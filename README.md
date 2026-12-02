[![make.fun](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)
[![Rank](https://make.fun/badge/nonogram-solver-01-run-20261202/golden-tapir-28/nonogram-solver-01-run-20261202/rank.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)
[![Reward](https://make.fun/badge/nonogram-solver-01-run-20261202/golden-tapir-28/nonogram-solver-01-run-20261202/reward.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)

Bounty: https://make.fun/c/nonogram-solver-01-run-20261202

# Nonogram solver

A Node 22 solver for the make.fun nonogram-solver bounty. It reads ten
`puzzle.txt` instances from `$MAKEFUN_INPUT_DIR` and writes a
`solution.txt` grid for each one under `$MAKEFUN_OUTPUT_DIR`.

## Approach

- **Exact line solving by dynamic programming.** For every row and column,
  two DP tables (prefix and suffix feasibility) compute exactly which
  cells can be filled and which can be empty in some placement consistent
  with the known cells. Cells forced by every placement are fixed.
  The tables are verified against brute-force enumeration on thousands
  of random lines.
- **Propagation in rounds.** Lines are solved round by round until a
  fixed point; each round solves every dirty line once, which keeps
  cascades cheap.
- **Probing at the root.** Each unknown cell is tried both ways with
  propagation; when one value contradicts, the cell is fixed to the
  other. This collapses puzzles whose cells are locally determined.
- **Backtracking search.** When propagation and probing leave cells
  unknown, the search branches on the line with the fewest consistent
  placements (counted cheaply by DP), trying its placements in order of
  agreement with the crossing lines' remaining fill ratios, with full
  propagation at every node. A line with too many placements falls back
  to branching on a single cell.
- **Deterministic budgets.** Search is capped by a node budget scaled to
  the grid size, never by wall-clock time, so two runs write identical
  bytes. Every instance always gets a valid-format answer, even when
  the search budget runs out (best-effort fallback grid).

## Practice set

| Instance | Size | Result |
| --- | --- | --- |
| i001–i004 | 17–30 a side | solved |
| i005 | 44 × 43 | see BUILD_LOG.md |
| i006 | 49 × 40 | solved (probing collapses it) |
| i007–i010 | 60–69 a side | see BUILD_LOG.md |

The house baseline (line-guess 1.0.0) scores 200,000 on the practice set.
Details, timings and the determinism check are in
`../nonogram-solver-dev/BUILD_LOG.md` (not part of this repository).

## Run locally

```sh
mkdir -p out
MAKEFUN_INPUT_DIR=<kit>/practice/input MAKEFUN_OUTPUT_DIR=out node main.ts
```

Node 22, standard library only, no network, no dependencies.
