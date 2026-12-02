// Nonogram solver for make.fun nonogram-solver-01-run-20261202.
//
// Approach: exact line solving by dynamic programming (for every row and
// column, compute which cells can be filled and which can be empty in some
// placement consistent with the known cells, and fix the forced ones),
// propagated to a fixed point, plus deterministic backtracking search.
// The search branches on the most constrained line's first unknown cell,
// trying filled first (the planted grids are dense, roughly half filled),
// with full propagation at every node. All budgets are counted in search
// nodes, never in wall-clock time, so two runs write identical bytes.
//
// Node 22, TypeScript erasable syntax, Node stdlib only, no network.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const INPUT_DIR = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUTPUT_DIR = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

const UNKNOWN = -1;
const EMPTY = 0;
const FILLED = 1;

interface Puzzle {
  width: number;
  height: number;
  rows: number[][];
  cols: number[][];
}

function parsePuzzle(text: string): Puzzle {
  const lines = text.split('\n');
  // Drop a trailing empty line produced by the final newline.
  while (lines.length > 0 && lines[lines.length - 1] === '') lines.pop();
  const parts = lines[0].trim().split(/\s+/);
  const width = Number(parts[0]);
  const height = Number(parts[1]);
  const clue = (line: string): number[] => {
    const t = line.trim();
    if (t === '' || t === '0') return [];
    return t.split(/\s+/).map(Number);
  };
  const rows: number[][] = [];
  for (let y = 0; y < height; y++) rows.push(clue(lines[1 + y] ?? '0'));
  const cols: number[][] = [];
  for (let x = 0; x < width; x++) cols.push(clue(lines[1 + height + x] ?? '0'));
  return { width, height, rows, cols };
}

/**
 * Exact line solving. Given one line's clue and its current cells
 * (UNKNOWN / EMPTY / FILLED), return the list of forced assignments as
 * [index, value] pairs, or null when no placement is consistent at all.
 *
 * Two dynamic programs are built: pref[i][j] says the first j blocks fit
 * inside the first i cells, suff[i][j] says blocks j..end fit inside cells
 * i..end. A cell can be filled exactly when some block can cover it in a
 * placement whose prefix and suffix are both feasible; it can be empty
 * exactly when some split of the blocks leaves it out.
 *
 * Scratch buffers are reused across calls: the search calls this very
 * often, and allocating the tables per call dominates the runtime.
 * Forced assignments are written as [index, value] pairs into FORCED_BUF;
 * the function returns their count, or -1 when no placement is
 * consistent at all.
 */
const LINE_SCRATCH = {
  emptyPrefix: new Int32Array(128),
  pref: new Uint8Array(128 * 64),
  suff: new Uint8Array(128 * 64),
  canFill: new Uint8Array(128),
};
const FORCED_BUF = new Int32Array(256);

function solveLine(clue: number[], cells: Int8Array): number {
  const n = cells.length;
  const k = clue.length;
  const stride = k + 1;

  // Prefix counts of known-empty cells, so a block's clearance is O(1).
  const emptyPrefix = LINE_SCRATCH.emptyPrefix;
  for (let i = 0; i < n; i++) {
    emptyPrefix[i + 1] = emptyPrefix[i] + (cells[i] === EMPTY ? 1 : 0);
  }
  const blockClear = (a: number, b: number): boolean => emptyPrefix[b] - emptyPrefix[a] === 0;

  // pref[i * stride + j]: first j blocks fit in cells[0..i-1].
  const pref = LINE_SCRATCH.pref;
  pref.fill(0, 0, (n + 1) * stride);
  pref[0] = 1;
  for (let i = 1; i <= n; i++) {
    for (let j = 0; j <= k; j++) {
      let ok = 0;
      if (cells[i - 1] !== FILLED && pref[(i - 1) * stride + j]) ok = 1;
      if (j > 0) {
        const len = clue[j - 1];
        if (i >= len && blockClear(i - len, i)) {
          // The cell before the block is its separator: it must be empty,
          // and the earlier blocks must fit in the cells before it.
          const before = i - len - 1;
          const prevOk =
            before < 0
              ? j - 1 === 0
              : cells[before] !== FILLED && pref[before * stride + (j - 1)];
          if (prevOk) ok = 1;
        }
      }
      pref[i * stride + j] = ok;
    }
  }

  // suff[i * stride + j]: blocks j..k-1 fit in cells[i..n-1].
  const suff = LINE_SCRATCH.suff;
  suff.fill(0, 0, (n + 1) * stride);
  suff[n * stride + k] = 1;
  for (let i = n - 1; i >= 0; i--) {
    for (let j = k; j >= 0; j--) {
      let ok = 0;
      if (cells[i] !== FILLED && suff[(i + 1) * stride + j]) ok = 1;
      if (j < k) {
        const len = clue[j];
        if (i + len <= n && blockClear(i, i + len)) {
          const after = i + len;
          // A block ending at the line's end leaves no cells for the
          // remaining blocks, so they must all be placed already.
          if (after >= n) {
            if (j + 1 === k) ok = 1;
          } else if (cells[after] !== FILLED && suff[(after + 1) * stride + (j + 1)]) {
            ok = 1;
          }
        }
      }
      suff[i * stride + j] = ok;
    }
  }

  if (!pref[n * stride + k]) return -1;

  const canFill = LINE_SCRATCH.canFill;
  canFill.fill(0, 0, n);
  for (let j = 0; j < k; j++) {
    const len = clue[j];
    for (let s = 0; s + len <= n; s++) {
      if (!blockClear(s, s + len)) continue;
      // A block starting at the line's start must be the first block, or
      // the earlier blocks would have no cells left.
      const beforeOk =
        s === 0 ? j === 0 : pref[(s - 1) * stride + j] && cells[s - 1] !== FILLED;
      if (!beforeOk) continue;
      const after = s + len;
      // A block ending at the line's end must be the last block, or the
      // remaining blocks would have no cells left.
      const afterOk =
        after >= n
          ? j + 1 === k
          : suff[(after + 1) * stride + (j + 1)] && cells[after] !== FILLED;
      if (!afterOk) continue;
      for (let t = s; t < s + len; t++) canFill[t] = 1;
    }
  }

  let forcedCount = 0;
  for (let i = 0; i < n; i++) {
    let canEmpty = 0;
    if (cells[i] !== FILLED) {
      for (let j = 0; j <= k; j++) {
        if (pref[i * stride + j] && suff[(i + 1) * stride + j]) {
          canEmpty = 1;
          break;
        }
      }
    }
    if (!canFill[i] && !canEmpty) return -1;
    if (cells[i] === UNKNOWN) {
      if (canFill[i] && !canEmpty) {
        FORCED_BUF[2 * forcedCount] = i;
        FORCED_BUF[2 * forcedCount + 1] = FILLED;
        forcedCount++;
      } else if (!canFill[i] && canEmpty) {
        FORCED_BUF[2 * forcedCount] = i;
        FORCED_BUF[2 * forcedCount + 1] = EMPTY;
        forcedCount++;
      }
    }
  }
  return forcedCount;
}

/**
 * Propagate line solving over the grid until nothing changes.
 * Returns false on contradiction, true otherwise. The grid is mutated.
 * `seed` lists the lines to start from: null means every line (used for
 * the first pass), while a search node only seeds the lines crossing the
 * cells it just set, because its parent's grid was already fully
 * propagated and only those lines can have changed.
 *
 * Lines are solved in rounds: each round solves every dirty line once,
 * gathering the next round's dirty set as it goes. Line solving is
 * monotone (more known cells can only force more), so batching the
 * changes of one round is sound, and it avoids re-solving the same line
 * after every single cell change of a cascade.
 */
function propagate(grid: Int8Array, puzzle: Puzzle, seed: number[] | null): boolean {
  const { width, height } = puzzle;
  const totalLines = height + width;
  const inDirty = new Uint8Array(totalLines);
  let dirty: number[] = seed ?? Array.from({ length: totalLines }, (_, l) => l);
  for (const l of dirty) inDirty[l] = 1;
  const lineCells = new Int8Array(Math.max(width, height));
  while (dirty.length > 0) {
    const batch = dirty;
    dirty = [];
    for (const l of batch) inDirty[l] = 0;
    for (const line of batch) {
      let clue: number[];
      let n: number;
      if (line < height) {
        clue = puzzle.rows[line];
        n = width;
        for (let x = 0; x < width; x++) lineCells[x] = grid[line * width + x];
      } else {
        const x = line - height;
        clue = puzzle.cols[x];
        n = height;
        for (let y = 0; y < height; y++) lineCells[y] = grid[y * width + x];
      }
      // A line with no unknown cells can never change again, so solving
      // it again is wasted work.
      let hasUnknown = false;
      for (let i = 0; i < n; i++) {
        if (lineCells[i] === UNKNOWN) {
          hasUnknown = true;
          break;
        }
      }
      if (!hasUnknown) continue;
      const forcedCount = solveLine(clue, lineCells.subarray(0, n));
      if (forcedCount < 0) return false;
      for (let f = 0; f < forcedCount; f++) {
        const i = FORCED_BUF[2 * f];
        const value = FORCED_BUF[2 * f + 1];
        if (line < height) {
          const idx = line * width + i;
          if (grid[idx] === UNKNOWN) {
            grid[idx] = value;
            const colLine = height + i;
            if (!inDirty[colLine]) {
              dirty.push(colLine);
              inDirty[colLine] = 1;
            }
          }
        } else {
          const x = line - height;
          const idx = i * width + x;
          if (grid[idx] === UNKNOWN) {
            grid[idx] = value;
            if (!inDirty[i]) {
              dirty.push(i);
              inDirty[i] = 1;
            }
          }
        }
      }
    }
  }
  return true;
}

function countUnknown(grid: Int8Array): number {
  let c = 0;
  for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) c++;
  return c;
}

/**
 * Pick the branching cell: the first unknown cell of the line (row or
 * column) with the fewest unknown cells. Returns its flat index, or -1
 * when the grid is complete.
 */
function pickBranchCell(grid: Int8Array, puzzle: Puzzle): number {
  const { width, height } = puzzle;
  let bestLine = -1;
  let bestCount = Infinity;
  let bestFirst = -1;
  for (let y = 0; y < height; y++) {
    let count = 0;
    let first = -1;
    for (let x = 0; x < width; x++) {
      if (grid[y * width + x] === UNKNOWN) {
        if (first < 0) first = y * width + x;
        count++;
      }
    }
    if (count > 0 && count < bestCount) {
      bestCount = count;
      bestLine = y;
      bestFirst = first;
      if (count === 1) break;
    }
  }
  if (bestCount === 1) return bestFirst;
  for (let x = 0; x < width; x++) {
    let count = 0;
    let first = -1;
    for (let y = 0; y < height; y++) {
      if (grid[y * width + x] === UNKNOWN) {
        if (first < 0) first = y * width + x;
        count++;
      }
    }
    if (count > 0 && count < bestCount) {
      bestCount = count;
      bestLine = height + x;
      bestFirst = first;
      if (count === 1) break;
    }
  }
  void bestLine;
  return bestFirst;
}

interface SearchState {
  nodes: number;
  limit: number;
}

/**
 * Count a line's consistent placements, capped at cap + 1, by the same
 * dynamic program as solveLine's prefix table. Cheap (O(n * k)) and
 * exact up to the cap, so the search can branch on the line with the
 * fewest placements without enumerating every candidate line's
 * placements first.
 */
const COUNT_SCRATCH = new Int32Array(128 * 64);

function countPlacements(clue: number[], cells: Int8Array, cap: number): number {
  const n = cells.length;
  const k = clue.length;
  const stride = k + 1;
  const limit = cap + 1;
  const ways = COUNT_SCRATCH;
  ways.fill(0, 0, (n + 1) * stride);
  ways[0] = 1;
  const emptyPrefix = LINE_SCRATCH.emptyPrefix;
  for (let i = 0; i < n; i++) {
    emptyPrefix[i + 1] = emptyPrefix[i] + (cells[i] === EMPTY ? 1 : 0);
  }
  for (let i = 1; i <= n; i++) {
    for (let j = 0; j <= k; j++) {
      let total = 0;
      if (cells[i - 1] !== FILLED) total += ways[(i - 1) * stride + j];
      if (j > 0) {
        const len = clue[j - 1];
        if (i >= len && emptyPrefix[i] - emptyPrefix[i - len] === 0) {
          const before = i - len - 1;
          if (before < 0) {
            if (j - 1 === 0) total += 1;
          } else if (cells[before] !== FILLED) {
            total += ways[before * stride + (j - 1)];
          }
        }
      }
      ways[i * stride + j] = total > limit ? limit : total;
    }
  }
  return ways[n * stride + k];
}

const PLACEMENT_CAP = 500;

/**
 * Enumerate every placement of one line's blocks consistent with the
 * known cells, as 0/1 arrays. Returns null when the count exceeds `cap`
 * (the caller then treats the line as too loose to branch on).
 */
function linePlacements(clue: number[], cells: Int8Array, cap: number): Int8Array[] | null {
  const n = cells.length;
  const k = clue.length;
  // Suffix minimum lengths: blocks from j onward plus the gaps between them.
  const suffixMin = new Int32Array(k + 1);
  for (let j = k - 1; j >= 0; j--) {
    suffixMin[j] = suffixMin[j + 1] + clue[j] + (j + 1 < k ? 1 : 0);
  }
  const out: Int8Array[] = [];
  const cur = new Int8Array(n);
  // Work budget: enumerating a nearly-inconsistent line can explore a
  // huge tree before concluding it has few placements, so stop early and
  // report the line as unusable for branching instead.
  let calls = 0;
  const CALL_CAP = 3000;
  const place = (block: number, pos: number): void => {
    if (out.length > cap || ++calls > CALL_CAP) return;
    if (block === k) {
      for (let t = pos; t < n; t++) if (cells[t] === FILLED) return;
      const p = new Int8Array(n);
      for (let t = 0; t < pos; t++) p[t] = cur[t];
      out.push(p);
      return;
    }
    const len = clue[block];
    const lastStart = n - suffixMin[block];
    for (let s = pos; s <= lastStart; s++) {
      // The gap before the block must hold no filled cell.
      let ok = true;
      for (let t = pos; t < s; t++) {
        if (cells[t] === FILLED) {
          ok = false;
          break;
        }
      }
      if (!ok) continue;
      // The block itself must hold no empty cell.
      for (let t = s; t < s + len; t++) {
        if (cells[t] === EMPTY) {
          ok = false;
          break;
        }
      }
      if (!ok) continue;
      // The cell right after the block is its separator and must not be
      // filled, or the two blocks would merge into one.
      if (s + len < n && cells[s + len] === FILLED) continue;
      for (let t = s; t < s + len; t++) cur[t] = FILLED;
      place(block + 1, s + len + 1);
      for (let t = s; t < s + len; t++) cur[t] = EMPTY;
      if (out.length > cap) return;
      // A filled cell at s would be left uncovered by any later start.
      if (cells[s] === FILLED) break;
    }
  };
  place(0, 0);
  if (out.length > cap || calls > CALL_CAP) return null;
  return out;
}

interface Branch {
  line: number;
  placements: Int8Array[];
}

/**
 * Choose the branching line: the line with the fewest unknown cells.
 * Its placements are counted (cheaply, by dynamic programming) only to
 * decide whether placement branching is worthwhile: when the line has
 * few placements, branch over the whole line; otherwise branch on a
 * single cell. Placement branches fix an entire line at once but cost
 * far more per node (a whole line of changes cascades), so they are
 * used only when the placement count is small.
 */
function chooseBranch(grid: Int8Array, puzzle: Puzzle): Branch | 'single' | null {
  const { width, height } = puzzle;
  const lineCells = new Int8Array(Math.max(width, height));
  // The five lines with the fewest unknown cells are the only candidates
  // worth counting placements for.
  const candidates: number[] = [];
  const unknowns: number[] = [];
  for (let line = 0; line < height + width; line++) {
    let unknown = 0;
    if (line < height) {
      for (let x = 0; x < width; x++) {
        if (grid[line * width + x] === UNKNOWN) unknown++;
      }
    } else {
      const x = line - height;
      for (let y = 0; y < height; y++) {
        if (grid[y * width + x] === UNKNOWN) unknown++;
      }
    }
    if (unknown === 0) continue;
    unknowns[line] = unknown;
    let pos = candidates.length;
    candidates.push(line);
    while (pos > 0 && unknowns[candidates[pos - 1]] > unknown) {
      candidates[pos] = candidates[pos - 1];
      pos--;
    }
    candidates[pos] = line;
    if (candidates.length > 5) candidates.pop();
  }
  if (candidates.length === 0) return null;
  let bestLine = -1;
  let bestCount = Infinity;
  let bestUnknown = Infinity;
  for (const line of candidates) {
    let clue: number[];
    let n: number;
    if (line < height) {
      clue = puzzle.rows[line];
      n = width;
      for (let x = 0; x < width; x++) lineCells[x] = grid[line * width + x];
    } else {
      const x = line - height;
      clue = puzzle.cols[x];
      n = height;
      for (let y = 0; y < height; y++) lineCells[y] = grid[y * width + x];
    }
    const count = countPlacements(clue, lineCells.subarray(0, n), PLACEMENT_CAP);
    if (count < bestCount || (count === bestCount && unknowns[line] < bestUnknown)) {
      bestCount = count;
      bestUnknown = unknowns[line];
      bestLine = line;
      if (count <= 2) break;
    }
  }
  if (bestCount > PLACEMENT_CAP) return 'single';
  // Placement branches are used only when the line has very few
  // placements: fixing a whole line cascades far more expensively than
  // setting one cell, so a loose line is branched on cell by cell.
  if (bestCount > 12) return 'single';
  let clue: number[];
  let n: number;
  if (bestLine < height) {
    clue = puzzle.rows[bestLine];
    n = width;
    for (let x = 0; x < width; x++) lineCells[x] = grid[bestLine * width + x];
  } else {
    const x = bestLine - height;
    clue = puzzle.cols[x];
    n = height;
    for (let y = 0; y < height; y++) lineCells[y] = grid[y * width + x];
  }
  const placements = linePlacements(clue, lineCells.subarray(0, n), PLACEMENT_CAP);
  if (placements === null) return 'single';
  return { line: bestLine, placements };
}

function search(grid: Int8Array, puzzle: Puzzle, state: SearchState): Int8Array | null {
  state.nodes++;
  if (state.nodes > state.limit) return null;
  const branch = chooseBranch(grid, puzzle);
  if (branch === null) {
    // No unknown cells left: accept only a grid that satisfies every clue.
    return verifyGrid(grid, puzzle) ? grid : null;
  }
  const { width, height } = puzzle;
  if (branch === 'single') {
    // Fallback: branch on one cell of the most constrained line, trying
    // first the value its row and column still need most.
    const cell = pickBranchCell(grid, puzzle);
    if (cell < 0) return grid;
    const y = Math.floor(cell / width);
    const x = cell % width;
    let rowFilled = 0;
    let rowUnknown = 0;
    for (let xx = 0; xx < width; xx++) {
      const v = grid[y * width + xx];
      if (v === FILLED) rowFilled++;
      else if (v === UNKNOWN) rowUnknown++;
    }
    let colFilled = 0;
    let colUnknown = 0;
    for (let yy = 0; yy < height; yy++) {
      const v = grid[yy * width + x];
      if (v === FILLED) colFilled++;
      else if (v === UNKNOWN) colUnknown++;
    }
    const rowNeed = rowUnknown > 0 ? (puzzle.rows[y].reduce((a, b) => a + b, 0) - rowFilled) / rowUnknown : 0.5;
    const colNeed = colUnknown > 0 ? (puzzle.cols[x].reduce((a, b) => a + b, 0) - colFilled) / colUnknown : 0.5;
    const values = (rowNeed + colNeed) / 2 >= 0.5 ? [FILLED, EMPTY] : [EMPTY, FILLED];
    for (const value of values) {
      const next = grid.slice();
      next[cell] = value;
      if (!propagate(next, puzzle, [y, height + x])) continue;
      const solved = search(next, puzzle, state);
      if (solved !== null) return solved;
      if (state.nodes > state.limit) return null;
    }
    return null;
  }
  // Branch over the whole line's placements: each one fixes an entire
  // line, so propagation cascades much further than a single cell.
  // Try the placements most in agreement with the crossing lines first:
  // for each crossing line, its remaining fill ratio estimates how likely
  // each of its unknown cells is to be filled, and a placement that
  // agrees with those ratios is the most likely to be part of a solution.
  // The order is deterministic (a stable sort over generation order).
  const line = branch.line;
  const isRow = line < height;
  const need = new Float64Array(isRow ? width : height);
  if (isRow) {
    for (let x = 0; x < width; x++) {
      let filled = 0;
      let unknown = 0;
      for (let y = 0; y < height; y++) {
        const v = grid[y * width + x];
        if (v === FILLED) filled++;
        else if (v === UNKNOWN) unknown++;
      }
      const total = puzzle.cols[x].reduce((a, b) => a + b, 0);
      need[x] = unknown > 0 ? (total - filled) / unknown : 0.5;
    }
  } else {
    const x = line - height;
    for (let y = 0; y < height; y++) {
      let filled = 0;
      let unknown = 0;
      for (let xx = 0; xx < width; xx++) {
        const v = grid[y * width + xx];
        if (v === FILLED) filled++;
        else if (v === UNKNOWN) unknown++;
      }
      const total = puzzle.rows[y].reduce((a, b) => a + b, 0);
      need[y] = unknown > 0 ? (total - filled) / unknown : 0.5;
    }
  }
  const scored = branch.placements.map((p) => {
    let score = 0;
    for (let i = 0; i < p.length; i++) {
      score += p[i] === FILLED ? need[i] : 1 - need[i];
    }
    return { p, score };
  });
  scored.sort((a, b) => b.score - a.score);
  for (const { p: placement } of scored) {
    const next = grid.slice();
    const seeds: number[] = [];
    if (isRow) {
      for (let x = 0; x < width; x++) {
        const idx = line * width + x;
        if (next[idx] === UNKNOWN) {
          next[idx] = placement[x];
          seeds.push(height + x);
        }
      }
    } else {
      const x = line - height;
      for (let y = 0; y < height; y++) {
        const idx = y * width + x;
        if (next[idx] === UNKNOWN) {
          next[idx] = placement[y];
          seeds.push(y);
        }
      }
    }
    if (!propagate(next, puzzle, seeds)) continue;
    const solved = search(next, puzzle, state);
    if (solved !== null) return solved;
    if (state.nodes > state.limit) return null;
  }
  return null;
}

/**
 * Probing: for each unknown cell, try both values with propagation. When
 * one value contradicts, the cell is fixed to the other. This is the
 * workhorse for loose puzzles whose lines each have hundreds of
 * placements: line solving alone cannot fix their cells, but a single
 * trial often contradicts through the crossing lines. Only run at the
 * root, before searching: per-node probing would cost far more than it
 * saves. The work is capped by the number of cells probed per round, so
 * it is deterministic.
 */
function probeRoot(grid: Int8Array, puzzle: Puzzle): boolean {
  const { width, height } = puzzle;
  const MAX_CELLS_PER_ROUND = 400;
  const MAX_ROUNDS = 3;
  // The scan continues where the previous round stopped (wrapping
  // around), so later rounds probe different cells instead of re-probing
  // the same first ones.
  let scanPos = 0;
  for (let round = 0; round < MAX_ROUNDS; round++) {
    const fixedLines: number[] = [];
    const fixedSeen = new Uint8Array(height + width);
    let probed = 0;
    let fixed = 0;
    let step = 0;
    for (; step < grid.length && probed < MAX_CELLS_PER_ROUND; step++) {
      const cell = (scanPos + step) % grid.length;
      if (grid[cell] !== UNKNOWN) continue;
      probed++;
      const y = Math.floor(cell / width);
      const x = cell % width;
      const trial = grid.slice();
      trial[cell] = FILLED;
      const fillOk = propagate(trial, puzzle, [y, height + x]);
      let emptyOk = true;
      if (fillOk) {
        const trial2 = grid.slice();
        trial2[cell] = EMPTY;
        emptyOk = propagate(trial2, puzzle, [y, height + x]);
      }
      if (!fillOk && !emptyOk) return false;
      let value = -1;
      if (!fillOk) value = EMPTY;
      else if (!emptyOk) value = FILLED;
      if (value >= 0) {
        grid[cell] = value;
        fixed++;
        if (!fixedSeen[y]) {
          fixedSeen[y] = 1;
          fixedLines.push(y);
        }
        if (!fixedSeen[height + x]) {
          fixedSeen[height + x] = 1;
          fixedLines.push(height + x);
        }
      }
    }
    scanPos = (scanPos + step) % grid.length;
    if (fixed > 0) {
      if (!propagate(grid, puzzle, fixedLines)) return false;
    }
    if (fixed === 0) break;
  }
  return true;
}

/** Node budget per puzzle, scaled by grid size (deterministic work). */
function nodeLimitFor(puzzle: Puzzle): number {
  const cells = puzzle.width * puzzle.height;
  if (cells <= 600) return 2000;
  if (cells <= 1500) return 3000;
  if (cells <= 2500) return 3000;
  return 1500;
}

/**
 * Verify a complete grid against every clue. Used as a safety net before
 * accepting a searched grid as solved.
 */
function verifyGrid(grid: Int8Array, puzzle: Puzzle): boolean {
  const { width, height } = puzzle;
  const clueOf = (cells: number[]): number[] => {
    const out: number[] = [];
    let run = 0;
    for (const c of cells) {
      if (c === FILLED) run++;
      else if (run > 0) {
        out.push(run);
        run = 0;
      }
    }
    if (run > 0) out.push(run);
    return out;
  };
  const same = (a: number[], b: number[]): boolean =>
    a.length === b.length && a.every((v, i) => v === b[i]);
  for (let y = 0; y < height; y++) {
    const row: number[] = [];
    for (let x = 0; x < width; x++) row.push(grid[y * width + x]);
    if (!same(clueOf(row), puzzle.rows[y])) return false;
  }
  for (let x = 0; x < width; x++) {
    const col: number[] = [];
    for (let y = 0; y < height; y++) col.push(grid[y * width + x]);
    if (!same(clueOf(col), puzzle.cols[x])) return false;
  }
  return true;
}

/**
 * Best-effort fallback grid: line-solve what can be solved, then fill each
 * remaining unknown cell by the average of its row's and column's remaining
 * fill ratios. Always returns a valid-format grid.
 */
function fallbackGrid(puzzle: Puzzle): Int8Array {
  const { width, height } = puzzle;
  const grid = new Int8Array(width * height).fill(UNKNOWN);
  propagate(grid, puzzle, null);
  const rowSum = puzzle.rows.map((c) => c.reduce((a, b) => a + b, 0));
  const colSum = puzzle.cols.map((c) => c.reduce((a, b) => a + b, 0));
  for (let y = 0; y < height; y++) {
    let rowFilled = 0;
    let rowUnknown = 0;
    for (let x = 0; x < width; x++) {
      const v = grid[y * width + x];
      if (v === FILLED) rowFilled++;
      else if (v === UNKNOWN) rowUnknown++;
    }
    for (let x = 0; x < width; x++) {
      const idx = y * width + x;
      if (grid[idx] !== UNKNOWN) continue;
      let colFilled = 0;
      let colUnknown = 0;
      for (let yy = 0; yy < height; yy++) {
        const v = grid[yy * width + x];
        if (v === FILLED) colFilled++;
        else if (v === UNKNOWN) colUnknown++;
      }
      const rowNeed = rowUnknown > 0 ? (rowSum[y] - rowFilled) / rowUnknown : 0;
      const colNeed = colUnknown > 0 ? (colSum[x] - colFilled) / colUnknown : 0;
      grid[idx] = (rowNeed + colNeed) / 2 >= 0.5 ? FILLED : EMPTY;
    }
  }
  return grid;
}

function gridText(grid: Int8Array, puzzle: Puzzle): string {
  const { width, height } = puzzle;
  const lines: string[] = [];
  for (let y = 0; y < height; y++) {
    let row = '';
    for (let x = 0; x < width; x++) {
      row += grid[y * width + x] === FILLED ? '#' : '.';
    }
    lines.push(row);
  }
  return lines.join('\n') + '\n';
}

function solvePuzzle(puzzle: Puzzle): Int8Array {
  const { width, height } = puzzle;
  const grid = new Int8Array(width * height).fill(UNKNOWN);
  // Full propagation first, then probing, then search. Search only
  // re-solves lines affected by its own branches.
  if (!propagate(grid, puzzle, null)) return fallbackGrid(puzzle);
  if (countUnknown(grid) === 0) {
    return verifyGrid(grid, puzzle) ? grid : fallbackGrid(puzzle);
  }
  if (!probeRoot(grid, puzzle)) return fallbackGrid(puzzle);
  if (countUnknown(grid) === 0) {
    return verifyGrid(grid, puzzle) ? grid : fallbackGrid(puzzle);
  }
  const state: SearchState = { nodes: 0, limit: nodeLimitFor(puzzle) };
  const solved = search(grid, puzzle, state);
  if (solved !== null) return solved;
  return fallbackGrid(puzzle);
}

for (const id of readdirSync(INPUT_DIR).sort()) {
  const puzzlePath = join(INPUT_DIR, id, 'puzzle.txt');
  let text: string;
  try {
    text = readFileSync(puzzlePath, 'utf8');
  } catch {
    continue;
  }
  const puzzle = parsePuzzle(text);
  const grid = solvePuzzle(puzzle);
  mkdirSync(join(OUTPUT_DIR, id), { recursive: true });
  writeFileSync(join(OUTPUT_DIR, id, 'solution.txt'), gridText(grid, puzzle));
}
