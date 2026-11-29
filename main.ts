// Rubik's Cube solver for make.fun rubiks-cube-solver-01-run-20261129.
//
// Approach: Herbert Kociemba's two-phase algorithm (the same family as the
// house baseline, cubejs two-phase 1.0.0, MIT), implemented here from scratch
// in TypeScript, with three measurable improvements over the baseline driver:
//   1. the search does NOT stop at the first solution of <=22 moves; it keeps
//      searching for shorter ones until a fixed, deterministic node budget is
//      spent (node counting, never the wall clock, so two runs agree byte for
//      byte);
//   2. every cube is also solved in each of the 24 whole-cube orientations
//      and the shortest mapped-back solution wins;
//   3. the pruning tables are built with a queue BFS instead of a full-table
//      scan per depth, so table setup is fast.
//
// A run answers all 10 instances in one process, verifies every solution by
// replaying it on the original cube before writing it, and falls back to a
// plain first-solution search if an improved search ever comes up empty.
// No network, no clock reads, no files outside /bot, /input, /output, /tmp.
//
// The two-phase coordinates, move tables and pruning tables follow Kociemba's
// published algorithm (see Herbert Kociemba, "Cube Explorer", and the cubejs
// implementation of the same ideas, MIT, Copyright (c) 2013-2017 Petri
// Lehtinen, Copyright (c) 2018 Ludovic Fernandez). The code below is an
// independent implementation of that algorithm; the cube model constants
// (the six face turns) are the cube's definition, shared with the kit's
// generator and checker.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

// ------------------------------------------------------------------ tuning
// Fixed work budgets (node counts, not wall time) so the program is fully
// deterministic and finishes well inside the 60 s wall budget for 10 cubes.
const NODES_PER_CUBE = 57000000; // total search nodes allowed per cube
const SCAN_PER_ROTATION = 1000000; // cheap scan of every orientation
const DEEP_PER_ROTATION = 16000000; // deep dive on the best orientations
const DEEP_COUNT = 2; // how many orientations get a deep dive
const FIRST_MAXLEN = 22; // fallback first-solution search cap
const STOP_AT = 14; // a 14-move solution already scores the maximum possible
const INPUT = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUTPUT = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

// ---------------------------------------------------------------- cube model
const FACES = 'URFDLB';

// Corners URF UFL ULB UBR DFR DLF DBL DRB (0..7);
// edges UR UF UL UB DR DF DL DB FR FL BL BR (0..11).
// The six face turns as cubie permutations + orientation deltas.
const BASIC = [
  { cp: [3, 0, 1, 2, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }, // U
  { cp: [4, 1, 2, 0, 7, 5, 6, 3], co: [2, 0, 0, 1, 1, 0, 0, 2], ep: [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }, // R
  { cp: [1, 5, 2, 3, 0, 4, 6, 7], co: [1, 2, 0, 0, 2, 1, 0, 0], ep: [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11], eo: [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0] }, // F
  { cp: [0, 1, 2, 3, 5, 6, 7, 4], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }, // D
  { cp: [0, 2, 6, 3, 4, 1, 5, 7], co: [0, 1, 2, 0, 0, 2, 1, 0], ep: [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }, // L
  { cp: [0, 1, 3, 7, 4, 5, 2, 6], co: [0, 0, 1, 2, 0, 0, 2, 1], ep: [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7], eo: [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1] }, // B
];

type State = { cp: number[]; co: number[]; ep: number[]; eo: number[] };

function solvedState(): State {
  return { cp: [0, 1, 2, 3, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] };
}

/** Applies one clockwise quarter turn of face f (0..5) to s, in place. */
function quarterTurn(s: State, f: number): void {
  const m = BASIC[f];
  const ncp = new Array(8);
  const nco = new Array(8);
  for (let i = 0; i < 8; i++) {
    const from = m.cp[i];
    ncp[i] = s.cp[from];
    nco[i] = (s.co[from] + m.co[i]) % 3;
  }
  s.cp = ncp;
  s.co = nco;
  const nep = new Array(12);
  const neo = new Array(12);
  for (let i = 0; i < 12; i++) {
    const from = m.ep[i];
    nep[i] = s.ep[from];
    neo[i] = (s.eo[from] + m.eo[i]) % 2;
  }
  s.ep = nep;
  s.eo = neo;
}

/** Applies move number m (face*3 + power, power 0/1/2 = quarter/half/counter). */
function applyMove(s: State, m: number): void {
  const f = (m / 3) | 0;
  const times = (m % 3) + 1;
  for (let k = 0; k < times; k++) quarterTurn(s, f);
}

function isSolved(s: State): boolean {
  for (let i = 0; i < 8; i++) if (s.cp[i] !== i || s.co[i] !== 0) return false;
  for (let i = 0; i < 12; i++) if (s.ep[i] !== i || s.eo[i] !== 0) return false;
  return true;
}

// Facelet tables (Kociemba's net: faces U R F D L B, 9 facelets each).
const fIdx = (face: string, n: number): number => 9 * FACES.indexOf(face) + n - 1;
const CORNER_FACELET = [
  [fIdx('U', 9), fIdx('R', 1), fIdx('F', 3)], [fIdx('U', 7), fIdx('F', 1), fIdx('L', 3)],
  [fIdx('U', 1), fIdx('L', 1), fIdx('B', 3)], [fIdx('U', 3), fIdx('B', 1), fIdx('R', 3)],
  [fIdx('D', 3), fIdx('F', 9), fIdx('R', 7)], [fIdx('D', 1), fIdx('L', 9), fIdx('F', 7)],
  [fIdx('D', 7), fIdx('B', 9), fIdx('L', 7)], [fIdx('D', 9), fIdx('R', 9), fIdx('B', 7)],
];
const EDGE_FACELET = [
  [fIdx('U', 6), fIdx('R', 2)], [fIdx('U', 8), fIdx('F', 2)], [fIdx('U', 4), fIdx('L', 2)], [fIdx('U', 2), fIdx('B', 2)],
  [fIdx('D', 6), fIdx('R', 8)], [fIdx('D', 2), fIdx('F', 8)], [fIdx('D', 4), fIdx('L', 8)], [fIdx('D', 8), fIdx('B', 8)],
  [fIdx('F', 6), fIdx('R', 4)], [fIdx('F', 4), fIdx('L', 6)], [fIdx('B', 6), fIdx('L', 4)], [fIdx('B', 4), fIdx('R', 6)],
];
const CORNER_COLOR = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const EDGE_COLOR = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];

/** The cube a 54-letter facelet string names, or null when it names none. */
function fromFacelets(s: string): State | null {
  if (typeof s !== 'string' || !/^[URFDLB]{54}$/.test(s)) return null;
  for (let i = 0; i < 6; i++) if (s[9 * i + 4] !== FACES[i]) return null;
  const c = solvedState();
  const seenC = new Set<number>();
  for (let i = 0; i < 8; i++) {
    let ori = 0;
    while (ori < 3 && s[CORNER_FACELET[i][ori]] !== 'U' && s[CORNER_FACELET[i][ori]] !== 'D') ori++;
    if (ori === 3) return null;
    const col1 = s[CORNER_FACELET[i][(ori + 1) % 3]];
    const col2 = s[CORNER_FACELET[i][(ori + 2) % 3]];
    const j = CORNER_COLOR.findIndex((cc) => cc[0] === s[CORNER_FACELET[i][ori]] && cc[1] === col1 && cc[2] === col2);
    if (j < 0 || seenC.has(j)) return null;
    seenC.add(j);
    c.cp[i] = j;
    c.co[i] = ori;
  }
  const seenE = new Set<number>();
  for (let i = 0; i < 12; i++) {
    const a = s[EDGE_FACELET[i][0]];
    const b = s[EDGE_FACELET[i][1]];
    let j = EDGE_COLOR.findIndex((ec) => ec[0] === a && ec[1] === b);
    let o = 0;
    if (j < 0) {
      j = EDGE_COLOR.findIndex((ec) => ec[0] === b && ec[1] === a);
      o = 1;
    }
    if (j < 0 || seenE.has(j)) return null;
    seenE.add(j);
    c.ep[i] = j;
    c.eo[i] = o;
  }
  if (toFacelets(c) !== s) return null;
  return c;
}

function toFacelets(c: State): string {
  const out = new Array(54);
  for (let i = 0; i < 6; i++) out[9 * i + 4] = FACES[i];
  for (let i = 0; i < 8; i++) for (let n = 0; n < 3; n++) out[CORNER_FACELET[i][(n + c.co[i]) % 3]] = CORNER_COLOR[c.cp[i]][n];
  for (let i = 0; i < 12; i++) for (let n = 0; n < 2; n++) out[EDGE_FACELET[i][(n + c.eo[i]) % 2]] = EDGE_COLOR[c.ep[i]][n];
  return out.join('');
}

const moveName = (m: number): string => FACES[(m / 3) | 0] + ['', '2', "'"][m % 3];

// ---------------------------------------------------------------- coordinates
const cnk = (n: number, k: number): number => {
  if (n < k) return 0;
  if (k > n / 2) k = n - k;
  let s = 1;
  for (let i = n, j = 1; i !== n - k; i--, j++) {
    s *= i;
    s /= j;
  }
  return s;
};
const fact = (n: number): number => {
  let r = 1;
  for (let i = 2; i <= n; i++) r *= i;
  return r;
};
const rotateLeft = (a: number[], l: number, r: number): void => {
  const t = a[l];
  for (let i = l; i < r; i++) a[i] = a[i + 1];
  a[r] = t;
};
const rotateRight = (a: number[], l: number, r: number): void => {
  const t = a[r];
  for (let i = r; i > l; i--) a[i] = a[i - 1];
  a[l] = t;
};

/**
 * A permutation coordinate: which positions the pieces `start..end` occupy
 * (combination part) and in what order (Lehmer part). `fromEnd` counts the
 * combination from the last position, which is how the slice-edge coordinate
 * (FR,FL,BL,BR) is defined so that index 0..23 means "slice edges at home".
 */
function permGet(perm: number[], start: number, end: number, fromEnd: boolean): number {
  const maxOur = end - start;
  const maxB = fact(maxOur + 1);
  const maxAll = perm.length - 1;
  const our = new Array(maxOur + 1).fill(-1);
  let a = 0;
  let b = 0;
  let x = 0;
  if (fromEnd) {
    for (let j = maxAll; j >= 0; j--) {
      if (start <= perm[j] && perm[j] <= end) {
        a += cnk(maxAll - j, x + 1);
        our[maxOur - x] = perm[j];
        x++;
      }
    }
  } else {
    for (let j = 0; j <= maxAll; j++) {
      if (start <= perm[j] && perm[j] <= end) {
        a += cnk(j, x + 1);
        our[x] = perm[j];
        x++;
      }
    }
  }
  for (let j = maxOur; j >= 0; j--) {
    let k = 0;
    while (our[j] !== start + j) {
      rotateLeft(our, 0, j);
      k++;
    }
    b = (j + 1) * b + k;
  }
  return a * maxB + b;
}

function permSet(perm: number[], start: number, end: number, fromEnd: boolean, index: number): void {
  const maxOur = end - start;
  const maxB = fact(maxOur + 1);
  const maxAll = perm.length - 1;
  const our = new Array(maxOur + 1);
  for (let i = 0; i <= maxOur; i++) our[i] = i + start;
  let b = index % maxB;
  let a = (index / maxB) | 0;
  for (let i = 0; i <= maxAll; i++) perm[i] = -1;
  for (let j = 1; j <= maxOur; j++) {
    let k = b % (j + 1);
    b = (b / (j + 1)) | 0;
    while (k > 0) {
      rotateRight(our, 0, j);
      k--;
    }
  }
  let x = maxOur;
  if (fromEnd) {
    for (let j = 0; j <= maxAll; j++) {
      const c = cnk(maxAll - j, x + 1);
      if (a - c >= 0) {
        perm[j] = our[maxOur - x];
        a -= c;
        x--;
      }
    }
  } else {
    for (let j = maxAll; j >= 0; j--) {
      const c = cnk(j, x + 1);
      if (a - c >= 0) {
        perm[j] = our[x];
        a -= c;
        x--;
      }
    }
  }
}

const twistGet = (s: State): number => {
  let v = 0;
  for (let i = 0; i <= 6; i++) v = 3 * v + s.co[i];
  return v;
};
const twistSet = (s: State, v: number): void => {
  let parity = 0;
  for (let i = 6; i >= 0; i--) {
    const ori = v % 3;
    v = (v / 3) | 0;
    s.co[i] = ori;
    parity += ori;
  }
  s.co[7] = (3 - (parity % 3)) % 3;
};
const flipGet = (s: State): number => {
  let v = 0;
  for (let i = 0; i <= 10; i++) v = 2 * v + s.eo[i];
  return v;
};
const flipSet = (s: State, v: number): void => {
  let parity = 0;
  for (let i = 10; i >= 0; i--) {
    const ori = v % 2;
    v = (v / 2) | 0;
    s.eo[i] = ori;
    parity += ori;
  }
  s.eo[11] = (2 - (parity % 2)) % 2;
};
const frtobrGet = (s: State): number => permGet(s.ep, 8, 11, true);
const frtobrSet = (s: State, v: number): void => permSet(s.ep, 8, 11, true, v);
const urftodlfGet = (s: State): number => permGet(s.cp, 0, 5, false);
const urftodlfSet = (s: State, v: number): void => permSet(s.cp, 0, 5, false, v);
const urtodfGet = (s: State): number => permGet(s.ep, 0, 5, false);
const urtodfSet = (s: State, v: number): void => permSet(s.ep, 0, 5, false, v);
const urtoulGet = (s: State): number => permGet(s.ep, 0, 2, false);
const urtoulSet = (s: State, v: number): void => permSet(s.ep, 0, 2, false, v);
const ubtodfGet = (s: State): number => permGet(s.ep, 3, 5, false);
const ubtodfSet = (s: State, v: number): void => permSet(s.ep, 3, 5, false, v);

const cornerParity = (s: State): number => {
  let n = 0;
  for (let i = 7; i >= 1; i--) for (let j = i - 1; j >= 0; j--) if (s.cp[j] > s.cp[i]) n++;
  return n % 2;
};

// ---------------------------------------------------------------- tables
const N_TWIST = 2187;
const N_FLIP = 2048;
const N_FRTOBR = 11880;
const N_SLICE = 495;
const N_SLICE2 = 24;
const N_URFTODLF = 20160;
const N_URTODF = 20160;
const N_URTOUL = 1320;
const N_UBTODF = 1320;

const PARITY_MOVE = [
  [1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1],
  [0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0],
];
/** Phase 2's moves: U, U2, U', R2, F2, D, D2, D', L2, B2. */
const MOVES2 = [0, 1, 2, 4, 7, 9, 10, 11, 13, 16];
const IN_MOVES2 = new Uint8Array(18);
for (const m of MOVES2) IN_MOVES2[m] = 1;

/** Moves allowed after a move of face `last` (6 = start): no face twice in a
 * row, and opposite faces only in the order U D, R L, F B. */
function nextMoves(last: number, moves: number[]): Int8Array {
  const out: number[] = [];
  for (const m of moves) {
    const face = (m / 3) | 0;
    if (last === 6 || (face !== last && face !== last - 3)) out.push(m);
  }
  return Int8Array.from(out);
}
const ALL_MOVES = Array.from({ length: 18 }, (_, m) => m);
const NEXT1 = Array.from({ length: 7 }, (_, last) => nextMoves(last, ALL_MOVES));
const NEXT2 = Array.from({ length: 7 }, (_, last) => nextMoves(last, MOVES2));

const T: {
  twist: Int32Array; flip: Int32Array; frtobr: Int32Array;
  urftodlf: Int32Array; urtodf: Int32Array; urtoul: Int32Array; ubtodf: Int32Array;
  merge: Int32Array;
  sliceTwist: Int8Array; sliceFlip: Int8Array;
  sliceUrfParity: Int8Array; sliceUrParity: Int8Array;
} = {} as never;

/** Move table for one coordinate: table[i*18 + m] = coordinate after move m. */
function buildMoveTable(get: (s: State) => number, set: (s: State, v: number) => void, size: number): Int32Array {
  const table = new Int32Array(size * 18);
  const s = solvedState();
  for (let i = 0; i < size; i++) {
    set(s, i);
    for (let f = 0; f < 6; f++) {
      for (let p = 0; p < 3; p++) {
        quarterTurn(s, f);
        table[i * 18 + f * 3 + p] = get(s);
      }
      quarterTurn(s, f); // fourth turn restores the face
    }
  }
  return table;
}

/** Pruning table by queue BFS: table[i] = distance from 0 under `moves`. */
function buildPruning(size: number, moves: number[], next: (i: number, m: number) => number): Int8Array {
  const table = new Int8Array(size).fill(-1);
  table[0] = 0;
  const queue = new Int32Array(size);
  queue[0] = 0;
  let head = 0;
  let tail = 1;
  while (head < tail) {
    const i = queue[head++];
    const d = table[i] + 1;
    for (let k = 0; k < moves.length; k++) {
      const j = next(i, moves[k]);
      if (table[j] < 0) {
        table[j] = d;
        queue[tail++] = j;
      }
    }
  }
  return table;
}

function buildTables(): void {
  T.twist = buildMoveTable(twistGet, twistSet, N_TWIST);
  T.flip = buildMoveTable(flipGet, flipSet, N_FLIP);
  T.frtobr = buildMoveTable(frtobrGet, frtobrSet, N_FRTOBR);
  T.urftodlf = buildMoveTable(urftodlfGet, urftodlfSet, N_URFTODLF);
  T.urtodf = buildMoveTable(urtodfGet, urtodfSet, N_URTODF);
  T.urtoul = buildMoveTable(urtoulGet, urtoulSet, N_URTOUL);
  T.ubtodf = buildMoveTable(ubtodfGet, ubtodfSet, N_UBTODF);
  // Merge of URtoUL + UBtoDF into URtoDF (both < 336 once the slice is home).
  T.merge = new Int32Array(336 * 336);
  const a = solvedState();
  const b = solvedState();
  for (let x = 0; x < 336; x++) {
    for (let y = 0; y < 336; y++) {
      urtoulSet(a, x);
      ubtodfSet(b, y);
      let v = 0;
      for (let i = 0; i < 8; i++) {
        if (a.ep[i] !== -1) {
          if (b.ep[i] !== -1) {
            v = -1;
            break;
          }
          b.ep[i] = a.ep[i];
        }
      }
      T.merge[x * 336 + y] = v === -1 ? -1 : urtodfGet(b);
    }
  }
  T.sliceTwist = buildPruning(N_SLICE * N_TWIST, ALL_MOVES, (i, m) => {
    const slice = i % N_SLICE;
    const twist = (i / N_SLICE) | 0;
    return T.twist[twist * 18 + m] * N_SLICE + ((T.frtobr[slice * 24 * 18 + m] / 24) | 0);
  });
  T.sliceFlip = buildPruning(N_SLICE * N_FLIP, ALL_MOVES, (i, m) => {
    const slice = i % N_SLICE;
    const flip = (i / N_SLICE) | 0;
    return T.flip[flip * 18 + m] * N_SLICE + ((T.frtobr[slice * 24 * 18 + m] / 24) | 0);
  });
  T.sliceUrfParity = buildPruning(N_SLICE2 * N_URFTODLF * 2, MOVES2, (i, m) => {
    const parity = i % 2;
    const slice = ((i / 2) | 0) % N_SLICE2;
    const c = (i / 2 / N_SLICE2) | 0;
    return (T.urftodlf[c * 18 + m] * N_SLICE2 + T.frtobr[slice * 18 + m]) * 2 + PARITY_MOVE[parity][m];
  });
  T.sliceUrParity = buildPruning(N_SLICE2 * N_URTODF * 2, MOVES2, (i, m) => {
    const parity = i % 2;
    const slice = ((i / 2) | 0) % N_SLICE2;
    const c = (i / 2 / N_SLICE2) | 0;
    return (T.urtodf[c * 18 + m] * N_SLICE2 + T.frtobr[slice * 18 + m]) * 2 + PARITY_MOVE[parity][m];
  });
}

// ---------------------------------------------------------------- the search
type SolveOpts = { maxLen: number; nodeBudget: number; first: boolean };

/**
 * Two-phase search for `cube`: phase 1 by iterative deepening into the
 * subgroup <U, D, R2, F2, L2, B2>, then phase 2 inside the moves left.
 * Returns the best solution found within `nodeBudget` nodes (null when none
 * fits maxLen). Deterministic: the budget is a node count, never the clock.
 */
function solveCube(cube: State, { maxLen, nodeBudget, first }: SolveOpts): { moves: number[] | null; nodes: number } {
  const flip0 = flipGet(cube);
  const twist0 = twistGet(cube);
  const frtobr0 = frtobrGet(cube);
  const slice0 = (frtobr0 / 24) | 0;
  const parity0 = cornerParity(cube);
  const urftodlf0 = urftodlfGet(cube);
  const urtoul0 = urtoulGet(cube);
  const ubtodf0 = ubtodfGet(cube);

  // Hoisted table references: the search below is the hot loop.
  const flipT = T.flip;
  const twistT = T.twist;
  const frtobrT = T.frtobr;
  const urftodlfT = T.urftodlf;
  const urtodfT = T.urtodf;
  const urtoulT = T.urtoul;
  const ubtodfT = T.ubtodf;
  const mergeT = T.merge;
  const sliceFlipT = T.sliceFlip;
  const sliceTwistT = T.sliceTwist;
  const sliceUrfT = T.sliceUrfParity;
  const sliceUrT = T.sliceUrParity;

  const path = new Int8Array(64);
  let best: number[] | null = null;
  let bestLen = maxLen + 1;
  let spent = 0;
  let stop = false;

  const dist1 = (flip: number, twist: number, slice: number): number => {
    const a = sliceFlipT[N_SLICE * flip + slice];
    const b = sliceTwistT[N_SLICE * twist + slice];
    return a > b ? a : b;
  };
  const dist2 = (urtodf: number, urftodlf: number, frtobr: number, parity: number): number => {
    const a = sliceUrT[(N_SLICE2 * urtodf + frtobr) * 2 + parity];
    const b = sliceUrfT[(N_SLICE2 * urftodlf + frtobr) * 2 + parity];
    return a > b ? a : b;
  };

  function phase2(depth: number, togo: number, urtodf: number, urftodlf: number, frtobr: number, parity: number, last: number): boolean {
    if (++spent > nodeBudget) {
      stop = true;
      return false;
    }
    const d = dist2(urtodf, urftodlf, frtobr, parity);
    if (togo === 0) return d === 0;
    if (d > togo) return false;
    const next = NEXT2[last];
    for (let k = 0; k < next.length; k++) {
      const m = next[k];
      path[depth] = m;
      if (phase2(depth + 1, togo - 1, urtodfT[urtodf * 18 + m], urftodlfT[urftodlf * 18 + m], frtobrT[frtobr * 18 + m], PARITY_MOVE[parity][m], (m / 3) | 0)) return true;
      if (stop) return false;
    }
    return false;
  }

  function startPhase2(d1: number): void {
    let urftodlf = urftodlf0;
    let frtobr = frtobr0;
    let parity = parity0;
    let urtoul = urtoul0;
    let ubtodf = ubtodf0;
    for (let i = 0; i < d1; i++) {
      const m = path[i];
      urftodlf = urftodlfT[urftodlf * 18 + m];
      frtobr = frtobrT[frtobr * 18 + m];
      parity = PARITY_MOVE[parity][m];
      urtoul = urtoulT[urtoul * 18 + m];
      ubtodf = ubtodfT[ubtodf * 18 + m];
    }
    const urtodf = mergeT[urtoul * 336 + ubtodf];
    const last = d1 === 0 ? 6 : (path[d1 - 1] / 3) | 0;
    const d2min = dist2(urtodf, urftodlf, frtobr, parity);
    for (let d2 = d2min; d1 + d2 < bestLen; d2++) {
      if (phase2(d1, d2, urtodf, urftodlf, frtobr, parity, last)) {
        best = Array.from(path.subarray(0, d1 + d2));
        bestLen = d1 + d2;
        if (first) stop = true;
        return;
      }
      if (stop) return;
    }
  }

  function phase1(depth: number, togo: number, flip: number, twist: number, slice: number, last: number): void {
    if (++spent > nodeBudget) {
      stop = true;
      return;
    }
    const d = dist1(flip, twist, slice);
    if (togo === 0) {
      if (d === 0 && (depth === 0 || !IN_MOVES2[path[depth - 1]])) startPhase2(depth);
      return;
    }
    if (d > togo) return;
    const next = NEXT1[last];
    for (let k = 0; k < next.length; k++) {
      const m = next[k];
      path[depth] = m;
      phase1(depth + 1, togo - 1, flipT[flip * 18 + m], twistT[twist * 18 + m], (frtobrT[slice * 24 * 18 + m] / 24) | 0, (m / 3) | 0);
      if (stop) return;
    }
  }

  for (let d1 = 0; d1 < bestLen && !stop; d1++) phase1(0, d1, flip0, twist0, slice0, 6);
  return { moves: best, nodes: Math.min(spent, nodeBudget) };
}

// ---------------------------------------------------------------- rotations
// 3D geometry of the net: face normals, picture-right (u) and picture-down (v).
const NORM: number[][] = [[0, 1, 0], [1, 0, 0], [0, 0, 1], [0, -1, 0], [-1, 0, 0], [0, 0, -1]];
const UAX: number[][] = [[1, 0, 0], [0, 0, -1], [1, 0, 0], [1, 0, 0], [0, 0, 1], [-1, 0, 0]];
const VAX: number[][] = [[0, 0, 1], [0, -1, 0], [0, -1, 0], [0, 0, -1], [0, -1, 0], [0, -1, 0]];

function matMul(a: number[][], b: number[][]): number[][] {
  const out: number[][] = [[0, 0, 0], [0, 0, 0], [0, 0, 0]];
  for (let i = 0; i < 3; i++) for (let j = 0; j < 3; j++) for (let k = 0; k < 3; k++) out[i][j] += a[i][k] * b[k][j];
  return out;
}
function matVec(a: number[][], v: number[]): number[] {
  return [a[0][0] * v[0] + a[0][1] * v[1] + a[0][2] * v[2], a[1][0] * v[0] + a[1][1] * v[1] + a[1][2] * v[2], a[2][0] * v[0] + a[2][1] * v[1] + a[2][2] * v[2]];
}
const matKey = (a: number[][]): string => a.flat().join(',');

/** Composition of states: (a∘b) is the state after applying b's moves and then
 * a's, in the same convention as applyMove (new cp[to] = a.cp[b.cp[to]]). */
function compose(a: State, b: State): State {
  const cp = new Array(8);
  const co = new Array(8);
  for (let i = 0; i < 8; i++) {
    cp[i] = a.cp[b.cp[i]];
    co[i] = (a.co[b.cp[i]] + b.co[i]) % 3;
  }
  const ep = new Array(12);
  const eo = new Array(12);
  for (let i = 0; i < 12; i++) {
    ep[i] = a.ep[b.ep[i]];
    eo[i] = (a.eo[b.ep[i]] + b.eo[i]) % 2;
  }
  return { cp, co, ep, eo };
}

function invertState(a: State): State {
  const cp = new Array(8);
  const co = new Array(8);
  for (let i = 0; i < 8; i++) cp[a.cp[i]] = i;
  for (let i = 0; i < 8; i++) co[i] = (3 - a.co[cp[i]]) % 3;
  const ep = new Array(12);
  const eo = new Array(12);
  for (let i = 0; i < 12; i++) ep[a.ep[i]] = i;
  for (let i = 0; i < 12; i++) eo[i] = (2 - a.eo[ep[i]]) % 2;
  return { cp, co, ep, eo };
}

/** The state a single move number m leaves a solved cube in. */
function moveState(m: number): State {
  const s = solvedState();
  applyMove(s, m);
  return s;
}

const statesEqual = (a: State, b: State): boolean =>
  a.cp.every((v, i) => v === b.cp[i]) && a.co.every((v, i) => v === b.co[i]) &&
  a.ep.every((v, i) => v === b.ep[i]) && a.eo.every((v, i) => v === b.eo[i]);

/** The 24 whole-cube rotations as cube symmetries: each holds the rotation
 * state R (the solved cube's pieces rotated, centres fixed) and conj[m], the
 * move number equal to R^-1 ∘ m ∘ R. Solving the conjugated cube
 * R ∘ C ∘ R^-1 and mapping its moves back through conj solves C. */
type Rotation = { rot: State; rotInv: State; conj: number[] };
function buildRotations(): Rotation[] {
  // Facelet centres (x3 to stay integral): 3*normal + u*(c-1) + v*(r-1).
  // (Using the bare corner points would collide: three facelets share one.)
  const posKey = new Map<string, number>();
  const posOf: number[][] = new Array(54);
  for (let f = 0; f < 6; f++) {
    for (let r = 0; r < 3; r++) {
      for (let c = 0; c < 3; c++) {
        const idx = f * 9 + r * 3 + c;
        const p = [
          3 * NORM[f][0] + UAX[f][0] * (c - 1) + VAX[f][0] * (r - 1),
          3 * NORM[f][1] + UAX[f][1] * (c - 1) + VAX[f][1] * (r - 1),
          3 * NORM[f][2] + UAX[f][2] * (c - 1) + VAX[f][2] * (r - 1),
        ];
        posOf[idx] = p;
        posKey.set(p.join(','), idx);
      }
    }
  }
  // Rotation group generated by 90-degree turns about X and Y.
  const rx = [[1, 0, 0], [0, 0, -1], [0, 1, 0]];
  const ry = [[0, 0, 1], [0, 1, 0], [-1, 0, 0]];
  const seen = new Map<string, number[][]>();
  const queue: number[][][] = [[[1, 0, 0], [0, 1, 0], [0, 0, 1]]];
  seen.set(matKey(queue[0]), queue[0]);
  while (queue.length > 0) {
    const a = queue.shift()!;
    for (const g of [rx, ry]) {
      const b = matMul(g, a);
      const k = matKey(b);
      if (!seen.has(k)) {
        seen.set(k, b);
        queue.push(b);
      }
    }
  }
  const solved = 'UUUUUUUUU' + 'RRRRRRRRR' + 'FFFFFFFFF' + 'DDDDDDDDD' + 'LLLLLLLLL' + 'BBBBBBBBB';
  const moveStates = Array.from({ length: 18 }, (_, m) => moveState(m));
  const rotations: Rotation[] = [];
  for (const a of seen.values()) {
    // Rotate the solved cube's stickers, then restore the centre letters.
    const perm = new Array(54);
    for (let old = 0; old < 54; old++) {
      const p2 = matVec(a, posOf[old]);
      perm[posKey.get(p2.join(','))!] = old;
    }
    const out = new Array(54);
    for (let i = 0; i < 54; i++) out[i] = solved[perm[i]];
    for (let i = 0; i < 6; i++) out[9 * i + 4] = FACES[i];
    const rot = fromFacelets(out.join(''))!;
    const rotInv = invertState(rot);
    // conj[m] = the move number of R^-1 ∘ m ∘ R (a single face move, since
    // R is a rotation): found by matching against the 18 move states.
    const conj = new Array(18);
    for (let m = 0; m < 18; m++) {
      const c = compose(compose(rotInv, moveStates[m]), rot);
      const hit = moveStates.findIndex((ms) => statesEqual(ms, c));
      if (hit < 0) throw new Error('rotation does not conjugate moves to moves');
      conj[m] = hit;
    }
    rotations.push({ rot, rotInv, conj });
  }
  // Identity first, then the rest in generation order (fixed, deterministic).
  const isIdentity = (r: Rotation): boolean => isSolved(r.rot);
  rotations.sort((x, y) => (isIdentity(x) ? 0 : 1) - (isIdentity(y) ? 0 : 1));
  return rotations;
}

// ---------------------------------------------------------------- driver
function solveOne(facelets: string, rotations: Rotation[]): number[] {
  const cube = fromFacelets(facelets);
  if (cube === null) return [];
  // Pass 1: a plain first solution, the fallback everything else improves on.
  let best: number[] | null = null;
  let spent = 0;
  for (const maxLen of [FIRST_MAXLEN, 24, 28]) {
    const r = solveCube(cube, { maxLen, nodeBudget: 2000000, first: true });
    spent += r.nodes;
    if (r.moves !== null) {
      best = r.moves;
      break;
    }
    if (spent > 4000000) break;
  }
  if (best === null) return [];
  // Pass 2 (scan): every other orientation once, cheaply, at a FIXED maxLen
  // (the initial best minus one) so the results classify the orientations:
  // tier A found a solution strictly below the cap (measured: those are the
  // orientations whose deep search jumps several moves at once); tier B found
  // exactly the cap (measured: those bottom out there and never improve);
  // tier C found nothing yet (its first solution is deep, which is often
  // where the short ones live).
  const scanMaxLen = best.length - 1;
  const tierA: number[] = [];
  const tierC: number[] = [];
  for (let ri = 1; ri < rotations.length; ri++) {
    if (best.length <= STOP_AT) break;
    if (spent >= NODES_PER_CUBE) break;
    const rot = rotations[ri];
    const rotCube = compose(compose(rot.rot, cube), rot.rotInv);
    const r = solveCube(rotCube, { maxLen: scanMaxLen, nodeBudget: SCAN_PER_ROTATION, first: false });
    spent += r.nodes;
    if (r.moves !== null) {
      const mapped = r.moves.map((m) => rot.conj[m]);
      const check = fromFacelets(facelets)!;
      for (const m of mapped) applyMove(check, m);
      if (isSolved(check)) {
        if (mapped.length < scanMaxLen) tierA.push(ri);
        if (mapped.length < best.length) best = mapped;
      } else {
        tierC.push(ri);
      }
    } else {
      tierC.push(ri);
    }
  }
  // Pass 3 (deep dive): spend the remaining budget on a few orientations,
  // spread across tier A (then tier C), looking for strictly shorter
  // solutions. A deep search can jump several moves at once (the short
  // solutions live at phase-1 depths a cheap scan never reaches).
  const picks: number[] = [];
  picks.push(...tierA.slice(0, DEEP_COUNT));
  if (picks.length < DEEP_COUNT) picks.push(...tierC.slice(0, DEEP_COUNT - picks.length));
  for (const ri of picks) {
    if (best.length <= STOP_AT) break;
    if (spent >= NODES_PER_CUBE) break;
    const rot = rotations[ri];
    const rotCube = compose(compose(rot.rot, cube), rot.rotInv);
    const cap = Math.min(DEEP_PER_ROTATION, NODES_PER_CUBE - spent);
    const r = solveCube(rotCube, { maxLen: best.length - 1, nodeBudget: cap, first: false });
    spent += r.nodes;
    if (r.moves !== null) {
      const mapped = r.moves.map((m) => rot.conj[m]);
      const check = fromFacelets(facelets)!;
      for (const m of mapped) applyMove(check, m);
      if (isSolved(check)) best = mapped;
    }
  }
  // Final safety: only ever return a solution verified on the original cube.
  const verify = fromFacelets(facelets)!;
  for (const m of best) applyMove(verify, m);
  if (!isSolved(verify)) {
    const r = solveCube(cube, { maxLen: FIRST_MAXLEN, nodeBudget: 2000000, first: true });
    if (r.moves !== null) return r.moves;
    return [];
  }
  return best;
}

function main(): void {
  buildTables();
  const rotations = buildRotations();
  for (const id of readdirSync(INPUT).sort()) {
    const facelets = readFileSync(join(INPUT, id, 'cube.txt'), 'utf8').trim();
    let moves: number[] = [];
    try {
      moves = solveOne(facelets, rotations);
    } catch {
      moves = [];
    }
    mkdirSync(join(OUTPUT, id), { recursive: true });
    writeFileSync(join(OUTPUT, id, 'solution.txt'), moves.map(moveName).join(' ') + '\n');
  }
}

main();
