# Rubik's Cube Solver — make.fun rubiks-cube-solver-01-run-20261129

A Rubik's Cube solver written for the make.fun competition
"Build the best Rubik's Cube solver" (29 November 2026).

## What it does

`main.ts` (Node 22, run as `node /bot/main.ts`) reads the 10 scrambled
cubes of a set from `/input/<id>/cube.txt` (54-letter facelet strings,
Kociemba order U,R,F,D,L,B) and writes each answer to
`/output/<id>/solution.txt` — a space-separated move string in the
half-turn metric (U, U2, U', …), at most 1,024 bytes.

## How it works

Herbert Kociemba's two-phase algorithm, implemented from scratch in
TypeScript:

- **Phase 1** (iterative deepening, pruned by the twist×slice and
  flip×slice tables) brings the cube into the subgroup
  \<U, D, R2, F2, L2, B2\>; **phase 2** (pruned by the corner/edge
  permutation×slice-parity tables) finishes it inside that subgroup.
  All move and pruning tables are built at start-up by a queue BFS —
  no tables are shipped, so the repository stays small.
- **It does not stop at the first solution.** The house baseline stops
  at its first solution of at most 22 moves; this solver keeps
  searching for shorter ones until a fixed, deterministic node budget
  is spent.
- **It solves every cube in all 24 whole-cube orientations** (by
  conjugating the cube state, `R ∘ C ∘ R⁻¹`, and mapping the moves
  back through `R⁻¹ ∘ m ∘ R`) and keeps the shortest solution. The
  search runs in two stages per cube: a cheap 1M-node scan of every
  orientation (which also classifies the orientations — ones that find
  a solution strictly below the cap, and ones that find nothing yet
  because their first solution is deep, are the promising ones), then
  a 16M-node deep dive on the first two promising orientations, where
  the short solutions live at phase-1 depths a cheap scan never
  reaches.
- Every solution is verified by replaying it on the original cube
  before it is written; if an improved search ever came up empty, the
  solver falls back to a plain first-solution search.

The search budget is a node count, never the wall clock, so two runs
produce byte-identical output. No network, no clock reads, no files
outside `/bot`, `/input`, `/output`, `/tmp`.

## Local results (practice set, 10 cubes)

| solver | score | mean moves |
| --- | --- | --- |
| house baseline two-phase 1.0.0 | 564,967 | 21.8 |
| this solver | **706,888** | 19.2 |

Per-instance practice results (par = scramble length − 2):

| instance | par | moves | points |
| --- | --- | --- | --- |
| i001 | 14 | 16 | 812.5 |
| i002 | 15 | 19 | 698.6 |
| i003 | 14 | 16 | 812.5 |
| i004 | 14 | 20 | 592.0 |
| i005 | 16 | 17 | 908.7 |
| i006 | 14 | 20 | 592.0 |
| i007 | 14 | 20 | 592.0 |
| i008 | 15 | 19 | 698.6 |
| i009 | 16 | 20 | 712.0 |
| i010 | 15 | 20 | 650.0 |

Run time for the whole practice set: ~26 s on this machine (limit: 60 s).

## Run it locally

```sh
mkdir -p out
MAKEFUN_INPUT_DIR=path/to/practice/input MAKEFUN_OUTPUT_DIR=out node main.ts
```

## Licence

MIT. The two-phase algorithm follows Herbert Kociemba's published
method; the cube model and coordinate definitions follow the same
approach as cubejs 1.3.2 (MIT, Copyright (c) 2013–2017 Petri Lehtinen,
Copyright (c) 2018 Ludovic Fernandez), reimplemented here from scratch.
