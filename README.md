# Futoshiki Blitz Solver

[![make.fun bounty](https://make.fun/badge/u-bryanphan-futoshiki-blitz-fastest-inequality-grid-e089a989.svg)](https://make.fun/bounty/u-bryanphan-futoshiki-blitz-fastest-inequality-grid-e089a989)
[![rank](https://make.fun/badge/u-bryanphan-futoshiki-blitz-fastest-inequality-grid-e089a989/iAm-182/futoshiki-blitz-solver/rank.svg)](https://make.fun/bounty/u-bryanphan-futoshiki-blitz-fastest-inequality-grid-e089a989)
[![reward](https://make.fun/badge/u-bryanphan-futoshiki-blitz-fastest-inequality-grid-e089a989/iAm-182/futoshiki-blitz-solver/reward.svg)](https://make.fun/bounty/u-bryanphan-futoshiki-blitz-fastest-inequality-grid-e089a989)

A fast Futoshiki solver in pure Python (standard library only), built for the
[make.fun bounty](https://make.fun/bounty/u-bryanphan-futoshiki-blitz-fastest-inequality-grid-e089a989)
"Futoshiki Blitz: Fastest Inequality Grid Solver".

`main.py` reads a batch of Futoshiki puzzles (grid sizes 4x4 to 8x8) from
`/input/<id>.in` and writes the solved grids to `/output/<id>.out`, honouring
`MAKEFUN_INPUT_DIR` / `MAKEFUN_OUTPUT_DIR` when set, with a stdin/stdout
fallback for local hand-runs.

## Approach

- Each cell's candidate values are a bitmask domain.
- Static bounds from inequality chains: a cell sitting above a chain of *k*
  strictly smaller cells cannot take a value ≤ *k*, and symmetrically below.
- Queue-driven propagation: a singleton value leaves its row and column;
  each inequality `a < b` trims `a` below `b`'s largest candidate and `b`
  above `a`'s smallest, propagated through empty cells to a fixpoint.
- Row/column deductions: hidden singles, hidden pairs/triples and naked
  pairs/triples, applied on dirty units through a worklist.
- Branching on the cell with the fewest candidates (MRV), tie-broken by
  dynamic degree (open neighbours per candidate), with least-constraining
  value order for cells with more than two candidates.
- If plain search exceeds a node budget, root probing (singleton consistency)
  prunes candidate values that lead to a contradiction, then search resumes.

The solver is deterministic: identical input bytes always produce identical
output bytes.
