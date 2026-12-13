# paired-hall — finite paired Hall certificates

The reusable mechanism inside the Erdős #1035 bridge, owned as its
own named object. Clone inherits the plan, never the status.

## Exact object
A finite list system with an aggregate pair table and banded cut
bounds that certify a system of distinct representatives (matching),
without constructing the table from any host graph. Solver-facing
reduction: certificate data in, matching out.

## What is proved here (PURE, one pin)
Lean **v4.36.0 + Mathlib v4.36.0**, `-DwarningAsError=true`, zero
sorry, standard axioms only, CI replay + axiom audit
(`lean/PairedHall.lean`, fresh implementation in this repo Dec 13,
2026; provenance: unsolved-math-lab PR #168 head `ddb9e68`, was
v4.33.1):

- `weightedCuts` — pair-mass bookkeeping for contained/meeting roles.
- `exists_injective_of_banded_cuts` — small/middle/single cuts ⇒ Hall.
- `exists_injective_of_pair_certificate` — pair table ⇒ matching.
- **Clone promotion gate**
  `exists_assignment_load_le_one_of_pair_certificate`: certificate
  profile data in ⇒ assignment with every vertex load `≤ 1` out
  (`load_le_one_of_injective`). A Sidon Joint 2 / EFX clone is a
  bridge exactly when it supplies lists, pair weights, and the
  banded cuts; resemblance supplies none of them.

Source bridge: Cinna Davis's written Erdős #1035 proof (**CLAIM,
not ours**, unrefereed, no full independent audit). This repo does
not settle #1035.

## Cube pair table (computational, exact)
`check_cube.py`: roles = even-parity vertices of `Q_d`, labels =
odd-parity vertices, lists = neighbours, uniform pair table on
`N(a) × N(a)`. Exact Fraction check over all label subsets:
certificate holds for `d = 1..5` (t = d), falsifiers rejected
(forced load-2 system; collapsed Q₃ lists), boundary d=1/empty.
This is the bare-cube neighbour system only — **not** Davis's table
for a host graph with deleted edges.

## Residual / next flip
Construct the pair table for the cube host graph (hidden labels →
candidate lists → fixed-point balancing) under deleted edges, or
instantiate the promotion gate for Sidon Joint 2 / EFX with real
profile data satisfying the banded cuts. Exact flip: one clone
instance whose cut bounds are proved, not asserted.

## Labels
PURE finite certificate core / computational cube check / CLAIM
source proof / conditional clones. No Palomar/upstream submission.
