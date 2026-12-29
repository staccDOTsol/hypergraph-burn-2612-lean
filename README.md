> Support independent formalization work (one-time or monthly): https://github.com/sponsors/staccDOTsol

# hypergraph-burn-2612-lean

Standalone zero-import Lean `4.37.1` companion formalization for `hexagonmath.org/2612.10699` (2026-12-29, "Counterexamples and a sharp bound for proportional hypergraph burning"): formally verifies the smallest counterexample `H_5 = ({0,1,2,3,4}, {{0,1,2}, {2,3,4}})` at proportion `p = 2/5` (`lazy_b = 3 > 2 = ceil((2/5) * 5)`) and the all-`k` edge-firing budget inequalities for the chain family `H_{2k+1}`.

Author: `@staccoverflow` (https://x.com/staccoverflow)

## Verified Theorems (`namespace HypergraphBurn2612`)

Zero imports, zero `sorry`, zero `native_decide`, zero `set_option`. Of the 11 headline theorems, **5 use 0 axioms** and 6 depend strictly on `[propext, Classical.choice, Quot.sound]`:

- `h5_edge_threshold_eq_two` (**`0` axioms**): every edge of `H_5` has size `3` and threshold `ceil((2/5) * 3) = 2 < 3` (spreads fire).
- `h5_conjectured_bound_eq_two` (**`0` axioms**): `ceil((2/5) * 5) = 2`.
- `h5_seed_013_burns_all` (**`0` axioms**): `{0, 1, 3}` burns all 5 vertices of `H_5` in 2 rounds.
- `h5_no_pair_burns_all` (**`0` axioms**) & `h5_pair_stalls_at_step_two` (**`0` axioms**): no seed of size `<= 2` burns all 5 vertices, and every such seed stabilizes by round 2.
- `h5_pair_never_burns_all` (std-3): for all `i, j < 5` and **ALL** rounds `t : Nat`, `seedSet [i, j]` never burns all 5 vertices.
- `h5_refutes_conjecture` (std-3): packages the strict violation `3 > 2` for `H_5` at `p = 2/5`.
- `fire_step_adds_at_most_one`, `chain_lower_bound_all_k`, `chain_exceeds_conjectured_bound`, and `chain_unbounded_gap` (std-3): edge-firing budget proving `k + 1 <= |S|` for any chain of `k` 3-edges of threshold `2`, giving `ceil((2/5) * (2k + 1)) < k + 1` for all `k >= 2` and an unbounded `Omega(k)` additive gap.

Note on docstrings: header line 21 names `h5_no_seed_size_le_2`, whereas the actual proved theorems are `h5_no_pair_burns_all` and `h5_pair_never_burns_all`; lines 225-235 contain trailing `#print axioms` statements. The `.lean` file is kept byte-for-byte identical to the audited SHA256.

## Contents

- `HypergraphBurn2612.lean` (`237` lines, `10,801` bytes, SHA256 `21f26b061bd8b396752eb38e78ff417ab968e6ced593ec822b6bce817e232b3e`)
- `LICENSE` (MIT)
- `CHANGELOG.md`
- `.github/FUNDING.yml`
- `SHA256SUMS.txt`

## Verification

```sh
elan run leanprover/lean4:v4.37.1 lean -DautoImplicit=false HypergraphBurn2612.lean
shasum -a 256 -c SHA256SUMS.txt
```

Full classification across all rational `p` in `(0, 1]` appears in `https://hexagonmath.org/2612.10699`.
