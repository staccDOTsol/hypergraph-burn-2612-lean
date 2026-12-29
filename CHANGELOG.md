# Changelog

## 2026-12-29

- Initial public release of `HypergraphBurn2612.lean` (standalone zero-import Lean `4.37.1` companion formalization for `hexagonmath.org/2612.10699`).
- Verified 11 headline theorems (5 with 0 axioms, 6 strictly `[propext, Classical.choice, Quot.sound]`), including `h5_refutes_conjecture` (for all rounds `t : Nat`) and the all-`k` chain lower bound and unbounded gap.
- Documented benign docstring note (`L21` name `h5_no_seed_size_le_2` vs actual `h5_no_pair_burns_all`/`h5_pair_never_burns_all`) while preserving the audited `.lean` file byte-for-byte.
- Added MIT `LICENSE`, `.github/FUNDING.yml`, `README.md`, and `SHA256SUMS.txt`.
