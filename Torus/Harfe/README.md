# Cubical fixed point theorem

Copyright (c) 2026 harfe. The [MIT license](LICENSE) accompanies this source.

These three Lean files are adapted from [harfe/fixed-point-theorems-lean4](https://github.com/harfe/fixed-point-theorems-lean4/tree/770940ddf9878cf61952ed53d910b92bca841838/FixedPointTheorems), commit `770940ddf9878cf61952ed53d910b92bca841838` of 28 July 2026, originally targeting Lean 4.32.0. This copy targets Lean and Mathlib 4.35.0-rc3.

In dependency order, `cubical_sperner_prep.lean`, `cubical_sperner.lean` and `apply_cubical_sperner.lean` provide the proof of `fixed_point_unit_cube`. The port adjusts local import paths, narrows the tactic imports, marks two classical definitions noncomputable, and adapts the finite-index and membership proofs to the newer elaborator. The original proof follows the cubical Sperner argument of H. W. Kuhn.

The surrounding project's [Brouwer module](../Brouwer.lean) separately proves the needed ball statement by transforming the finite-dimensional supremum-norm ball into this unit cube. It uses no other results from the upstream package.
