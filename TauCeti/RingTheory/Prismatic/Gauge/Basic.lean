/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.LinearMap
public import Mathlib.Algebra.Module.LinearMap.End

/-!
# Algebraic gauges in filtration indices

Bhatt, *Prismatic F-gauges*, §3.3 and Remark 3.4.6. Index `i` here
corresponds to internal degree `-i`, so `t` lowers the index. These are
ordinary modules with no finiteness, completeness or injectivity assumptions.
-/

public section

universe u v

namespace TauCeti.Prismatic.Gauge

/-- The homogeneous pieces of a gauge, with its two adjacent operators. -/
structure Diagram (W : Type u) [CommRing W] (p : ℕ) where
  /-- The module at filtration index i, of internal degree −i. -/
  M : ℤ → Type v
  [add (i : ℤ) : AddCommGroup (M i)]
  [moduleW (i : ℤ) : Module W (M i)]
  /-- The operator lowering the filtration index. -/
  t (i : ℤ) : M (i + 1) →ₗ[W] M i
  /-- The operator raising the filtration index. -/
  u (i : ℤ) : M i →ₗ[W] M (i + 1)
  tu (i : ℤ) (x : M i) : t i (u i x) = p • x
  ut (i : ℤ) (x : M (i + 1)) : u i (t i x) = p • x

attribute [instance] Diagram.add Diagram.moduleW

end TauCeti.Prismatic.Gauge
