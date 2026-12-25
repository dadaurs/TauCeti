import Mathlib
import TauCeti.RingTheory.Perfect.PointModule.BaseChange
import TauCeti.RingTheory.Length.BaseChange
import TauCeti.RingTheory.Length.Semilinear
open Module
theorem X {K V : Type*} [DivisionRing K] [AddCommGroup V]
    [Module K V] {S T : Submodule K V} [Module.Finite K (V ⧸ S)] (h : S < T) :
    finrank K (V ⧸ T) < finrank K (V ⧸ S) := by exact?
theorem Y {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    {H : Submodule K V} {x y : V} (hxy : x ∈ H ⊔ Submodule.span K {y}) (hx : x ∉ H) : y ∈ H ⊔ Submodule.span K {x} := by exact?
