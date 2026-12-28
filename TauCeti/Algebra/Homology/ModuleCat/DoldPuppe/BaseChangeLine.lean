/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.DoldPuppe.ConnectiveBaseChange
public import TauCeti.Algebra.Homology.ModuleCat.DoldPuppe.Powers
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import TauCeti.RingTheory.DividedPowerAlgebra.RankOne

/-!
# Divided powers of the line after derived base change

Use the connective base change comparison to compute degree-zero cohomology of the
derived scalar extension of the divided powers of a free line. The class of the ordinary
power is the factorial times the divided power class. Modulo two the former vanishes
in weight two and the latter survives.
-/

public noncomputable section

universe u w w'

open CategoryTheory DerivedCategory DerivedCategory.Connective DividedPowerAlgebra

namespace TauCeti.DerivedDeRham

section

variable {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S)
  [HasDerivedCategory.{w} (ModuleCat.{u} R)] [HasDerivedCategory.{w'} (ModuleCat.{u} S)]
  (n : ℕ)

/-- Identify the homogeneous piece over `S` with the zeroth cohomology of the derived
scalar extension of the divided power of the free line over `R`. -/
def dividedPowerLineBaseChangeEquiv :
    (ModuleCat.of S S).dividedPower n ≃ₗ[S]
      (homologyFunctor (ModuleCat.{u} S) 0).obj ((derivedExtendScalars.{u, w, w'} f).obj
        ((derivedDividedPower R n).obj (shifted (ModuleCat.of R R) 0))) := by
  let X := shifted (ModuleCat.of R R) 0
  let Y := shifted (ModuleCat.of S S) 0
  let e : (baseChange.{u, w, w'} f).obj X ≅ Y :=
    ObjectProperty.isoMk _ (f.derivedExtendScalarsUnitIso 0)
  let a := connectiveDividedPowerBaseChangeIso f n X ≪≫
    (derivedDividedPower S n).mapIso e ≪≫
    projectiveIso (ModuleCat.dividedPower.functor.{u} S n) (ModuleCat.of S S)
  exact (((homologyFunctor (ModuleCat.{u} S) 0).mapIso a ≪≫
    (singleFunctorCompHomologyFunctorIso (ModuleCat.{u} S) 0).app _).symm).toLinearEquiv

/-- The class of the ordinary power in weight `n` is `n!` times the divided power class. -/
lemma dividedPowerLineBaseChangeEquiv_pow :
    dividedPowerLineBaseChangeEquiv.{u, w, w'} f n
      ⟨dp S 1 (1 : S) ^ n, by
        rw [← natFactorial_mul_dp_eq, ← nsmul_eq_mul]
        exact Submodule.smul_of_tower_mem _ _ (dp_mem_homogeneousSubmodule n _)⟩ =
    n.factorial • dividedPowerLineBaseChangeEquiv f n
      ⟨dp S n (1 : S), dp_mem_homogeneousSubmodule n _⟩ := by
  rw [← map_nsmul]
  congr 1
  apply Subtype.ext
  exact (natFactorial_mul_dp_eq n (1 : S)).symm.trans (nsmul_eq_mul _ _).symm

end

/-- After reduction modulo any `m > 1` dividing `n!`, the ordinary power represents
zero, whereas the divided power represents a nonzero class. This applies in particular
to weight `p` over a prime field of characteristic `p`. -/
theorem dividedPowerLineBaseChange_zmod_factorial (m n : ℕ) (hm : 1 < m) (h : m ∣ n.factorial)
    [HasDerivedCategory.{w} (ModuleCat.{0} ℤ)]
    [HasDerivedCategory.{w'} (ModuleCat.{0} (ZMod m))] :
    let e := dividedPowerLineBaseChangeEquiv.{0, w, w'} (Int.castRingHom (ZMod m)) n
    e ⟨dp (ZMod m) 1 (1 : ZMod m) ^ n, by
        rw [← natFactorial_mul_dp_eq, ← nsmul_eq_mul]
        exact Submodule.smul_of_tower_mem _ _ (dp_mem_homogeneousSubmodule n _)⟩ = 0 ∧
      e ⟨dp (ZMod m) n (1 : ZMod m), dp_mem_homogeneousSubmodule n _⟩ ≠ 0 := by
  intro e
  constructor
  · dsimp only [e]
    rw [dividedPowerLineBaseChangeEquiv_pow, ← Nat.cast_smul_eq_nsmul (ZMod m),
      (ZMod.natCast_eq_zero_iff _ _).mpr h, zero_smul]
  · intro he
    have : Fact (1 < m) := ⟨hm⟩
    exact dp_at_one_ne_zero (ZMod m) n (congrArg Subtype.val (e.injective
      (he.trans (map_zero e).symm)))

/-- In `H⁰(𝔽₂ ⊗ᴸ_ℤ LΓ²_ℤ(ℤ))` the ordinary square represents zero and the second
divided power represents a nonzero class. -/
theorem dividedPowerLineBaseChange_zmod_two
    [HasDerivedCategory.{w} (ModuleCat.{0} ℤ)]
    [HasDerivedCategory.{w'} (ModuleCat.{0} (ZMod 2))] :
    let e := dividedPowerLineBaseChangeEquiv.{0, w, w'} (Int.castRingHom (ZMod 2)) 2
    e ⟨dp (ZMod 2) 1 (1 : ZMod 2) ^ 2, by
        rw [← natFactorial_mul_dp_eq, ← nsmul_eq_mul]
        exact Submodule.smul_of_tower_mem _ _ (dp_mem_homogeneousSubmodule 2 _)⟩ = 0 ∧
      e ⟨dp (ZMod 2) 2 (1 : ZMod 2), dp_mem_homogeneousSubmodule 2 _⟩ ≠ 0 :=
  dividedPowerLineBaseChange_zmod_factorial 2 2 (by decide) (dvd_refl 2)

end TauCeti.DerivedDeRham
