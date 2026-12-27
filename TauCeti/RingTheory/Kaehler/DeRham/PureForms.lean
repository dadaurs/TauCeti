/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import TauCeti.RingTheory.AdicCompletion.DerivedComplete.Extension
public import TauCeti.RingTheory.Kaehler.DeRham.Basic

/-!
# Evaluation of a differential graded algebra map on pure forms

The image of a form `a df₁ ∧ ... ∧ dfₙ` is the product of the image of `a` and the ordered
list of differentials of the images of the functions. The target algebra need not be
commutative. This is the formula for the Hodge–Tate comparison of Bhatt and Scholze,
Construction 4.9, when the differential on the target is the Bockstein.
-/

public noncomputable section

open scoped KaehlerDifferential

namespace TauCeti.KaehlerDeRham

variable {R S B : Type*} [CommRing R] [CommRing S] [Algebra R S] [Ring B] [Algebra R B]
  {ℬ : ℤ → Submodule R B} [GradedAlgebra ℬ] {d : B →ₗ[R] B}
  {hB : IsDGAlgebra ℬ d} (F : DGAlgHom (isDGAlgebra R S) hB) {n : ℕ}

/-- An ordered product of exact one-forms is taken to the corresponding ordered
product of differentials in the target algebra. -/
theorem map_ιMulti_D (f : Fin n → S) :
    F (ExteriorAlgebra.ιMulti S n (fun i ↦ KaehlerDifferential.D R S (f i))) =
      (List.ofFn fun i ↦ d (F (algebraMap S (ExteriorAlgebra S Ω[S⁄R]) (f i)))).prod := by
  rw [ExteriorAlgebra.ιMulti_apply, map_list_prod, List.map_ofFn]
  simp only [Function.comp_def, F.map_d, extDeriv_algebraMap]

/-- Evaluation on pure differential forms with a leading coefficient. -/
theorem map_smul_ιMulti_D (a : S) (f : Fin n → S) :
    F (a • ExteriorAlgebra.ιMulti S n (fun i ↦ KaehlerDifferential.D R S (f i))) =
      F (algebraMap S (ExteriorAlgebra S Ω[S⁄R]) a) *
        (List.ofFn fun i ↦ d (F (algebraMap S (ExteriorAlgebra S Ω[S⁄R]) (f i)))).prod := by
  rw [Algebra.smul_def, map_mul, map_ιMulti_D]

variable {M : Type*} [AddCommGroup M] [Module S M]

/-- Maps on an exterior power of Kähler differentials agree if they agree on the ordered
wedges of differentials of functions. -/
theorem forms_ext_on_D {f g : (⋀[S]^n Ω[S⁄R]) →ₗ[S] M}
    (h : ∀ a : Fin n → S, f (exteriorPower.ιMulti S n (KaehlerDifferential.D R S ∘ a)) =
      g (exteriorPower.ιMulti S n (KaehlerDifferential.D R S ∘ a))) : f = g := by
  rw [Submodule.linearMap_eq_iff_of_span_eq_top _ _ (exteriorPower.ιMulti_span_of_span S n
    Ω[S⁄R] (KaehlerDifferential.span_range_derivation R S))]
  rintro ⟨_, v, hv, rfl⟩
  choose a ha using fun i ↦ hv (Set.mem_range_self (f := v) i)
  have he : KaehlerDifferential.D R S ∘ a = v := funext ha
  simpa only [he] using h a

/-- A map from completed forms to a derived complete module is determined by exactly
the same ordered wedges. This uniqueness needs no bounded torsion hypothesis. -/
theorem completedForms_ext_on_D {I : Ideal S} (hI : I.FG) (hM : IsDerivedComplete I M)
    {f g : AdicCompletion I (⋀[S]^n Ω[S⁄R]) →ₗ[S] M}
    (h : ∀ a : Fin n → S, f (AdicCompletion.of I _
      (exteriorPower.ιMulti S n (KaehlerDifferential.D R S ∘ a))) = g (AdicCompletion.of I _
      (exteriorPower.ιMulti S n (KaehlerDifferential.D R S ∘ a)))) : f = g := by
  have he : f ∘ₗ AdicCompletion.of I _ = g ∘ₗ AdicCompletion.of I _ :=
    forms_ext_on_D h
  exact AdicCompletion.semilinearMap_ext_of_isDerivedComplete hI (by simpa using hM)
    (LinearMap.congr_fun he)

end TauCeti.KaehlerDeRham
