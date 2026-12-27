/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.ULift
import TauCeti.AlgebraicTopology.SimplicialSet.Factorization

/-!
# Universe lifts of trivial fibrations

The universe lift of a trivial fibration, that is, of a map with the right lifting property against
all monomorphisms, is a trivial fibration. Hence every map of small simplicial sets factors as a
monomorphism followed by a map whose universe lift is a trivial fibration.

## Main results

* `SSet.rlp_monomorphisms_uliftFunctor_map`: universe lifts of trivial fibrations.
* `SSet.exists_mono_rlp_uliftFunctor_map`: factorization in the smaller universe.
-/

public section

universe w u

open CategoryTheory Limits MorphismProperty Simplicial

namespace SSet

open modelCategoryQuillen

/-- The universe lift of a trivial fibration is a trivial fibration. -/
theorem rlp_monomorphisms_uliftFunctor_map {A B : SSet.{w}} {p : A ⟶ B}
    (hp : (monomorphisms SSet.{w}).rlp p) :
    (monomorphisms SSet.{max w u}).rlp (uliftFunctor.{u}.map p) := by
  rw [rlp_monomorphisms]
  intro S T i hi
  obtain ⟨n⟩ := hi
  have := hp ∂Δ[n].ι (.infer_property _)
  refine ⟨fun {t b} sq ↦ ?_⟩
  have hb : ∃ s : (∂Δ[n] : SSet.{w}) ⟶ A, s ≫ p = ∂Δ[n].ι ≫ uliftFunctorHomEquiv B _ b ∧
      ∀ l : Δ[n] ⟶ A, ∂Δ[n].ι ≫ l = s → ∂Δ[n].ι ≫ (uliftFunctorHomEquiv A _).symm l = t := by
    obtain _ | n := n
    · have h : IsInitial (∂Δ[0] : SSet.{w}) :=
        isInitialOfNotNonempty (by simp [boundary_zero])
      have h' : IsInitial (∂Δ[0] : SSet.{max w u}) :=
        isInitialOfNotNonempty (by simp [boundary_zero])
      exact ⟨h.to A, h.hom_ext _ _, fun _ _ ↦ h'.hom_ext _ _⟩
    · have hf : boundary.IsCompatible
          (fun j ↦ uliftFunctorHomEquiv.{w, u} A ⦋n⦌ (boundary.ι j ≫ t)) :=
        (boundary.isCompatible_uliftFunctorHomEquiv_iff _).2 (.of_hom t)
      refine ⟨hf.desc, boundary.hom_ext fun j ↦ ?_, fun l hl ↦ boundary.hom_ext fun j ↦
        (uliftFunctorHomEquiv A _).injective ?_⟩
      · rw [hf.ι_desc_assoc, ← uliftFunctorHomEquiv_comp_map, Category.assoc, sq.w,
          boundary.ι_ι_assoc, boundary.ι_ι_assoc, uliftFunctorHomEquiv_δ_comp]
      · rw [boundary.ι_ι_assoc, uliftFunctorHomEquiv_δ_comp, Equiv.apply_symm_apply,
          ← boundary.ι_ι_assoc, hl, hf.ι_desc]
  obtain ⟨s, hs, hs'⟩ := hb
  have sq' : CommSq s ∂Δ[n].ι p (uliftFunctorHomEquiv B _ b) := ⟨hs⟩
  refine ⟨⟨(uliftFunctorHomEquiv A _).symm sq'.lift, hs' _ sq'.fac_left, ?_⟩⟩
  apply (uliftFunctorHomEquiv B _).injective
  rw [uliftFunctorHomEquiv_comp_map, Equiv.apply_symm_apply, sq'.fac_right]

/-- Every map of small simplicial sets factors as a monomorphism followed by a map whose universe
lift is a trivial fibration. -/
theorem exists_mono_rlp_uliftFunctor_map {A B : SSet.{w}} (f : A ⟶ B) :
    ∃ (E : SSet.{w}) (i : A ⟶ E) (p : E ⟶ B), Mono i ∧ i ≫ p = f ∧
      (monomorphisms SSet.{max w u}).rlp (uliftFunctor.{u}.map p) := by
  let d := factorizationData (monomorphisms SSet.{w}) I.rlp f
  exact ⟨d.Z, d.i, d.p, d.hi, d.fac,
    rlp_monomorphisms_uliftFunctor_map (by rw [rlp_monomorphisms]; exact d.hp)⟩

end SSet
