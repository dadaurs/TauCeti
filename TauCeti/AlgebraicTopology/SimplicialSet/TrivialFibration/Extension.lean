/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.Monomorphisms
public import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty

import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.ExtendFibration
import TauCeti.AlgebraicTopology.SimplicialSet.Factorization
import TauCeti.CategoryTheory.Subfunctor.Pullback

/-!
# Trivial fibrations extend along monomorphisms

Let `j : A ⟶ W` be a monomorphism and `t : P ⟶ A` a trivial fibration. Then `t` is the base change
along `j` of a trivial fibration over `W`. Factor `t ≫ j` as a monomorphism `P ⟶ Q` followed by a
trivial fibration `Q ⟶ W`, and take the largest subcomplex of `Q` whose part over `A` is `P`.

## References

* C. Kapulkin and P. LeFanu Lumsdaine, *The simplicial model of univalent foundations (after
  Voevodsky)*, Lemma 2.3.
-/

public section

universe u

open CategoryTheory Limits MorphismProperty Opposite Simplicial

namespace SSet

/-- **Trivial fibrations extend along monomorphisms.** -/
theorem exists_rlp_monomorphisms_isPullback {P A W : SSet.{u}} {t : P ⟶ A}
    (ht : (monomorphisms SSet.{u}).rlp t) (j : A ⟶ W) [Mono j] :
    ∃ (F : SSet.{u}) (e : P ⟶ F) (u : F ⟶ W), (monomorphisms SSet.{u}).rlp u ∧
      IsPullback e t u j := by
  let d := factorizationData (monomorphisms SSet.{u}) modelCategoryQuillen.I.rlp (t ≫ j)
  have : Mono d.i := d.hi
  let D := (Subcomplex.range j).preimage d.p
  let G := Subcomplex.relativeCore D (Subcomplex.range d.i)
  let e : P ⟶ G := Subcomplex.lift d.i (Subcomplex.le_relativeCore _ _)
  have he : e ≫ G.ι = d.i := Subcomplex.lift_ι _ _
  have : Mono e := mono_of_mono_fac he
  have sq : IsPullback e t (G.ι ≫ d.p) j := by
    refine .flip (NatTrans.isPullback_of_preimage_range _ _ _ _ (by rw [reassoc_of% he, d.fac]) ?_)
    ext n x
    constructor
    · intro hx
      obtain ⟨y, hy⟩ := Subcomplex.relativeCore_inf_le D (Subcomplex.range d.i) _
        ⟨x.property, hx⟩
      exact ⟨y, Subtype.ext hy⟩
    · rintro ⟨y, rfl⟩
      exact ⟨t.app n y, congr($(d.fac.symm).app n y)⟩
  refine ⟨G, e, G.ι ≫ d.p, ?_, sq⟩
  rw [SSet.rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  refine ⟨fun {b σ} sq' ↦ ?_⟩
  by_cases hσ : yonedaEquiv σ ∈ (Subcomplex.range j).obj _
  · -- A simplex over `A` is lifted along `t`.
    obtain ⟨a, ha⟩ := hσ
    have hσ' : yonedaEquiv.symm a ≫ j = σ := by
      rw [yonedaEquiv_symm_comp, ha, Equiv.symm_apply_apply]
    let b' := sq.lift b (∂Δ[n].ι ≫ yonedaEquiv.symm a) (by rw [sq'.w, Category.assoc, hσ'])
    have := ht _ (monomorphisms.infer_property ∂Δ[n].ι)
    have sq₁ : CommSq b' ∂Δ[n].ι t (yonedaEquiv.symm a) := ⟨sq.lift_snd _ _ _⟩
    exact ⟨⟨sq₁.lift ≫ e, by rw [sq₁.fac_left_assoc, sq.lift_fst],
      by rw [Category.assoc, sq.w, sq₁.fac_right_assoc, hσ']⟩⟩
  · -- For the other simplices any filler in the larger trivial fibration will do.
    have := d.hp _ ⟨n⟩
    have sq₁ : CommSq (b ≫ G.ι) ∂Δ[n].ι d.p σ := ⟨by rw [Category.assoc, sq'.w]⟩
    have hx : Subcomplex.range sq₁.lift ≤ G := by
      rw [Subcomplex.range_eq_ofSimplex, Subcomplex.ofSimplex_le_iff]
      refine (Subcomplex.mem_relativeCore_iff _ _ _).2 fun m f hf ↦ ?_
      by_cases hm : stdSimplex.objEquiv.symm f.unop ∈ (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).obj m
      · have h₁ : d.Z.map f (yonedaEquiv sq₁.lift) = (b.app m ⟨_, hm⟩).val := by
          have := congr($(sq₁.fac_left).app m ⟨_, hm⟩)
          refine Eq.trans ?_ this
          obtain ⟨y, hy⟩ := yonedaEquiv.symm.surjective sq₁.lift
          rw [NatTrans.comp_app_apply, ← hy, Equiv.apply_symm_apply]
          rfl
        rw [h₁] at hf ⊢
        exact Subcomplex.relativeCore_inf_le D _ _ ⟨(b.app m ⟨_, hm⟩).property, hf⟩
      · refine (hσ ?_).elim
        have : Epi f.unop := by
          rw [SimplexCategory.epi_iff_surjective]
          exact not_not.1 hm
        have := isSplitEpi_of_epi f.unop
        have h₂ := D.map (section_ f.unop).op hf
        have h₃ : d.Z.map (section_ f.unop).op (d.Z.map f (yonedaEquiv sq₁.lift)) =
            yonedaEquiv sq₁.lift := by
          rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
          have : f ≫ (section_ f.unop).op = 𝟙 _ := Quiver.Hom.unop_inj (IsSplitEpi.id f.unop)
          rw [this]
          simp
        change d.Z.map _ _ ∈ D.obj _ at h₂
        rw [h₃] at h₂
        have h₄ : yonedaEquiv σ = d.p.app _ (yonedaEquiv sq₁.lift) := by
          rw [← yonedaEquiv_comp, sq₁.fac_right]
        rw [h₄]
        exact h₂
    exact ⟨⟨Subcomplex.lift sq₁.lift hx, by
      rw [← cancel_mono G.ι, Category.assoc, Subcomplex.lift_ι, sq₁.fac_left],
      by rw [Subcomplex.lift_ι_assoc, sq₁.fac_right]⟩⟩

end SSet
