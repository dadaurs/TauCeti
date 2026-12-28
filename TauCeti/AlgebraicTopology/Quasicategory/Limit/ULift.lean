/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.HasLimits
public import TauCeti.AlgebraicTopology.Quasicategory.Limit.RelativeColimit
public import TauCeti.AlgebraicTopology.SimplicialSet.Coslice.ULift
public import TauCeti.AlgebraicTopology.SimplicialSet.SmallTrivialFibration

/-!
# Colimits in a universe lift

Let `φ : K ⋆ Δ[0] ⟶ C` be a cocone in a simplicial set `C`. It gives a cocone `uliftCocone φ` in the
universe lift of `C`, and `φ` is a colimit cocone exactly when `uliftCocone φ` is one
(`SSet.isColimitCocone_uliftCocone_iff`). Hence the universe lift of a simplicial set with small
colimits has small colimits.
-/

public section

open CategoryTheory Limits MorphismProperty Simplicial

universe w v u

namespace SSet

variable {K C X Y : SSet.{u}}

/-- The universe lift preserves and reflects trivial fibrations. -/
theorem rlp_monomorphisms_uliftFunctor_map_iff {p : X ⟶ Y} :
    (monomorphisms SSet.{max u v}).rlp (uliftFunctor.{v}.map p) ↔
      (monomorphisms SSet.{u}).rlp p := by
  refine ⟨fun h A B i (hi : Mono i) ↦ ⟨fun {f g} sq ↦ ?_⟩, rlp_monomorphisms_uliftFunctor_map⟩
  have := h (uliftFunctor.{v}.map i) (.infer_property _)
  have sq' := sq.map uliftFunctor.{v}
  exact ⟨⟨uliftFunctor.{v}.preimage sq'.lift,
    uliftFunctor.{v}.map_injective (by simp), uliftFunctor.{v}.map_injective (by simp)⟩⟩

/-- The cocone in the universe lift obtained from a cocone. -/
noncomputable def uliftCocone (φ : join K Δ[0] ⟶ C) :
    join (uliftFunctor.{v}.obj K) Δ[0] ⟶ uliftFunctor.{v}.obj C :=
  join.map (𝟙 _) uliftPointIso.hom ≫ uliftJoin φ

/-- Cocones under the universe lift of a simplicial set in a universe lift are the cocones in the
original simplicial set. -/
lemma uliftCocone_bijective :
    Function.Bijective (uliftCocone.{v} : (join K Δ[0] ⟶ C) → _) := by
  exact ⟨fun _ _ h ↦ uliftJoin_bijective.1 ((cancel_epi _).1 h), fun ψ ↦ by
    obtain ⟨φ, hφ⟩ := uliftJoin_bijective.{v}.2
      (inv (join.map (𝟙 (uliftFunctor.{v}.obj K)) uliftPointIso.{v, u}.hom) ≫ ψ)
    exact ⟨φ, by rw [uliftCocone, hφ, IsIso.hom_inv_id_assoc]⟩⟩

@[reassoc (attr := simp)]
lemma inl_uliftCocone (φ : join K Δ[0] ⟶ C) :
    join.inl _ _ ≫ uliftCocone.{v} φ = uliftFunctor.{v}.map (join.inl K Δ[0] ≫ φ) := by
  rw [uliftCocone, join.inl_map_assoc, Category.id_comp, inl_uliftJoin]

@[reassoc]
lemma inr_uliftCocone (φ : join K Δ[0] ⟶ C) :
    join.inr _ _ ≫ uliftCocone.{v} φ =
      uliftPointIso.hom ≫ uliftFunctor.{v}.map (join.inr K Δ[0] ≫ φ) := by
  rw [uliftCocone, join.inr_map_assoc, inr_uliftJoin]

variable (K) in
/-- The cone over the universe lift of `K` is the universe lift of the cone over `K`. -/
noncomputable def joinPointUliftIso :
    join (uliftFunctor.{v}.obj K) Δ[0] ≅ uliftFunctor.{v}.obj (join K Δ[0]) :=
  asIso (join.map (𝟙 _) uliftPointIso.hom) ≪≫ (join.uliftIso K Δ[0]).symm

lemma joinPointUliftIso_hom_comp (φ : join K Δ[0] ⟶ C) :
    (joinPointUliftIso K).hom ≫ uliftFunctor.{v}.map φ = uliftCocone φ := by
  simp [joinPointUliftIso, uliftCocone, uliftJoin_eq]

/-- The universe lift of cocones commutes with maps of the target. -/
@[reassoc]
lemma uliftCocone_comp {D : SSet.{u}} (φ : join K Δ[0] ⟶ C) (m : C ⟶ D) :
    uliftCocone.{v} (φ ≫ m) = uliftCocone.{v} φ ≫ uliftFunctor.{v}.map m := by
  rw [← joinPointUliftIso_hom_comp, ← joinPointUliftIso_hom_comp, Functor.map_comp,
    Category.assoc]

@[reassoc (attr := simp)]
lemma inl_joinPointUliftIso_hom :
    join.inl _ _ ≫ (joinPointUliftIso.{v} K).hom = uliftFunctor.{v}.map (join.inl K Δ[0]) := by
  have := joinPointUliftIso_hom_comp.{v} (𝟙 (join K Δ[0]))
  rw [CategoryTheory.Functor.map_id, Category.comp_id] at this
  rw [this, inl_uliftCocone, Category.comp_id]

/-- **Colimits in a universe lift.** A cocone is a colimit cocone exactly when the cocone that it
gives in the universe lift is one. -/
theorem isColimitCocone_uliftCocone_iff (φ : join K Δ[0] ⟶ C) :
    IsColimitCocone (uliftCocone.{v} φ) ↔ IsColimitCocone φ := by
  rw [isColimitCocone_iff_rlp φ, ← rlp_monomorphisms_uliftFunctor_map_iff.{v},
    ← (monomorphisms SSet.{max u v}).rlp.cancel_right_of_respectsIso _ (coslice.uliftIso _).hom,
    coslice.uliftFunctor_map_map_comp_uliftIso_hom,
    (monomorphisms SSet.{max u v}).rlp.cancel_left_of_respectsIso, isColimitCocone_iff_rlp]
  have h : (joinPointUliftIso K).hom ≫ uliftFunctor.{v}.map φ ≫ 𝟙 _ = uliftCocone φ := by
    rw [Category.comp_id, joinPointUliftIso_hom_comp]
  have h' : join.inl _ _ ≫ uliftCocone.{v} φ ≫ 𝟙 _ =
      uliftFunctor.{v}.map (join.inl K Δ[0] ≫ φ) := by
    rw [Category.comp_id, inl_uliftCocone]
  have : IsIso (coslice.map (joinPointUliftIso K).hom (𝟙 _) h) := by
    refine ⟨coslice.map (joinPointUliftIso K).inv (𝟙 _) (by
      rw [Category.comp_id, ← h, Category.comp_id, Iso.inv_hom_id_assoc]), ?_, ?_⟩
    all_goals
      rw [coslice.map_comp]
      refine (coslice.map_eq_map ?_ (Category.comp_id _) _ (by simp)).trans (coslice.map_id _)
      simp
  have key : coslice.map (joinPointUliftIso K).hom (𝟙 _) h ≫
      coslice.map (join.inl _ _) (𝟙 _) h' =
        coslice.map (uliftFunctor.{v}.map (join.inl K Δ[0])) (uliftFunctor.{v}.map (𝟙 C)) (by
          rw [← Functor.map_comp, ← Functor.map_comp, Category.comp_id]) :=
    coslice.map_comp_map_eq _ _ inl_joinPointUliftIso_hom (by simp) _
  rw [← key, (monomorphisms SSet.{max u v}).rlp.cancel_left_of_respectsIso]
  exact coslice.rlp_map_iff_of_eq _ _ rfl _ _

/-- The apex of the cocone in the universe lift. -/
lemma uliftCocone_apex (φ : join K Δ[0] ⟶ C) :
    yonedaEquiv (join.inr _ _ ≫ uliftCocone.{v} φ) =
      C.uliftFunctorObjEquiv _ (yonedaEquiv (join.inr K Δ[0] ≫ φ)) := by
  obtain ⟨x, hx⟩ : ∃ x : C _⦋0⦌, join.inr K Δ[0] ≫ φ = const x :=
    ⟨yonedaEquiv (join.inr K Δ[0] ≫ φ), by rw [← yonedaEquiv_symm_zero, Equiv.symm_apply_apply]⟩
  rw [inr_uliftCocone, hx, uliftFunctor_map_const, comp_const, yonedaEquiv_const, yonedaEquiv_const]

end SSet
