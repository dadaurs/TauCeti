/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DoldKan.FunctorGamma

/-!
# Base change for Dold–Kan denormalization

A functor preserving zero maps and finite coproducts commutes with denormalization.
In degree `m` the comparison identifies the summands indexed by each epimorphism
`[m] ⟶ [k]`. This applies in particular to extension of scalars along any ring map.
-/

public noncomputable section

open CategoryTheory Limits SimplicialObject

namespace AlgebraicTopology.DoldKan.Γ₀

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  (F : C ⥤ D) [F.PreservesZeroMorphisms]

/-- The maps on the summands of the denormalization commute with `F`: they are identities,
differentials or zero. -/
lemma map_mapMono (K : ChainComplex C ℕ) {Δ Δ' : SimplexCategory} (i : Δ' ⟶ Δ) [Mono i] :
    F.map (Obj.Termwise.mapMono K i) =
      Obj.Termwise.mapMono ((F.mapHomologicalComplex _).obj K) i := by
  unfold Obj.Termwise.mapMono
  split_ifs with h
  · subst h
    simp
  · rfl
  · exact F.map_zero _ _

variable [HasFiniteCoproducts C] [HasFiniteCoproducts D] [PreservesFiniteCoproducts F]

private def mapObjIso (K : ChainComplex C ℕ) (Δ : SimplexCategoryᵒᵖ) :
    F.obj ((Γ₀.obj K).obj Δ) ≅ (Γ₀.obj ((F.mapHomologicalComplex _).obj K)).obj Δ := by
  let e := (((splitting K).map F).isColimit Δ).coconePointUniqueUpToIso
    ((splitting ((F.mapHomologicalComplex _).obj K)).isColimit Δ)
  exact e

omit [Preadditive D] [F.PreservesZeroMorphisms] [HasFiniteCoproducts D] in
private lemma map_inj (K : ChainComplex C ℕ) (Δ : SimplexCategoryᵒᵖ) (A : Splitting.IndexSet Δ) :
    (((splitting K).map F).cofan Δ).inj A = F.map (((splitting K).cofan Δ).inj A) := by
  erw [Splitting.cofan_inj_eq, Splitting.cofan_inj_eq, Functor.map_comp]
  rfl

@[reassoc]
private lemma mapObjIso_inj (K : ChainComplex C ℕ) (Δ : SimplexCategoryᵒᵖ)
    (A : Splitting.IndexSet Δ) :
    F.map (((splitting K).cofan Δ).inj A) ≫ (mapObjIso F K Δ).hom =
      ((splitting ((F.mapHomologicalComplex _).obj K)).cofan Δ).inj A := by
  erw [← map_inj]
  exact (((splitting K).map F).isColimit Δ).comp_coconePointUniqueUpToIso_hom
    ((splitting ((F.mapHomologicalComplex _).obj K)).isColimit Δ) ⟨A⟩

private def mapIso (K : ChainComplex C ℕ) :
    Γ₀.obj K ⋙ F ≅ Γ₀.obj ((F.mapHomologicalComplex _).obj K) :=
  NatIso.ofComponents (mapObjIso F K) fun {Δ Δ'} θ ↦ by
    apply ((splitting K).map F).hom_ext'
    intro A
    erw [map_inj, Functor.comp_map, ← Category.assoc, ← F.map_comp, Obj.map_on_summand',
      F.map_comp, Category.assoc, mapObjIso_inj, mapObjIso_inj_assoc, Obj.map_on_summand',
      map_mapMono]
    rfl

/-- Denormalization commutes naturally with functors preserving zero maps and finite coproducts. -/
def baseChangeIso :
    Γ₀ ⋙ (SimplicialObject.whiskering C D).obj F ≅ F.mapHomologicalComplex _ ⋙ Γ₀ :=
  NatIso.ofComponents (mapIso F) fun {K L} f ↦ by
    ext Δ
    apply ((splitting K).map F).hom_ext'
    intro A
    change _ ≫ F.map ((Γ₀.map f).app Δ) ≫ (mapObjIso F L Δ).hom =
      _ ≫ (mapObjIso F K Δ).hom ≫ (Γ₀.map ((F.mapHomologicalComplex _).map f)).app Δ
    erw [map_inj, ← Category.assoc, ← F.map_comp, map_app_on_summand,
      F.map_comp, Category.assoc, mapObjIso_inj, mapObjIso_inj_assoc, map_app_on_summand,
      Functor.mapHomologicalComplex_map_f]
    rfl

/-- The base change comparison acts by the identity on every summand. -/
@[reassoc]
lemma baseChangeIso_hom_app_on_summand (K : ChainComplex C ℕ) (Δ : SimplexCategoryᵒᵖ)
    (A : Splitting.IndexSet Δ) :
    F.map (((splitting K).cofan Δ).inj A) ≫ ((baseChangeIso F).hom.app K).app Δ =
      ((splitting ((F.mapHomologicalComplex _).obj K)).cofan Δ).inj A :=
  mapObjIso_inj F K Δ A

end AlgebraicTopology.DoldKan.Γ₀
