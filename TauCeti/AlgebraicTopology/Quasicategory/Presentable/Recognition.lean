/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Comma
public import TauCeti.AlgebraicTopology.Quasicategory.Limit.RelativeColimit
public import TauCeti.AlgebraicTopology.Quasicategory.Postcomposition
public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.Cardinal
import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.CompactObject
import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.FullyFaithful
import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.Limit
import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.Op
import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.UniversalArrow
import TauCeti.AlgebraicTopology.Quasicategory.CategoricalEquivalence.Presentable
import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.AdjointFunctor
import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.CardinalSmallColimit
import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.Density
import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.EssentiallySmall
import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.Extension
import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.RightAdjoint
import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.SmallColimit
import TauCeti.AlgebraicTopology.Quasicategory.FullSubcategory.LeftComma
import TauCeti.AlgebraicTopology.Quasicategory.FullyFaithful.Equivalence
import TauCeti.AlgebraicTopology.Quasicategory.Limit.SkeletalPreservation
import TauCeti.AlgebraicTopology.Quasicategory.Limit.InitialSummand
import TauCeti.AlgebraicTopology.Quasicategory.Limit.Preservation
import TauCeti.AlgebraicTopology.Quasicategory.Limit.Interchange
import TauCeti.AlgebraicTopology.Quasicategory.FullSubcategory.Limit
import TauCeti.AlgebraicTopology.Quasicategory.IdempotentComplete.Colimit
import TauCeti.AlgebraicTopology.Quasicategory.Limit.Shapes
import TauCeti.AlgebraicTopology.Quasicategory.MappingSpace.PostcompositionEquivalence
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.CompactPartULift
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexSmallModel
import TauCeti.AlgebraicTopology.Quasicategory.RexFunctors.Equivalence
import TauCeti.AlgebraicTopology.SimplicialSet.SmallSimplices

/-!
# A recognition theorem for `κ`-accessible quasicategories

Let `κ` be an uncountable regular cardinal, `C` a locally small quasicategory with small colimits,
and `P` a property of vertices of `C`, satisfied by essentially a small set of them, closed under
`κ`-small colimits, and such that the mapping spaces out of the objects of `P` detect equivalences.
Suppose that every pushout in `C` and every small coproduct in `C` is a colimit of pushouts, resp.
coproducts, of objects of `P`, and that the mapping spaces out of the objects of `P` commute with
this colimit (`SSet.IsColimitOfCocones`). Then `C` is `κ`-accessible, and the objects of `P` are
`κ`-compact (`SSet.isCardinalAccessible_of_isColimitOfCocones`). No filtered colimit is mentioned
in the hypotheses, and the `κ`-compactness of the objects of `P` is part of the conclusion.

## Proof

Let `S` be the full subcategory of `C` on the objects of `P`. It is equivalent to the subcategory
`D^κ` of `κ`-compact objects of a `κ`-accessible quasicategory `D` with small colimits. The
inclusion of `S` extends to a functor `L : D ⟶ C` which preserves small colimits, and `L` has a
right adjoint `N`. The hypotheses on pushouts and coproducts show that `N` preserves them, hence
that it preserves all small colimits (`SSet.preservesColimitsOfSize_of_pushouts_and_coproducts`).
The unit of the adjunction is an equivalence on `D^κ`, hence everywhere, and `N` reflects
equivalences since the objects of `P` detect them. So `L` is an equivalence.

## References

* J. Lurie, *Higher Topos Theory*, Propositions 5.3.5.11 and 4.4.2.7.
-/

open CategoryTheory Limits MorphismProperty Opposite Simplicial

universe w v u

namespace SSet

open HomotopyCategory QCat

variable {κ : Cardinal.{w}}

/-! ### Colimit cocones as maps out of a join -/

section Cocones

variable {K S X Y : SSet.{u}}

/-- Pointwise equivalent maps `K ⋆ Δ[0] ⟶ Y` are colimit cocones together. -/
lemma isColimitCocone_iff_of_homotopy [Quasicategory Y] {φ ψ : join K Δ[0] ⟶ Y}
    (H : Homotopy φ ψ) (h : ∀ k, (H.component k).IsEquivalence) :
    IsColimitCocone φ ↔ IsColimitCocone ψ := by
  have := coslice.isColimit_map_iff_of_pointwiseEquivalence H h (p := join.inl K Δ[0]) rfl rfl
    (coslice.objEquiv.symm ⟨𝟙 _, Category.comp_id _⟩)
  rwa [← isColimitCocone_comp_iff, ← isColimitCocone_comp_iff, Equiv.apply_symm_apply,
    Category.id_comp, Category.id_comp] at this

lemma IsColimitCocone.comp_of_preservesCardinalSmallColimits {φ : join K Δ[0] ⟶ X}
    (hφ : IsColimitCocone φ) (hK : HasCardinalLT K.N κ) (f : X ⟶ Y)
    [PreservesCardinalSmallColimits f κ] : IsColimitCocone (φ ≫ f) := by
  have := PreservesCardinalSmallColimits.isColimit_map (f := f) κ hK (Category.id_comp _)
    ((isColimitCocone_iff_of_eq rfl).1 hφ)
  rwa [← isColimitCocone_comp_iff, Equiv.apply_symm_apply] at this

lemma isColimitCocone_of_comp_fullEnhancedSubcategory_ι (P : X _⦋0⦌ → Prop)
    (φ : join K Δ[0] ⟶ X.fullEnhancedSubcategory P)
    (hφ : IsColimitCocone (φ ≫ (X.fullEnhancedSubcategory P).ι)) : IsColimitCocone φ := by
  rw [isColimitCocone_iff_of_eq rfl]
  refine coslice.isColimit_of_map_fullEnhancedSubcategory_ι P _ _ ?_
  rwa [← isColimitCocone_comp_iff, Equiv.apply_symm_apply]

/-- **Colimits of colimit cocones are colimit cocones.** -/
lemma isColimitCocone_of_forall_isColimitCocone [Quasicategory Y] {L : SSet.{u}}
    (F : join K Δ[0] ⟶ (ihom (join L Δ[0])).obj Y) (h₁ : ∀ v, IsColimitCocone (F ≫ evalAt v Y))
    (h₂ : ∀ k : K _⦋0⦌, IsColimitCocone (ihomObj₀Equiv _ _ ((join.inl _ _ ≫ F).app _ k))) :
    IsColimitCocone (ihomObj₀Equiv _ _ (F.app _ (yonedaEquiv (join.inr K Δ[0])))) := by
  have := coslice.isColimit_map_of_forall_isColimit (p := join.inl _ _ ≫ F)
    (coslice.objEquiv.symm ⟨F, rfl⟩) (fun v ↦ by
      rw [← isColimitCocone_comp_iff, Equiv.apply_symm_apply]
      exact h₁ v) (q := join.inl L Δ[0]) (coslice.objEquiv.symm ⟨𝟙 _, Category.comp_id _⟩)
    (fun k ↦ by
      rw [← isColimitCocone_comp_iff, Equiv.apply_symm_apply, Category.id_comp]
      exact h₂ k) rfl
  rw [← isColimitCocone_comp_iff, Equiv.apply_symm_apply, Category.id_comp, coslice.π_app,
    Equiv.apply_symm_apply, yonedaEquiv_comp] at this
  exact this

lemma preservesCardinalSmallColimits_of_homotopy [Quasicategory Y] {f g : X ⟶ Y}
    (H : Homotopy f g) (h : ∀ k, (H.component k).IsEquivalence)
    [PreservesCardinalSmallColimits f κ] : PreservesCardinalSmallColimits g κ where
  isColimit_map _ hK _ _ hq _ hc :=
    (coslice.isColimit_map_iff_of_pointwiseEquivalence H h (Category.id_comp _) hq _).1
      (PreservesCardinalSmallColimits.isColimit_map κ hK (Category.id_comp _) hc)

end Cocones

/-! ### The comparison with the `κ`-accessible quasicategory generated by the full subcategory -/

/-- The full subcategory of a quasicategory on the vertices satisfying `P`, with its inclusion. -/
abbrev part {C : QCat.{u}} (P : C.obj _⦋0⦌ → Prop) : QCat.{u} :=
  ⟨C.obj.fullEnhancedSubcategory P, inferInstance⟩

abbrev partι {C : QCat.{u}} (P : C.obj _⦋0⦌ → Prop) : part P ⟶ C :=
  ObjectProperty.homMk (C.obj.fullEnhancedSubcategory P).ι

section Comparison

variable {C D : QCat.{max w u}} [IsCardinalAccessible D.obj κ] {P : C.obj _⦋0⦌ → Prop}
  {g : compactPart D κ ⟶ part P} {L : D ⟶ C} {N : C ⟶ D}

/-- The right adjoint of an extension of `D^κ ≃ S ⊆ C` to `D` takes the objects of `S` to
`κ`-compact objects. -/
lemma isCardinalCompact_rightAdjoint_obj (hg : IsCategoricalEquivalence g)
    (adj : Bicategory.Adjunction L N) [PreservesCardinalFilteredColimits L.hom κ]
    (hL : compactPartι D κ ≫ L = g ≫ partι P) (x : C.obj _⦋0⦌) (hx : P x) :
    IsCardinalCompact (N.hom.app _ x) κ := by
  have : Fact κ.IsRegular := ⟨IsCardinalAccessible.isRegular D.obj⟩
  have : HasCardinalFilteredColimits D.obj κ := IsCardinalAccessible.hasCardinalFilteredColimits
  obtain ⟨f, _, ⟨a⟩, _⟩ := hg.exists_mutual_adjunction
  let s : (part P).obj _⦋0⦌ := ⟨x, (mem_fullEnhancedSubcategory_obj_zero_iff P _).2 hx⟩
  -- The comma quasicategory of `D^κ` over `x` has a terminal vertex.
  obtain ⟨z, hz, -⟩ := exists_isTerminalVertex_leftComma_of_adjunction a s
  replace hz := hz.map_iso (leftComma.fullSubcategoryIso P g.hom s)
  have hL' : (D.obj.compactObjects κ).ι ≫ L.hom =
      g.hom ≫ (C.obj.fullEnhancedSubcategory P).ι := congr($(hL).hom)
  obtain ⟨z', hz'⟩ : ∃ z',
      (leftComma ((D.obj.compactObjects κ).ι ≫ L.hom) x).IsTerminalVertex z' := by
    rw [hL']
    exact ⟨_, hz⟩
  have := small_sigma_stdSimplex.{w, max w u} 0
  obtain ⟨t, ht, b, hb, hbt⟩ :=
    IsCardinalAccessible.exists_isTerminalVertex_leftComma (κ := κ) L.hom x hz'.isFinal_const
  obtain ⟨t', ht', htx⟩ := exists_isTerminalVertex_leftComma_of_adjunction adj x
  obtain ⟨e⟩ := ht'.nonempty_edge t
  have he : e.IsEquivalence := (ht.nonempty_invStruct ht' e).some.isEquivalence
  rw [← htx, ← (he.map (leftComma.π _ _)).isCardinalCompact_iff, ← hbt]
  exact IsCardinalCompact.of_isColimit
    (hasCardinalLT_of_finite _ κ (Fact.out : κ.IsRegular).aleph0_le)
    (fun y ↦ (mem_compactObjects_obj_zero_iff _).1 (Subtype.property _)) hb

/-- An adjunction has an invertible unit at `d` if the left adjoint is bijective on the morphisms
from `d` and from `N (L d)` to `d`. -/
lemma isIso_unit_app_of_bijective {A B : Type*} [Category* A] [Category* B] {F : A ⥤ B} {G : B ⥤ A}
    (adj : F ⊣ G) (d : A) (h₁ : Function.Bijective (F.map : (d ⟶ d) → _))
    (h₂ : Function.Bijective (F.map : (G.obj (F.obj d) ⟶ d) → _)) : IsIso (adj.unit.app d) := by
  have h {y : A} (h : Function.Bijective (F.map : (y ⟶ d) → _)) :
      Function.Bijective fun φ : y ⟶ d ↦ φ ≫ adj.unit.app d := by
    have e : (fun φ : y ⟶ d ↦ φ ≫ adj.unit.app d) = adj.homEquiv y (F.obj d) ∘ F.map :=
      funext fun φ ↦ by simp [Adjunction.homEquiv_unit]
    rw [e]
    exact (adj.homEquiv y (F.obj d)).bijective.comp h
  obtain ⟨r, hr⟩ := (h h₂).2 (𝟙 _)
  exact ⟨r, (h h₁).1 (by simpa using congrArg (adj.unit.app d ≫ ·) hr), hr⟩

lemma bijective_map_obj_of_comp {A B E : Type*} [Category* A] [Category* B] [Category* E]
    (F : A ⥤ B) (G : B ⥤ E) [F.Full] [F.Faithful] [(F ⋙ G).Full] [(F ⋙ G).Faithful] (a b : A) :
    Function.Bijective (G.map : (F.obj a ⟶ F.obj b) → _) := by
  have h : Function.Bijective ((F ⋙ G).map : (a ⟶ b) → _) :=
    ⟨(F ⋙ G).map_injective, (F ⋙ G).map_surjective⟩
  have h' : Function.Bijective (F.map : (a ⟶ b) → _) := ⟨F.map_injective, F.map_surjective⟩
  exact (Function.Bijective.of_comp_iff (G.map : (F.obj a ⟶ F.obj b) → _) h').1 h

/-- The unit of the adjunction is invertible at the `κ`-compact objects. -/
lemma isIso_unit_app_of_isCardinalCompact (hg : IsCategoricalEquivalence g)
    (adj : Bicategory.Adjunction L N) [PreservesCardinalFilteredColimits L.hom κ]
    (hL : compactPartι D κ ≫ L = g ≫ partι P) (d : D.obj _⦋0⦌) (hd : IsCardinalCompact d κ) :
    IsIso (adj.mapHomotopyCategory.unit.app (mk d)) := by
  have hL' : (D.obj.compactObjects κ).ι ≫ L.hom =
      g.hom ≫ (C.obj.fullEnhancedSubcategory P).ι := congr($(hL).hom)
  have hι : IsFullyFaithful (D.obj.compactObjects κ).ι := by
    rw [compactObjects_eq]
    infer_instance
  have : IsFullyFaithful g.hom := hg.isFullyFaithful
  have hj : IsFullyFaithful ((D.obj.compactObjects κ).ι ≫ L.hom) := by
    rw [hL']
    infer_instance
  have key (y : D.obj _⦋0⦌) (hy : IsCardinalCompact y κ) :
      Function.Bijective ((mapHomotopyCategory L.hom).map : (mk y ⟶ mk d) → _) := by
    let a : (D.obj.compactObjects κ : SSet) _⦋0⦌ := ⟨y, (mem_compactObjects_obj_zero_iff _).2 hy⟩
    let b : (D.obj.compactObjects κ : SSet) _⦋0⦌ := ⟨d, (mem_compactObjects_obj_zero_iff _).2 hd⟩
    have h : mapHomotopyCategory (D.obj.compactObjects κ).ι ⋙ mapHomotopyCategory L.hom =
      mapHomotopyCategory ((D.obj.compactObjects κ).ι ≫ L.hom) :=
      (mapHomotopyCategory_comp _ _).symm
    have : (mapHomotopyCategory (D.obj.compactObjects κ).ι ⋙ mapHomotopyCategory L.hom).Full := by
      rw [h]; infer_instance
    have : (mapHomotopyCategory (D.obj.compactObjects κ).ι ⋙
        mapHomotopyCategory L.hom).Faithful := by
      rw [h]; infer_instance
    exact bijective_map_obj_of_comp (mapHomotopyCategory (D.obj.compactObjects κ).ι)
      (mapHomotopyCategory L.hom) (mk a) (mk b)
  refine isIso_unit_app_of_bijective _ _ (key d hd) (key _ ?_)
  refine isCardinalCompact_rightAdjoint_obj hg adj hL _ ?_
  have : L.hom.app _ d = (g.hom.app _ ⟨d, (mem_compactObjects_obj_zero_iff _).2 hd⟩).val :=
    congr(($(hL')).app _ ⟨d, (mem_compactObjects_obj_zero_iff _).2 hd⟩)
  change P (L.hom.app _ d)
  rw [this]
  exact (mem_fullEnhancedSubcategory_obj_zero_iff P _).1 (Subtype.property _)

/-- The restriction of `L ≫ N` to the `κ`-compact objects is equivalent to the inclusion. -/
lemma exists_homotopy_compactPartι (hg : IsCategoricalEquivalence g)
    (adj : Bicategory.Adjunction L N) [PreservesCardinalFilteredColimits L.hom κ]
    (hL : compactPartι D κ ≫ L = g ≫ partι P) :
    ∃ H : Homotopy (compactPartι D κ).hom (g.hom ≫ (partι P).hom ≫ N.hom),
      ∀ k, (H.component k).IsEquivalence := by
  have hL' : (compactPartι D κ).hom ≫ L.hom = g.hom ≫ (partι P).hom := congr($(hL).hom)
  suffices h : ∃ H : Homotopy ((compactPartι D κ).hom ≫ 𝟙 _)
      ((compactPartι D κ).hom ≫ L.hom ≫ N.hom), ∀ k, (H.component k).IsEquivalence by
    rwa [Category.comp_id, ← Category.assoc, hL', Category.assoc] at h
  obtain ⟨H, hH⟩ := adj.exists_homotopy_unit
  refine ⟨H.precomp _, fun k ↦ ?_⟩
  rw [Homotopy.component_precomp]
  obtain ⟨e, he, h⟩ := hH ((compactPartι D κ).hom.app _ k)
  refine (Edge.isEquivalence_iff_of_edge_eq ((H.component_edge _).trans he.symm)).2 ?_
  rw [Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk, ← h]
  exact isIso_unit_app_of_isCardinalCompact hg adj hL _
    ((mem_compactObjects_obj_zero_iff _).1 k.property)

/-- The restriction of the right adjoint `N` to the full subcategory preserves `κ`-small
colimits. -/
lemma preservesCardinalSmallColimits_partι_rightAdjoint (hg : IsCategoricalEquivalence g)
    (adj : Bicategory.Adjunction L N) [PreservesCardinalFilteredColimits L.hom κ]
    [HasColimitsOfSize.{w, u} D.obj] (hL : compactPartι D κ ≫ L = g ≫ partι P) :
    PreservesCardinalSmallColimits (partι P ≫ N).hom κ := by
  obtain ⟨H, hH⟩ := exists_homotopy_compactPartι hg adj hL
  have : PreservesCardinalSmallColimits (compactPartι D κ).hom κ :=
    inferInstanceAs (PreservesCardinalSmallColimits (D.obj.compactObjects κ).ι κ)
  have h := preservesCardinalSmallColimits_of_homotopy (κ := κ) H hH
  exact (hg.preservesCardinalSmallColimits_comp_left_iff (h := partι P ≫ N)).1 h

/-- The right adjoint `N` takes `κ`-small colimit cocones with values in the full subcategory to
colimit cocones. -/
lemma isColimitCocone_comp_rightAdjoint_of_hasCardinalLT (hg : IsCategoricalEquivalence g)
    (adj : Bicategory.Adjunction L N) [PreservesCardinalFilteredColimits L.hom κ]
    [HasColimitsOfSize.{w, u} D.obj]
    (hL : compactPartι D κ ≫ L = g ≫ partι P) {K : SSet.{max w u}} (hK : HasCardinalLT K.N κ)
    (q : join K Δ[0] ⟶ C.obj) (hq : IsColimitCocone q) (hP : ∀ v, P (q.app _ v)) :
    IsColimitCocone (q ≫ N.hom) := by
  have := preservesCardinalSmallColimits_partι_rightAdjoint hg adj hL
  obtain ⟨q, rfl⟩ : ∃ q' : join K Δ[0] ⟶ C.obj.fullEnhancedSubcategory P,
      q' ≫ (C.obj.fullEnhancedSubcategory P).ι = q :=
    ⟨Subcomplex.lift q ((range_le_fullEnhancedSubcategory_iff _ _).2 hP), Subcomplex.lift_ι _ _⟩
  rw [Category.assoc]
  have hq' := isColimitCocone_of_comp_fullEnhancedSubcategory_ι P q hq
  exact hq'.comp_of_preservesCardinalSmallColimits hK (partι P ≫ N).hom

/-- The right adjoint `N` takes a coproduct cocone with values in the full subcategory to a
coproduct cocone if fewer than `κ` of its summands are not initial. -/
lemma isColimitCocone_comp_rightAdjoint_of_coproduct (hg : IsCategoricalEquivalence g)
    (adj : Bicategory.Adjunction L N) [PreservesCardinalFilteredColimits L.hom κ]
    [HasColimitsOfSize.{w, u} D.obj]
    (hL : compactPartι D κ ≫ L = g ≫ partι P) {I : Type (max w u)}
    (q : join (∐ fun _ : I ↦ (Δ[0] : SSet.{max w u})) Δ[0] ⟶ C.obj) (hq : IsColimitCocone q)
    (hP : ∀ v, P (q.app _ v))
    (hI : HasCardinalLT {i : I // ¬ C.obj.IsInitialVertex (yonedaEquiv
      (Sigma.ι (fun _ : I ↦ (Δ[0] : SSet.{max w u})) i ≫ join.inl _ _ ≫ q))} κ) :
    IsColimitCocone (q ≫ N.hom) := by
  have : Fact κ.IsRegular := ⟨IsCardinalAccessible.isRegular D.obj⟩
  have := preservesCardinalSmallColimits_partι_rightAdjoint hg adj hL
  obtain ⟨q, rfl⟩ : ∃ q' : join _ Δ[0] ⟶ C.obj.fullEnhancedSubcategory P,
      q' ≫ (C.obj.fullEnhancedSubcategory P).ι = q :=
    ⟨Subcomplex.lift q ((range_le_fullEnhancedSubcategory_iff _ _).2 hP), Subcomplex.lift_ι _ _⟩
  rw [Category.assoc]
  have hq' := isColimitCocone_of_comp_fullEnhancedSubcategory_ι P q hq
  refine hq'.comp_of_hasCardinalLT_not_isInitialVertex (κ := κ) ?_ (partι P ≫ N).hom
  refine hI.of_injective (fun i ↦ ⟨i.val, fun h ↦ i.property ?_⟩) fun i j h ↦
    Subtype.ext congr(($h).val)
  refine fullEnhancedSubcategory.isInitialVertex_of_app (C := C.obj) P (yonedaEquiv
    (Sigma.ι (fun _ : I ↦ (Δ[0] : SSet.{max w u})) i.val ≫ join.inl _ _ ≫ q)) ?_
  rwa [← Category.assoc, ← Category.assoc, yonedaEquiv_comp, Category.assoc] at h

/-- The right adjoint `N` takes a cocone of objects of the full subcategory to a colimit cocone if
the objects of the full subcategory detect it. -/
lemma isColimitCocone_comp_rightAdjoint_of_isWeakHomotopyEquivalence
    (hg : IsCategoricalEquivalence g)
    (adj : Bicategory.Adjunction L N) [PreservesCardinalFilteredColimits L.hom κ]
    (hL : compactPartι D κ ≫ L = g ≫ partι P) {K : SSet.{max w u}} (q : join K Δ[0] ⟶ C.obj)
    (hP : ∀ k : K _⦋0⦌, P ((join.inl _ _ ≫ q).app _ k))
    (hq : ∀ x, P x →
      IsWeakHomotopyEquivalence (comma.map (i := q) (b := x) (join.inl K Δ[0]) rfl)) :
    IsColimitCocone (q ≫ N.hom) := by
  refine IsCardinalAccessible.isColimitCocone_of_isWeakHomotopyEquivalence (κ := κ) _
    (fun k ↦ ?_) fun y hy ↦ ?_
  · rw [← Category.assoc]
    exact isCardinalCompact_rightAdjoint_obj hg adj hL _ (hP k)
  · obtain ⟨z, hz, hzy⟩ := adj.exists_isInitialVertex_comma y
    refine (comma.isWeakHomotopyEquivalence_map_iff_of_isInitialVertex N.hom hz
      (i := q) (join.inl K Δ[0]) rfl).1 ?_
    rw [hzy]
    refine hq _ ?_
    have h : L.hom.app _ y = (g.hom.app _ ⟨y, (mem_compactObjects_obj_zero_iff _).2 hy⟩).val :=
      congr(($(hL).hom).app _ ⟨y, (mem_compactObjects_obj_zero_iff _).2 hy⟩)
    rw [h]
    exact (mem_fullEnhancedSubcategory_obj_zero_iff P _).1 (Subtype.property _)

/-- The right adjoint `N` takes a colimit cocone `r` to a colimit cocone if `r` is a colimit, seen
by the full subcategory, of cocones with values in the full subcategory which `N` takes to colimit
cocones. -/
lemma isColimitCocone_comp_rightAdjoint_of_cocones (hg : IsCategoricalEquivalence g)
    (adj : Bicategory.Adjunction L N) [PreservesCardinalFilteredColimits L.hom κ]
    (hL : compactPartι D κ ≫ L = g ≫ partι P) {K Λ : SSet.{max w u}} {r : join Λ Δ[0] ⟶ C.obj}
    (F : join K Δ[0] ⟶ (ihom (join Λ Δ[0])).obj C.obj)
    {e : Edge (F.app _ (yonedaEquiv (join.inr K Δ[0]))) ((ihomObj₀Equiv _ _).symm r)}
    (he : e.IsEquivalence)
    (hF : ∀ k : K _⦋0⦌, IsColimitCocone (ihomObj₀Equiv _ _ ((join.inl _ _ ≫ F).app _ k) ≫ N.hom))
    (hP : ∀ (k : K _⦋0⦌) v, P ((ihomObj₀Equiv _ _ ((join.inl _ _ ≫ F).app _ k)).app _ v))
    (hq : ∀ v x, P x → IsWeakHomotopyEquivalence
      (comma.map (i := F ≫ evalAt v C.obj) (b := x) (join.inl K Δ[0]) rfl)) :
    IsColimitCocone (r ≫ N.hom) := by
  have h := isColimitCocone_of_forall_isColimitCocone (F ≫ (ihom _).map N.hom) (fun v ↦ by
    have := isColimitCocone_comp_rightAdjoint_of_isWeakHomotopyEquivalence hg adj hL
      (F ≫ evalAt v C.obj) (fun k ↦ by
        have := hP k v
        rwa [← evalAt_app_ihomObj₀Equiv_symm, Equiv.symm_apply_apply] at this) (hq v)
    rwa [Category.assoc, ihom_map_evalAt, ← Category.assoc]) (fun k ↦ by
      have := hF k
      rwa [← ihomObj₀Equiv_ihom_map_app] at this)
  obtain ⟨x, hx⟩ := (ihomObj₀Equiv _ _).symm.surjective
    (F.app _ (yonedaEquiv (join.inr K Δ[0])))
  have hx' : ihomObj₀Equiv _ _ ((F ≫ (ihom _).map N.hom).app _ (yonedaEquiv (join.inr K Δ[0]))) =
      x ≫ N.hom := by
    rw [NatTrans.comp_app, ConcreteCategory.comp_apply, ihomObj₀Equiv_ihom_map_app, ← hx,
      Equiv.apply_symm_apply]
  rw [hx'] at h
  clear hx'
  revert e
  rw [← hx]
  intro e he
  refine (isColimitCocone_iff_of_homotopy ((ihomEdgeEquiv _ _ e).postcomp N.hom) fun v ↦ ?_).1 h
  rw [Homotopy.component_postcomp, Homotopy.component_eq_ofEq_map_evalAt, Equiv.symm_apply_apply]
  exact ((Edge.isEquivalence_ofEq_iff _ _).2 (he.map _)).map _

/-- The right adjoint `N` detects equivalences if mapping out of the full subcategory does. -/
lemma isEquivalence_of_isEquivalence_map_rightAdjoint (hg : IsCategoricalEquivalence g)
    (adj : Bicategory.Adjunction L N) [PreservesCardinalFilteredColimits L.hom κ]
    (hL : compactPartι D κ ≫ L = g ≫ partι P)
    (hP : ∀ ⦃y z : C.obj _⦋0⦌⦄ (e : Edge y z), (∀ x, P x →
      IsWeakHomotopyEquivalence (rightMappingSpace.postcomp x e)) → e.IsEquivalence)
    {y z : C.obj _⦋0⦌} (e : Edge y z) (he : (e.map N.hom).IsEquivalence) : e.IsEquivalence := by
  refine hP e fun x hx ↦ ?_
  have hN (d) : IsWeakHomotopyEquivalence (rightMappingSpace.map x d N.hom) := by
    let s : (part P).obj _⦋0⦌ := ⟨x, (mem_fullEnhancedSubcategory_obj_zero_iff P _).2 hx⟩
    obtain ⟨a, b, hb⟩ := hg.exists_isEquivalence s
    have hu := isIso_unit_app_of_isCardinalCompact hg adj hL _
      ((mem_compactObjects_obj_zero_iff _).1 a.property)
    have h : L.hom.app _ a.val = (g.hom.app _ a).val := congr(($(hL).hom).app _ a)
    rw [← rightMappingSpace.isIso_mapClass_iff]
    have := adj.isIso_mapClass_right_of_isIso_unit_app a.val d hu
    refine (rightMappingSpace.isIso_mapClass_iff_of_iso d N.hom ?_).2 this
    rw [h]
    exact (nonempty_iso_mk_iff.2 ⟨_, hb.map (partι P).hom⟩).some
  refine (rightMappingSpace.isWeakHomotopyEquivalence_postcomp_map_iff x e N.hom (hN y) (hN z)).1 ?_
  exact rightMappingSpace.isWeakHomotopyEquivalence_postcomp _ _ he

/-- The unit of `L ⊣ N` is an equivalence everywhere if it is one at the `κ`-compact objects and
`N` preserves `κ`-filtered colimits. -/
lemma isIso_unit_app_of_forall_isCardinalCompact (adj : Bicategory.Adjunction L N)
    [PreservesCardinalFilteredColimits L.hom κ] [PreservesCardinalFilteredColimits N.hom κ]
    (h : ∀ d : D.obj _⦋0⦌, IsCardinalCompact d κ →
      IsIso (adj.mapHomotopyCategory.unit.app (mk d))) (d : D.obj _⦋0⦌) :
    IsIso (adj.mapHomotopyCategory.unit.app (mk d)) := by
  have : HasCardinalFilteredColimits D.obj κ := IsCardinalAccessible.hasCardinalFilteredColimits
  obtain ⟨H, hH⟩ := adj.exists_homotopy_unit
  have hH' (d) : (H.component d).IsEquivalence ↔
      IsIso (adj.mapHomotopyCategory.unit.app (mk d)) := by
    obtain ⟨e, he, h⟩ := hH d
    rw [h]
    exact (Edge.isEquivalence_iff_of_edge_eq ((H.component_edge _).trans he.symm)).trans
      (Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk _)
  rw [← hH']
  -- The unit as an edge of the quasicategory of functors which preserve `κ`-filtered colimits.
  let e := (ihomEdgeEquiv _ _).symm H
  suffices he : e.IsEquivalence by
    rw [Homotopy.component_eq_ofEq_map_evalAt, Edge.isEquivalence_ofEq_iff]
    exact he.map _
  have hmem {G : D.obj ⟶ D.obj} (hG : PreservesCardinalFilteredColimits G κ) :=
    mem_cardinalFilteredColimitFunctors_iff.2 hG
  have h₀ := hmem (G := 𝟙 D.obj) inferInstance
  have h₁ := hmem (G := L.hom ≫ N.hom) inferInstance
  let e' : Edge (X := (cardinalFilteredColimitFunctors D.obj D.obj κ : SSet)) ⟨_, h₀⟩ ⟨_, h₁⟩ :=
    { edge := ⟨e.edge, by
        rw [cardinalFilteredColimitFunctors_def, mem_fullEnhancedSubcategory_obj_zero_iff] at h₀ h₁
        rw [cardinalFilteredColimitFunctors_def]
        exact (Edge.mem_fullEnhancedSubcategory_obj_iff _ e).2 ⟨h₀, h₁⟩⟩
      src_eq := Subtype.ext e.src_eq
      tgt_eq := Subtype.ext e.tgt_eq }
  have hr := IsCategoricalEquivalence.of_rlp_monomorphisms
    (X := ⟨(cardinalFilteredColimitFunctors D.obj D.obj κ : SSet), inferInstance⟩)
    (Y := ⟨(ihom (D.obj.compactObjects κ : SSet)).obj D.obj, inferInstance⟩)
    (IsCardinalAccessible.rlp_restrictCompactObjects (C := D.obj) (D := D.obj) (κ := κ))
  suffices he' : e'.IsEquivalence from
    he'.map (cardinalFilteredColimitFunctors D.obj D.obj κ).ι
  refine (hr.isEquivalence_map_iff e').1 ?_
  refine (Edge.isEquivalence_iff_forall_isEquivalence_map_evalAt _).2 fun x ↦ ?_
  have := (hH' x.val).2 (h _ ((mem_compactObjects_obj_zero_iff _).1 x.property))
  refine (Edge.isEquivalence_iff_of_edge_eq ?_).1 this
  have hx : restrictCompactObjects D.obj D.obj κ ≫ evalAt x D.obj =
      (cardinalFilteredColimitFunctors D.obj D.obj κ).ι ≫ evalAt x.val D.obj := by
    rw [restrictCompactObjects_def, Category.assoc, pre_app_comp_evalAt]
    rfl
  refine (H.component_edge _).trans ((ihomEdgeEquiv_symm_map_evalAt_edge _ H x.val).symm.trans ?_)
  exact congr(($hx).app _ e'.edge).symm

/-- **The comparison is an equivalence.** Let `C` be a locally small quasicategory with small
colimits and `S ⊆ C` a full subcategory which is equivalent to the `κ`-compact objects of a
`κ`-accessible quasicategory `D` with small colimits. If the right adjoint of the extension
`L : D ⟶ C` of `D^κ ≃ S ⊆ C` preserves `κ`-filtered colimits, and `S` detects equivalences in
`C`, then `L` is an equivalence. -/
lemma isCategoricalEquivalence_of_preservesCardinalFilteredColimits_rightAdjoint
    (hg : IsCategoricalEquivalence g)
    (adj : Bicategory.Adjunction L N) [PreservesCardinalFilteredColimits L.hom κ]
    [PreservesCardinalFilteredColimits N.hom κ]
    (hL : compactPartι D κ ≫ L = g ≫ partι P)
    (hP : ∀ ⦃y z : C.obj _⦋0⦌⦄ (e : Edge y z), (∀ x, P x →
      IsWeakHomotopyEquivalence (rightMappingSpace.postcomp x e)) → e.IsEquivalence) :
    IsCategoricalEquivalence L := by
  have hu := isIso_unit_app_of_forall_isCardinalCompact adj fun d hd ↦
    isIso_unit_app_of_isCardinalCompact hg adj hL d hd
  have hfl := adj.isWeakHomotopyEquivalence_map_left_of_isIso_unit
    (adj.isIso_unit_iff.2 (NatTrans.isIso_iff_isIso_app _ |>.2 fun d ↦ hu d.as.as))
  obtain ⟨H, hH⟩ := adj.exists_homotopy_counit
  refine (isCategoricalEquivalence_iff _).2 ⟨hfl, fun y ↦ ?_⟩
  obtain ⟨e, -, h⟩ := hH y
  refine ⟨N.hom.app _ y, e, isEquivalence_of_isEquivalence_map_rightAdjoint hg adj hL hP e ?_⟩
  rw [Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk]
  have ht := adj.mapHomotopyCategory.right_triangle_components (mk y)
  have : IsIso (adj.mapHomotopyCategory.unit.app ((mapHomotopyCategory N.hom).obj (mk y))) :=
    hu (N.hom.app _ y)
  have hc : IsIso ((mapHomotopyCategory N.hom).map (adj.mapHomotopyCategory.counit.app (mk y))) :=
    IsIso.of_isIso_fac_left ht
  rw [h] at hc
  exact hc

end Comparison

/-! ### The recognition theorem -/

section Recognition

/-- Let `P` be a property of the vertices of `C`. A cocone `r` of shape `Λ` in `C` is a *colimit of
cocones with values in `P`* if there is a cocone `F` of shape `K` in the quasicategory of cocones
`Λ ⋆ Δ[0] ⟶ C`, with cone point equivalent to `r`, such that `F k` is a colimit cocone with values
in `P` for all `k`, and such that the mapping spaces out of the objects of `P` commute with the
colimit: for a vertex `v` of `Λ ⋆ Δ[0]` and an object `x` of `P`, the inclusion of the objects of
`K` under `x` into the objects of `K ⋆ Δ[0]` under `x` is a weak homotopy equivalence. -/
public structure IsColimitOfCocones {C : SSet.{u}} (P : C _⦋0⦌ → Prop) {K Λ : SSet.{u}}
    (F : join K Δ[0] ⟶ (ihom (join Λ Δ[0])).obj C) (r : join Λ Δ[0] ⟶ C) : Prop where
  /-- The cone point is equivalent to `r`. -/
  exists_isEquivalence : ∃ e : Edge (F.app _ (yonedaEquiv (join.inr K Δ[0])))
    ((ihomObj₀Equiv _ _).symm r), e.IsEquivalence
  /-- The cocones in the diagram are colimit cocones. -/
  isColimitCocone (k : K _⦋0⦌) : IsColimitCocone (ihomObj₀Equiv _ _ ((join.inl _ _ ≫ F).app _ k))
  /-- The cocones in the diagram have values in `P`. -/
  prop (k : K _⦋0⦌) (v) : P ((ihomObj₀Equiv _ _ ((join.inl _ _ ≫ F).app _ k)).app _ v)
  /-- The mapping spaces out of the objects of `P` commute with the colimit. -/
  isWeakHomotopyEquivalence (v) (x) (hx : P x) : IsWeakHomotopyEquivalence
    (comma.map (i := F ≫ evalAt v C) (b := x) (join.inl K Δ[0]) rfl)

variable {C : QCat.{max w u}} {P : C.obj _⦋0⦌ → Prop}

/-- The recognition theorem, for a full subcategory which is given as the `κ`-compact objects of a
`κ`-accessible quasicategory `D`. -/
public theorem exists_isCategoricalEquivalence_of_isColimitOfCocones {D : QCat.{max w u}}
    [IsCardinalAccessible D.obj κ] [HasColimitsOfSize.{w, u} D.obj]
    {g : compactPart D κ ⟶ ⟨C.obj.fullEnhancedSubcategory P, inferInstance⟩}
    (hg : IsCategoricalEquivalence g)
    [IsLocallySmall.{w} C.obj] [HasColimitsOfSize.{w, u} C.obj]
    [PreservesCardinalSmallColimits (C.obj.fullEnhancedSubcategory P).ι κ]
    (hP : ∀ ⦃y z : C.obj _⦋0⦌⦄ (e : Edge y z), (∀ x, P x →
      IsWeakHomotopyEquivalence (rightMappingSpace.postcomp x e)) → e.IsEquivalence)
    (hpush : ∀ r : join (Λ[2, 0] : SSet.{max w u}) Δ[0] ⟶ C.obj, IsColimitCocone r →
      ∃ (K : SSet.{max w u}) (F : join K Δ[0] ⟶ _), IsColimitOfCocones P F r)
    (hsum : ∀ (I : Type (max w u)) [Small.{w} I]
      (r : join (∐ fun _ : I ↦ (Δ[0] : SSet.{max w u})) Δ[0] ⟶ C.obj), IsColimitCocone r →
      ∃ (K : SSet.{max w u}) (F : join K Δ[0] ⟶ _), IsColimitOfCocones P F r ∧
        ∀ k : K _⦋0⦌, HasCardinalLT {i : I // ¬ C.obj.IsInitialVertex (yonedaEquiv
          (Sigma.ι (fun _ : I ↦ (Δ[0] : SSet.{max w u})) i ≫ join.inl _ _ ≫
            ihomObj₀Equiv _ _ ((join.inl _ _ ≫ F).app _ k)))} κ) :
    ∃ L : D ⟶ C, IsCategoricalEquivalence L ∧ ∀ x, P x → IsCardinalCompact x κ := by
  have : Fact κ.IsRegular := ⟨IsCardinalAccessible.isRegular D.obj⟩
  have := HasColimitsOfSize.hasCardinalFilteredColimits.{w, u} C.obj κ
  have := HasColimitsOfSize.hasCardinalFilteredColimits.{w, u} D.obj κ
  obtain ⟨L, _, hL⟩ : ∃ L : D ⟶ C, PreservesCardinalFilteredColimits L.hom κ ∧
      compactPartι D κ ≫ L = g ≫ partι P := by
    obtain ⟨⟨l, hl⟩, h⟩ := exists_app_eq_of_rlp
      (IsCardinalAccessible.rlp_restrictCompactObjects (C := D.obj) (D := C.obj) (κ := κ))
      ((ihomObj₀Equiv _ _).symm (g.hom ≫ (C.obj.fullEnhancedSubcategory P).ι))
    obtain ⟨l, rfl⟩ := (ihomObj₀Equiv _ _).symm.surjective l
    refine ⟨ObjectProperty.homMk l, mem_cardinalFilteredColimitFunctors_iff.1 hl, ?_⟩
    rw [restrictCompactObjects_def, NatTrans.comp_app, ConcreteCategory.comp_apply] at h
    have h' := (pre_app_app_ihomObj₀Equiv_symm _ _).symm.trans h
    exact ObjectProperty.hom_ext _ ((ihomObj₀Equiv _ _).symm.injective h')
  have : PreservesCardinalSmallColimits ((D.obj.compactObjects κ).ι ≫ L.hom) κ := by
    have h : (D.obj.compactObjects κ).ι ≫ L.hom =
      g.hom ≫ (C.obj.fullEnhancedSubcategory P).ι := congr($(hL).hom)
    have : PreservesCardinalSmallColimits g.hom κ := hg.preservesCardinalSmallColimits
    rw [h]
    infer_instance
  obtain ⟨N, ⟨adj⟩⟩ := exists_adjunction_of_preservesCardinalSmallColimits (κ := κ) L
  have key {Λ : SSet.{max w u}} (r : join Λ Δ[0] ⟶ C.obj) {K : SSet.{max w u}}
      {F : join K Δ[0] ⟶ (ihom (join Λ Δ[0])).obj C.obj} (h : IsColimitOfCocones P F r)
      (hF : ∀ k : K _⦋0⦌,
        IsColimitCocone (ihomObj₀Equiv _ _ ((join.inl _ _ ≫ F).app _ k) ≫ N.hom)) :
      IsColimitCocone (r ≫ N.hom) := by
    obtain ⟨e, he⟩ := h.exists_isEquivalence
    exact isColimitCocone_comp_rightAdjoint_of_cocones hg adj hL F he hF h.prop
      h.isWeakHomotopyEquivalence
  have : PreservesColimitsOfSize.{w, u} N.hom := by
    refine preservesColimitsOfSize_of_pushouts_and_coproducts _ (fun q c hc ↦ ?_)
      fun I _ q c hc ↦ ?_
    · rw [← isColimitCocone_comp_iff]
      obtain ⟨K, F, h⟩ := hpush _ ((isColimitCocone_iff c).2 hc)
      exact key _ h fun k ↦ isColimitCocone_comp_rightAdjoint_of_hasCardinalLT hg adj hL
        (hasCardinalLT_of_finite _ κ (Fact.out : κ.IsRegular).aleph0_le) _ (h.isColimitCocone k)
        (h.prop k)
    · rw [← isColimitCocone_comp_iff]
      obtain ⟨K, F, h, hI⟩ := hsum I _ ((isColimitCocone_iff c).2 hc)
      exact key _ h fun k ↦ isColimitCocone_comp_rightAdjoint_of_coproduct hg adj hL _
        (h.isColimitCocone k) (h.prop k) (hI k)
  have := PreservesColimitsOfSize.preservesCardinalFilteredColimits.{w, u} N.hom κ
  have hL' :=
    isCategoricalEquivalence_of_preservesCardinalFilteredColimits_rightAdjoint hg adj hL hP
  refine ⟨L, hL', fun x hx ↦ ?_⟩
  let s : (part P).obj _⦋0⦌ := ⟨x, (mem_fullEnhancedSubcategory_obj_zero_iff P _).2 hx⟩
  obtain ⟨a, b, hb⟩ := hg.exists_isEquivalence s
  have ha : IsCardinalCompact a.val κ := (mem_compactObjects_obj_zero_iff _).1 a.property
  have h : L.hom.app _ a.val = (g.hom.app _ a).val := congr(($(hL).hom).app _ a)
  have := adj.isCardinalCompact_obj a.val κ
  rw [h] at this
  exact (hb.map (partι P).hom).isCardinalCompact_iff.1 this

section Closure

variable (hcolim : ∀ ⦃K : SSet.{max w u}⦄, HasCardinalLT K.N κ → ∀ φ : join K Δ[0] ⟶ C.obj,
  IsColimitCocone φ → (∀ k : K _⦋0⦌, P ((join.inl K Δ[0] ≫ φ).app _ k)) →
    P (yonedaEquiv (join.inr K Δ[0] ≫ φ)))

include hcolim

lemma prop_of_isColimit {K : SSet.{max w u}} (hK : HasCardinalLT K.N κ)
    (p : K ⟶ (C.obj.fullEnhancedSubcategory P : SSet))
    (c : (coslice (p ≫ (C.obj.fullEnhancedSubcategory P).ι)) _⦋0⦌) (hc : coslice.IsColimit _ c) :
    P ((coslice.π (p ≫ (C.obj.fullEnhancedSubcategory P).ι)).app _ c) := by
  rw [coslice.π_app]
  refine hcolim hK _ ((isColimitCocone_iff c).2 hc) fun k ↦ ?_
  rw [(coslice.objEquiv c).property]
  exact (mem_fullEnhancedSubcategory_obj_zero_iff P _).1 (p.app _ k).property

lemma hasCardinalSmallColimits_part [C.obj.HasCardinalSmallColimits κ] :
    (C.obj.fullEnhancedSubcategory P : SSet).HasCardinalSmallColimits κ where
  exists_isColimit K hK p := by
    obtain ⟨c, hc⟩ := HasCardinalSmallColimits.exists_isColimit κ hK
      (p ≫ (C.obj.fullEnhancedSubcategory P).ι)
    obtain ⟨d, hd, -⟩ := coslice.exists_isColimit_map_fullEnhancedSubcategory_ι_eq P p c hc
      (prop_of_isColimit hcolim hK p c hc)
    exact ⟨d, hd⟩

lemma preservesCardinalSmallColimits_part_ι [C.obj.HasCardinalSmallColimits κ] :
    PreservesCardinalSmallColimits (C.obj.fullEnhancedSubcategory P).ι κ where
  isColimit_map K hK p q h c hc := by
    obtain rfl : p ≫ (C.obj.fullEnhancedSubcategory P).ι = q := by rw [← h, Category.id_comp]
    obtain ⟨t, ht⟩ := HasCardinalSmallColimits.exists_isColimit κ hK
      (p ≫ (C.obj.fullEnhancedSubcategory P).ι)
    exact (coslice.isColimit_map_fullEnhancedSubcategory_ι_iff P p t ht
      (prop_of_isColimit hcolim hK p t ht) c).2 hc

end Closure

end Recognition

/-- **Recognition theorem for `κ`-accessible quasicategories.** Let `κ` be an uncountable regular
cardinal, `C` a locally small quasicategory with small colimits and `P` a property of vertices of
`C`. Suppose that
* every object of `P` is isomorphic in the homotopy category to a member of a small set `S` of
  objects of `P`;
* `P` is closed under `κ`-small colimits in `C`;
* an edge of `C` is an equivalence if postcomposition with it is a weak homotopy equivalence on the
  mapping spaces out of all objects of `P`;
* every pushout cocone in `C` is a colimit of pushout cocones with values in `P`, in the sense of
  `SSet.IsColimitOfCocones`;
* every small coproduct cocone in `C` is such a colimit of coproduct cocones with values in `P`,
  each with fewer than `κ` summands which are not initial.

Then `C` is `κ`-accessible and the objects of `P` are `κ`-compact. -/
public theorem isCardinalAccessible_of_isColimitOfCocones (hκ : κ.IsRegular)
    (hκ' : Cardinal.aleph0 < κ) {C : SSet.{max (w + 1) v}} [Quasicategory C]
    [IsLocallySmall.{w} C] [HasColimitsOfSize.{w, max (w + 1) v} C] {P : C _⦋0⦌ → Prop}
    (S : Set (C _⦋0⦌)) [Small.{w} S] (hS : ∀ y ∈ S, P y)
    (hS' : ∀ x, P x → ∃ y ∈ S, Nonempty (mk x ≅ mk y))
    (hcolim : ∀ ⦃K : SSet.{max (w + 1) v}⦄, HasCardinalLT K.N κ → ∀ φ : join K Δ[0] ⟶ C,
      IsColimitCocone φ → (∀ k : K _⦋0⦌, P ((join.inl K Δ[0] ≫ φ).app _ k)) →
        P (yonedaEquiv (join.inr K Δ[0] ≫ φ)))
    (hP : ∀ ⦃y z : C _⦋0⦌⦄ (e : Edge y z), (∀ x, P x →
      IsWeakHomotopyEquivalence (rightMappingSpace.postcomp x e)) → e.IsEquivalence)
    (hpush : ∀ r : join (Λ[2, 0] : SSet.{max (w + 1) v}) Δ[0] ⟶ C, IsColimitCocone r →
      ∃ (K : SSet.{max (w + 1) v}) (F : join K Δ[0] ⟶ _), IsColimitOfCocones P F r)
    (hsum : ∀ (I : Type (max (w + 1) v)) [Small.{w} I]
      (r : join (∐ fun _ : I ↦ (Δ[0] : SSet.{max (w + 1) v})) Δ[0] ⟶ C), IsColimitCocone r →
      ∃ (K : SSet.{max (w + 1) v}) (F : join K Δ[0] ⟶ _), IsColimitOfCocones P F r ∧
        ∀ k : K _⦋0⦌, HasCardinalLT {i : I // ¬ C.IsInitialVertex (yonedaEquiv
          (Sigma.ι (fun _ : I ↦ (Δ[0] : SSet.{max (w + 1) v})) i ≫ join.inl _ _ ≫
            ihomObj₀Equiv _ _ ((join.inl _ _ ≫ F).app _ k)))} κ) :
    IsCardinalAccessible C κ ∧ ∀ x, P x → IsCardinalCompact x κ := by
  let C' : QCat.{max (w + 1) v} := ⟨C, inferInstance⟩
  have : C'.obj.HasCardinalSmallColimits κ :=
    HasCardinalSmallColimits.of_hasColimitsOfSize.{w, max (w + 1) v} C κ
  have hS'' := hasCardinalSmallColimits_part.{w, max (w + 1) v} (C := C') hcolim
  have := preservesCardinalSmallColimits_part_ι.{w, max (w + 1) v} (C := C') hcolim
  have hA : IsRexObject κ (part (C := C') P) :=
    ⟨inferInstanceAs (IsLocallySmall.{w} (C.fullEnhancedSubcategory P : SSet)),
      essentiallySmall_homotopyCategory_fullEnhancedSubcategory_of_retracts C S hS
        fun x hx ↦ (hS' x hx).imp fun y h ↦ ⟨h.1, h.2.map .ofIso⟩,
      HasCardinalSmallColimits.isIdempotentComplete _ hκ', hS''⟩
  obtain ⟨D, ⟨_, _⟩, f, hf⟩ := hA.exists_isCategoricalEquivalence_compactPart_max.{w, v} hκ hκ'
  obtain ⟨e, -⟩ := (isCategoricalEquivalence_iff_exists_equivalence _).1 hf
  obtain ⟨L, hL, h⟩ := exists_isCategoricalEquivalence_of_isColimitOfCocones.{w, max (w + 1) v}
    (C := C') ((isCategoricalEquivalence_iff_exists_equivalence _).2 ⟨e.symm, rfl⟩) hP hpush hsum
  exact ⟨(hL.isCardinalAccessible_iff κ).1 inferInstance, h⟩

end SSet
