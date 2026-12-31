/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Limit.SequentialColimit
public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.CompactRestriction
public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexPresentation

import TauCeti.AlgebraicTopology.Quasicategory.CatInfty.Equivalence
import TauCeti.AlgebraicTopology.Quasicategory.CatInfty.HomotopyClass
import TauCeti.AlgebraicTopology.Quasicategory.CategoricalEquivalence.Presentable
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.SegalHom
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.CompactPartULift
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexSmallModel
import TauCeti.AlgebraicTopology.SimplicialNerve.Homotopy

/-!
# Colimits of sequences of `κ`-presentable quasicategories, on compact objects

By Gabriel–Ulmer duality, a cocone over a sequence in the quasicategory `PrLCardinal κ` of
`κ`-presentable quasicategories is a colimit if its restriction to `κ`-compact objects is a colimit
in `RexCardinal κ`. We prove this in terms of models `A n ⟶ C n` for the `κ`-compact objects.

## Main definitions

* `SSet.prLEdge`: the edge of `PrLCardinal κ` given by a functor.

## Main results

* `SSet.isEquivalence_prLEdge`: categorical equivalences are equivalences.
* `SSet.homMk_prLEdge_eq`: isomorphic functors have the same class.
* `SSet.isSequentialColimit_prLEdge_of_isCompactModel`: the criterion on compact objects.

## References

* J. Lurie, *Higher Topos Theory*, Proposition 5.5.7.8.
* P. Scholze, *Geometry and Higher Category Theory*, Lecture II.
-/

public section

universe w v u

open CategoryTheory Simplicial Bicategory SimplicialNerve

namespace SSet

open QCat HomotopyCategory

variable {κ : Cardinal.{w}}

section

variable {C D : QCat.{max w u}} (hC : cardinalPresentableObjects.{w, u} κ C)
  (hD : cardinalPresentableObjects.{w, u} κ D)

/-- The edge of `PrLCardinal κ` given by a functor between `κ`-presentable quasicategories that
preserves small colimits and `κ`-compact objects. -/
@[expose]
noncomputable def prLEdge (F : C ⟶ D) (hF : preservesColimitsAndCompactObjects.{w} κ F) :
    Edge (CatInftyΔ.vertex _ _ C hC : PrLCardinal.{w, u} κ _⦋0⦌) (CatInftyΔ.vertex _ _ D hD) :=
  edgeMk (CatInftyΔ.homMk _ (preservesColimitsAndCompactObjects.{w} κ) hC hD F hF)

/-- The edge given by a functor corresponds to the functor. -/
lemma edgeEquiv_prLEdge (F : C ⟶ D) (hF : preservesColimitsAndCompactObjects.{w} κ F) :
    CatInftyΔ.edgeEquiv _ _ hC hD (prLEdge hC hD F hF) = ⟨F, hF⟩ :=
  CatInftyΔ.edgeEquiv_edgeMk _ _ hC hD _

/-- Composition of functors is composition in the homotopy category of `PrLCardinal κ`. -/
lemma homMk_prLEdge_comp {E : QCat.{max w u}} (hE : cardinalPresentableObjects.{w, u} κ E)
    {F : C ⟶ D} (hF : preservesColimitsAndCompactObjects.{w} κ F) {G : D ⟶ E}
    (hG : preservesColimitsAndCompactObjects.{w} κ G)
    (h : preservesColimitsAndCompactObjects.{w} κ (F ≫ G)) :
    homMk (prLEdge hC hD F hF) ≫ homMk (prLEdge hD hE G hG) = homMk (prLEdge hC hE (F ≫ G) h) :=
  homMk_edgeMk_comp _ _

/-- A categorical equivalence preserves small colimits and `κ`-compact objects. -/
lemma _root_.SSet.QCat.IsCategoricalEquivalence.preservesColimitsAndCompactObjects {F : C ⟶ D}
    (hF : IsCategoricalEquivalence F) : preservesColimitsAndCompactObjects.{w} κ F :=
  ⟨hF.preservesSmallColimits_and_accessibleRightAdjoints.{w, u}.1,
    fun x hx ↦ (hF.isCardinalCompact_iff x κ).2 hx⟩

/-- A categorical equivalence is an equivalence in `PrLCardinal κ`. -/
theorem isEquivalence_prLEdge {F : C ⟶ D} (hF : IsCategoricalEquivalence F)
    (h : preservesColimitsAndCompactObjects.{w} κ F) : (prLEdge hC hD F h).IsEquivalence := by
  have := CatInftyΔ.isEquivalence_edgeEquiv_symm (cardinalPresentableObjects.{w, u} κ)
    (preservesColimitsAndCompactObjects.{w} κ) hC hD hF h
    fun _ h ↦ h.preservesColimitsAndCompactObjects
  rwa [← edgeEquiv_prLEdge hC hD F h, Equiv.symm_apply_apply] at this

/-- Isomorphic functors determine the same morphism of the homotopy category of `PrLCardinal κ`. -/
theorem homMk_prLEdge_eq {F G : C ⟶ D} (hF : preservesColimitsAndCompactObjects.{w} κ F)
    (hG : preservesColimitsAndCompactObjects.{w} κ G) (h : Nonempty (F ≅ G)) :
    homMk (prLEdge hC hD F hF) = homMk (prLEdge hC hD G hG) :=
  CatInftyΔ.homMk_edgeMk_homMk_eq _ _ hC hD hF hG h

end

private lemma nonempty_iso_of_comp_ι {A C : QCat.{u}} {I : C.obj.Subcomplex} [Quasicategory I]
    {P : C.obj _⦋0⦌ → Prop} (hI : I = C.obj.fullEnhancedSubcategory P)
    {f g : A ⟶ (⟨I, inferInstance⟩ : QCat.{u})}
    (h : Nonempty (f ≫ ObjectProperty.homMk (Y := C) I.ι ≅ g ≫ ObjectProperty.homMk I.ι)) :
    Nonempty (f ≅ g) := by
  subst hI
  exact nonempty_iso_of_comp_fullEnhancedSubcategory_ι h.some

/-- Functors to the full subcategory of `κ`-compact objects are isomorphic if they are isomorphic as
functors to the ambient quasicategory. -/
private lemma nonempty_iso_of_comp_compactPartι {A C : QCat.{u}} {f g : A ⟶ compactPart C κ}
    (h : Nonempty (f ≫ compactPartι C κ ≅ g ≫ compactPartι C κ)) : Nonempty (f ≅ g) :=
  nonempty_iso_of_comp_ι (compactObjects_eq C.obj κ) h

/-- **Colimits of sequences on compact objects.** Consider a sequence of functors `L n` between
`κ`-presentable quasicategories `C n` and functors `l n : C n ⟶ P` to a `κ`-presentable
quasicategory, all preserving small colimits and `κ`-compact objects. If models for the restrictions
to `κ`-compact objects exhibit a colimit in `RexCardinal κ`, then the functors `l n` exhibit `P` as
the colimit of the sequence `L n` in `PrLCardinal κ`. -/
theorem isSequentialColimit_prLEdge_of_isCompactModel (hκ : κ.IsRegular) (hκ' : Cardinal.aleph0 < κ)
    {A C : ℕ → QCat.{max (w + 1) v}}
    (hA : ∀ n, IsRexObject.{w, max (w + 1) v} κ (A n))
    (hC : ∀ n, cardinalPresentableObjects.{w, max (w + 1) v} κ (C n)) {B P : QCat.{max (w + 1) v}}
    (hB : IsRexObject.{w, max (w + 1) v} κ B)
    (hP : cardinalPresentableObjects.{w, max (w + 1) v} κ P)
    {i : ∀ n, A n ⟶ A (n + 1)} (hi : ∀ n, PreservesCardinalSmallColimits (i n).hom κ)
    {b : ∀ n, A n ⟶ B} (hb : ∀ n, PreservesCardinalSmallColimits (b n).hom κ)
    {L : ∀ n, C n ⟶ C (n + 1)} (hL : ∀ n, preservesColimitsAndCompactObjects.{w} κ (L n))
    {l : ∀ n, C n ⟶ P} (hl : ∀ n, preservesColimitsAndCompactObjects.{w} κ (l n))
    {j : ∀ n, A n ⟶ C n} (hj : ∀ n, IsCompactModel κ (j n)) {k : B ⟶ P} (hk : IsCompactModel κ k)
    (s : ∀ n, Nonempty (i n ≫ j (n + 1) ≅ j n ≫ L n)) (t : ∀ n, Nonempty (b n ≫ k ≅ j n ≫ l n))
    (h : IsSequentialColimit (fun n ↦ edgeMk (rexHom (hA n) (hA (n + 1)) (i n) (hi n)))
      fun n ↦ edgeMk (rexHom (hA n) hB (b n) (hb n))) :
    IsSequentialColimit (fun n ↦ prLEdge (hC n) (hC (n + 1)) (L n) (hL n))
      fun n ↦ prLEdge (hC n) hP (l n) (hl n) := by
  refine .of_map (isCategoricalEquivalence_compactObjectsFunctor_max.{w, v} hκ hκ') ?_
  choose a ha haj using hj
  obtain ⟨f, hf, rfl⟩ := hk
  -- Equivalences in `RexCardinal κ` from the models to the compact objects.
  let v {X Y : QCat.{max (w + 1) v}} (hX : IsRexObject.{w, max (w + 1) v} κ X)
      (hY : cardinalPresentableObjects.{w, max (w + 1) v} κ Y) (g : X ⟶ compactPart Y κ)
      (hg : IsCategoricalEquivalence g) :
      Edge (CatInftyΔ.vertex _ _ X hX : RexCardinal.{w, max (w + 1) v} κ _⦋0⦌)
        ((compactObjectsFunctor.{w, max (w + 1) v} κ).app _ (CatInftyΔ.vertex _ _ Y hY)) :=
    (edgeMk (rexHom hX hY.isRexObject_compactPart g hg.preservesCardinalSmallColimits)).ofEq rfl
      (compactObjectsFunctor_app_vertex κ hY).symm
  have hve {X Y : QCat.{max (w + 1) v}} (hX : IsRexObject.{w, max (w + 1) v} κ X)
      (hY : cardinalPresentableObjects.{w, max (w + 1) v} κ Y) (g : X ⟶ compactPart Y κ)
      (hg : IsCategoricalEquivalence g) : (edgeMk (rexHom hX hY.isRexObject_compactPart g
        hg.preservesCardinalSmallColimits)).edge = (v hX hY g hg).edge :=
    (Edge.ofEq_edge _ rfl (compactObjectsFunctor_app_vertex κ hY).symm).symm
  have hv {X Y : QCat.{max (w + 1) v}} (hX : IsRexObject.{w, max (w + 1) v} κ X)
      (hY : cardinalPresentableObjects.{w, max (w + 1) v} κ Y) (g : X ⟶ compactPart Y κ)
      (hg : IsCategoricalEquivalence g) : (v hX hY g hg).IsEquivalence := by
    refine (Edge.isEquivalence_ofEq_iff _ _).2 ?_
    have h := edgeEquiv_symm_eq_edgeMk_rexHom hX hY.isRexObject_compactPart g
      hg.preservesCardinalSmallColimits
    exact (congrArg Edge.IsEquivalence h).mp (isEquivalence_edgeEquiv_rexCardinal hg hX _)
  have key {X X' Y Y' : QCat.{max (w + 1) v}} (hX : IsRexObject.{w, max (w + 1) v} κ X)
      (hX' : IsRexObject.{w, max (w + 1) v} κ X')
      (hY : cardinalPresentableObjects.{w, max (w + 1) v} κ Y)
      (hY' : cardinalPresentableObjects.{w, max (w + 1) v} κ Y') (F : X ⟶ X')
      (hF : PreservesCardinalSmallColimits F.hom κ) (G : Y ⟶ Y')
      (hG : preservesColimitsAndCompactObjects.{w} κ G) (g : X ⟶ compactPart Y κ)
      (hg : IsCategoricalEquivalence g) (g' : X' ⟶ compactPart Y' κ)
      (hg' : IsCategoricalEquivalence g')
      (e : Nonempty (F ≫ g' ≫ compactPartι Y' κ ≅ (g ≫ compactPartι Y κ) ≫ G)) :
      homMk (edgeMk (rexHom hX hX' F hF)) ≫ homMk (v hX' hY' g' hg') =
        homMk (v hX hY g hg) ≫ homMk ((prLEdge hY hY' G hG).map
          (compactObjectsFunctor.{w, max (w + 1) v} κ)) := by
    obtain ⟨H, hH, hH₁, hH₂⟩ :=
      exists_edgeMk_map_compactObjectsFunctor.{w, max (w + 1) v} κ hY hY' G hG
    have he : Nonempty (F ≫ g' ≅ g ≫ H) := nonempty_iso_of_comp_compactPartι
      ⟨Bicategory.associator _ _ _ ≪≫ e.some ≪≫ Bicategory.associator _ _ _ ≪≫
        eqToIso (congrArg (g ≫ ·) hH₁.symm) ≪≫ (Bicategory.associator _ _ _).symm⟩
    have h₁ := hg.preservesCardinalSmallColimits (κ := κ)
    have h₁' := hg'.preservesCardinalSmallColimits (κ := κ)
    have h₂ : homMk (edgeMk (rexHom hX hX' F hF)) ≫
        homMk (edgeMk (rexHom hX' hY'.isRexObject_compactPart g' h₁')) =
        homMk (edgeMk (rexHom hX hY.isRexObject_compactPart g h₁)) ≫
          homMk (edgeMk (rexHom hY.isRexObject_compactPart hY'.isRexObject_compactPart H hH)) := by
      rw [homMk_edgeMk_comp, homMk_edgeMk_comp]
      exact CatInftyΔ.homMk_edgeMk_homMk_eq _ _ hX _
        ((preservesCardinalSmallColimits κ).comp_mem _ _ hF h₁')
        ((preservesCardinalSmallColimits κ).comp_mem _ _ h₁ hH) he
    exact homMk_square_of_edge_eq h₂ rfl (hve hX' hY' g' hg') (hve hX hY g hg) hH₂.symm
  refine h.of_isEquivalence (fun n ↦ v (hA n) (hC n) (a n) (ha n)) (fun n ↦ hv _ _ _ (ha n))
    (v hB hP f hf) (hv _ _ _ hf) (fun n ↦ ?_) fun n ↦ ?_
  · refine key _ _ _ _ _ _ _ _ _ (ha n) _ (ha (n + 1)) ?_
    rw [haj, haj]
    exact s n
  · refine key _ _ _ _ _ _ _ _ _ (ha n) _ hf ?_
    rw [haj]
    exact t n

end SSet

end
