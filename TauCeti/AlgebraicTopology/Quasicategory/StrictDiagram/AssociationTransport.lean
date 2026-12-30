/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.StrictDiagram.StrictAssociation
import TauCeti.AlgebraicTopology.Quasicategory.HomotopyCategory.Homotopy
import TauCeti.AlgebraicTopology.Quasicategory.MappingSpace.TerminalVertex
import TauCeti.AlgebraicTopology.Quasicategory.StrictDiagram.CoherentValue
import TauCeti.AlgebraicTopology.Quasicategory.StrictDiagram.CorepresentedPoint
import TauCeti.AlgebraicTopology.SimplicialNerve.Quasicategory
import TauCeti.AlgebraicTopology.SimplicialNerve.WeakComma

/-!
# Change of the diagram of a corepresenting functor

Let `s` be a functor that corepresents a diagram `Θ` of simplicial copresheaves, restricted along
`E`. We show that a functor equivalent to `s` corepresents this diagram as well, and that `s` also
corepresents every diagram `Θ'` with a natural transformation `Θ ⟶ Θ'` which is a levelwise weak
homotopy equivalence. In particular, the property does not depend on the choice of the corepresenting
elements.

## Main definitions

* `CategoryTheory.CopresheafDiagram.Hom`: the natural transformations of diagrams.

## Main results

* `CategoryTheory.CopresheafDiagram.Cograph.Corepresents.congr`
* `CategoryTheory.CopresheafDiagram.Cograph.Corepresents.of_hom`

## References

* J. Lurie, *Higher Topos Theory*, §2.3.1 and Proposition 5.2.4.2.
-/

public section

open CategoryTheory EnrichedCategory MonoidalCategory CartesianMonoidalCategory Simplicial
  Opposite SimplicialNerve SSet SimplicialCopresheaf SimplicialCategory HomotopyCategory

universe v u

namespace CategoryTheory.CopresheafDiagram

variable {L : Type u} [Category.{v} L] {D : Type u} [Category.{v} D] [SimplicialCategory D]
  {I : Type (max u v)} [SmallCategory I]

/-- A natural transformation between contravariant diagrams of simplicial copresheaves. -/
structure Hom (Θ Θ' : CopresheafDiagram L D) where
  /-- The components. -/
  app (l : L) : SimplicialCopresheaf.Hom (Θ.obj l) (Θ'.obj l)
  naturality {l l' : L} (f : l ⟶ l') (X : D) :
    (Θ.map f).app X ≫ (app l).app X = (app l').app X ≫ (Θ'.map f).app X

variable {Θ Θ' : CopresheafDiagram L D} {E : I ⥤ L} {s s' : nerve I ⟶ SimplicialNerve D}

/-- The image of a section of coherent points. -/
@[expose, simps]
def ConeSection.map (t : ConeSection Θ E s) (φ : Hom Θ Θ') : ConeSection Θ' E s where
  app l := t.app l ≫ (φ.app l).pointsMap
  app_π l := by rw [Category.assoc, pointsMap_π, t.app_π]
  naturality {l l'} f := by
    have h : (Θ.map f).pointsMap ≫ (φ.app l).pointsMap =
        (φ.app l').pointsMap ≫ (Θ'.map f).pointsMap :=
      NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun ⟨F, a⟩ ↦
        congrArg (Sigma.mk F) (CoherentPoint.ext fun i ↦
          (Category.assoc _ _ _).trans ((congrArg (a.app i ≫ ·) (φ.naturality f _)).trans
            (Category.assoc _ _ _).symm)))
    rw [← Category.assoc, t.naturality, Category.assoc, h, Category.assoc]

variable [∀ X Y : D, SSet.KanComplex (X ⟶[SSet] Y)]

omit [∀ X Y : D, SSet.KanComplex (X ⟶[SSet] Y)] in
/-- A levelwise weak homotopy equivalence of copresheaves preserves and detects initial coherent
points. -/
lemma isInitialVertex_pointsMap_app_iff {M N : SimplicialCopresheaf D}
    (φ : SimplicialCopresheaf.Hom M N) (hM : ∀ X, SSet.KanComplex (M.obj X))
    (hN : ∀ X, SSet.KanComplex (N.obj X)) (hφ : ∀ X, IsWeakHomotopyEquivalence (φ.app X))
    (p : (points M) _⦋0⦌) :
    (points N).IsInitialVertex (φ.pointsMap.app _ p) ↔ (points M).IsInitialVertex p := by
  obtain ⟨e, rfl⟩ := ((elementsPointsIso M).app (op ⦋0⦌)).toEquiv.surjective p
  have h : φ.pointsMap.app _ ((elementsPointsIso M).hom.app _ e) =
      (elementsPointsIso N).hom.app _ (φ.elementsMap.app _ e) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (elementsPointsIso_hom_pointsMap φ) _) e
  have h₁ {M : SimplicialCopresheaf D} (e : M.elements _⦋0⦌) :
      (points M).IsInitialVertex ((elementsPointsIso M).hom.app _ e) ↔
        M.elements.IsInitialVertex e := by
    refine ⟨fun h ↦ ?_, fun h ↦ h.map_iso _⟩
    have h' := h.map_iso (elementsPointsIso M).symm
    exact (congrArg M.elements.IsInitialVertex (ConcreteCategory.congr_hom
      (NatTrans.congr_app (elementsPointsIso M).hom_inv_id _) e)).mp h'
  refine (iff_of_eq (congrArg _ h)).trans ((h₁ _).trans (Iff.trans ?_ (h₁ e).symm))
  exact SimplicialCopresheaf.Hom.isInitialVertex_elementsMap_app_iff φ hM hN hφ e

omit [∀ X Y : D, SSet.KanComplex (X ⟶[SSet] Y)] in
theorem ConeSection.IsInitial.map {t : ConeSection Θ E s} (ht : t.IsInitial) (φ : Hom Θ Θ')
    (hΘ : ∀ l X, SSet.KanComplex ((Θ.obj l).obj X))
    (hΘ' : ∀ l X, SSet.KanComplex ((Θ'.obj l).obj X))
    (hφ : ∀ l X, IsWeakHomotopyEquivalence ((φ.app l).app X)) : (t.map φ).IsInitial :=
  fun i ↦ (isInitialVertex_pointsMap_app_iff (φ.app _) (hΘ _) (hΘ' _) (hφ _) _).2 (ht i)

namespace Cograph

variable {a a' : L → D} {r : ∀ l, ((Θ.obj l).obj (a l)) _⦋0⦌}
  {r' : ∀ l, ((Θ'.obj l).obj (a' l)) _⦋0⦌}

/-- A functor equivalent to a corepresenting functor is corepresenting. -/
theorem Corepresents.congr (hΘ : ∀ l X, SSet.KanComplex ((Θ.obj l).obj X))
    (hs : Corepresents Θ r E s) (h : EquivalentFunctors s s') : Corepresents Θ r E s' := by
  have := kanComplex_sHom hΘ
  obtain ⟨U, e, he⟩ := hs
  obtain ⟨w, hw⟩ := EquivalentFunctors.iff_exists_edge.1 h
  let W : Homotopy s s' := ihomEdgeEquiv _ _ w
  let G := simplicialNerveMap (inr Θ)
  have hW (x) : (W.component x).IsEquivalence := by
    rw [Homotopy.component_eq_ofEq_map_evalAt, Edge.isEquivalence_ofEq_iff,
      Equiv.symm_apply_apply]
    exact hw.map _
  obtain ⟨c, hc⟩ := homMk_surjective (homMk ((ihomEdgeEquiv _ _).symm U) ≫
    homMk ((ihomEdgeEquiv _ _).symm (W.postcomp G)))
  have hU := Homotopy.homMk_component_comp_homMk_component_eq U (W.postcomp G)
    (ihomEdgeEquiv _ _ c) (by rw [Equiv.symm_apply_apply, hc])
  have key (i : I) : ∃ e' : Edge ((vertexEquiv D).symm (a (E.obj i)))
      (s'.app _ (nerveEquiv.symm i)), e'.IsEquivalence ∧
        homMk e' = homMk (e i) ≫ homMk (W.component (nerveEquiv.symm i)) := by
    obtain ⟨e', h'⟩ := homMk_surjective (homMk (e i) ≫ homMk (W.component (nerveEquiv.symm i)))
    refine ⟨e', ?_, h'⟩
    have := (Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk _).1 (he i).1
    have := (Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk _).1 (hW (nerveEquiv.symm i))
    refine (Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk _).2 ?_
    rw [h']
    infer_instance
  choose e' he' h' using key
  refine ⟨ihomEdgeEquiv _ _ c, e', fun i ↦ ⟨he' i, ?_⟩⟩
  refine .trans ?_ (hU (nerveEquiv.symm i))
  refine .trans ?_ (congrArg (· ≫ _) (he i).2)
  refine .trans ?_ (Category.assoc _ _ _).symm
  refine congrArg (_ ≫ ·) ?_
  have h₁ := congrArg (mapHomotopyCategory G).map (h' i)
  rw [Functor.map_comp, mapHomotopyCategory_map_homMk, mapHomotopyCategory_map_homMk,
    mapHomotopyCategory_map_homMk] at h₁
  exact h₁.trans (congrArg (homMk ((e i).map G) ≫ homMk ·) (Homotopy.component_postcomp W G _).symm)

/-- **Change of the diagram of a corepresenting functor.** -/
theorem Corepresents.of_hom (hs : Corepresents Θ r E s) (φ : Hom Θ Θ')
    (hΘ : ∀ l X, SSet.KanComplex ((Θ.obj l).obj X))
    (hΘ' : ∀ l X, SSet.KanComplex ((Θ'.obj l).obj X))
    (hr : ∀ l Y, IsWeakHomotopyEquivalence (corepMap Θ (r l) Y))
    (hr' : ∀ l Y, IsWeakHomotopyEquivalence (corepMap Θ' (r' l) Y))
    (hφ : ∀ l X, IsWeakHomotopyEquivalence ((φ.app l).app X)) : Corepresents Θ' r' E s := by
  obtain ⟨s₀, t₀, h₀⟩ := exists_coneSection_isInitial E hΘ hr
  exact ((h₀.map φ hΘ hΘ' hφ).corepresents hΘ' hr').congr hΘ'
    ((h₀.corepresents hΘ hr).equivalentFunctors hΘ hr hs)

end Cograph

end CategoryTheory.CopresheafDiagram

end
