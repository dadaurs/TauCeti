/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.StrictDiagram.AssociationTransport
import TauCeti.AlgebraicTopology.Quasicategory.InitialVertex

/-!
# Restriction of associated functors

Let `Θ` be a contravariant diagram of simplicial copresheaves on `D` indexed by `L`, and let
`s : N(I) ⟶ N(D)` be a homotopy coherent diagram with a functor `E : I ⥤ L`, such that `s i`
corepresents `Θ (E i)`, coherently in `i`. We show that the restriction of `s` along a functor
`G : I₀ ⥤ I` corepresents the restriction of `Θ` along `F : L₀ ⥤ L`, if `G` lies over `F` up to
isomorphism.

## Main definitions

* `CategoryTheory.CopresheafDiagram.precomp`: the restriction of a diagram of copresheaves.
* `CategoryTheory.CopresheafDiagram.ConeSection.restrictIndex`: the restriction of sections of
  coherent points.

## Main results

* `CategoryTheory.CopresheafDiagram.Cograph.Corepresents.restrictIndex`

## References

* J. Lurie, *Higher Topos Theory*, Proposition 4.2.4.4.
-/

public section

open CategoryTheory EnrichedCategory MonoidalCategory CartesianMonoidalCategory SSet Simplicial
  Opposite SimplicialCategory SimplicialNerve SimplicialCopresheaf HomotopyCategory

universe v u

namespace CategoryTheory.CopresheafDiagram

variable {L : Type u} [Category.{v} L] {D : Type u} [Category.{v} D] [SimplicialCategory D]
  {L₀ : Type u} [Category.{v} L₀]

/-- The restriction of a diagram of copresheaves. -/
@[expose, simps]
def precomp (Θ : CopresheafDiagram L D) (F : L₀ ⥤ L) : CopresheafDiagram L₀ D where
  obj l := Θ.obj (F.obj l)
  map f := Θ.map (F.map f)
  map_id l X := by rw [F.map_id, Θ.map_id]
  map_comp f g X := by rw [F.map_comp, Θ.map_comp]

variable {I : Type (max u v)} [SmallCategory I] {I₀ : Type (max u v)} [SmallCategory I₀]
  {Θ : CopresheafDiagram L D} {E : I ⥤ L} {s : nerve I ⟶ SimplicialNerve D} {E₀ : I₀ ⥤ L₀}
  {F : L₀ ⥤ L} {G : I₀ ⥤ I} (β : E₀ ⋙ F ⟶ G ⋙ E)

namespace ConeSection

/-- The functor between undercategories given by a square of functors. -/
@[expose, simps! obj_left obj_right obj_hom map_right]
def underMap (l : L₀) : StructuredArrow l E₀ ⥤ StructuredArrow (F.obj l) E :=
  StructuredArrow.map₂ (𝟙 (F.obj l)) β

private lemma homMk_heq {l : L} {i j : I} {h h' : l ⟶ E.obj i} {k k' : l ⟶ E.obj j} (e : h = h')
    (e' : k = k') (φ : i ⟶ j) (w : h ≫ E.map φ = k) (w' : h' ≫ E.map φ = k') :
    HEq (StructuredArrow.homMk φ w : StructuredArrow.mk h ⟶ .mk k)
      (StructuredArrow.homMk φ w' : StructuredArrow.mk h' ⟶ .mk k') := by
  subst e e'
  rfl

/-- The restriction of sections along a square of functors. -/
@[expose, simps]
def restrictIndex (t : ConeSection Θ E s) : ConeSection (Θ.precomp F) E₀ (nerveMap G ≫ s) where
  app l := nerveMap (underMap β l) ≫ t.app (F.obj l)
  app_π l := (Category.assoc _ _ _).trans
    (congrArg (nerveMap (underMap β l) ≫ ·) (t.app_π (F.obj l)))
  naturality {l l'} f := by
    have h := t.naturality (F.map f)
    have h' (X : StructuredArrow l' E₀) : 𝟙 _ ≫ F.map (f ≫ X.hom) ≫ β.app X.right =
        F.map f ≫ 𝟙 _ ≫ F.map X.hom ≫ β.app X.right := by simp
    refine .trans ?_ ((congrArg (nerveMap (underMap β l') ≫ ·) h).trans
      (Category.assoc _ _ _).symm)
    refine (Category.assoc _ _ _).symm.trans (.trans ?_ (Category.assoc _ _ _))
    refine congrArg (· ≫ t.app (F.obj l)) (congrArg nerveMap
      (CategoryTheory.Functor.hext (fun X ↦ congrArg StructuredArrow.mk (h' X))
        fun X Y g ↦ homMk_heq (E := E) (i := G.obj X.right) (j := G.obj Y.right)
          (h' X) (h' Y) (G.map g.right)
          (StructuredArrow.w ((StructuredArrow.map f ⋙ underMap β l).map g))
            (StructuredArrow.w ((underMap β l' ⋙ StructuredArrow.map (F.map f)).map g))) :
        nerveMap (StructuredArrow.map f ⋙ underMap β l) =
          nerveMap (underMap β l' ⋙ StructuredArrow.map (F.map f)))

lemma restrictIndex_app_app (t : ConeSection Θ E s) {l : L₀} {i : I₀} (f : l ⟶ E₀.obj i) :
    ((t.restrictIndex β).app l).app (op ⦋0⦌) (nerveEquiv.symm (StructuredArrow.mk f)) =
      (t.app (F.obj l)).app (op ⦋0⦌)
        (nerveEquiv.symm (StructuredArrow.mk (F.map f ≫ β.app i))) := by
  refine congrArg ((t.app (F.obj l)).app (op ⦋0⦌)) ?_
  refine (nerveMap_app_nerveEquiv_symm _ _).trans (congrArg nerveEquiv.symm ?_)
  exact congrArg StructuredArrow.mk (Category.id_comp (F.map f ≫ β.app i))

/-- The restriction of sections consisting of initial coherent points. -/
theorem IsInitial.restrictIndex [IsIso β] {t : ConeSection Θ E s} (ht : t.IsInitial) :
    (t.restrictIndex β).IsInitial := by
  intro i
  let b : F.obj (E₀.obj i) ≅ E.obj (G.obj i) := asIso (β.app i)
  have h := (ht (G.obj i)).map_iso (Θ.pointsFunctor.mapIso b.op)
  refine (congrArg (points (Θ.obj (F.obj (E₀.obj i)))).IsInitialVertex ?_).mpr h
  refine (t.restrictIndex_app_app β _).trans ?_
  refine .trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app (t.naturality (β.app i))
    (op ⦋0⦌)) (nerveEquiv.symm (StructuredArrow.mk (𝟙 (E.obj (G.obj i))))))
  refine congrArg ((t.app (F.obj (E₀.obj i))).app (op ⦋0⦌)) ?_
  refine .trans ?_ (nerveMap_app_nerveEquiv_symm _ _).symm
  refine congrArg nerveEquiv.symm (congrArg StructuredArrow.mk ?_)
  exact (congrArg (· ≫ _) (F.map_id _)).trans
    ((Category.id_comp _).trans (Category.comp_id (β.app i)).symm)

end ConeSection

variable [∀ X Y : D, KanComplex (X ⟶[SSet] Y)] {a : L → D} {r : ∀ l, ((Θ.obj l).obj (a l)) _⦋0⦌}

/-- **Restriction of associated functors.** -/
theorem Cograph.Corepresents.restrictIndex [IsIso β]
    (hΘ : ∀ l X, KanComplex ((Θ.obj l).obj X))
    (hr : ∀ l Y, IsWeakHomotopyEquivalence (Cograph.corepMap Θ (r l) Y))
    (hs : Cograph.Corepresents Θ r E s) :
    Cograph.Corepresents (Θ.precomp F) (fun l ↦ r (F.obj l)) E₀ (nerveMap G ≫ s) := by
  obtain ⟨s', t, ht⟩ := exists_coneSection_isInitial E hΘ hr
  have hs' := (ht.corepresents hΘ hr).equivalentFunctors hΘ hr hs
  have hr' (l : L₀) (Y : D) : IsWeakHomotopyEquivalence
      (Cograph.corepMap (Θ.precomp F) (l := l) (r (F.obj l)) Y) :=
    (congrArg IsWeakHomotopyEquivalence ((Cograph.corepMap_eq (Θ := Θ.precomp F) (l := l)
      (r (F.obj l)) Y).trans (Cograph.corepMap_eq (r (F.obj l)) Y).symm)).mpr (hr (F.obj l) Y)
  exact ((ht.restrictIndex β).corepresents (fun l ↦ hΘ (F.obj l)) hr').congr
    (fun l ↦ hΘ (F.obj l)) (hs'.comp_left (nerveMap G))

end CategoryTheory.CopresheafDiagram

end
