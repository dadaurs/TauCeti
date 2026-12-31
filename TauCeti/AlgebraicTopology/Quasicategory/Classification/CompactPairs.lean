/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Classification.CompactDiagram
public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexPairs
public import TauCeti.AlgebraicTopology.Quasicategory.StrictModel.HoFunctor
public import TauCeti.CategoryTheory.HomCorrespondence

/-!
# Strict pairs of compact objects in a presentable family

## Main definitions

* `SSet.PresentableFamily.compactPairs`: compatible pairs of `κ`-compact objects of the members of a
  presentable family define a strict diagram of pairs in small quasicategories with `κ`-small
  colimits.
* `SSet.PresentableFamily.homCorrespondence`: the maps between the two objects correspond to the
  morphisms out of a vertex of the classifying quasicategory of pairs.
-/

public section

universe w

open CategoryTheory Opposite Simplicial TauCeti SSet.InfinityOperad

open scoped Prod

namespace SSet.PresentableFamily

open QCat HomotopyCategory

variable {κ : Cardinal.{w}} {K : SSet.{w + 1}} {S : PresentableFamily κ K}
  (hS : S.PreservesCompactObjects) {L : Type (w + 2)} [SmallCategory L] (j : L ⥤ SimplexIndex K)

/-- The transition functors of the diagram of compact objects are restrictions of the transition
functors of the family. -/
lemma compactDiagram_map_val {t t' : SimplexIndex K} (f : t ⟶ t') {n : SimplexCategoryᵒᵖ}
    (s : (compactPart (S.member t) κ).obj.obj n) :
    ((RexSimplicial.toQCatMap.{w, w + 1} (κ := κ) (X := (compactDiagram hS).obj t)
      (Y := (compactDiagram hS).obj t') ((compactDiagram hS).map f)).hom.app n s).val =
      (S.transition f).hom.app n s.val := by
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg (·.hom)
    (compactPartMap_ι (S.transition f) (hS.preservesCompactObjects_transition f))) n) s

/-- A compatible family of `κ`-compact objects of the members of a presentable family. -/
structure CompactPoint (S : PresentableFamily κ K) (j : L ⥤ SimplexIndex K) where
  /-- The objects. -/
  point (l : L) : (S.member (j.obj l)).obj _⦋0⦌
  map_point {l l' : L} (g : l ⟶ l') : (S.transition (j.map g)).hom.app _ (point l) = point l'
  isCardinalCompact (l : L) : IsCardinalCompact (point l) κ

variable {j}

/-- The object of the compact part. -/
def CompactPoint.compactPoint (x : S.CompactPoint j) (l : L) :
    (compactPart (S.member (j.obj l)) κ).obj _⦋0⦌ :=
  ⟨x.point l, (mem_compactObjects_obj_zero_iff _).2 (x.isCardinalCompact l)⟩

/-- Two compatible families of `κ`-compact objects define strict pairs. -/
noncomputable def compactPairs (x y : S.CompactPoint j) :
    StrictPairs.{w + 1} (j ⋙ compactDiagram hS) where
  fst := x.compactPoint
  snd := y.compactPoint
  map_fst g := Subtype.ext ((compactDiagram_map_val hS (j.map g) _).trans (x.map_point g))
  map_snd g := Subtype.ext ((compactDiagram_map_val hS (j.map g) _).trans (y.map_point g))

/-- The edge of the member given by an edge between compact objects. -/
noncomputable def CompactPoint.memberEdge {x y : S.CompactPoint j} {l : L}
    (e : Edge ((compactPairs hS x y).fst l) ((compactPairs hS x y).snd l)) :
    Edge (x.point l) (y.point l) :=
  .mk e.edge.val (congrArg Subtype.val e.src_eq) (congrArg Subtype.val e.tgt_eq)

/-- **Natural correspondences from strict pairs.** Let `x` and `y` be compatible families of
`κ`-compact objects of the members of a presentable family, classified by a functor to the
quasicategory `Y` of small quasicategories with two objects. Let `E` be a functor such that the
morphisms `c ⟶ E l` are the homotopy classes of maps `x l ⟶ y l`, naturally in `l`. Then the
morphisms `c ⟶ E l` correspond naturally to morphisms out of the vertex `b` of `Y`. -/
noncomputable def homCorrespondence (x y : S.CompactPoint j) {Y : SSet.{w + 2}} [Y.Quasicategory]
    {r : Y ⟶ RexCardinal.{w, w + 1} κ} {b : Y _⦋0⦌}
    (C : (compactPairs hS x y).Classification r b) {D : Type*} [Category* D] {E : L ⥤ D} {c : D}
    (θ : ∀ l, (c ⟶ E.obj l) → (HomotopyCategory.mk (x.point l) ⟶ HomotopyCategory.mk (y.point l)))
    (hθ : ∀ l, Function.Bijective (θ l))
    (hθ' : ∀ {l l' : L} (g : l ⟶ l') (φ : c ⟶ E.obj l) (e : Edge (x.point l) (y.point l)),
      θ l φ = homMk e → θ l' (φ ≫ E.map g) =
        homMk ((e.map (S.transition (j.map g)).hom).ofEq (x.map_point g) (y.map_point g))) :
    HomCorrespondence E (nerveHoFunctor C.functor) c (HomotopyCategory.mk b) where
  Rel l φ α := ∃ e, C.Rel l e α ∧ θ l φ = homMk (CompactPoint.memberEdge hS e)
  exists_right {l} φ := by
    obtain ⟨e, he⟩ := homMk_surjective (θ l φ)
    let e' : Edge ((compactPairs hS x y).fst l) ((compactPairs hS x y).snd l) :=
      .mk ⟨e.edge, by
        rw [compactObjects_eq]
        exact (Edge.mem_fullEnhancedSubcategory_obj_iff (IsCardinalCompact · κ) e).2
          ⟨x.isCardinalCompact l, y.isCardinalCompact l⟩⟩
        (Subtype.ext e.src_eq) (Subtype.ext e.tgt_eq)
    obtain ⟨α, hα⟩ := C.exists_rel l e'
    exact ⟨α, e', hα, he.symm⟩
  exists_left {l} α := by
    obtain ⟨e, he⟩ := C.exists_edge l α
    obtain ⟨φ, hφ⟩ := (hθ l).2 (homMk (CompactPoint.memberEdge hS e))
    exact ⟨φ, e, he, hφ⟩
  left_eq := by
    rintro l φ φ' α ⟨e, he, h⟩ ⟨e', he', h'⟩
    refine (hθ l).1 (h.trans (Eq.trans ?_ h'.symm))
    exact congrArg (mapHomotopyCategory ((S.member (j.obj l)).obj.compactObjects κ).ι).map
      (C.homMk_eq he he')
  map := by
    rintro l l' g φ α ⟨e, he, h⟩
    refine ⟨_, C.map g he, (hθ' g φ _ h).trans (congrArg homMk (Edge.ext ?_))⟩
    refine (Edge.ofEq_edge _ (x.map_point g) (y.map_point g)).trans ((Edge.map_edge _ _).trans ?_)
    refine (compactDiagram_map_val hS (j.map g) e.edge).symm.trans ?_
    exact congrArg Subtype.val (StrictPairs.mapEdge_edge (compactPairs hS x y) g e).symm

end SSet.PresentableFamily

end
