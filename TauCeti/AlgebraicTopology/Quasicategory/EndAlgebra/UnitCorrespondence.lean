/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Classification.CompactPairs
public import TauCeti.AlgebraicTopology.Quasicategory.Classification.SimplexULift
public import TauCeti.AlgebraicTopology.Quasicategory.EndAlgebra.Descent
public import TauCeti.AlgebraicTopology.Quasicategory.EndAlgebra.UnderlyingObject
import TauCeti.AlgebraicTopology.Quasicategory.Classification.SimplexCorrespondence
import TauCeti.AlgebraicTopology.Quasicategory.Comma.Edge
import TauCeti.AlgebraicTopology.Quasicategory.LeftFibration.UndercategoryModel
import TauCeti.AlgebraicTopology.Quasicategory.StrictModel.HoFunctorEquivalence

/-!
# Maps to the endomorphism object of the unit as morphisms in a quasicategory of pairs

Let `S` be a strict family of `κ`-presentable symmetric monoidal quasicategories over `K`, let `c`
be a vertex of `K` and let `a` be a `κ`-compact object of the member `C` at `c`. For `D` in the
undercategory of `c`, with structure functor `f : C ⟶ D`, the objects `f a` and `1` of `D` are
`κ`-compact, and the maps `f a ⟶ 1` are the maps from `a` to the object underlying `End_D(1)`. If a
quasicategory `Y` classifies pairs of objects in small quasicategories with `κ`-small colimits, such
that the maps between the two objects are the morphisms out of a vertex `b`, we get a natural
correspondence between the maps `a ⟶ End_D(1)` and morphisms out of `b`.

## Main definitions and results

* `SSet.PresentableFamily.sourcePoint`, `SSet.PresentableFamily.unitPoint`: the compatible families
  of the objects `f a` and `1`.
* `SSet.IsEndFunctor.exists_homCorrespondence`: the correspondence.

## References

* P. Scholze, *Geometry and Higher Category Theory*, Theorem 3.11.
-/

public section

universe w

open CategoryTheory Opposite Simplicial TauCeti SSet.InfinityOperad Functor.weightedNerve

open scoped Prod

namespace SSet

open QCat HomotopyCategory

variable {κ : Cardinal.{w}} {K : SSet.{w + 1}} {S : PresentableFamily κ K} (c : K _⦋0⦌)

namespace PresentableFamily

/-- The simplices of the universe lift of the coslice, as cones. -/
abbrev coneIndex (c : K _⦋0⦌) :
    SimplexIndex (uliftFunctor.{w + 2}.obj (cosliceModel K c : SSet.{w + 1})) ⥤ SimplexIndex K :=
  SimplexIndex.fromULift _ ⋙ SimplexIndex.cone c

variable (hS : S.PreservesCompactObjects)

private lemma transition_coneVertex_comp
    {l l' : SimplexIndex (uliftFunctor.{w + 2}.obj (cosliceModel K c : SSet.{w + 1}))}
    (g : l ⟶ l') :
    S.transition ((SimplexIndex.coneVertex c).app ((SimplexIndex.fromULift _).obj l)) ≫
        S.transition ((coneIndex c).map g) =
      S.transition ((SimplexIndex.coneVertex c).app ((SimplexIndex.fromULift _).obj l')) := by
  refine ObjectProperty.hom_ext _ ((S.functor.map_comp _ _).symm.trans
    (congrArg S.functor.map (Prod.ext (Category.id_comp _) ?_)))
  exact ((SimplexIndex.coneVertex c).naturality ((SimplexIndex.fromULift _).map g)).symm.trans
    (Category.id_comp _)

include hS in
/-- The compatible family of the images of a `κ`-compact object. -/
@[expose]
def sourcePoint (a : (S.member (SimplexIndex.vertex c)).obj _⦋0⦌) (ha : IsCardinalCompact a κ) :
    S.CompactPoint (coneIndex c) where
  point l := (S.transition ((SimplexIndex.coneVertex c).app
    ((SimplexIndex.fromULift _).obj l))).hom.app _ a
  map_point {l l'} g := by
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg (·.hom)
      (transition_coneVertex_comp c g)) (op ⦋0⦌)) a
  isCardinalCompact l := hS.preservesCompactObjects_transition _ a ha

include hS in
/-- The compatible family of the units. -/
@[expose]
def unitPoint (u : (S.functor.obj (.mk 0, SimplexIndex.vertex c)) _⦋0⦌) :
    S.CompactPoint (coneIndex c) where
  point l := coneUnit S.functor (SimplexIndex.coneVertex c) u
    (.mk 1, (SimplexIndex.fromULift _).obj l)
  map_point {l l'} g := coneUnit_map S.functor (SimplexIndex.coneVertex c) u
    (𝟙 (FinPointed.mk 1) ×ₘ (SimplexIndex.fromULift _).map g)
  isCardinalCompact l := by
    have h := hS (l := (.mk 0, SimplexIndex.vertex c)) (l' := (.mk 1, (coneIndex c).obj l))
      (FinPointed.fromZero _ ×ₘ (SimplexIndex.coneVertex c).app _) u (fun i ↦ i.elim0) (0 : Fin 1)
    exact (congrArg (fun g ↦ IsCardinalCompact ((S.functor.map (FinPointed.fromZero _ ×ₘ
      (SimplexIndex.coneVertex c).app _) ≫ g).app (op ⦋0⦌) u) κ)
        (S.monoidFamily_proj_mk_one _ 0)).mp h

end PresentableFamily

/-- Commutative triangles are preserved by functors, up to changes of the endpoints. -/
private lemma homMk_comp_map {X Y : SSet.{w}} [X.Quasicategory] [Y.Quasicategory] (F : X ⟶ Y)
    {x y z : X _⦋0⦌} {e : Edge x y} {f : Edge y z} {g : Edge x z} (h : homMk e ≫ homMk f = homMk g)
    {x' y' z' : Y _⦋0⦌} {e' : Edge x' y'} {f' : Edge y' z'} {g' : Edge x' z'}
    (he : e'.edge = F.app _ e.edge) (hf : f'.edge = F.app _ f.edge)
    (hg : g'.edge = F.app _ g.edge) : homMk e' ≫ homMk f' = homMk g' := by
  obtain ⟨s⟩ := (homMk_comp_homMk_eq_iff _ _ _).1 h
  let s' := s.map F
  exact homMk_comp_homMk (.mk s'.simplex (s'.d₂.trans ((Edge.map_edge _ _).trans he.symm))
    (s'.d₀.trans ((Edge.map_edge _ _).trans hf.symm))
    (s'.d₁.trans ((Edge.map_edge _ _).trans hg.symm)))

open PresentableFamily in
/-- **Maps to the endomorphism object as morphisms in a quasicategory of pairs.** -/
theorem IsEndFunctor.exists_homCorrespondence [K.Quasicategory] (hS : S.PreservesCompactObjects)
    {u : (S.functor.obj (.mk 0, SimplexIndex.vertex c)) _⦋0⦌}
    {R : (cosliceModel K c : SSet.{w + 1}) ⟶
      commAlgebras (π (monoidFamily.member S.functor (SimplexIndex.vertex c)))}
    (hR : IsEndFunctor S.functor c u R)
    (a : (S.member (SimplexIndex.vertex c)).obj _⦋0⦌) (ha : IsCardinalCompact a κ)
    {Y : SSet.{w + 2}} [Y.Quasicategory] {r : Y ⟶ RexCardinal.{w, w + 1} κ} {b : Y _⦋0⦌}
    (C : (compactPairs hS (sourcePoint c hS a ha) (unitPoint c hS u)).Classification r b)
    {Ψ : uliftFunctor.{w + 2}.obj (cosliceModel K c : SSet.{w + 1}) ⟶ Y}
    (hΨ : EquivalentFunctors (SimplexIndex.lastVertex _ ≫ Ψ) C.functor) :
    Nonempty (HomCorrespondence
      (uliftDown (cosliceModel K c : SSet.{w + 1}) ⋙
        mapHomotopyCategory (commAlgebras.underlying R))
      (mapHomotopyCategory Ψ) (HomotopyCategory.mk a) (HomotopyCategory.mk b)) := by
  obtain ⟨R', hR', hRR'⟩ := hR
  obtain ⟨ε, hε, hε'⟩ := hR'.exists_counit
    (hx := coneUnit_map S.functor (SimplexIndex.coneVertex c) u)
  let P := SimplexIndex.fromULift (cosliceModel K c : SSet.{w + 1})
  let H := homCorrespondence hS _ _ C (E := P ⋙ nerveHoFunctor (commAlgebras.underlying R'))
    (c := HomotopyCategory.mk a) (fun l φ ↦ (mapHomotopyCategory (strictFamilyMap
      (coneMap S.functor (SimplexIndex.coneVertex c)) (P.obj l))).map φ ≫ homMk (ε (P.obj l)))
    (fun l ↦ hε (P.obj l) a) (by
      intro l l' g φ e he
      obtain ⟨p, rfl⟩ := homMk_surjective φ
      have hf : strictFamilyMap (coneMap S.functor (SimplexIndex.coneVertex c)) (P.obj l) ≫
          (coneFamily S.functor (SimplexIndex.cone c)).map (𝟙 (FinPointed.mk 1) ×ₘ P.map g) =
            strictFamilyMap (coneMap S.functor (SimplexIndex.coneVertex c)) (P.obj l') :=
        congrArg (fun k : S.member (SimplexIndex.vertex c) ⟶ S.member ((coneIndex c).obj l') ↦
          k.hom) (transition_coneVertex_comp c g)
      have hf' {n : SimplexCategoryᵒᵖ} (z) := ConcreteCategory.congr_hom (NatTrans.congr_app hf n) z
      let ε' := ((ε (P.obj l)).map ((coneFamily S.functor (SimplexIndex.cone c)).map
        (𝟙 (FinPointed.mk 1) ×ₘ P.map g))).ofEq (hf' _) (coneUnit_map _ _ _ _)
      have h₁ : ε'.edge = _ := (Edge.ofEq_edge _ (hf' _) (coneUnit_map _ _ _ _)).trans
        (Edge.map_edge _ _)
      refine (congrArg (· ≫ _) (Functor.map_comp _ _ _)).trans ((Category.assoc _ _ _).trans ?_)
      refine (congrArg (_ ≫ ·) (hε' (P.map g) ε' h₁)).trans ?_
      refine homMk_comp_map ((coneFamily S.functor (SimplexIndex.cone c)).map
        (𝟙 (FinPointed.mk 1) ×ₘ P.map g)) he ?_ h₁ ?_
      · exact (Edge.map_edge _ _).trans (hf' _).symm
      · exact (Edge.ofEq_edge _ _ _).trans (Edge.map_edge _ _))
  have h₁ : EquivalentFunctors
      (SimplexIndex.lastVertex (cosliceModel K c : SSet.{w + 1}) ≫ commAlgebras.underlying R)
      (commAlgebras.underlying R') := by
    rw [commAlgebras.underlying_def, commAlgebras.underlying_def]
    exact (EquivalentFunctors.of_eq (Category.assoc _ _ _).symm).trans (hRR'.comp_right _)
  obtain ⟨e₁⟩ := h₁.nonempty_iso_nerveHoFunctor
  obtain ⟨e₂⟩ := hΨ.nonempty_iso_nerveHoFunctor
  let e₁' := P.isoWhiskerLeft e₁.symm ≪≫ (Functor.associator P (nerveHoFunctor
    (SimplexIndex.lastVertex _)) (mapHomotopyCategory (commAlgebras.underlying R))).symm ≪≫
    Functor.isoWhiskerRight (SimplexIndex.lastVertexULiftIso _).symm
      (mapHomotopyCategory (commAlgebras.underlying R))
  exact ⟨SimplexIndex.descendCorrespondence (H.ofIso e₁' e₂.symm)⟩

end SSet

end
