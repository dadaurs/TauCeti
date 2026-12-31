/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.InitialVertex
public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexFreeMaps
import TauCeti.AlgebraicTopology.Quasicategory.Arrow.Equivalences
import TauCeti.AlgebraicTopology.Quasicategory.Comma.Edge
import TauCeti.AlgebraicTopology.Quasicategory.StrictDiagram.PointClass
import TauCeti.AlgebraicTopology.SimplicialSet.TwoPoints

/-!
# Pairs of objects of quasicategories with `κ`-small colimits

There is a quasicategory `𝒫` of triples `(X, x, y)`, where `X` is a small quasicategory with
`κ`-small colimits and `x` and `y` are objects of `X`. It is a left fibration over
`SSet.RexCardinal κ` with an initial object. The morphisms from `x` to `y` in `X` are, naturally in
`(X, x, y)`, the morphisms from a fixed object of `𝒫` to `(X, x, y)`: the free quasicategory with
`κ`-small colimits on an arrow, together with the two ends of the arrow. This object and the initial
object lie over `κ`-compact objects.

Hence a statement about maps `x ⟶ y` in a `κ`-filtered colimit of quasicategories with `κ`-small
colimits becomes a statement about `κ`-compact objects.

## Main definitions

* `SSet.StrictPairs`: a strictly compatible family of pairs of objects for a strict diagram of
  quasicategories.
* `SSet.StrictPairs.Classification`: a functor to `𝒫` with a description of the maps between the
  two objects as morphisms in `𝒫`.

## Main results

* `SSet.exists_rexPairs`: the existence of `𝒫` and of the classifications.

## References

* P. Scholze, *Geometry and Higher Category Theory*, Theorem 3.11.
* K. Aoki, *Higher presentable categories and limits*, Lemma 2.11.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed SimplicialCategory SimplicialNerve
  Simplicial Opposite EnrichedCategory HomotopicalAlgebra SSet.modelCategoryQuillen
  SimplicialCopresheaf

universe u w

namespace SSet

open CatInftyΔ QCat HomotopyCategory

variable {κ : Cardinal.{w}} {L : Type (max w u + 1)} [SmallCategory L]

/-- Two strictly compatible families of objects for a strict diagram of quasicategories with
`κ`-small colimits. -/
structure StrictPairs (T : L ⥤ RexSimplicial.{w, max w u} κ) where
  /-- The first objects. -/
  fst (l : L) : (T.obj l).toQCat.obj _⦋0⦌
  /-- The second objects. -/
  snd (l : L) : (T.obj l).toQCat.obj _⦋0⦌
  map_fst {l l' : L} (g : l ⟶ l') :
    (RexSimplicial.toQCatMap (T.map g)).hom.app _ (fst l) = fst l'
  map_snd {l l' : L} (g : l ⟶ l') :
    (RexSimplicial.toQCatMap (T.map g)).hom.app _ (snd l) = snd l'

namespace StrictPairs

variable {T : L ⥤ RexSimplicial.{w, max w u} κ}

/-- The image of an edge between the two objects under a transition functor. -/
def mapEdge (S : StrictPairs T) {l l' : L} (g : l ⟶ l') (e : Edge (S.fst l) (S.snd l)) :
    Edge (S.fst l') (S.snd l') :=
  (e.map (RexSimplicial.toQCatMap (T.map g)).hom).ofEq (S.map_fst g) (S.map_snd g)

@[simp]
lemma mapEdge_edge (S : StrictPairs T) {l l' : L} (g : l ⟶ l') (e : Edge (S.fst l) (S.snd l)) :
    (S.mapEdge g e).edge = (RexSimplicial.toQCatMap (T.map g)).hom.app _ e.edge :=
  (Edge.ofEq_edge _ (S.map_fst g) (S.map_snd g)).trans (Edge.map_edge _ _)

/-- A classification of a strictly compatible family of pairs by a functor to a quasicategory `Y`
over `RexCardinal κ`. The maps between the two objects correspond to the morphisms out of the
vertex `b` of `Y`. -/
structure Classification (S : StrictPairs T) {Y : SSet.{max w u + 1}} [Y.Quasicategory]
    (r : Y ⟶ RexCardinal.{w, max w u} κ) (b : Y _⦋0⦌) where
  /-- The classifying functor. -/
  functor : nerve L ⟶ Y
  functor_comp : functor ≫ r = nerveToSimplicialNerve T
  /-- The correspondence between edges and morphisms out of `b`. -/
  Rel (l : L) : Edge (S.fst l) (S.snd l) →
    (HomotopyCategory.mk b ⟶ HomotopyCategory.mk (functor.app _ (nerveEquiv.symm l))) → Prop
  exists_rel (l : L) (e : Edge (S.fst l) (S.snd l)) : ∃ α, Rel l e α
  exists_edge (l : L)
    (α : HomotopyCategory.mk b ⟶ HomotopyCategory.mk (functor.app _ (nerveEquiv.symm l))) :
    ∃ e, Rel l e α
  homMk_eq {l : L} {e e' : Edge (S.fst l) (S.snd l)} {α} (h : Rel l e α) (h' : Rel l e' α) :
    homMk e = homMk e'
  map {l l' : L} (g : l ⟶ l') {e : Edge (S.fst l) (S.snd l)} {α} (h : Rel l e α) :
    Rel l' (S.mapEdge g e) (α ≫ homMk ((nerve.edgeMk g).map functor))

end StrictPairs

/-- Edges that correspond to each other under a homotopy with degenerate components at the
endpoints are homotopic. -/
private lemma homMk_eq_of_homotopy {X Z : SSet.{u}} {f g : X ⟶ Z} (H : Homotopy f g)
    {v v' : X _⦋0⦌} (ε : Edge v v') {x y : Z _⦋0⦌} {k l : Edge x y}
    (hk : k.edge = f.app _ ε.edge) (hl : l.edge = g.app _ ε.edge)
    (h₀ : (H.component v).edge = Z.σ 0 x) (h₁ : (H.component v').edge = Z.σ 0 y) :
    homMk k = homMk l := by
  obtain rfl : f.app _ v = x := by
    rw [← k.src_eq, hk, ← Edge.map_edge]
    exact (ε.map f).src_eq.symm
  obtain rfl : g.app _ v' = y := by
    rw [← l.tgt_eq, hl, ← Edge.map_edge]
    exact (ε.map g).tgt_eq.symm
  have h := homMk_comp_homMk_eq_comp_of_edge_eq (e₁' := k) (f₁' := .id _) (e₂' := .id _) (f₂' := l)
    ((Edge.map_edge _ _).trans hk.symm) (h₁.trans (Edge.id_edge _).symm)
    (h₀.trans (Edge.id_edge _).symm) ((Edge.map_edge _ _).trans hl.symm)
    (H.homMk_component_naturality ε)
  rwa [homMk_id, homMk_id, Category.comp_id, Category.id_comp] at h

/-- The first end of the walking arrow. -/
private def zeroVertex : (uliftFunctor.{u}.obj Δ[1] : SSet.{max w u}) _⦋0⦌ :=
  ((stdSimplexUliftIso.{w, u}.app ⦋1⦌).inv).app _ (yonedaEquiv (stdSimplex.δ 1))

/-- The second end of the walking arrow. -/
private def oneVertex : (uliftFunctor.{u}.obj Δ[1] : SSet.{max w u}) _⦋0⦌ :=
  ((stdSimplexUliftIso.{w, u}.app ⦋1⦌).inv).app _ (yonedaEquiv (stdSimplex.δ 0))

/-- The walking arrow. -/
private def walkingEdge : Edge zeroVertex.{u, w} oneVertex.{u, w} :=
  Edge.map (Edge.mk (yonedaEquiv (𝟙 _)) (by
    rw [← stdSimplex.yonedaEquiv_δ_comp, Category.comp_id]) (by
    rw [← stdSimplex.yonedaEquiv_δ_comp, Category.comp_id]))
    (stdSimplexUliftIso.{w, u}.app ⦋1⦌).inv

/-- The map from the walking arrow given by an edge. -/
private def edgeMap {Z : SSet.{max w u}} (e : Z _⦋1⦌) : uliftFunctor.{u}.obj Δ[1] ⟶ Z :=
  (stdSimplexUliftIso.{w, u}.app ⦋1⦌).hom ≫ yonedaEquiv.symm e

/-- The map from two points given by two vertices. -/
private def pairMap {Z : SSet.{max w u}} (x y : Z _⦋0⦌) :
    uliftFunctor.{u}.obj twoPoints.{w} ⟶ Z :=
  twoPoints.uliftIso.hom ≫ twoPoints.desc x y

private lemma edgeMap_app_edge {Z : SSet.{max w u}} (e : Z _⦋1⦌) :
    (edgeMap.{u, w} e).app _ walkingEdge.edge = e := by
  have h₁ : (walkingEdge.{u, w}).edge = ((stdSimplexUliftIso.{w, u}.app ⦋1⦌).inv).app _
      (yonedaEquiv (𝟙 _)) := Edge.map_edge _ _
  refine (congrArg ((edgeMap.{u, w} e).app _) h₁).trans ?_
  have h₂ : (stdSimplexUliftIso.{w, u}.app ⦋1⦌).inv ≫ edgeMap.{u, w} e = yonedaEquiv.symm e :=
    Iso.inv_hom_id_assoc _ _
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app h₂ (op ⦋1⦌)) (yonedaEquiv (𝟙 _))).trans ?_
  refine (yonedaEquiv_comp (𝟙 _) _).symm.trans ?_
  rw [Category.id_comp, Equiv.apply_symm_apply]

private lemma edgeMap_app_zeroVertex {Z : SSet.{max w u}} {x y : Z _⦋0⦌} (e : Edge x y) :
    (edgeMap.{u, w} e.edge).app _ zeroVertex = x := by
  rw [← (walkingEdge.map (edgeMap.{u, w} e.edge)).src_eq, Edge.map_edge, edgeMap_app_edge, e.src_eq]

private lemma edgeMap_app_oneVertex {Z : SSet.{max w u}} {x y : Z _⦋0⦌} (e : Edge x y) :
    (edgeMap.{u, w} e.edge).app _ oneVertex = y := by
  rw [← (walkingEdge.map (edgeMap.{u, w} e.edge)).tgt_eq, Edge.map_edge, edgeMap_app_edge, e.tgt_eq]

/-- The two points. -/
private noncomputable def pairVertex (b : Bool) : (uliftFunctor.{u}.obj twoPoints.{w}) _⦋0⦌ :=
  twoPoints.uliftIso.inv.app _ (twoPoints.vertex b)

private lemma pairMap_app {Z : SSet.{max w u}} (x y : Z _⦋0⦌) (b : Bool) :
    (pairMap.{u, w} x y).app _ (pairVertex.{u, w} b) = cond b y x := by
  refine .trans ?_ (twoPoints.desc_app_vertex x y b)
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (Iso.inv_hom_id_assoc
    twoPoints.uliftIso.{u, w} (twoPoints.desc x y)) (op ⦋0⦌)) (twoPoints.vertex b)

private lemma pairMap_comp {Z W : SSet.{max w u}} (x y : Z _⦋0⦌) (f : Z ⟶ W) :
    pairMap.{u, w} x y ≫ f = pairMap (f.app _ x) (f.app _ y) := by
  refine (Category.assoc _ _ _).trans
    (congrArg (twoPoints.uliftIso.hom ≫ ·) (twoPoints.hom_ext fun b ↦ ?_))
  refine (congrArg (f.app _) (twoPoints.desc_app_vertex x y b)).trans ?_
  rw [twoPoints.desc_app_vertex]
  cases b <;> rfl

private lemma pairMap_injective {Z : SSet.{max w u}} {x y x' y' : Z _⦋0⦌}
    (h : pairMap.{u, w} x y = pairMap x' y') : x = x' ∧ y = y' := by
  have h' (b : Bool) := (twoPoints.desc_app_vertex x y b).symm.trans
    ((ConcreteCategory.congr_hom (NatTrans.congr_app
      ((cancel_epi twoPoints.uliftIso.hom).1 h) (op ⦋0⦌)) (twoPoints.vertex b)).trans
        (twoPoints.desc_app_vertex x' y' b))
  exact ⟨h' false, h' true⟩

private instance : Mono (pairMap.{u, w} zeroVertex.{u, w} oneVertex.{u, w}) := by
  have := twoPoints.mono_desc (x := zeroVertex.{u, w}) (y := oneVertex.{u, w}) fun h ↦ by
    have h' := congrArg (((stdSimplexUliftIso.{w, u}.app ⦋1⦌).hom).app (op ⦋0⦌)) h
    have hv (z : (Δ[1] : SSet.{max w u}) _⦋0⦌) :
        ((stdSimplexUliftIso.{w, u}.app ⦋1⦌).hom).app (op ⦋0⦌)
          (((stdSimplexUliftIso.{w, u}.app ⦋1⦌).inv).app (op ⦋0⦌) z) = z :=
      ConcreteCategory.congr_hom (NatTrans.congr_app
        (stdSimplexUliftIso.{w, u}.app ⦋1⦌).inv_hom_id (op ⦋0⦌)) z
    have h₂ := yonedaEquiv.injective ((hv _).symm.trans (h'.trans (hv _)))
    rw [stdSimplex.δ_one_eq_const, stdSimplex.δ_zero_eq_const] at h₂
    have h₃ := congrArg yonedaEquiv h₂
    rw [yonedaEquiv_const, yonedaEquiv_const] at h₃
    have h₄ := congrArg (fun z ↦ stdSimplex.obj₀Equiv z) h₃
    simp at h₄
  exact mono_comp _ _

section

variable {ι : Type w} {K : ι → SSet.{max w u}} (hK : IsCardinalShapeFamily κ K)

/-- The pairs of objects, as a copresheaf. -/
private noncomputable abbrev pairs : SimplicialCopresheaf (RexSimplicial.{w, max w u} κ) :=
  freeMaps hK (uliftFunctor.{u}.obj twoPoints.{w})

/-- The arrows, as a copresheaf. -/
private noncomputable abbrev arrows : SimplicialCopresheaf (RexSimplicial.{w, max w u} κ) :=
  freeMaps hK (uliftFunctor.{u}.obj Δ[1])

/-- The two ends of an arrow. -/
private noncomputable abbrev ends : SimplicialCopresheaf.Hom (arrows.{u} hK) (pairs.{u} hK) :=
  freeMapsRestrict hK (pairMap zeroVertex oneVertex)

variable {T : L ⥤ RexSimplicial.{w, max w u} κ}

private lemma exists_compatibleVertices (S : StrictPairs T) :
    ∃ m : CompatibleVertices T (pairs.{u} hK),
      ∀ l, freeMaps.value (m.vertex l) = pairMap (S.fst l) (S.snd l) := by
  choose q hq using fun l ↦ freeMaps.value_surjective (hK := hK)
    (pairMap.{u, w} (S.fst l) (S.snd l))
  refine ⟨⟨fun l ↦ (unitHomEquiv _).symm (q l), fun {l l'} g ↦ (unitHomEquiv _).injective ?_⟩,
    fun l ↦ (congrArg freeMaps.value ((unitHomEquiv _).apply_symm_apply (q l))).trans (hq l)⟩
  refine .trans ?_ ((unitHomEquiv _).apply_symm_apply (q l')).symm
  refine (congrArg (((pairs.{u} hK).toFunctor.map (T.map g)).app _)
    ((unitHomEquiv _).apply_symm_apply (q l))).trans (freeMaps.value_injective ?_)
  rw [freeMaps.value_map, hq, hq, pairMap_comp, S.map_fst, S.map_snd]

/-- The classification of a family of pairs by the coherent points of the copresheaf of pairs. -/
private theorem nonempty_classification [(points (arrows.{u} hK)).Quasicategory]
    [(points (pairs.{u} hK)).Quasicategory] [LeftFibration (ends.{u} hK).pointsMap]
    {e₀ : (points (arrows.{u} hK)) _⦋0⦌} (h₀ : (points (arrows.{u} hK)).IsInitialVertex e₀)
    (S : StrictPairs T) :
    Nonempty (S.Classification (pointsπ (pairs.{u} hK)) ((ends.{u} hK).pointsMap.app _ e₀)) := by
  obtain ⟨m, hm⟩ := exists_compatibleVertices hK S
  have hends {l : L} {p : ((arrows.{u} hK).obj (T.obj l)) _⦋0⦌}
      (h : ((ends.{u} hK).app (T.obj l)).app _ p = m.vertex l) :
      (freeMaps.value p).app _ zeroVertex.{u, w} = S.fst l ∧
        (freeMaps.value p).app _ oneVertex.{u, w} = S.snd l := by
    have h' := congrArg freeMaps.value h
    rw [freeMaps.value_restrict, hm, pairMap_comp] at h'
    exact pairMap_injective h'
  exact ⟨{
    functor := m.toPoints
    functor_comp := m.toPoints_π
    Rel l e α := ∃ p, Represents (ends.{u} hK) e₀ p α ∧
      e.edge = (freeMaps.value p).app _ (walkingEdge.{u, w}).edge
    exists_rel l e := by
      obtain ⟨p, hp⟩ := freeMaps.value_surjective (hK := hK) (edgeMap.{u, w} e.edge)
      have h : ((ends.{u} hK).app (T.obj l)).app _ p = m.vertex l := by
        refine freeMaps.value_injective ?_
        rw [freeMaps.value_restrict, hm, hp, pairMap_comp, edgeMap_app_zeroVertex,
          edgeMap_app_oneVertex]
      obtain ⟨α, hα⟩ := exists_represents_of_eq (ρ := ends.{u} hK) h₀
        ((pointsMap_app_pointsVertex (ends.{u} hK) _ p).trans ((congrArg _ h).trans
          (m.toPoints_app_vertex l).symm))
      exact ⟨α, p, hα, by rw [hp, edgeMap_app_edge]⟩
    exists_edge l α := by
      obtain ⟨p, hp, hα⟩ := exists_represents (ρ := ends.{u} hK) (m.toPoints_app_vertex l).symm α
      exact ⟨((walkingEdge.{u, w}).map (freeMaps.value p)).ofEq (hends hp).1 (hends hp).2, p, hα,
        (Edge.ofEq_edge _ _ _).trans (Edge.map_edge _ _)⟩
    homMk_eq := by
      rintro l e e' α ⟨p, hp, he⟩ ⟨p', hp', he'⟩
      obtain ⟨d, hd⟩ := hp.exists_edge (m.toPoints_app_vertex l).symm hp'
      obtain ⟨H, hH⟩ := freeMaps.exists_homotopy d
      have hv := freeMaps.component_edge_of_restrict_eq hH hd
      have hq (v) : (freeMaps.value (m.vertex l)).app (op ⦋0⦌) v =
          (pairMap.{u, w} (S.fst l) (S.snd l)).app _ v := by rw [hm]
      have h₁ := pairMap_app.{u, w} (Z := uliftFunctor.{u}.obj Δ[1])
        zeroVertex.{u, w} oneVertex.{u, w}
      have h₂ := pairMap_app.{u, w} (S.fst l) (S.snd l)
      refine homMk_eq_of_homotopy H walkingEdge.{u, w} he he' ?_ ?_
      · have h := hv (pairVertex.{u, w} false)
        rw [hq, h₂] at h
        rwa [h₁] at h
      · have h := hv (pairVertex.{u, w} true)
        rw [hq, h₂] at h
        rwa [h₁] at h
    map := by
      rintro l l' g e α ⟨p, hp, he⟩
      refine ⟨_, hp.comp m g, ?_⟩
      rw [StrictPairs.mapEdge_edge, freeMaps.value_map, he]
      rfl }⟩

end

/-- **Pairs of objects.** There are a quasicategory `𝒫` with a left fibration to `RexCardinal κ`, an
initial object of `𝒫` and an object `b` of `𝒫`, both over `κ`-compact objects, such that each
strictly compatible family of pairs of objects `x` and `y` in a strict diagram of quasicategories
with `κ`-small colimits is classified by a functor to `𝒫`, for which the homotopy classes of maps
`x ⟶ y` are, naturally, the morphisms out of `b`. -/
theorem exists_rexPairs [Fact κ.IsRegular] (hκ : Cardinal.aleph0 < κ) :
    ∃ (Y : SSet.{max w u + 1}) (_ : Y.Quasicategory) (r : Y ⟶ RexCardinal.{w, max w u} κ)
      (_ : LeftFibration r) (y₀ b : Y _⦋0⦌),
      Y.IsInitialVertex y₀ ∧ IsCardinalCompact (r.app _ y₀) κ ∧ IsCardinalCompact (r.app _ b) κ ∧
        ∀ {L : Type (max w u + 1)} [SmallCategory L] {T : L ⥤ RexSimplicial.{w, max w u} κ}
          (S : StrictPairs T), Nonempty (S.Classification r b) := by
  obtain ⟨ι, K, hK⟩ := exists_isCardinalShapeFamily.{w, u} κ
  have key (A : SSet.{w}) [A.Finite] :
      LeftFibration (pointsπ (freeMaps hK (uliftFunctor.{u}.obj A)))
      ∧ ∃ e : (points (freeMaps hK (uliftFunctor.{u}.obj A))) _⦋0⦌,
        (points (freeMaps hK (uliftFunctor.{u}.obj A))).IsInitialVertex e ∧
          IsCardinalCompact ((pointsπ (freeMaps hK (uliftFunctor.{u}.obj A))).app _ e) κ := by
    obtain ⟨B, hB, k, hk, hc⟩ := exists_isColimitPresentation_isCardinalCompact.{w, u} hκ hK A
    have := hk.leftFibration_elementsπ_relationMaps hK hB
    obtain ⟨e, he, he'⟩ := hk.exists_isInitialVertex_elements_relationMaps hK hB
    refine ⟨leftFibration_pointsπ, _, he.map_iso (elementsPointsIso _), ?_⟩
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app
      (elementsPointsIso_hom_π (M := freeMaps hK (uliftFunctor.{u}.obj A))) (op ⦋0⦌)) e
    exact (congrArg (fun z ↦ IsCardinalCompact z κ) (h.trans he')).mpr hc
  obtain ⟨h₁, y₀, hy₀, hc₀⟩ := key twoPoints.{w}
  obtain ⟨h₂, e₀, he₀, hc₁⟩ := key Δ[1]
  have : (points (arrows.{u} hK)).Quasicategory :=
    quasicategory_of_innerFibration (pointsπ (arrows.{u} hK))
  have : (points (pairs.{u} hK)).Quasicategory :=
    quasicategory_of_innerFibration (pointsπ (pairs.{u} hK))
  have : LeftFibration (ends.{u} hK).pointsMap := Hom.leftFibration_pointsMap _ fun X ↦
    fibration_relationMapsRestrict_app hK _ _ X
  refine ⟨_, inferInstance, pointsπ (pairs.{u} hK), h₁, y₀, (ends.{u} hK).pointsMap.app _ e₀, hy₀,
    hc₀, ?_, fun S ↦ nonempty_classification hK he₀ S⟩
  exact hc₁

end SSet
