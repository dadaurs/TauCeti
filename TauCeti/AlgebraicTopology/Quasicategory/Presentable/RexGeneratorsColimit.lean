/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Limit.ColimitCells
public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexGenerators
public import TauCeti.AlgebraicTopology.SimplicialSet.ShapeMarked.CardinalPresentable
import TauCeti.AlgebraicTopology.Quasicategory.FilteredColimitEquivalence
import TauCeti.AlgebraicTopology.Quasicategory.Limit.RelativeColimit
import TauCeti.AlgebraicTopology.SimplicialSet.SmallSimplices

/-!
# Maps out of small presentations commute with filtered colimits

Let `κ` be an uncountable regular cardinal. The simplicial sets with marked cocones for which every
diagram has a marked cocone, and the marked cocones are colimit cocones, give a strict model of the
quasicategories with `κ`-small colimits: a morphism between them preserves `κ`-small colimits
(`SSet.saturatedToRex`). For a `κ`-filtered diagram of such objects, a cocone or an edge that
becomes a colimit cocone or an equivalence in the colimit does so at a stage of the diagram.
So the maps out of a `κ`-small simplicial set with marked cocones commute with the colimit. In view
of `SSet.IsColimitPresentation.exists_isInitialVertex_elements_relationMaps`, this is the strict
form of the statement that the objects with a `κ`-small presentation are `κ`-compact.

## Main definitions

* `SSet.saturated`: the property of simplicial sets with marked cocones.
* `SSet.saturatedToRex`: the functor to the simplicial category of quasicategories with `κ`-small
  colimits.

## Main results

* `SSet.nonempty_isColimit_relationMaps`: the copresheaf `SSet.relationMaps` of a `κ`-small object
  commutes with `κ`-filtered colimits.

## References

* J. Lurie, *Higher Topos Theory*, §5.4.7.
-/

public section

open CategoryTheory Limits MonoidalClosed MonoidalCategory Simplicial Opposite

universe w u

namespace SSet

/-- The class of the marked maps of a simplicial set with marked maps. -/
abbrev ShapeMarked.relations {ι : Type*} {T : ι → SSet.{u}} (A : ShapeMarked T) (i : ι)
    (φ : T i ⟶ A.right) : Prop := ∃ m : A.Label i, A.marked m = φ

variable {κ : Cardinal.{w}} {ι : Type w} {K : ι → SSet.{max w u}}
  {T : ι → SSet.{w}} (e : ∀ i, join (K i) Δ[0] ≅ uliftFunctor.{u}.obj (T i))

/-- The simplicial sets with marked cocones for which every diagram has a marked cocone, and the
marked cocones are colimit cocones. The shapes `T i` are models of the shapes `K i ⋆ Δ[0]` in a
smaller universe. -/
@[expose]
def saturated : ObjectProperty (ShapeMarked T) :=
  fun M ↦ IsSaturated K ((ShapeMarked.uliftFunctor.{w, u} e).obj M)

section ToRex

variable (hκ : Cardinal.aleph0 < κ) (hK : IsCardinalShapeFamily κ K)

/-- The quasicategory given by a saturated simplicial set with marked cocones. -/
@[expose]
def saturatedQCat (M : (saturated e).FullSubcategory) : QCat.{max w u} :=
  ⟨uliftFunctor.{u}.obj M.obj.right, M.property.quasicategory⟩

variable {e} in
include hκ hK in
lemma isRexObject_saturatedQCat (M : (saturated e).FullSubcategory) :
    IsRexObject.{w, max w u} κ (saturatedQCat e M) :=
  have : Quasicategory (uliftFunctor.{u}.obj M.obj.right) := M.property.quasicategory
  have : (uliftFunctor.{u}.obj M.obj.right).HasCardinalSmallColimits κ :=
    (hK.hasColimitsOfShapes_iff _).1 M.property.hasColimitsOfShapes
  isRexObject_uliftFunctor hκ M.obj.right

/-- The functor given by a morphism of saturated simplicial sets with marked cocones. -/
@[expose]
def saturatedQCatMap {M N : (saturated e).FullSubcategory} (f : M ⟶ N) :
    saturatedQCat e M ⟶ saturatedQCat e N :=
  ObjectProperty.homMk (uliftFunctor.{u}.map f.hom.right)

variable {e} in
include hK in
lemma preservesCardinalSmallColimits_saturatedQCatMap {M N : (saturated e).FullSubcategory}
    (f : M ⟶ N) : PreservesCardinalSmallColimits (saturatedQCatMap e f).hom κ :=
  have : Quasicategory (uliftFunctor.{u}.obj M.obj.right) := M.property.quasicategory
  have : (saturatedQCat e M).obj.HasCardinalSmallColimits κ :=
    (hK.hasColimitsOfShapes_iff _).1 M.property.hasColimitsOfShapes
  (hK.preservesColimitsOfShapes_iff _).1 (M.property.preservesColimitsOfShapes_right N.property
    ((ShapeMarked.uliftFunctor.{w, u} e).map f.hom))

/-- The functor from saturated simplicial sets with marked cocones to the simplicial category of
quasicategories with `κ`-small colimits. -/
@[expose]
noncomputable def saturatedToRex :
    (saturated e).FullSubcategory ⥤ RexSimplicial.{w, max w u} κ where
  obj M := rexMk _ (isRexObject_saturatedQCat hκ hK M)
  map f := rexHom _ _ (saturatedQCatMap e f) (preservesCardinalSmallColimits_saturatedQCatMap hK f)
  map_id _ := rfl
  map_comp _ _ := rfl

end ToRex

variable [Fact κ.IsRegular] {D : Type w} [SmallCategory D]

section Descent

variable [IsFiltered D] {G : D ⥤ ShapeMarked T} {c : Cocone G}
  (hc : IsColimit ((Comma.snd _ _).mapCocone c))
  (hG : ∀ d, IsSaturated K ((ShapeMarked.uliftFunctor.{w, u} e).obj (G.obj d)))
  (hG' : IsSaturated K ((ShapeMarked.uliftFunctor.{w, u} e).obj c.pt))

include hc hG hG'

/-- A cocone in a filtered diagram of saturated simplicial sets with marked cocones that becomes a
colimit cocone in the colimit is a colimit cocone at a later stage. -/
private lemma exists_isColimitCocone_of_isColimit {d : D} {i : ι}
    (φ : join (K i) Δ[0] ⟶ uliftFunctor.{u}.obj (G.obj d).right)
    (hφ : IsColimitCocone (φ ≫ uliftFunctor.{u}.map (c.ι.app d).right)) :
    ∃ (d' : D) (f : d ⟶ d'), ∀ ⦃d'' : D⦄ (g : d' ⟶ d''),
      IsColimitCocone (φ ≫ uliftFunctor.{u}.map (G.map (f ≫ g)).right) := by
  let U := ShapeMarked.uliftFunctor.{w, u} e
  have := (hG d).quasicategory
  obtain ⟨m, hm⟩ := (hG d).exists_marked (join.inl _ _ ≫ φ)
  obtain ⟨s, hs⟩ := ((hG d).isColimitCocone m).exists_isColimitCocone_comp_iff hm
  have h {M : ShapeMarked T} (hM : IsSaturated K (U.obj M)) (f : G.obj d ⟶ M) :
      IsColimitCocone (φ ≫ uliftFunctor.{u}.map f.right) ↔
        (Edge.mk' ((uliftFunctor.{u}.map f.right).app _ s)).IsEquivalence :=
    have : Quasicategory (uliftFunctor.{u}.obj M.right) := hM.quasicategory
    hs _ ((hG d).preservesColimitsOfShapes_right hM (U.map f) i _ ((hG d).isColimitCocone m))
  let F : D ⥤ SSet.{max w u} := (G ⋙ Comma.snd _ _) ⋙ uliftFunctor.{u}
  obtain ⟨d', f, hf⟩ := Edge.exists_isEquivalence_of_isColimit (F := F)
    (isColimitOfPreserves uliftFunctor.{u} hc) s ((h hG' _).1 hφ)
  refine ⟨d', f, fun d'' g ↦ (h (hG d'') _).2 ?_⟩
  refine (Edge.isEquivalence_iff_of_edge_eq ?_).1 (hf.mk'_app (F.map g))
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app (F.map_comp f g) _) s).symm

omit hG hG' in
/-- An edge in a filtered diagram that becomes an equivalence in the colimit is an equivalence at
all later stages. -/
private lemma exists_isEquivalence_of_isColimit' {d : D}
    (s : (uliftFunctor.{u}.obj (G.obj d).right) _⦋1⦌)
    (hs : (Edge.mk' ((uliftFunctor.{u}.map (c.ι.app d).right).app _ s)).IsEquivalence) :
    ∃ (d' : D) (f : d ⟶ d'), ∀ ⦃d'' : D⦄ (g : d' ⟶ d''),
      (Edge.mk' ((uliftFunctor.{u}.map (G.map (f ≫ g)).right).app _ s)).IsEquivalence := by
  let F : D ⥤ SSet.{max w u} := (G ⋙ Comma.snd _ _) ⋙ uliftFunctor.{u}
  obtain ⟨d', f, hf⟩ := Edge.exists_isEquivalence_of_isColimit (F := F)
    (isColimitOfPreserves uliftFunctor.{u} hc) s hs
  refine ⟨d', f, fun d'' g ↦ ?_⟩
  refine (Edge.isEquivalence_iff_of_edge_eq ?_).1 (hf.mk'_app (F.map g))
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app (F.map_comp f g) _) s).symm

end Descent

section Colimit

variable [CategoryTheory.IsCardinalFiltered D κ] {G : D ⥤ ShapeMarked T} {c : Cocone G}

/-- Maps from a small simplicial set to a filtered colimit come from a stage of the colimit. -/
private lemma exists_comp_eq_of_isColimit (hκ : Cardinal.aleph0 < κ)
    (hc : IsColimit ((Comma.snd _ _).mapCocone c)) {B : SSet.{max w u}}
    [Small.{w} (Σ n : ℕ, B _⦋n⦌)] (hB : HasCardinalLT B.N κ)
    (f : B ⟶ uliftFunctor.{u}.obj c.pt.right) :
    ∃ (d : D) (g : B ⟶ uliftFunctor.{u}.obj (G.obj d).right),
      g ≫ uliftFunctor.{u}.map (c.ι.app d).right = f := by
  obtain ⟨B₀, ⟨b⟩⟩ := exists_iso_uliftFunctor_obj.{w, u} B
  have : IsCardinalPresentable B₀ κ := (isCardinalPresentable_iff hκ B₀).2
    ((hasCardinalLT_N_uliftFunctor_iff.{w, w, u} hκ _).1
      ((hasCardinalLT_N_iff_of_iso b).2 hB))
  obtain ⟨d, g, hg⟩ := IsCardinalPresentable.exists_hom_of_isColimit κ hc
    (uliftFunctor.{u}.preimage (b.hom ≫ f))
  refine ⟨d, b.inv ≫ uliftFunctor.{u}.map g, ?_⟩
  have h := congrArg uliftFunctor.{u}.map hg
  rw [Functor.map_comp, Functor.map_preimage] at h
  exact (Category.assoc _ _ _).trans ((congrArg (b.inv ≫ ·) h).trans (b.inv_hom_id_assoc f))

private lemma exists_comp_map_eq_of_isColimit (hκ : Cardinal.aleph0 < κ)
    (hc : IsColimit ((Comma.snd _ _).mapCocone c)) {B : SSet.{max w u}}
    [Small.{w} (Σ n : ℕ, B _⦋n⦌)] (hB : HasCardinalLT B.N κ) {d : D}
    (f g : B ⟶ uliftFunctor.{u}.obj (G.obj d).right)
    (h : f ≫ uliftFunctor.{u}.map (c.ι.app d).right = g ≫ uliftFunctor.{u}.map (c.ι.app d).right) :
    ∃ (d' : D) (a : d ⟶ d'), f ≫ uliftFunctor.{u}.map (G.map a).right =
      g ≫ uliftFunctor.{u}.map (G.map a).right := by
  obtain ⟨B₀, ⟨b⟩⟩ := exists_iso_uliftFunctor_obj.{w, u} B
  have : IsCardinalPresentable B₀ κ := (isCardinalPresentable_iff hκ B₀).2
    ((hasCardinalLT_N_uliftFunctor_iff.{w, w, u} hκ _).1
      ((hasCardinalLT_N_iff_of_iso b).2 hB))
  have h' : uliftFunctor.{u}.preimage (b.hom ≫ f) ≫ (c.ι.app d).right =
      uliftFunctor.{u}.preimage (b.hom ≫ g) ≫ (c.ι.app d).right :=
    uliftFunctor.{u}.map_injective (by simp [h])
  obtain ⟨d', a, ha⟩ := IsCardinalPresentable.exists_eq_of_isColimit' κ hc _ _ h'
  refine ⟨d', a, (cancel_epi b.hom).1 ?_⟩
  have h := congrArg uliftFunctor.{u}.map ha
  rw [Functor.map_comp, Functor.map_comp, Functor.map_preimage, Functor.map_preimage] at h
  exact (Category.assoc _ _ _).symm.trans (h.trans (Category.assoc _ _ _))

variable (hG : ∀ d, IsSaturated K ((ShapeMarked.uliftFunctor.{w, u} e).obj (G.obj d)))
  (hG' : IsSaturated K ((ShapeMarked.uliftFunctor.{w, u} e).obj c.pt))

include hG hG' in
private lemma exists_mem_relationSubcomplex_of_isColimit (hκ : Cardinal.aleph0 < κ)
    (hc : IsColimit ((Comma.snd _ _).mapCocone c))
    (A : ShapeMarked fun i ↦ join (K i) Δ[0]) [Small.{w} (Σ n : ℕ, A.right _⦋n⦌)]
    (hA : HasCardinalLT A.right.N κ) (hA' : HasCardinalLT (Σ i, A.Label i) κ) (n : ℕ)
    (x : ((ihom A.right).obj (uliftFunctor.{u}.obj c.pt.right)) _⦋n⦌)
    (hx : x ∈ (relationSubcomplex K (ShapeMarked.relations A)
      (uliftFunctor.{u}.obj c.pt.right)).obj _) :
    ∃ (d : D) (y : ((ihom A.right).obj (uliftFunctor.{u}.obj (G.obj d).right)) _⦋n⦌),
      y ∈ (relationSubcomplex K (ShapeMarked.relations A)
        (uliftFunctor.{u}.obj (G.obj d).right)).obj _ ∧
      ((ihom A.right).map (uliftFunctor.{u}.map (c.ι.app d).right)).app _ y = x := by
  have := isFiltered_of_isCardinalFiltered D κ
  have hκ' : Cardinal.aleph0 ≤ κ := hκ.le
  have : Small.{w} (Σ m : ℕ, (A.right ⊗ Δ[n] : SSet.{max w u}) _⦋m⦌) := by
    have := small_sigma_stdSimplex.{w, max w u} n
    exact small_sigma_tensorObj
  obtain ⟨d, g, hg⟩ := exists_comp_eq_of_isColimit hκ hc (hasCardinalLT_N_tensor_stdSimplex hκ hA n)
    (ihomObjEquiv _ _ x)
  obtain ⟨y, rfl⟩ := (ihomObjEquiv _ _).surjective g
  have hy : ((ihom A.right).map (uliftFunctor.{u}.map (c.ι.app d).right)).app _ y = x :=
    (ihomObjEquiv _ _).injective ((ihomObjEquiv_ihom_map_app _ _ _).trans hg)
  subst hy
  -- The vertices and edges of the image of `y`.
  have h₀ {Z : SSet.{max w u}} (q : uliftFunctor.{u}.obj (G.obj d).right ⟶ Z) (v : ⦋0⦌ ⟶ ⦋n⦌) :
      ihomObj₀Equiv _ _ (((ihom A.right).obj Z).map v.op (((ihom A.right).map q).app _ y)) =
        ihomObj₀Equiv _ _ (((ihom A.right).obj _).map v.op y) ≫ q := by
    rw [← ihomObj₀Equiv_ihom_map_app]
    exact congrArg _ (ConcreteCategory.congr_hom
      (((ihom A.right).map q).naturality v.op) y).symm
  have h₁ {Z : SSet.{max w u}} (q : uliftFunctor.{u}.obj (G.obj d).right ⟶ Z) (v : ⦋1⦌ ⟶ ⦋n⦌)
      (a : A.right _⦋0⦌) :
      (evalAt a Z).app _ (((ihom A.right).obj Z).map v.op (((ihom A.right).map q).app _ y)) =
        q.app _ ((evalAt a _).app _ (((ihom A.right).obj _).map v.op y)) := by
    refine .trans (congrArg _ (ConcreteCategory.congr_hom
      (((ihom A.right).map q).naturality v.op) y).symm) ?_
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (ihom_map_evalAt a q) _) _
  have h₂ (v : ⦋0⦌ ⟶ ⦋n⦌) (m : Σ i, A.Label i) := exists_isColimitCocone_of_isColimit e hc hG hG'
    (A.marked m.2 ≫ ihomObj₀Equiv _ _ (((ihom A.right).obj _).map v.op y)) (by
      rw [Category.assoc, ← h₀]
      exact (mem_fullEnhancedSubcategory_obj_iff _ _).1 hx.1 v _ _ ⟨m.2, rfl⟩)
  have h₃ (v : ⦋1⦌ ⟶ ⦋n⦌) (a : A.right _⦋0⦌) := exists_isEquivalence_of_isColimit' hc
    ((evalAt a _).app _ (((ihom A.right).obj _).map v.op y)) (by
      rw [← h₁]
      exact ((mem_core_iff _).1 hx.2 v).mk'_app (evalAt a _))
  choose d₂ f₂ hf₂ using h₂
  choose d₃ f₃ hf₃ using h₃
  let I := ((⦋0⦌ ⟶ ⦋n⦌) × Σ i, A.Label i) ⊕ ((⦋1⦌ ⟶ ⦋n⦌) × A.right _⦋0⦌)
  have hI : HasCardinalLT I κ := by
    have hA₀ : HasCardinalLT (A.right _⦋0⦌) κ := ((hasCardinalLT_N_iff hκ _).1 hA).of_injective
      (Sigma.mk (β := fun m : ℕ ↦ A.right _⦋m⦌) 0) sigma_mk_injective
    exact (hasCardinalLT_sum_iff _ _ _ hκ').2
      ⟨hasCardinalLT_prod hκ' (hasCardinalLT_of_finite _ κ hκ') hA',
      hasCardinalLT_prod hκ' (hasCardinalLT_of_finite _ κ hκ') hA₀⟩
  obtain ⟨d', b, t, ht⟩ := IsCardinalFiltered.wideSpan (J := D) (κ := κ) (ι := I) (j := d)
    (k := Sum.elim (fun x ↦ d₂ x.1 x.2) fun x ↦ d₃ x.1 x.2)
    (fun x ↦ match x with
      | .inl x => f₂ x.1 x.2
      | .inr x => f₃ x.1 x.2) hI
  refine ⟨d', ((ihom A.right).map (uliftFunctor.{u}.map (G.map t).right)).app _ y, ⟨?_, ?_⟩, ?_⟩
  · refine (mem_fullEnhancedSubcategory_obj_iff _ _).2 fun v i φ hφ ↦ ?_
    obtain ⟨m, rfl⟩ := hφ
    have h := hf₂ v ⟨i, m⟩ (b (.inl (v, ⟨i, m⟩)))
    rw [Category.assoc, ← h₀] at h
    have h' : f₂ v ⟨i, m⟩ ≫ b (.inl (v, ⟨i, m⟩)) = t := ht (.inl (v, ⟨i, m⟩))
    rwa [h'] at h
  · have : Quasicategory (uliftFunctor.{u}.obj (G.obj d').right) := (hG d').quasicategory
    refine (mem_core_iff _).2 fun v ↦
      (Edge.isEquivalence_iff_forall_isEquivalence_map_evalAt _).2 fun a ↦ ?_
    have h := hf₃ v a (b (.inr (v, a)))
    have h' : f₃ v a ≫ b (.inr (v, a)) = t := ht (.inr (v, a))
    rw [← h₁, h'] at h
    exact (Edge.isEquivalence_iff_of_edge_eq (by rw [Edge.map_edge, Edge.mk'_edge,
      Edge.mk'_edge])).2 h
  · refine (ConcreteCategory.congr_hom (NatTrans.congr_app
      ((ihom A.right).map_comp _ _).symm (.op ⦋n⦌)) y).trans ?_
    rw [← Functor.map_comp, ← c.w t]
    rfl

end Colimit

omit [Fact κ.IsRegular] in
/-- The values of `relationMaps` are functorial by composition. -/
private lemma coe_relationMaps_map (hκ : Cardinal.aleph0 < κ) (hK : IsCardinalShapeFamily κ K)
    {A : SSet.{max w u}} (R : ∀ i, (join (K i) Δ[0] ⟶ A) → Prop)
    {M N : (saturated e).FullSubcategory} (f : M ⟶ N) {n : ℕ}
    (y : ((relationMaps K R hK).obj ((saturatedToRex e hκ hK).obj M)) _⦋n⦌) :
    Subtype.val (((relationMaps K R hK).toFunctor.map
      ((saturatedToRex e hκ hK).map f)).app _ y) =
      ((ihom A).map (uliftFunctor.{u}.map f.hom.right)).app _ y.val := by
  have h := toFunctor_relationMaps_map_ι (R := R) hK
    (isRexObject_saturatedQCat hκ hK M) (isRexObject_saturatedQCat hκ hK N)
    (saturatedQCatMap e f) (preservesCardinalSmallColimits_saturatedQCatMap hK f)
  have h' := NatTrans.congr_app h (.op ⦋n⦌)
  have h'' := ConcreteCategory.congr_hom h' y
  exact h''

/-- **Maps out of small presentations commute with filtered colimits.** Let `κ` be an uncountable
regular cardinal and let `A` be a `κ`-small simplicial set with marked cocones. The copresheaf of
the maps out of `A` that send the marked cocones to colimit cocones commutes with the colimits of
`κ`-filtered diagrams of saturated simplicial sets with marked cocones. -/
theorem nonempty_isColimit_relationMaps (hκ : Cardinal.aleph0 < κ) (hK : IsCardinalShapeFamily κ K)
    [CategoryTheory.IsCardinalFiltered D κ] {G : D ⥤ (saturated e).FullSubcategory} (c : Cocone G)
    (hc : IsColimit (((saturated e).ι ⋙ Comma.snd _ _).mapCocone c))
    (A : ShapeMarked fun i ↦ join (K i) Δ[0]) [Small.{w} (Σ n : ℕ, A.right _⦋n⦌)]
    (hA : HasCardinalLT A.right.N κ) (hA' : HasCardinalLT (Σ i, A.Label i) κ) :
    Nonempty (IsColimit ((relationMaps K A.relations hK).toFunctor.mapCocone
      ((saturatedToRex e hκ hK).mapCocone c))) := by
  have := isFiltered_of_isCardinalFiltered D κ
  let G' : D ⥤ ShapeMarked T := G ⋙ (saturated e).ι
  let c' : Cocone G' := (saturated e).ι.mapCocone c
  have hc' : IsColimit ((Comma.snd _ _).mapCocone c') := hc
  have hι {M N : (saturated e).FullSubcategory} (f : M ⟶ N) {n : ℕ}
      (y : ((relationMaps K A.relations hK).obj ((saturatedToRex e hκ hK).obj M)) _⦋n⦌) :=
    coe_relationMaps_map e hκ hK A.relations f y
  refine ⟨evaluationJointlyReflectsColimits _ fun ⟨⟨n⟩⟩ ↦
    Types.FilteredColimit.isColimitOf' _ _ (fun x ↦ ?_) fun d x y hxy ↦ ?_⟩
  · obtain ⟨d, y, hy, hy'⟩ := exists_mem_relationSubcomplex_of_isColimit e (c := c')
      (fun d ↦ (G.obj d).property) c.pt.property hκ hc' A hA hA' n x.val x.property
    exact ⟨d, ⟨y, hy⟩, Subtype.ext
      (hy'.symm.trans (hι (c.ι.app d) ⟨y, hy⟩).symm)⟩
  · have : Small.{w} (Σ m : ℕ, (A.right ⊗ Δ[n] : SSet.{max w u}) _⦋m⦌) := by
      have := small_sigma_stdSimplex.{w, max w u} n
      exact small_sigma_tensorObj
    have h := (hι (c.ι.app d) x).symm.trans ((congrArg Subtype.val hxy).trans
      (hι (c.ι.app d) y))
    obtain ⟨d', a, ha⟩ := exists_comp_map_eq_of_isColimit (c := c') hκ hc'
      (hasCardinalLT_N_tensor_stdSimplex hκ hA n) (ihomObjEquiv _ _ x.val) (ihomObjEquiv _ _ y.val)
      ((ihomObjEquiv_ihom_map_app _ _ _).symm.trans ((congrArg _ h).trans
        (ihomObjEquiv_ihom_map_app _ _ _)))
    refine ⟨d', a, Subtype.ext ((hι (G.map a) x).trans (Eq.trans ?_ (hι (G.map a) y).symm))⟩
    exact (ihomObjEquiv _ _).injective ((ihomObjEquiv_ihom_map_app _ _ _).trans
      (ha.trans (ihomObjEquiv_ihom_map_app _ _ _).symm))

end SSet
