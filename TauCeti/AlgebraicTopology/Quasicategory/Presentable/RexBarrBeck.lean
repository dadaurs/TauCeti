/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Monad.BarrBeckLurie
public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.Cardinal
import TauCeti.AlgebraicTopology.Quasicategory.CatInfty.EdgeFunctor
import TauCeti.AlgebraicTopology.Quasicategory.HomotopyCategory.ULift
import TauCeti.AlgebraicTopology.Quasicategory.IdempotentComplete.Colimit
import TauCeti.AlgebraicTopology.Quasicategory.Limit.SplitCoequalizer
import TauCeti.AlgebraicTopology.Quasicategory.LocallySmall.EssentiallySmall
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexSmallModel
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexFibration

/-!
# The Barr–Beck conditions for quasicategories with `κ`-small colimits

Let `κ` be an uncountable cardinal. The forgetful functor from the quasicategory of small
quasicategories with `κ`-small colimits to Cat∞ satisfies the conditions of the Barr–Beck–Lurie
theorem.

## Strategy of the proof

Let `X` be a simplicial object of `RexCardinal κ` whose underlying simplicial object of Cat∞ is
split, with augmentation `Y`. Then `Y` is a split coequalizer of `X₁ ⇉ X₀` up to equivalence of
functors. So `Y` has `κ`-small colimits, and a functor `Y ⟶ Z` preserves them if and only if the
composite `X₀ ⟶ Y ⟶ Z` does. Hence the colimit cocone with cone point `Y` in Cat∞ is a cocone in
`RexCardinal κ`, and it is a colimit cocone there.

## Main results

* `SSet.rexForget κ`: the forgetful functor.
* `SSet.isBarrBeck_rexForget`.

## References

* P. Scholze, *Geometry and Higher Category Theory*, Theorem 2.9.
* J. Lurie, *Higher Algebra*, Theorem 4.7.3.5.
-/

public section

open CategoryTheory Opposite Simplicial SSet.QCat TauCeti.AugmentedSimplexCategory
  TauCeti.SimplexCategory

universe v w

namespace SSet

/-! ### Diagrams of quasicategories -/

section Diagram

variable {J : Type} [SmallCategory J]

private lemma δ_yonedaEquiv {X : SSet.{v}} {n : ℕ} (y : Δ[n + 1] ⟶ X) (i : Fin (n + 2)) :
    X.δ i (yonedaEquiv y) = yonedaEquiv (stdSimplex.δ i ≫ y) :=
  yonedaEquiv_naturality (SimplexCategory.δ i) y

/-- The vertex of the lifted nerve. -/
private abbrev vtx (a : J) : (SSet.uliftFunctor.{v}.obj (nerve J)) _⦋0⦌ :=
  (nerve J).uliftFunctorObjEquiv _ (nerveEquiv.symm a)

/-- The edge of the lifted nerve. -/
private abbrev edg {a b : J} (f : a ⟶ b) : Edge (vtx.{v} a) (vtx b) :=
  Edge.uliftEquiv (nerve.edgeMk f)

private lemma exists_vtx_eq (x : (SSet.uliftFunctor.{v}.obj (nerve J)) _⦋0⦌) :
    ∃ a : J, vtx a = x := by
  obtain ⟨x, rfl⟩ := (uliftFunctorObjEquiv _ _).surjective x
  obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective x
  exact ⟨a, rfl⟩

private lemma exists_edg_eq {a b : J} (e : Edge (vtx.{v} a) (vtx b)) : ∃ f, edg f = e := by
  obtain ⟨e, rfl⟩ := Edge.uliftEquiv.surjective e
  obtain ⟨f, rfl⟩ := nerve.edgeMk_surjective e
  exact ⟨f, rfl⟩

variable (S : SSet.uliftFunctor.{v + 1}.obj (nerve J) ⟶ catInfty.{v})

/-- The quasicategory at an object. -/
private noncomputable abbrev ob (a : J) : QCat.{v} := catInfty.obj (S.app _ (vtx a))

/-- The functor at a morphism. -/
private noncomputable abbrev mor {a b : J} (f : a ⟶ b) : ob S a ⟶ ob S b :=
  catInfty.functor ((edg f).map S)

private lemma mor_comp {a b c : J} (f : a ⟶ b) (g : b ⟶ c) :
    EquivalentFunctors ((mor S f).hom ≫ (mor S g).hom) (mor S (f ≫ g)).hom := by
  obtain ⟨h⟩ := (Edge.nonempty_compStruct_uliftEquiv_iff.{v + 1}).2
    ((nerve.nonempty_compStruct_iff f g (f ≫ g)).2 rfl)
  exact catInfty.equivalentFunctors_comp (h.map S)

private lemma mor_id (a : J) : mor S (𝟙 a) = 𝟙 (ob S a) := by
  have h : (edg (𝟙 a)).map S = Edge.id (S.app _ (vtx a)) :=
    (congrArg (Edge.map · S) ((congrArg Edge.uliftEquiv (nerve.edgeMk_id a)).trans
      Edge.uliftEquiv_id)).trans (Edge.map_id _ _)
  rw [mor, h, catInfty.functor_id]

end Diagram

section Split

variable (S : splitSimplicialShape.{v + 1} ⟶ catInfty.{v})

/-- The index of the `n`-simplices. -/
private abbrev idx (n : ℕ) : BotPreservingᵒᵖ := op (adjoinBot.obj (.of ⦋n⦌))

/-- The augmentation index. -/
private abbrev aug : BotPreservingᵒᵖ := op (adjoinBot.obj .star)

/-- The morphism of indices given by an operator. -/
private abbrev opr {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) : idx n ⟶ idx m :=
  (adjoinBot.map (_root_.AugmentedSimplexCategory.inclusion.map f)).op

private lemma toSplit_app_vtx (n : ℕ) :
    simplicialShape.toSplit.{v}.app _ (vtx (op ⦋n⦌)) = vtx (idx n) :=
  (uliftFunctor_map_uliftFunctorObjEquiv _ _ _).trans
    (congrArg _ (nerveMap_app_nerveEquiv_symm _ _))

private lemma toSplit_app_edg {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) :
    simplicialShape.toSplit.{v}.app _ (edg f.op).edge = (edg (opr f)).edge :=
  (congrArg _ (Edge.uliftEquiv_edge _)).trans
    (((uliftFunctor_map_uliftFunctorObjEquiv _ _ (nerve.edgeMk f.op).edge).trans
      (congrArg _ (nerveMap_app_mk₁ (_root_.AugmentedSimplexCategory.inclusion ⋙ adjoinBot).op
        f.op))).trans (Edge.uliftEquiv_edge (nerve.edgeMk (opr f))).symm)

private lemma δ_one_comp_σ_zero : (BotPreserving.δ 1 : BotPreserving.mk 1 ⟶ BotPreserving.mk 2) ≫
    BotPreserving.σ 0 = BotPreserving.σ 0 ≫ BotPreserving.δ 0 := by
  refine WideSubcategory.hom_ext _ ?_
  rw [WideSubcategory.comp_def, WideSubcategory.comp_def, BotPreserving.δ_hom,
    BotPreserving.δ_hom, BotPreserving.σ_hom, BotPreserving.σ_hom]
  exact SimplexCategory.δ_comp_σ_of_gt (i := 1) (j := 0) Fin.zero_lt_one

/-- The augmentation is a split coequalizer. -/
private lemma isSplitCoequalizer (q : idx 0 ⟶ aug) :
    IsSplitCoequalizer (mor S (opr (SimplexCategory.δ 0))).hom
      (mor S (opr (SimplexCategory.δ 1))).hom (mor S q).hom := by
  have ht {a : BotPreservingᵒᵖ} (f g : a ⟶ aug) : f = g :=
    isInitialAdjoinBotObjStar.op.hom_ext f g
  let s : aug ⟶ idx 0 := (BotPreserving.σ 0 : BotPreserving.mk 1 ⟶ BotPreserving.mk 0).op
  let t : idx 0 ⟶ idx 1 := (BotPreserving.σ 0 : BotPreserving.mk 2 ⟶ BotPreserving.mk 1).op
  have h₁ : t ≫ opr (SimplexCategory.δ 0) = 𝟙 _ := by
    refine Quiver.Hom.unop_inj ?_
    refine (congrArg (· ≫ (BotPreserving.σ 0 : BotPreserving.mk 2 ⟶ BotPreserving.mk 1))
      (adjoinBot_map_δ 0)).trans ?_
    exact BotPreserving.δ_comp_σ 0
  have h₂ : t ≫ opr (SimplexCategory.δ 1) = q ≫ s := by
    refine Quiver.Hom.unop_inj ?_
    have hq : q.unop = (BotPreserving.δ 0 : BotPreserving.mk 0 ⟶ BotPreserving.mk 1) :=
      isInitialAdjoinBotObjStar.hom_ext _ _
    refine (congrArg (· ≫ (BotPreserving.σ 0 : BotPreserving.mk 2 ⟶ BotPreserving.mk 1))
      (adjoinBot_map_δ 1)).trans (.trans ?_ (congrArg
        ((BotPreserving.σ 0 : BotPreserving.mk 1 ⟶ BotPreserving.mk 0) ≫ ·) hq).symm)
    exact δ_one_comp_σ_zero
  refine ⟨?_, (mor S s).hom, (mor S t).hom, ?_, ?_, ?_⟩
  · refine (mor_comp S _ _).trans (.trans (.of_eq ?_) (mor_comp S _ _).symm)
    rw [ht (_ ≫ q)]
  · refine (mor_comp S s q).trans (.of_eq ?_)
    rw [ht (s ≫ q) (𝟙 _), mor_id]
    rfl
  · refine (mor_comp S t _).trans (.of_eq ?_)
    rw [h₁, mor_id]
    rfl
  · refine (mor_comp S t _).trans (.trans (.of_eq ?_) (mor_comp S _ _).symm)
    rw [h₂]

end Split

section Rex

variable {κ : Cardinal.{w}}

/-- A small quasicategory with `κ`-small colimits is an object of `RexCardinal κ`. -/
theorem isRexObject_of_hasCardinalSmallColimits (hκ : Cardinal.aleph0 < κ) (B : QCat.{w})
    [B.obj.HasCardinalSmallColimits κ] : IsRexObject.{w, w} κ B := by
  have h : IsLocallySmall.{w} B.obj := inferInstance
  have := IsLocallySmall.locallySmall_homotopyCategory B.obj
  have : Small.{w} B.obj.HomotopyCategory :=
    small_of_surjective (f := HomotopyCategory.mk) fun X ↦ by
      induction X with | mk x => exact ⟨x, rfl⟩
  exact ⟨h, inferInstance, HasCardinalSmallColimits.isIdempotentComplete _ hκ, inferInstance⟩

/-- The forgetful functor from `RexCardinal κ` to Cat∞. -/
noncomputable abbrev rexForget (κ : Cardinal.{w}) : RexCardinal.{w, w} κ ⟶ catInfty.{w} :=
  CatInftyΔ.ι (IsRexObject.{w, w} κ) (preservesCardinalSmallColimits κ)

private lemma isDeterminedByEdges_rexForget (κ : Cardinal.{w}) :
    IsDeterminedByEdges (rexForget κ) :=
  CatInftyΔ.isDeterminedByEdges_ι _ _ fun X Y f g h hf ↦ by
    obtain ⟨e, he⟩ := EquivalentFunctors.iff_exists_edge.1 h
    have := preservesCardinalSmallColimits_iff_of_isEquivalence (κ := κ) e he
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this
    exact this.1 hf

/-- A functor along which preservation of `κ`-small colimits can be checked. -/
private def precompIff (κ : Cardinal.{w}) : MorphismProperty QCat.{w} := fun _ Y q ↦
  ∀ ⦃Z : QCat.{w}⦄ (F : Y ⟶ Z),
    PreservesCardinalSmallColimits (q.hom ≫ F.hom) κ ↔ PreservesCardinalSmallColimits F.hom κ

variable {p : simplicialShape.{w + 1} ⟶ RexCardinal.{w, w} κ}
  {S : splitSimplicialShape.{w + 1} ⟶ catInfty.{w}}
  (hS : simplicialShape.toSplit ≫ S = p ≫ rexForget κ)

include hS in
private lemma isRexObject_ob (n : ℕ) : IsRexObject.{w, w} κ (ob S (idx n)) := by
  have h := CatInftyΔ.property_obj (p.app _ (vtx (op ⦋n⦌)))
  rw [← NatTrans.comp_app_apply, ← hS, NatTrans.comp_app_apply, toSplit_app_vtx] at h
  exact h

include hS in
private lemma preserves_mor_opr {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) :
    PreservesCardinalSmallColimits (mor S (opr f)).hom κ := by
  have h := CatInftyΔ.property_functor ((edg f.op).map p)
  refine (catInfty.prop_functor_iff_of_edge_eq (preservesCardinalSmallColimits κ) ?_).1 h
  rw [Edge.map_edge, Edge.map_edge, Edge.map_edge, ← NatTrans.comp_app_apply, ← hS,
    NatTrans.comp_app_apply, toSplit_app_edg]

include hS in
/-- The augmentation of a split simplicial object of quasicategories with `κ`-small colimits. -/
private lemma split_aug (hκ : Cardinal.aleph0 < κ) (q : idx 0 ⟶ aug) :
    IsRexObject.{w, w} κ (ob S aug) ∧
      PreservesCardinalSmallColimits (mor S q).hom κ ∧ precompIff κ (mor S q) := by
  obtain ⟨ι, K, hK⟩ := exists_isCardinalShapeFamily.{w, w} κ
  have h := isSplitCoequalizer S q
  have h₁ := (hK.hasColimitsOfShapes_iff _).2 (isRexObject_ob hS 1).hasCardinalSmallColimits
  have h₀ := (hK.hasColimitsOfShapes_iff _).2 (isRexObject_ob hS 0).hasCardinalSmallColimits
  have hd (i : Fin 2) :=
    hK.preservesColimitsOfShapes (preserves_mor_opr hS (SimplexCategory.δ i))
  have := (hK.hasColimitsOfShapes_iff _).1 (h.hasColimitsOfShapes h₁ h₀ (hd 0) (hd 1))
  have := (isRexObject_ob hS 0).hasCardinalSmallColimits
  refine ⟨isRexObject_of_hasCardinalSmallColimits hκ _,
    (hK.preservesColimitsOfShapes_iff _).1 (h.preservesColimitsOfShapes h₁ h₀ (hd 0) (hd 1)),
    fun Z F ↦ ?_⟩
  rw [← hK.preservesColimitsOfShapes_iff, ← hK.preservesColimitsOfShapes_iff]
  exact h.preservesColimitsOfShapes_comp_iff h₁ h₀ (hd 0) (hd 1)

include hS in
/-- Every morphism to the augmentation belongs to `RexCardinal κ`. -/
private lemma mor_to_aug (hκ : Cardinal.aleph0 < κ) (q : idx 0 ⟶ aug) {a : BotPreservingᵒᵖ}
    (f : a ⟶ aug) : IsRexObject.{w, w} κ (ob S a) ∧
      PreservesCardinalSmallColimits (mor S f).hom κ := by
  obtain ⟨hY, hq, -⟩ := split_aug hS hκ q
  obtain ⟨a⟩ := a
  obtain ⟨a, rfl⟩ := adjoinBot_obj_bijective.2 a
  cases a with
  | star =>
    refine ⟨hY, ?_⟩
    rw [isInitialAdjoinBotObjStar.op.hom_ext f (𝟙 _), mor_id]
    exact inferInstanceAs (PreservesCardinalSmallColimits (𝟙 _) κ)
  | of n =>
    induction n using SimplexCategory.rec with | _ n
    refine ⟨isRexObject_ob hS n, ?_⟩
    let g : idx n ⟶ idx 0 := opr (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0)
    rw [isInitialAdjoinBotObjStar.op.hom_ext f (g ≫ q)]
    obtain ⟨ι, K, hK⟩ := exists_isCardinalShapeFamily.{w, w} κ
    have := (isRexObject_ob hS n).hasCardinalSmallColimits
    rw [← hK.preservesColimitsOfShapes_iff,
      ← (mor_comp S g q).preservesColimitsOfShapes_iff K]
    exact (hK.preservesColimitsOfShapes (preserves_mor_opr hS _)).comp
      (hK.preservesColimitsOfShapes hq)

include hS in
/-- The colimit cocone of a split simplicial object lifts to `RexCardinal κ`. -/
private lemma exists_lift (hκ : Cardinal.aleph0 < κ) :
    ∃ φ : join simplicialShape.{w + 1} Δ[0] ⟶ RexCardinal.{w, w} κ,
      join.inl _ _ ≫ φ = p ∧ IsColimitCocone φ ∧ IsColimitCocone (φ ≫ rexForget κ) := by
  let q : idx 0 ⟶ aug := (isInitialAdjoinBotObjStar.to _).op
  obtain ⟨φ₀, hφ₀, hφ₀', h₀⟩ := simplicialShape.exists_cocone.{w + 1}
  obtain ⟨hY, -, hiff⟩ := split_aug hS hκ q
  have hU := isDeterminedByEdges_rexForget κ
  obtain ⟨φ, hφ⟩ := hU (φ₀ ≫ S) fun y ↦ by
    obtain ⟨z, rfl⟩ | hy := exists_comp_inl_eq_or y
    · exact ⟨z ≫ p, by rw [Category.assoc, Category.assoc, ← hS, reassoc_of% hφ₀]⟩
    obtain ⟨a, ha⟩ := exists_vtx_eq (yonedaEquiv (stdSimplex.δ 1 ≫ y ≫ φ₀))
    obtain ⟨f, hf⟩ := exists_edg_eq (a := a) (b := aug) (.mk (yonedaEquiv (y ≫ φ₀))
      (by rw [ha, δ_yonedaEquiv]) (by rw [δ_yonedaEquiv, reassoc_of% hy, hφ₀']))
    obtain ⟨ha, hf'⟩ := mor_to_aug hS hκ q f
    obtain ⟨e, he⟩ := CatInftyΔ.exists_comp_ι_eq (P := IsRexObject.{w, w} κ)
      (W := preservesCardinalSmallColimits κ) ((edg f).map S) ha hY hf'
    refine ⟨e, he.trans ((Equiv.symm_apply_eq _).2 ?_)⟩
    rw [Edge.map_edge, congrArg Edge.edge hf]
    refine (congrArg _ (Edge.mk_edge _ _ _)).trans ?_
    rw [← yonedaEquiv_comp, Category.assoc]
  have hφp : join.inl _ _ ≫ φ = p := by
    rw [← cancel_mono (rexForget κ), Category.assoc, hφ, reassoc_of% hφ₀, hS]
  refine ⟨φ, hφp, isColimitCocone_of_isDeterminedByEdges hU (hφ ▸ h₀ S) ?_, hφ ▸ h₀ S⟩
  rintro F hF ⟨b, hb⟩
  -- The triangle given by the vertex `0` of the simplicial shape.
  let k : Δ[0] ⟶ simplicialShape.{w + 1} := yonedaEquiv.symm (vtx (op ⦋0⦌))
  obtain ⟨σ, h₂, h₀, h₁⟩ := exists_comp_eq_of_join F k
  obtain ⟨x, y, z, e, f, g, he, hf, hg, h⟩ := catInfty.exists_equivalentFunctors (yonedaEquiv σ)
  let j := (join.stdSimplexIso.{w + 1} 0 0).inv
  have hj₁ : stdSimplex.δ (1 : Fin 2) ≫ j = join.inl _ _ := join.δ_last_comp_stdSimplexIso_inv 0
  have hj₀ : stdSimplex.δ (0 : Fin 2) ≫ j = join.inr _ _ :=
    (Iso.comp_inv_eq _).2 join.inr_comp_stdSimplexIso_zero_zero_hom.symm
  -- The first edge is the augmentation.
  obtain ⟨q', hq'⟩ := exists_edg_eq (a := idx 0) (b := aug)
    (.mk (yonedaEquiv (j ≫ join.map k (𝟙 _) ≫ φ₀)) (by
      rw [δ_yonedaEquiv, reassoc_of% hj₁, join.inl_map_assoc, hφ₀, yonedaEquiv_comp,
        Equiv.apply_symm_apply, toSplit_app_vtx]) (by
      rw [δ_yonedaEquiv, reassoc_of% hj₀, join.inr_map_assoc, Category.id_comp, hφ₀']))
  obtain rfl : q = q' := isInitialAdjoinBotObjStar.op.hom_ext _ _
  have he' : ((edg q).map S).edge = e.edge := by
    rw [Edge.map_edge, congrArg Edge.edge hq']
    refine (congrArg _ (Edge.mk_edge _ _ _)).trans ?_
    rw [← yonedaEquiv_comp, he, δ_yonedaEquiv, h₂,
      hF, hφ, Category.assoc, Category.assoc]
  have hy : S.app _ (vtx aug) = y := ((edg q).map S).tgt_eq.symm.trans
    ((congrArg _ he').trans e.tgt_eq)
  -- The last edge belongs to `RexCardinal κ`.
  have hg' : ((Edge.mk' (yonedaEquiv (j ≫ join.map k (𝟙 _) ≫ b))).map (rexForget κ)).edge =
      g.edge := by
    rw [Edge.map_edge, Edge.mk'_edge, ← yonedaEquiv_comp, hg, δ_yonedaEquiv, h₁, Category.assoc,
      Category.assoc, hb]
  have hgW : PreservesCardinalSmallColimits (catInfty.functor g).hom κ :=
    (catInfty.prop_functor_iff_of_edge_eq (preservesCardinalSmallColimits κ) hg').1
      (CatInftyΔ.property_functor _)
  have hz : (rexForget κ).app _ _ = z := ((Edge.mk' (yonedaEquiv (j ≫ join.map k (𝟙 _) ≫ b))).map
    (rexForget κ)).tgt_eq.symm.trans ((congrArg _ hg').trans g.tgt_eq)
  -- Hence so does the edge of the cone points.
  have hfW : PreservesCardinalSmallColimits (catInfty.functor f).hom κ := by
    refine ((catInfty.prop_functor_iff_of_edge_eq (precompIff κ) he').1 hiff _).1 ?_
    obtain ⟨ι, K, hK⟩ := exists_isCardinalShapeFamily.{w, w} κ
    have hx : S.app _ (vtx (idx 0)) = x := ((edg q).map S).src_eq.symm.trans
      ((congrArg _ he').trans e.src_eq)
    have hX : IsRexObject κ (catInfty.obj x) := hx ▸ isRexObject_ob hS 0
    have := hX.hasCardinalSmallColimits
    rw [← hK.preservesColimitsOfShapes_iff] at hgW ⊢
    exact (h.preservesColimitsOfShapes_iff K).2 hgW
  obtain ⟨u, hu⟩ := CatInftyΔ.exists_comp_ι_eq (P := IsRexObject.{w, w} κ)
    (W := preservesCardinalSmallColimits κ) f (hy ▸ hY) (hz ▸ CatInftyΔ.property_obj _) hfW
  refine ⟨(join.stdSimplexIso.{w + 1} 0 0).hom ≫ u, ?_⟩
  rw [Category.assoc, hu, hf, δ_yonedaEquiv, Equiv.symm_apply_apply, h₀, Iso.hom_inv_id_assoc]

/-- The forgetful functor to Cat∞ is conservative. -/
theorem isEquivalence_of_map_rexForget {x y : RexCardinal.{w, w} κ _⦋0⦌} (e : Edge x y)
    (he : (e.map (rexForget κ)).IsEquivalence) : e.IsEquivalence := by
  obtain ⟨X, hX, rfl⟩ := exists_vertex_eq x
  obtain ⟨Y, hY, rfl⟩ := exists_vertex_eq y
  have h := (CatInftyΔ.prop_functor_map_ι_iff
    (fun X Y F ↦ QCat.IsCategoricalEquivalence F) hX hY e).1
      (catInfty.isCategoricalEquivalence_functor he)
  have h' := isEquivalence_edgeEquiv_rexCardinal h hX hY
  rwa [Subtype.coe_eta, Equiv.symm_apply_apply] at h'

/-- **The Barr–Beck conditions.** For an uncountable cardinal `κ`, the forgetful functor from small
quasicategories with `κ`-small colimits to Cat∞ is conservative, and it creates the colimits of the
simplicial objects whose image is split. -/
theorem isBarrBeck_rexForget (hκ : Cardinal.aleph0 < κ) : IsBarrBeck (rexForget κ) where
  isEquivalence_of_map _ _ e he := isEquivalence_of_map_rexForget e he
  exists_isColimitCocone p hp := by
    obtain ⟨S, hS⟩ := (isSplitSimplicialObject_iff _).1 hp
    obtain ⟨φ, hφ, hφ', -⟩ := exists_lift hS hκ
    exact ⟨φ, hφ, hφ'⟩
  isColimitCocone_comp φ hp hφ := by
    obtain ⟨S, hS⟩ := (isSplitSimplicialObject_iff _).1 hp
    obtain ⟨ψ, hψ, hψ', hψU⟩ := exists_lift hS hκ
    exact hψ'.comp_of_comp hφ hψ hψU

end Rex

end SSet
