/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.MarkedFunctorFamily
public import TauCeti.AlgebraicTopology.Quasicategory.SplitDiagram
public import TauCeti.AlgebraicTopology.SimplicialSet.WeaklyContractible
import TauCeti.AlgebraicTopology.Quasicategory.AccessibleFunctor.Constant
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Equivalence
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Arrow
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.ColimitEdges
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.FamilyRestriction
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.FunctorFibration
import TauCeti.AlgebraicTopology.Quasicategory.FullSubcategory.Limit
import TauCeti.AlgebraicTopology.Quasicategory.InitialVertex
import TauCeti.AlgebraicTopology.Quasicategory.Limit.PresentationInduction
import TauCeti.AlgebraicTopology.Quasicategory.Limit.Shapes
import TauCeti.AlgebraicTopology.Quasicategory.LocallySmall.Slice

/-!
# Colimits in families of functors

Let `p : X ⟶ S` be a map of quasicategories and `J` a weakly contractible simplicial set, such as
the shape of simplicial objects or a filtered quasicategory. We say that `p` has fibrewise
`J`-colimits if every diagram of shape `J` in a fibre of `p` has a colimit in this fibre which is
also a colimit in `X`. For a coCartesian fibration this means that the fibres have `J`-colimits and
that the transport functors preserve them. If `q : X ⟶ B` has this property, then so does the
family of functors `SSet.ihomFamily q f` over its parameters, and the family of functors which
preserve marked edges. The colimits are computed pointwise. The same holds for the restriction along
a monomorphism of shapes.

## Main definitions

* `SSet.HasFiberwiseColimits J p`: the condition on `p`.
* `SSet.HasFiberwiseRealizations p`: the case of geometric realizations.

## Main results

* `SSet.IsColimitCocone.isCoCartesian_of_isColimitCocone_evalAt`: colimits of coCartesian edges are
  coCartesian.
* `SSet.markedFamily.exists_isColimitCocone_evalAt`: pointwise colimits in families of functors.
* `SSet.markedFamily.isColimitCocone_comp_evalAt`: all `J`-colimits are pointwise.
* `SSet.markedFamily.hasFiberwiseColimits_restr`: colimits relative to a restriction.

## References

* J. Lurie, *Higher Topos Theory*, Corollary 4.3.1.11 and Proposition 5.1.2.2.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial
  Opposite

namespace SSet

variable {X B K K' Z J : SSet.{u}}

variable (J) in
/-- A map `p : X ⟶ S` *has fibrewise `J`-colimits* if every diagram of shape `J` in a fibre of `p`
has a colimit in this fibre, which is also a colimit in `X`. -/
def HasFiberwiseColimits (p : X ⟶ B) : Prop :=
  ∀ (b : B _⦋0⦌) (d : J ⟶ X), d ≫ p = const b →
    ∃ ψ : join J Δ[0] ⟶ X,
      join.inl _ _ ≫ ψ = d ∧ IsColimitCocone ψ ∧ ψ ≫ p = const b

lemma hasFiberwiseColimits_iff {p : X ⟶ B} : HasFiberwiseColimits J p ↔
    ∀ (b : B _⦋0⦌) (d : J ⟶ X), d ≫ p = const b →
      ∃ ψ : join J Δ[0] ⟶ X,
        join.inl _ _ ≫ ψ = d ∧ IsColimitCocone ψ ∧ ψ ≫ p = const b := Iff.rfl

/-- The shape of simplicial objects has an initial object, so it is weakly contractible. -/
instance isWeaklyContractible_simplicialShape : IsWeaklyContractible simplicialShape.{u} :=
  ((nerve.isInitialVertex_uliftFunctorObjEquiv_iff _).2
    ⟨initialOpOfTerminal SimplexCategory.isTerminalZero⟩).isWeaklyContractible

/-- A map `p : X ⟶ S` *has fibrewise realizations* if every simplicial object of a fibre of `p` has
a colimit in this fibre, which is also a colimit in `X`. -/
abbrev HasFiberwiseRealizations (p : X ⟶ B) : Prop := HasFiberwiseColimits simplicialShape.{u} p

variable [IsWeaklyContractible J]

/-- **Colimits of coCartesian edges.** The colimit of a diagram of arrows, computed at the source
and at the target, whose image in the base is constant, is coCartesian if the arrows of the diagram
are. -/
theorem IsColimitCocone.isCoCartesian_of_isColimitCocone_evalAt [B.Quasicategory] {p : X ⟶ B}
    [InnerFibration p] {ψ : join J Δ[0] ⟶ (ihom Δ[1]).obj X}
    (hψ : ∀ s, IsColimitCocone (ψ ≫ evalAt s X)) {σ : ((ihom Δ[1]).obj B) _⦋0⦌}
    (hσ : ψ ≫ (ihom Δ[1]).map p = const σ)
    (h : ∀ k, (Edge.mk' (yonedaEquiv (ihomObj₀Equiv _ _
      ((join.inl _ _ ≫ ψ).app _ k)))).IsCoCartesian p) :
    (Edge.mk' (yonedaEquiv (ihomObj₀Equiv _ _
      (yonedaEquiv (join.inr _ _ ≫ ψ))))).IsCoCartesian p := by
  have : X.Quasicategory := quasicategory_of_innerFibration p
  have hr : IsColimitCocone (ψ ≫ arrowRestriction p) :=
    .of_isPullback (IsPullback.of_hasPullback _ _)
      (by rw [Category.assoc, arrowRestriction_fst]; exact hψ _)
      (by
        rw [Category.assoc, arrowRestriction_snd, hσ]
        exact isColimitCocone_const_of_isWeaklyContractible _)
      (by
        rw [Category.assoc, arrowRestriction_fst_assoc, ← ihom_map_evalAt, reassoc_of% hσ,
          const_comp]
        exact isColimitCocone_const_of_isWeaklyContractible _)
  have := quasicategory_of_innerFibration (arrowRestriction p)
  exact (isInitialVertexOver_arrowRestriction_iff _).1
    ((isColimitCocone_of_forall_evalAt ψ hψ).isInitialVertexOver hr fun k ↦
      (isInitialVertexOver_arrowRestriction_iff _).2 (h k))

/-- **Colimits in a fibre of a fibre product.** Let `P = Y ×_W T`, where `Y ⟶ W` is a categorical
fibration, and let `d` be a diagram in `P` with constant image in `T`. If the image of `d` in `Y`
has a colimit, which is preserved in `W`, then `d` has a colimit, with constant image in `T`. -/
theorem exists_isColimitCocone_of_isPullback {P Y T W : SSet.{u}} [Y.Quasicategory]
    [T.Quasicategory] [W.Quasicategory] {f : P ⟶ Y} {g : P ⟶ T} {p : Y ⟶ W} {h : T ⟶ W}
    [CategoricalFibration p] (sq : IsPullback f g p h) {d : J ⟶ P} {t : T _⦋0⦌}
    (hd : d ≫ g = const t) {θ : join J Δ[0] ⟶ Y} (hθ : join.inl _ _ ≫ θ = d ≫ f)
    (hθc : IsColimitCocone θ) (hθp : IsColimitCocone (θ ≫ p)) :
    ∃ ψ : join J Δ[0] ⟶ P, join.inl _ _ ≫ ψ = d ∧ IsColimitCocone ψ ∧ ψ ≫ g = const t ∧
      IsColimitCocone (ψ ≫ f) := by
  obtain ⟨l, hl, hld, hlq⟩ := exists_isColimitCocone_lift (p := p) hθ hθc hθp
    (isColimitCocone_const_of_isWeaklyContractible (h.app _ t))
    (by rw [Category.assoc, sq.w, reassoc_of% hd, comp_const, const_comp])
  let ψ : join J Δ[0] ⟶ P := sq.lift l (const t) (by rw [hlq, const_comp])
  have h₁ : ψ ≫ f = l := sq.lift_fst _ _ _
  have h₂ : ψ ≫ g = const t := sq.lift_snd _ _ _
  refine ⟨ψ, sq.hom_ext ?_ ?_, .of_isPullback sq (by rwa [h₁]) ?_ ?_, h₂, by rwa [h₁]⟩
  · rw [Category.assoc, h₁, hld]
  · rw [Category.assoc, h₂, hd, comp_const]
  · rw [h₂]
    exact isColimitCocone_const_of_isWeaklyContractible _
  · rw [reassoc_of% h₁, hlq]
    exact isColimitCocone_const_of_isWeaklyContractible _

/-- Postcomposition with a coCartesian fibration is a coCartesian fibration on functor
categories. -/
instance coCartesianFibration_ihom_map (q : X ⟶ B) [CoCartesianFibration q] (K : SSet.{u}) :
    CoCartesianFibration ((ihom K).map q) := by
  have h := ihomFamily.isPullback q (uncurry (𝟙 ((ihom K).obj B)))
  rw [curry_uncurry] at h
  have : IsIso (ihomFamily.toIhom q (uncurry (𝟙 ((ihom K).obj B)))) := h.isIso_fst_of_isIso
  have e : (ihom K).map q = inv (ihomFamily.toIhom q (uncurry (𝟙 ((ihom K).obj B)))) ≫
      ihomFamily.π q _ := by
    rw [IsIso.eq_inv_comp, h.w, Category.comp_id]
  rw [e]
  infer_instance

namespace ihomFamily

variable {q : X ⟶ B} {f : K ⊗ Z ⟶ B} [B.Quasicategory] [Z.Quasicategory] [CoCartesianFibration q]

omit [IsWeaklyContractible J] [CoCartesianFibration q] [B.Quasicategory] [Z.Quasicategory] in
private lemma toIhom_map {W : SSet.{u}} {d : W ⟶ ihomFamily q f} {z : Z _⦋0⦌}
    (h : d ≫ π q f = const z) :
    d ≫ toIhom q f ≫ (ihom K).map q = const ((curry f).app _ z) := by
  rw [(isPullback q f).w, reassoc_of% h, const_comp]

omit [IsWeaklyContractible J] [CoCartesianFibration q] [B.Quasicategory] [Z.Quasicategory] in
/-- The values of a family of functors with constant parameter lie in a fibre. -/
lemma evalAt_comp {W : SSet.{u}} {d : W ⟶ ihomFamily q f} {z : Z _⦋0⦌}
    (h : d ≫ π q f = const z) (k : K _⦋0⦌) :
    (d ≫ evalAt q f k) ≫ q = const (f.app _ (k, z)) := by
  rw [← toIhom_evalAt, Category.assoc, Category.assoc, ← ihom_map_evalAt,
    reassoc_of% toIhom_map h, const_comp, evalAt_app_curry_app]
  exact congrArg (fun k ↦ const (f.app _ (k, z))) (Prod.mk.inj (lift_id_const_app_zero k z)).2

/-- Pointwise colimits in a family of functors are colimits. -/
theorem isColimitCocone_of_forall_evalAt {ψ : join J Δ[0] ⟶ ihomFamily q f}
    {z : Z _⦋0⦌} (hz : ψ ≫ π q f = const z) (h : ∀ k, IsColimitCocone (ψ ≫ evalAt q f k)) :
    IsColimitCocone ψ := by
  have : X.Quasicategory := quasicategory_of_innerFibration q
  refine .of_isPullback (isPullback q f)
    (SSet.isColimitCocone_of_forall_evalAt _ fun k ↦ ?_) ?_ ?_
  · rw [Category.assoc, toIhom_evalAt]
    exact h k
  · rw [hz]
    exact isColimitCocone_const_of_isWeaklyContractible _
  · rw [toIhom_map hz]
    exact isColimitCocone_const_of_isWeaklyContractible _

/-- **Colimits in families of functors.** They exist, and are computed pointwise. -/
theorem exists_isColimitCocone_evalAt (hq : HasFiberwiseColimits J q) {z : Z _⦋0⦌}
    (d : J ⟶ ihomFamily q f) (hd : d ≫ π q f = const z) :
    ∃ ψ : join J Δ[0] ⟶ ihomFamily q f, join.inl _ _ ≫ ψ = d ∧
      IsColimitCocone ψ ∧ ψ ≫ π q f = const z ∧ ∀ k, IsColimitCocone (ψ ≫ evalAt q f k) := by
  have : X.Quasicategory := quasicategory_of_innerFibration q
  have hpt (k : K _⦋0⦌) : ∃ θ : join J Δ[0] ⟶ X,
      join.inl _ _ ≫ θ = (d ≫ toIhom q f) ≫ SSet.evalAt k X ∧ IsColimitCocone θ ∧
        IsColimitCocone (θ ≫ q) := by
    obtain ⟨θ, h₁, h₂, h₃⟩ := hq _ (d ≫ evalAt q f k) (evalAt_comp hd k)
    refine ⟨θ, by rw [h₁, Category.assoc, toIhom_evalAt], h₂, ?_⟩
    rw [h₃]
    exact isColimitCocone_const_of_isWeaklyContractible _
  obtain ⟨θ, hθ, hθc⟩ := (exists_isColimitCocone_iff (d ≫ toIhom q f)).2
    (coslice.exists_isColimit_of_forall_evalAt fun k ↦ (exists_isColimitCocone_iff _).1
      ((hpt k).imp fun _ h ↦ ⟨h.1, h.2.1⟩))
  have hev {θ : join J Δ[0] ⟶ (ihom K).obj X}
      (hθ : join.inl _ _ ≫ θ = d ≫ toIhom q f) (hθc : IsColimitCocone θ) (k) :
      IsColimitCocone (θ ≫ SSet.evalAt k X) := hθc.comp_evalAt
    (fun k ↦ by rw [hθ]; exact (hpt k).imp fun _ h ↦ ⟨h.1, h.2.1⟩) k
  have hθq : IsColimitCocone (θ ≫ (ihom K).map q) :=
    SSet.isColimitCocone_of_forall_evalAt _ fun k ↦ by
      obtain ⟨θ', h, hc, hp⟩ := hpt k
      rw [Category.assoc, ihom_map_evalAt, ← Category.assoc]
      exact hc.comp_of_comp (hev hθ hθc k) (by rw [h, reassoc_of% hθ, Category.assoc]) hp
  obtain ⟨ψ, h₁, h₂, h₃, h₄⟩ := exists_isColimitCocone_of_isPullback (isPullback q f) hd hθ hθc hθq
  refine ⟨ψ, h₁, h₂, h₃, fun k ↦ ?_⟩
  rw [← toIhom_evalAt, ← Category.assoc]
  exact hev (by rw [reassoc_of% h₁]) h₄ k

/-- The arrow of values at an edge `e` of `K`, for a family of functors. -/
private noncomputable def evalEdge {W : SSet.{u}} (ψ : W ⟶ ihomFamily q f) {k k' : K _⦋0⦌}
    (e : Edge k k') : W ⟶ (ihom Δ[1]).obj X :=
  curry (yonedaEquiv.symm e.edge ▷ _ ≫ K ◁ ψ ≫ ev q f)

omit [IsWeaklyContractible J] [CoCartesianFibration q] [B.Quasicategory] [Z.Quasicategory] in
private lemma evalEdge_evalAt {W : SSet.{u}} (ψ : W ⟶ ihomFamily q f) {k k' : K _⦋0⦌}
    (e : Edge k k') (s : (Δ[1] : SSet.{u}) _⦋0⦌) :
    evalEdge ψ e ≫ SSet.evalAt s X = ψ ≫ evalAt q f ((yonedaEquiv.symm e.edge).app _ s) := by
  rw [evalEdge, curry_evalAt, lift_whiskerRight_assoc, const_comp, comp_evalAt,
    lift_whiskerLeft_assoc, Category.id_comp]

omit [IsWeaklyContractible J] [CoCartesianFibration q] [B.Quasicategory] [Z.Quasicategory] in
private lemma evalEdge_map {W : SSet.{u}} {ψ : W ⟶ ihomFamily q f} {z : Z _⦋0⦌}
    (h : ψ ≫ π q f = const z) {k k' : K _⦋0⦌} (e : Edge k k') :
    evalEdge ψ e ≫ (ihom Δ[1]).map q =
      const ((curry (yonedaEquiv.symm e.edge ▷ Z ≫ f)).app _ z) := by
  rw [evalEdge, ← curry_natural_right, Category.assoc, Category.assoc, ev_comp,
    ← MonoidalCategory.whiskerLeft_comp_assoc, h, ← whisker_exchange_assoc, curry_natural_left,
    const_comp]

omit [IsWeaklyContractible J] [CoCartesianFibration q] [B.Quasicategory] [Z.Quasicategory] in
private lemma evalEdge_edge {W : SSet.{u}} (ψ : W ⟶ ihomFamily q f) {k k' : K _⦋0⦌}
    (e : Edge k k') (x : W _⦋0⦌) :
    yonedaEquiv (ihomObj₀Equiv _ _ ((evalEdge ψ e).app _ x)) =
      ((e.tensor (Edge.id (ψ.app _ x))).map (ev q f)).edge := by
  rw [ihomObj₀Equiv_app, evalEdge, uncurry_curry, lift_whiskerRight_assoc, Category.id_comp,
    lift_whiskerLeft_assoc, const_comp, yonedaEquiv_comp]
  let a : Δ[1] ⟶ K ⊗ ihomFamily q f :=
    CartesianMonoidalCategory.lift (yonedaEquiv.symm e.edge) (const (ψ.app _ x))
  have h₁ : (fst K (ihomFamily q f)).app _ (yonedaEquiv a) = e.edge := by
    rw [← yonedaEquiv_comp, lift_fst, Equiv.apply_symm_apply]
  have h₂ : (snd K (ihomFamily q f)).app _ (yonedaEquiv a) = yonedaEquiv (const (ψ.app _ x)) := by
    rw [← yonedaEquiv_comp, lift_snd]
  refine congrArg ((ev q f).app _) (Prod.ext ?_ ?_)
  · exact h₁
  · refine h₂.trans ?_
    exact (σ_zero_eq_yonedaEquiv_const _).symm

omit [Z.Quasicategory] in
/-- The colimit of a pointwise colimit cocone of functors which preserve marked edges preserves
marked edges. -/
private lemma preservesMarked_colimit {M : Set (K _⦋1⦌)}
    {ψ : join J Δ[0] ⟶ ihomFamily q f}
    {z : Z _⦋0⦌} (hz : ψ ≫ π q f = const z) (h : ∀ k, IsColimitCocone (ψ ≫ evalAt q f k))
    (hM : ∀ k, PreservesMarked M ((join.inl _ _ ≫ ψ).app _ k)) :
    PreservesMarked M (yonedaEquiv (join.inr _ _ ≫ ψ)) := by
  refine preservesMarked_iff.2 fun k k' e he ↦ ?_
  have := IsColimitCocone.isCoCartesian_of_isColimitCocone_evalAt (p := q) (ψ := evalEdge ψ e)
    (fun s ↦ by rw [evalEdge_evalAt]; exact h _) (evalEdge_map hz e) fun x ↦
      ((preservesMarked_iff.1 (hM x)) e he).of_edge_eq (evalEdge_edge ψ e _).symm
  refine this.of_edge_eq ?_
  rw [yonedaEquiv_comp, Edge.mk'_edge, evalEdge_edge, yonedaEquiv_comp]

end ihomFamily

namespace markedFamily

open ihomFamily

variable {q : X ⟶ B} {f : K ⊗ Z ⟶ B} [B.Quasicategory] [Z.Quasicategory] [CoCartesianFibration q]
  {M : Set (K _⦋1⦌)}

/-- Pointwise colimits of functors which preserve marked edges are colimits. -/
theorem isColimitCocone_of_forall_evalAt {ψ : join J Δ[0] ⟶ markedFamily q f M}
    {z : Z _⦋0⦌} (hz : ψ ≫ ι q f M ≫ π q f = const z)
    (h : ∀ k, IsColimitCocone (ψ ≫ ι q f M ≫ ihomFamily.evalAt q f k)) : IsColimitCocone ψ :=
  isColimitCocone_of_comp_fullEnhancedSubcategory_ι _ _
    (ihomFamily.isColimitCocone_of_forall_evalAt (by rwa [Category.assoc]) fun k ↦ by
      rw [Category.assoc]
      exact h k)

/-- **Colimits of functors which preserve marked edges.** They exist, and are computed
pointwise. -/
theorem exists_isColimitCocone_evalAt (hq : HasFiberwiseColimits J q) {z : Z _⦋0⦌}
    (d : J ⟶ markedFamily q f M) (hd : d ≫ ι q f M ≫ π q f = const z) :
    ∃ ψ : join J Δ[0] ⟶ markedFamily q f M, join.inl _ _ ≫ ψ = d ∧
      IsColimitCocone ψ ∧ ψ ≫ ι q f M ≫ π q f = const z ∧
        ∀ k, IsColimitCocone (ψ ≫ ι q f M ≫ ihomFamily.evalAt q f k) := by
  obtain ⟨ψ, hψd, -, hψz, hψk⟩ := ihomFamily.exists_isColimitCocone_evalAt hq (d ≫ ι q f M)
    (by rwa [Category.assoc])
  have hd' (k) : PreservesMarked M ((join.inl _ _ ≫ ψ).app _ k) := by
    rw [hψd]
    exact (mem_fullEnhancedSubcategory_obj_zero_iff _ _).1 (d.app _ k).property
  let ψ' : join J Δ[0] ⟶ markedFamily q f M :=
    Subcomplex.lift ψ ((range_le_fullEnhancedSubcategory_iff _ _).2 fun x ↦ by
      obtain ⟨k, rfl⟩ | ⟨y, rfl⟩ := join.exists_eq_inl_or_inr x
      · exact hd' k
      · have := preservesMarked_colimit hψz hψk hd'
        obtain rfl : yonedaEquiv (𝟙 _) = y :=
          yonedaEquiv.symm.injective (stdSimplex.isTerminalObj₀.hom_ext _ _)
        rwa [← Category.id_comp (join.inr _ _ ≫ ψ), yonedaEquiv_comp] at this)
  have hψ' : ψ' ≫ ι q f M = ψ := Subcomplex.lift_ι _ _
  have h₁ : ψ' ≫ ι q f M ≫ π q f = const z := by rw [reassoc_of% hψ', hψz]
  have h₂ (k) : IsColimitCocone (ψ' ≫ ι q f M ≫ ihomFamily.evalAt q f k) := by
    rw [reassoc_of% hψ']
    exact hψk k
  refine ⟨ψ', ?_, isColimitCocone_of_forall_evalAt h₁ h₂, h₁, h₂⟩
  rw [← cancel_mono (ι q f M), Category.assoc, hψ', hψd]

/-- Colimits of functors which preserve marked edges are pointwise colimits. -/
theorem isColimitCocone_comp_evalAt (hq : HasFiberwiseColimits J q)
    {ψ : join J Δ[0] ⟶ markedFamily q f M} (hψ : IsColimitCocone ψ) {z : Z _⦋0⦌}
    (hz : join.inl _ _ ≫ ψ ≫ ι q f M ≫ π q f = const z) (k : K _⦋0⦌) :
    IsColimitCocone (ψ ≫ ι q f M ≫ ihomFamily.evalAt q f k) := by
  have : X.Quasicategory := quasicategory_of_innerFibration q
  obtain ⟨ψ', h, hψ', -, h'⟩ := exists_isColimitCocone_evalAt hq (join.inl _ _ ≫ ψ)
    (by rwa [Category.assoc])
  exact hψ'.comp_of_comp hψ h (h' k)

/-- **Colimits relative to a restriction of functors.** -/
theorem hasFiberwiseColimits_restr (hq : HasFiberwiseColimits J q) (j : K' ⟶ K) [Mono j]
    {f' : K' ⊗ Z ⟶ B} (h : f' = j ▷ Z ≫ f) {M' : Set (K' _⦋1⦌)} (hj : ∀ e ∈ M', j.app _ e ∈ M) :
    HasFiberwiseColimits J (restr q j h hj) := by
  intro A d hd
  have hπ : restr q j h hj ≫ ι q f' M' ≫ π q f' = ι q f M ≫ π q f := by
    rw [restr_ι_assoc, restr_π]
  have hd' : d ≫ ι q f M ≫ π q f = const ((ι q f' M' ≫ π q f').app _ A) := by
    rw [← hπ, reassoc_of% hd, const_comp]
  obtain ⟨ψ, hψd, hψ, hψz, hψk⟩ := exists_isColimitCocone_evalAt hq d hd'
  obtain ⟨l, hl, hld, hlr⟩ := exists_isColimitCocone_lift (p := restr q j h hj) hψd hψ
    (isColimitCocone_of_forall_evalAt (z := (ι q f' M' ≫ π q f').app _ A)
      (by rw [Category.assoc, hπ, hψz]) fun k ↦ by
        rw [Category.assoc, restr_evalAt]
        exact hψk _)
    (isColimitCocone_const_of_isWeaklyContractible A) (by rw [comp_const, hd])
  exact ⟨l, hld, hl, hlr⟩

end markedFamily

end SSet
