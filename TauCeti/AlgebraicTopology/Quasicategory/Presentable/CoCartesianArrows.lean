/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Lifts
public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.EquivalentFunctors
public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.StrictEmbedding
import TauCeti.AlgebraicTopology.Quasicategory.CardinalFiltered.Sifted
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Families
import TauCeti.AlgebraicTopology.Quasicategory.Limit.ColimitCoconeEquivalence
import TauCeti.AlgebraicTopology.Quasicategory.Limit.SequenceNat
import TauCeti.AlgebraicTopology.Quasicategory.Limit.Shapes
import TauCeti.AlgebraicTopology.SimplicialSet.CardinalFiltered.WeaklyContractible

/-!
# Colimits of coCartesian arrows

Let `p : X ⟶ S` be a coCartesian fibration with `κ`-accessible fibres and `e : s ⟶ t` an edge
of `S`. The `p`-coCartesian arrows over `e` form a quasicategory `SSet.coCartesianArrows p e`, and
the source of an arrow defines a trivial fibration to the fibre over `s`. Let `g : X ⟶ E` be a
strict compact embedding. We show that the functor from coCartesian arrows over `e` to arrows of
`E` preserves `κ`-filtered colimits and sequential colimits of arrows with `κ`-compact sources.

## Main definitions

* `SSet.coCartesianArrows p e`: the coCartesian arrows over `e`.
* `SSet.coCartesianArrows.source`: the source of an arrow.
* `SSet.coCartesianArrows.toArrow`: the functor to the arrows of `E`.

## Main results

* `SSet.coCartesianArrows.rlp_source`: the source is a trivial fibration.
* `SSet.IsStrictCompactEmbedding.isColimitCocone_comp_toArrow`
* `SSet.IsStrictCompactEmbedding.isColimitCocone_comp_toArrow_of_infiniteSpine`

## References

* J. Lurie, *Higher Topos Theory*, Proposition 3.3.3.1 and §5.4.7.
-/

public section

universe w u

open CategoryTheory Limits MorphismProperty CartesianMonoidalCategory MonoidalClosed Opposite
  Simplicial MonoidalCategory

namespace SSet

variable {X S E : SSet.{u}} (p : X ⟶ S) {s t : S _⦋0⦌} (e : Edge s t) (g : X ⟶ E)

/-- The quasicategory of `p`-coCartesian arrows over `e`. -/
abbrev coCartesianArrows : (ihomOver p (yonedaEquiv.symm e.edge) : SSet).Subcomplex :=
  coCartesianLifts p (yonedaEquiv.symm e.edge)

namespace coCartesianArrows

/-- The source of a coCartesian arrow. -/
def source : (coCartesianArrows p e : SSet) ⟶ fiber p s :=
  coCartesianLifts.eval p (stdSimplex.obj₀Equiv.symm 0) e.yonedaEquiv_symm_edge_app_zero

/-- The target of a coCartesian arrow. -/
@[expose]
def target : (coCartesianArrows p e : SSet) ⟶ fiber p t :=
  coCartesianLifts.eval p (stdSimplex.obj₀Equiv.symm 1) e.yonedaEquiv_symm_edge_app_one

/-- A coCartesian arrow is determined by its source up to a contractible choice. -/
theorem rlp_source [CoCartesianFibration p] [S.Quasicategory] :
    (monomorphisms SSet.{u}).rlp (source p e) :=
  coCartesianLifts.rlp_eval (stdSimplex.contraction 1).h (stdSimplex.contraction 1).h₀
    (stdSimplex.contraction 1).h₁ (stdSimplex.lift_const_zero_contraction_h 1 _) _

/-- The target of a coCartesian arrow is the transport of its source. -/
theorem equivalentFunctors_target [CoCartesianFibration p] (T : CoCartesianTransport p e) :
    EquivalentFunctors (source p e ≫ T.functor) (target p e) := by
  have hq : ∀ b, (fiber p b : SSet).Quasicategory := inferInstance
  let e₀₁ : Edge (stdSimplex.obj₀Equiv.symm 0 : (Δ[1] : SSet.{u}) _⦋0⦌)
      (stdSimplex.obj₀Equiv.symm 1) :=
    Edge.mk (yonedaEquiv (𝟙 Δ[1])) (by ext a; fin_cases a; rfl) (by ext a; fin_cases a; rfl)
  refine EquivalentFunctors.iff_exists_edge.2
    (coCartesianLifts.exists_isEquivalence_eval e₀₁ (e' := e) ?_ _ _ T)
  change (yonedaEquiv.symm e.edge).app _ (yonedaEquiv (𝟙 Δ[1])) = _
  rw [← yonedaEquiv_comp, Category.id_comp, Equiv.apply_symm_apply]

/-- The functor from the coCartesian arrows over `e` to the arrows of `E` induced by a functor
`g : X ⟶ E`. -/
def toArrow : (coCartesianArrows p e : SSet) ⟶ (ihom Δ[1]).obj E :=
  curry (coCartesianLifts.universal p _ ≫ g)

/-- The arrows of `E` given by a family of coCartesian arrows. -/
lemma uncurry_comp_toArrow {Z : SSet.{u}} (f : Z ⟶ coCartesianArrows p e) :
    uncurry (f ≫ toArrow p e g) = (coCartesianLifts.homEquiv f).val ≫ g := by
  rw [toArrow, uncurry_natural_left, uncurry_curry, coCartesianLifts.homEquiv_coe, Category.assoc]

/-- The arrow of `E` underlying a coCartesian arrow. -/
lemma toArrow_app (A : (coCartesianArrows p e : SSet) _⦋0⦌) :
    (toArrow p e g).app _ A = (ihomObj₀Equiv _ _).symm ((lift (𝟙 _) (const A) ≫
      coCartesianLifts.universal p (yonedaEquiv.symm e.edge)) ≫ g) := by
  rw [Equiv.eq_symm_apply, ihomObj₀Equiv_app, toArrow, uncurry_curry, Category.assoc]

/-- The object of `X` underlying the source of a coCartesian arrow. -/
lemma source_app_coe (A : (coCartesianArrows p e : SSet) _⦋0⦌) :
    ((source p e).app _ A).val = (lift (𝟙 _) (const A) ≫
      coCartesianLifts.universal p (yonedaEquiv.symm e.edge)).app _
        (stdSimplex.obj₀Equiv.symm 0) := by
  refine (congrArg (fun f ↦ f.app (op ⦋0⦌) A) (coCartesianLifts.eval_ι (q := p)
    (stdSimplex.obj₀Equiv.symm 0) e.yonedaEquiv_symm_edge_app_zero)).trans ?_
  rw [NatTrans.comp_app_apply, NatTrans.comp_app_apply]
  congr 1
  rw [lift_id_const_app_zero]
  have h := congrArg (fun k ↦ k.app (op ⦋0⦌) A) (lift_fst
    (const (stdSimplex.obj₀Equiv.symm 0) : (coCartesianArrows p e : SSet) ⟶ Δ[1]) (𝟙 _))
  have h' := congrArg (fun k ↦ k.app (op ⦋0⦌) A) (lift_snd
    (const (stdSimplex.obj₀Equiv.symm 0) : (coCartesianArrows p e : SSet) ⟶ Δ[1]) (𝟙 _))
  simp only [NatTrans.comp_app] at h h'
  exact Prod.ext (h.trans (by simp [const_app, SimplexCategory.const_eq_id])) h'

lemma toArrow_evalAt_zero : toArrow p e g ≫ evalAt (stdSimplex.obj₀Equiv.symm 0) E =
    source p e ≫ (fiber p s).ι ≫ g := by
  rw [toArrow, curry_evalAt, source, ← Category.assoc, ← Category.assoc, coCartesianLifts.eval_ι]

lemma toArrow_evalAt_one : toArrow p e g ≫ evalAt (stdSimplex.obj₀Equiv.symm 1) E =
    target p e ≫ (fiber p t).ι ≫ g := by
  rw [toArrow, curry_evalAt, target, ← Category.assoc, ← Category.assoc, coCartesianLifts.eval_ι]

end coCartesianArrows

namespace IsStrictCompactEmbedding

open coCartesianArrows

variable {κ : Cardinal.{w}} {p e g} [CoCartesianFibration p] [E.Quasicategory]

/-- A cocone of coCartesian arrows is a colimit cocone in the arrows of `E` if the cocones of its
sources and of the transports of its sources are colimit cocones in `E`. -/
private lemma isColimitCocone_comp_toArrow_aux (T : CoCartesianTransport p e) {K : SSet.{u}}
    {φ : join K Δ[0] ⟶ (coCartesianArrows p e : SSet)}
    (h₀ : IsColimitCocone ((φ ≫ source p e) ≫ (fiber p s).ι ≫ g))
    (h₁ : IsColimitCocone (((φ ≫ source p e) ≫ T.functor) ≫ (fiber p t).ι ≫ g)) :
    IsColimitCocone (φ ≫ toArrow p e g) := by
  refine isColimitCocone_of_forall_evalAt (Y := E) _ fun i ↦ ?_
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective i
  fin_cases i
  · change IsColimitCocone (_ ≫ evalAt (stdSimplex.obj₀Equiv.symm 0) E)
    rwa [Category.assoc, toArrow_evalAt_zero, ← Category.assoc]
  · change IsColimitCocone (_ ≫ evalAt (stdSimplex.obj₀Equiv.symm 1) E)
    rw [Category.assoc, toArrow_evalAt_one, ← Category.assoc]
    obtain ⟨a, ha⟩ := EquivalentFunctors.iff_exists_edge.1
      (((equivalentFunctors_target p e T).comp_left φ).comp_right ((fiber p t).ι ≫ g))
    refine (isColimitCocone_iff_of_isEquivalence ha).1 ?_
    rwa [← Category.assoc φ]

/-- The functor from coCartesian arrows to arrows of `E` preserves `κ`-filtered colimits. -/
theorem isColimitCocone_comp_toArrow (hg : IsStrictCompactEmbedding κ p g)
    (hp : HasAccessibleFibers κ p) (hκ : κ.IsRegular) {K : SSet.{u}} [K.Quasicategory]
    [Small.{w} (Σ n : ℕ, K _⦋n⦌)] [K.IsCardinalFiltered κ]
    {φ : join K Δ[0] ⟶ (coCartesianArrows p e : SSet)} (hφ : IsColimitCocone (φ ≫ source p e)) :
    IsColimitCocone (φ ≫ toArrow p e g) := by
  obtain ⟨T⟩ := CoCartesianFibration.exists_transport p e
  have : IsSifted K := IsCardinalFiltered.isSifted hκ K
  have : IsWeaklyContractible K :=
    IsCardinalFiltered.isWeaklyContractible (κ := κ) hκ.aleph0_le
  exact isColimitCocone_comp_toArrow_aux T (hg.isColimitCocone_comp hφ)
    (hg.isColimitCocone_comp (hp.isColimitCocone_comp T hφ))

/-- The functor from coCartesian arrows to arrows of `E` preserves colimits of sequences of arrows
with `κ`-compact sources. -/
theorem isColimitCocone_comp_toArrow_of_infiniteSpine (hg : IsStrictCompactEmbedding κ p g)
    (hp : HasAccessibleFibers κ p) {φ : join infiniteSpine Δ[0] ⟶ (coCartesianArrows p e : SSet)}
    (hφ : IsColimitCocone (φ ≫ source p e))
    (h : ∀ k, IsCardinalCompact ((join.inl _ _ ≫ φ ≫ source p e).app _ k) κ) :
    IsColimitCocone (φ ≫ toArrow p e g) := by
  obtain ⟨T⟩ := CoCartesianFibration.exists_transport p e
  refine isColimitCocone_comp_toArrow_aux T (hg.isColimitCocone_comp_of_infiniteSpine hφ h)
    (hg.isColimitCocone_comp_of_infiniteSpine ?_ fun k ↦ ?_)
  · exact hp.isColimitCocone_comp_of_infiniteSpine T hφ
  · rw [← Category.assoc, NatTrans.comp_app_apply]
    exact hp.isCardinalCompact_app T _ (h k)

end IsStrictCompactEmbedding

end SSet
