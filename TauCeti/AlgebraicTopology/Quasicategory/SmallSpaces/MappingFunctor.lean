/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.EquivalentFunctors
public import TauCeti.AlgebraicTopology.Quasicategory.EquivalenceFrom
public import TauCeti.AlgebraicTopology.Quasicategory.HasLimits
public import TauCeti.AlgebraicTopology.Quasicategory.SmallSpaces.NaturalTransformation
public import TauCeti.AlgebraicTopology.Quasicategory.SmallSpaces.Yoneda
import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.Limit
import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.UniversalArrow
import TauCeti.AlgebraicTopology.Quasicategory.Limit.Edge
import TauCeti.AlgebraicTopology.Quasicategory.LocallySmall.Op
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.Copower
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.Limits
import TauCeti.AlgebraicTopology.Quasicategory.RightFibration.TerminalComparison
import TauCeti.AlgebraicTopology.Quasicategory.SmallSpaces.FiberwiseEquivalence
import TauCeti.AlgebraicTopology.Quasicategory.SmallSpaces.Presentable
import TauCeti.AlgebraicTopology.Quasicategory.SmallSpaces.Representable
import TauCeti.AlgebraicTopology.Quasicategory.SmallSpaces.RestrictedYoneda
import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.Op

/-!
# The functor of maps into a presheaf of spaces

Let `A` be a small quasicategory, `y : A ⟶ P(A)` the Yoneda embedding and `φ` a presheaf of spaces
on `A`. We construct the functor `M = Map(-, φ)` from `P(A)ᵒᵖ` to spaces and show that its
restriction along `y` is equivalent to `φ`. It preserves small limits, so that it is the extension
of `φ` which takes colimits of presheaves to limits of spaces.

## Main results

* `SSet.yonedaEmbedding.exists_mapping_functor`: the functor `M`.

## References

* J. Lurie, *Higher Topos Theory*, Section 5.1.3 and Theorem 5.1.5.6.
-/

public section

universe w

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory

namespace SSet

open smallSpaces twistedArrow HomotopyCategory

/-- The universal left fibration over the quasicategory of spaces has an initial vertex over a
space whose left fibration over the point is an isomorphism. -/
lemma smallSpaces.exists_isInitialVertex_universalTotal (x : smallSpaces.{w} _⦋0⦌)
    (hx : IsIso (fibration (const x : Δ[0] ⟶ smallSpaces.{w})).proj) :
    ∃ u : universalTotal.{w} _⦋0⦌, universalProj.app _ u = x ∧ IsInitialVertex u := by
  let S := smallSpaces.{w}
  let φ : Δ[0] ⟶ S := const x
  let a : Δ[0] _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let r := (inv (fibration φ).proj).app _ a
  have hr : (fibration φ).proj.app _ r = a := by
    rw [← NatTrans.comp_app_apply, IsIso.inv_hom_id]
    rfl
  have hr' : IsInitialVertex r := isInitialVertex_of_isTerminal
    (stdSimplex.isTerminalObj₀.ofIso (asIso (fibration φ).proj).symm) _
  have hφ : universalProj.app _ ((totalMap φ (𝟙 S) (Category.comp_id _)).app _ r) = x := by
    rw [← NatTrans.comp_app_apply, totalMap_proj, NatTrans.comp_app_apply, hr]
    simp [φ, SSet.const]
  have sq := isPullback_totalMap (evalAt a S) (𝟙 S) (Category.comp_id _)
  have : IsIso (evalAt a S) := isIso_evalAt_of_isTerminal stdSimplex.isTerminalObj₀ a S
  have := sq.isIso_fst_of_isIso
  obtain ⟨v, hv, hv'⟩ := ((Limits.Types.isPullback_iff _ _ _ _).1
    (sq.map ((CategoryTheory.evaluation _ _).obj (op ⦋0⦌)))).2.2
      ((totalMap φ (𝟙 S) (Category.comp_id _)).app _ r) ((ihomObj₀Equiv _ _).symm φ) (by
        refine hφ.trans ((evalAt_app_ihomObj₀Equiv_symm a φ).trans ?_).symm
        simp [φ, SSet.const])
  have hv₀ := isInitialVertex_of_isInitialVertex φ a hr' hr hv'
    (congrArg (fun y ↦ y.val.2) hv)
  refine ⟨_, hφ, ?_⟩
  rw [← hv]
  exact (isInitialVertex_iff_of_iso
    (asIso (totalMap (evalAt a S) (𝟙 S) (Category.comp_id _))) v).2 hv₀

namespace yonedaEmbedding

variable {A : SSet.{w + 1}} [Quasicategory A] [Small.{w} (Σ n : ℕ, A _⦋n⦌)]

/-- A functor `M` on `P(A)ᵒᵖ` which is corepresented by `φ` restricts to `φ` along the Yoneda
embedding. -/
private lemma equivalentFunctors_of_isInitialVertex (φ : A.op ⟶ smallSpaces.{w})
    (M : (presheaves A).op ⟶ smallSpaces.{w}) {x : smallSpaces.{w} _⦋0⦌}
    {u : universalTotal.{w} _⦋0⦌} (hu : universalProj.app _ u = x) (hu' : IsInitialVertex u)
    {z : (comma M x) _⦋0⦌} (hz : IsInitialVertex z)
    (hzφ : (comma.π M x).app _ z = opObjEquiv.symm ((ihomObj₀Equiv _ _).symm φ)) :
    EquivalentFunctors φ (opFunctor.map (yonedaEmbedding A) ≫ M) := by
  let P : SSet := presheaves A
  let o : P.op.op ≅ P := opFunctorCompOpFunctorIso.app P
  let p : (comma M x).op ⟶ P := opFunctor.map (comma.π M x) ≫ o.hom
  have : RightFibration p := inferInstance
  obtain ⟨θ, sq, hθ⟩ := exists_fiberwise_of_isTerminalVertex φ p
    (t := opObjEquiv.symm z) ((isInitialVertex_iff_isTerminalVertex_op z).1 hz)
    (congrArg opObjEquiv hzφ)
  let ρ := (fibration φ).proj
  let K : SSet := (fibration φ).total
  let q : ((comma M x).op).op ⟶ P.op := opFunctor.map p
  -- The square of left fibrations opposite to `sq`.
  have s₀ : IsPullback (opFunctorCompOpFunctorIso.app K).inv ρ (opFunctor.map (opProj ρ))
      (𝟙 A.op) := .of_horiz_isIso ⟨rfl⟩
  have s₂ : IsPullback (opFunctorCompOpFunctorIso.app (comma M x)).hom q (comma.π M x)
      (𝟙 P.op) := .of_horiz_isIso ⟨rfl⟩
  have s₃ := (comma.isPullback M x).flip
  -- Compare the coslice under `x` with the universal left fibration.
  have hid := coslice.isInitialVertex_idVertex x
  have sqζ : CommSq (const u) (const (coslice.idVertex x) : Δ[0] ⟶ _) universalProj
      (coslice.π (const x)) :=
    ⟨by rw [const_comp, const_comp, hu, coslice.π_app_idVertex]⟩
  have := hid.leftAnodyneExtensions_const.hasLiftingProperty universalProj.{w}
  have hζ : sqζ.lift.app _ (coslice.idVertex x) = u := by
    have h := sqζ.fac_left
    rw [const_comp] at h
    have h' := congrArg yonedaEquiv h
    rwa [yonedaEquiv_const, yonedaEquiv_const] at h'
  have s₄ : CommSq sqζ.lift (coslice.π (const x)) universalProj (𝟙 _) :=
    ⟨by rw [sqζ.fac_right, Category.comp_id]⟩
  have h₄ : s₄.IsFiberwiseEquivalence := fun s ↦ by
    rw [fiber.mapOfCommSq_eq_map]
    exact LeftFibration.isWeakHomotopyEquivalence_fiber_map_of_isInitialVertex _ hid
      (by rw [hζ]; exact hu') s
  have key := (CommSq.IsFiberwiseEquivalence.of_isPullback s₀).horiz_comp
    ((CommSq.IsFiberwiseEquivalence.op (sq := sq) hθ).horiz_comp
      ((CommSq.IsFiberwiseEquivalence.of_isPullback s₂).horiz_comp
        ((CommSq.IsFiberwiseEquivalence.of_isPullback s₃).horiz_comp h₄)))
  let ψ : A.op ⟶ smallSpaces.{w} := opFunctor.map (yonedaEmbedding A) ≫ M
  have sqψ := isPullback_totalMap ψ (𝟙 _) (Category.comp_id _)
  let θ' : K ⟶ (fibration ψ).total := sqψ.lift _ ρ (by
    refine (CommSq.horiz_comp s₀.toCommSq ((sq.map opFunctor).horiz_comp
      (s₂.toCommSq.horiz_comp (s₃.toCommSq.horiz_comp s₄)))).w.trans ?_
    simp [ψ])
  have hθ' : θ' ≫ (fibration ψ).proj = ρ := sqψ.lift_snd _ _ _
  have s₅ : CommSq θ' ρ (fibration ψ).proj (𝟙 A.op) := ⟨by rw [hθ', Category.comp_id]⟩
  have h₅ : s₅.IsFiberwiseEquivalence :=
    CommSq.IsFiberwiseEquivalence.of_horiz_comp (sq' := sqψ) key (sqψ.lift_fst _ _ _) (by simp [ψ])
  refine equivalentFunctors_of_fiber θ' hθ' fun s ↦ ?_
  have := h₅ s
  rwa [fiber.mapOfCommSq_eq_map] at this

/-- **The functor of maps into a presheaf.** For every presheaf of spaces `φ` on a small
quasicategory `A` there is a functor `M` from the opposite of the quasicategory of presheaves to
spaces, which preserves small limits, restricts to `φ` along the Yoneda embedding, and takes an edge
to an equivalence exactly when the edge is an equivalence as seen from `φ`. -/
theorem exists_mapping_functor (φ : A.op ⟶ smallSpaces.{w}) :
    ∃ M : (presheaves A).op ⟶ smallSpaces.{w}, PreservesLimitsOfSize.{w, w + 1} M ∧
      EquivalentFunctors (opFunctor.map (yonedaEmbedding A) ≫ M) φ ∧
      ∀ ⦃v v' : (presheaves A).op _⦋0⦌⦄ (e : Edge v v'), (e.map M).IsEquivalence ↔
        e.IsEquivalenceFrom (opObjEquiv.symm ((ihomObj₀Equiv A.op smallSpaces.{w}).symm φ)) := by
  let D : QCat.{w + 1} := ⟨(presheaves A).op, inferInstance⟩
  have : HasLimitsOfSize.{w, w + 1} (presheaves A) := inferInstance
  obtain ⟨x, T, M, hx, -, hx', ⟨adj⟩, ⟨a⟩⟩ := exists_copower_adjunction D
    (opObjEquiv.symm ((ihomObj₀Equiv A.op smallSpaces.{w}).symm φ))
  obtain ⟨u, hu, hu'⟩ := exists_isInitialVertex_universalTotal x hx
  obtain ⟨z, hz, hzx⟩ := adj.exists_isInitialVertex_comma x
  let φ' : A.op ⟶ smallSpaces.{w} := ihomObj₀Equiv _ _ (opObjEquiv (T.hom.app _ x))
  have hφ' : EquivalentFunctors φ' φ := by
    have h : T.hom.app _ x = opObjEquiv.symm ((ihomObj₀Equiv _ _).symm φ') := by
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    obtain ⟨e, he⟩ := nonempty_iso_mk_iff.1 ⟨a.symm⟩
    refine EquivalentFunctors.iff_exists_edge.2 ⟨Edge.opEquiv.symm (e.ofEq rfl h), ?_⟩
    rw [← Edge.isEquivalence_opEquiv_iff, Equiv.apply_symm_apply, Edge.isEquivalence_ofEq_iff]
    exact he
  refine ⟨M.hom, adj.rightAdjoint_preservesLimits, ?_, fun v v' e ↦ ?_⟩
  · refine (equivalentFunctors_of_isInitialVertex φ' M.hom hu hu' hz ?_).symm.trans hφ'
    rw [hzx, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  · refine Iff.trans ?_ (Edge.isEquivalenceFrom_iff_of_iso e a)
    refine Iff.trans ?_ (Edge.isEquivalenceFrom_iff_of_adjunction adj e x).symm
    exact ⟨fun h ↦ h.isEquivalenceFrom x, fun h ↦ hx'.isEquivalence _ h⟩

end yonedaEmbedding

end SSet
