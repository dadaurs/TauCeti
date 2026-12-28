/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Families
public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.PushforwardFamily
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Composition
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Equivalence
public import TauCeti.AlgebraicTopology.Quasicategory.HomotopyComponent
import TauCeti.AlgebraicTopology.SimplicialSet.Homotopy.OfEdge
import TauCeti.AlgebraicTopology.SimplicialSet.Homotopy.Op
import TauCeti.AlgebraicTopology.SimplicialSet.WeaklyContractible

/-!
# Existence of Cartesian pullbacks of families

Let `p : X ⟶ S` be a Cartesian fibration, `e : s ⟶ t` an edge of `S` and `v : A ⟶ X` a family of
objects in the fibre over `t`. Then there is a family `u` in the fibre over `s` with a homotopy from
`u` to `v` over `e` whose components are `p`-Cartesian. This is dual to the existence of coCartesian
pushforwards, and is deduced from it by passing to opposites.

## Main statements

* `SSet.IsPushforward.op`: the opposite of a pushforward is a pullback for the opposite map.
* `SSet.IsPullbackFamily.of_isEquivalence`: pullbacks of families are invariant under equivalence.
* `SSet.IsPushforward.of_isPullback`, `SSet.IsPullbackFamily.of_isPullback`: pushforwards and
  pullbacks of families in a base change.
* `SSet.CartesianFibration.exists_isPullbackFamily`: existence of pullbacks of families.
* `SSet.CartesianFibration.exists_fiberMap`: the pullback functor between the fibres.
-/

public section

universe u

open CategoryTheory CartesianMonoidalCategory MonoidalCategory MonoidalClosed Simplicial

namespace SSet

variable {X S A : SSet.{u}} {p : X ⟶ S} {e : S _⦋1⦌} {u v : A ⟶ X}

/-- The opposite of a pushforward of a family is a pullback for the opposite map. -/
theorem IsPushforward.op (h : IsPushforward p e u v) :
    IsPullbackFamily (opFunctor.map p) (opObjEquiv.symm e) (opFunctor.map v) (opFunctor.map u) := by
  obtain ⟨H, hp, hc⟩ := h
  refine ⟨H.op, ?_, fun a ↦ ?_⟩
  · rw [Homotopy.op_h]
    have h' : opFunctor.map H.h ≫ opFunctor.map p =
        opFunctor.map (snd A Δ[1]) ≫ opFunctor.map (yonedaEquiv.symm e) := by
      rw [← opFunctor.map_comp, hp, opFunctor.map_comp]
    -- The composites pass through `(A ⊗ Δ[1]).op`, which is by definition `A.op ⊗ Δ[1].op`.
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h').trans ?_)
    exact (whiskerLeft_snd_assoc _ _ _).trans (congrArg (snd _ _ ≫ ·)
      (stdSimplex.opIso_inv_comp_opFunctor_map_yonedaEquiv_symm _))
  · rw [Homotopy.component_op]
    exact ((Edge.isCoCartesian_iff_isCartesian_opEquiv _ _).1 (hc _)).of_edge_eq
      ((Edge.opEquiv_edge _).trans (Edge.op_edge _).symm)

/-- Pullbacks of families can be computed after an isomorphism of maps. -/
theorem IsPullbackFamily.of_iso {X' S' : SSet.{u}} {p' : X' ⟶ S'} {i : X ⟶ X'} [IsIso i]
    {j : S ⟶ S'} [IsIso j] (sq : CommSq i p p' j)
    (h : IsPullbackFamily p' (j.app _ e) (u ≫ i) (v ≫ i)) : IsPullbackFamily p e u v := by
  obtain ⟨H, hp, hc⟩ := h
  have sq' : CommSq (inv i) p' p (inv j) := ⟨by simp [← sq.w]⟩
  let K : Homotopy u v := .mk' (H.h ≫ inv i) (by simp) (by simp)
  refine ⟨K, ?_, fun a ↦ ?_⟩
  · rw [Homotopy.mk'_h, Category.assoc, sq'.w, reassoc_of% hp, ← yonedaEquiv_symm_comp]
    simp
  · refine ((Edge.isCartesian_map_iff_of_iso (i := asIso (inv i)) (j := asIso (inv j)) sq' _).2
      (hc a)).of_edge_eq ?_
    rw [Edge.map_edge, Homotopy.component_edge, Homotopy.component_edge, Homotopy.mk'_h,
      ← yonedaEquiv_comp, Category.assoc]
    rfl

/-- A family of objects of the fibre which is equivalent to a pullback of a family is a pullback of
that family. -/
theorem IsPullbackFamily.of_isEquivalence [Quasicategory S] [InnerFibration p] {s : S _⦋0⦌}
    (hs : S.δ 1 e = s) {w w' : A ⟶ (fiber p s : SSet)}
    (h : IsPullbackFamily p e (w ≫ (fiber p s).ι) v)
    {α : Edge ((ihomObj₀Equiv _ _).symm w') ((ihomObj₀Equiv _ _).symm w)} (hα : α.IsEquivalence) :
    IsPullbackFamily p e (w' ≫ (fiber p s).ι) v := by
  subst hs
  have := quasicategory_of_innerFibration p
  obtain ⟨H, hp, hc⟩ := h
  obtain ⟨J, hJ⟩ := Homotopy.exists_of_isEquivalence α hα
  let J' := J.postcomp (fiber p _).ι
  let c := Edge.CompStruct.idComp (Edge.mk' e)
  have hJ' (x : A _⦋0⦌) : (J'.component x).IsCartesian p := by
    rw [Homotopy.component_postcomp]
    exact ((hJ x).map _).isCartesian p
  -- Compose the two homotopies over the degenerate triangle of the base.
  obtain ⟨G, d, hd⟩ := InnerFibration.exists_compStruct ((ihom A).map p)
    (yonedaEquiv (curry (snd _ _ ≫ yonedaEquiv.symm c.simplex)))
    ((ihomEdgeEquiv _ _).symm J') ((ihomEdgeEquiv _ _).symm H)
    (by
      rw [δ_yonedaEquiv_curry_snd_comp_yonedaEquiv_symm, c.d₂,
        ihom_map_app_ihomEdgeEquiv_symm_edge, Homotopy.postcomp_h,
        Category.assoc, fiber.ι_comp, comp_const, Edge.id_edge]
      exact congrArg (fun f ↦ yonedaEquiv (curry (snd A Δ[1] ≫ f)))
        (yonedaEquiv.symm_apply_eq.2 (yonedaEquiv_const_one _).symm))
    (by
      rw [δ_yonedaEquiv_curry_snd_comp_yonedaEquiv_symm, c.d₀,
        ihom_map_app_ihomEdgeEquiv_symm_edge, hp, Edge.mk'_edge])
  obtain ⟨K, rfl⟩ := (ihomEdgeEquiv _ _).symm.surjective G
  refine ⟨K, ?_, fun x ↦ ?_⟩
  · have h := δ_naturality_apply ((ihom A).map p) 1 d.simplex
    rw [hd, d.d₁, δ_yonedaEquiv_curry_snd_comp_yonedaEquiv_symm, c.d₁,
      ihom_map_app_ihomEdgeEquiv_symm_edge] at h
    exact curry_injective (yonedaEquiv.injective h)
  · have h₁ : (((ihomEdgeEquiv _ _).symm J').map (evalAt x X)).IsCartesian p :=
      (hJ' x).of_edge_eq (by rw [ihomEdgeEquiv_symm_map_evalAt_edge, Homotopy.component_edge])
    have h₂ : (((ihomEdgeEquiv _ _).symm H).map (evalAt x X)).IsCartesian p :=
      (hc x).of_edge_eq (by rw [ihomEdgeEquiv_symm_map_evalAt_edge, Homotopy.component_edge])
    exact (h₁.of_compStruct h₂ (d.map (evalAt x X))).of_edge_eq
      (by rw [ihomEdgeEquiv_symm_map_evalAt_edge, Homotopy.component_edge])

section isPullback

variable {X' S' : SSet.{u}} {t : X' ⟶ X} {p' : X' ⟶ S'} {b : S' ⟶ S} {e' : S' _⦋1⦌}
  {u' v' : A ⟶ X'}

/-- A homotopy over an edge lifts to a base change. -/
private lemma exists_homotopy_of_isPullback (sq : IsPullback t p' p b)
    (hu : u' ≫ p' = const (S'.δ 1 e')) (hv : v' ≫ p' = const (S'.δ 0 e'))
    (H : Homotopy (u' ≫ t) (v' ≫ t)) (hH : H.h ≫ p = snd _ _ ≫ yonedaEquiv.symm (b.app _ e')) :
    ∃ H' : Homotopy u' v', H'.h ≫ p' = snd _ _ ≫ yonedaEquiv.symm e' ∧ H'.postcomp t = H := by
  have hw : H.h ≫ p = (snd _ _ ≫ yonedaEquiv.symm e') ≫ b := by
    rw [hH, Category.assoc, yonedaEquiv_symm_comp]
  refine ⟨.mk' (sq.lift H.h (snd _ _ ≫ yonedaEquiv.symm e') hw) (sq.hom_ext ?_ ?_)
    (sq.hom_ext ?_ ?_), ?_, ?_⟩
  · rw [Category.assoc, sq.lift_fst, H.h₀]
  · rw [Category.assoc, sq.lift_snd, hu]
    exact Edge.ι₀_snd_yonedaEquiv_symm_edge (Edge.mk' e')
  · rw [Category.assoc, sq.lift_fst, H.h₁]
  · rw [Category.assoc, sq.lift_snd, hv]
    exact Edge.ι₁_snd_yonedaEquiv_symm_edge (Edge.mk' e')
  · rw [Homotopy.mk'_h, sq.lift_snd]
  · apply RelativeMorphism.Homotopy.ext
    rw [Homotopy.postcomp_h, Homotopy.mk'_h, sq.lift_fst]

/-- Pushforwards of families in a base change can be tested in the original fibration. -/
theorem IsPushforward.of_isPullback (sq : IsPullback t p' p b)
    (hu : u' ≫ p' = const (S'.δ 1 e')) (hv : v' ≫ p' = const (S'.δ 0 e'))
    (h : IsPushforward p (b.app _ e') (u' ≫ t) (v' ≫ t)) : IsPushforward p' e' u' v' := by
  obtain ⟨H, hH, hc⟩ := h
  obtain ⟨H', hH', rfl⟩ := exists_homotopy_of_isPullback sq hu hv H hH
  exact ⟨H', hH', fun a ↦ .of_isPullback sq (by rw [← Homotopy.component_postcomp]; exact hc a)⟩

/-- Pullbacks of families in a base change can be tested in the original fibration. -/
theorem IsPullbackFamily.of_isPullback (sq : IsPullback t p' p b)
    (hu : u' ≫ p' = const (S'.δ 1 e')) (hv : v' ≫ p' = const (S'.δ 0 e'))
    (h : IsPullbackFamily p (b.app _ e') (u' ≫ t) (v' ≫ t)) : IsPullbackFamily p' e' u' v' := by
  obtain ⟨H, hH, hc⟩ := h
  obtain ⟨H', hH', rfl⟩ := exists_homotopy_of_isPullback sq hu hv H hH
  exact ⟨H', hH', fun a ↦ .of_isPullback sq (by rw [← Homotopy.component_postcomp]; exact hc a)⟩

end isPullback

/-- **Families of objects can be pulled back along edges of the base of a Cartesian
fibration.** -/
theorem CartesianFibration.exists_isPullbackFamily (p : X ⟶ S) [CartesianFibration p]
    {s t : S _⦋0⦌} (e : Edge s t) (v : A ⟶ X) (hv : v ≫ p = const t) :
    ∃ u : A ⟶ X, IsPullbackFamily p e.edge u v := by
  obtain ⟨H, h₀, hp, hc⟩ := CoCartesianFibration.exists_lift_homotopy (opFunctor.map p)
    (opFunctor.map v) (snd _ _ ≫ yonedaEquiv.symm (Edge.opEquiv e).edge) (by
      rw [Edge.ι₀_snd_yonedaEquiv_symm_edge, ← opFunctor.map_comp, hv]
      rfl)
  have h : IsPushforward (opFunctor.map p) (opObjEquiv.symm e.edge) (opFunctor.map v) (ι₁ ≫ H) :=
    ⟨.mk' H h₀ rfl, by rw [Homotopy.mk'_h, hp, Edge.opEquiv_edge],
      fun a ↦ (hc a).of_edge_eq (by rw [Homotopy.component_edge]; rfl)⟩
  let i (Z : SSet.{u}) : Z ≅ Z.op.op := opFunctorCompOpFunctorIso.symm.app Z
  refine ⟨(i A).hom ≫ opFunctor.map (ι₁ ≫ H) ≫ (i X).inv,
    .of_iso (i := (i X).hom) (j := (i S).hom) (p' := opFunctor.map (opFunctor.map p))
      ⟨(opFunctorCompOpFunctorIso.inv.naturality p).symm⟩ ?_⟩
  have := h.op.precomp (i A).hom
  rw [show v ≫ (i X).hom = (i A).hom ≫ opFunctor.map (opFunctor.map v) from
    opFunctorCompOpFunctorIso.inv.naturality v]
  refine Eq.subst (motive := fun x ↦ IsPullbackFamily _ x _ _)
    (opFunctorCompOpFunctorIso_inv_app_app_hom_apply S _ e.edge).symm ?_
  simpa using this

/-- The fibres of a Cartesian fibration are related by pullback functors. -/
theorem CartesianFibration.exists_fiberMap (p : X ⟶ S) [CartesianFibration p]
    {s t : S _⦋0⦌} (e : Edge s t) : ∃ u : (fiber p t : SSet) ⟶ (fiber p s : SSet),
      IsPullbackFamily p e.edge (u ≫ (fiber p s).ι) (fiber p t).ι := by
  obtain ⟨u, H, hp, hc⟩ := exists_isPullbackFamily p e (fiber p t).ι (fiber.ι_comp p t)
  refine ⟨fiber.lift u p s ?_, ?_⟩
  · rw [← H.h₀, Category.assoc, hp, Edge.ι₀_snd_yonedaEquiv_symm_edge]
  · rw [fiber.lift_ι]
    exact ⟨H, hp, hc⟩

end SSet
