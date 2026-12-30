/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.FamilyFiber
public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Pushforward
import TauCeti.AlgebraicTopology.SimplicialSet.Homotopy.OfEdge

/-!
# Pushforwards in families of functors

Let `q : X ⟶ B` be a map of simplicial sets and `f : K × Z ⟶ B`. We describe two pushforwards along
edges of `B` which are given by families of functors `K ⟶ X` over `f (-, z)`.

* If the functors send an edge `e : k ⟶ k'` of `K` to coCartesian edges, then their values at `k'`
  are the pushforwards of their values at `k`.
* The values of the free functors with respect to a coreflection `T : P ⟶ L`, with counit `ε`, at
  `x` are the pushforwards of the values at `T x` along the images of `ε x`.

## Main results

* `SSet.markedFamily.isCoCartesianPushforward_evalAt`
* `SSet.Coreflection.isCoCartesianPushforward_freeFunctor_evalAt`

## References

* J. Lurie, *Higher Topos Theory*, §3.2.2 and §4.3.2.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace SSet

variable {X B K L P Z W : SSet.{u}} {q : X ⟶ B}

/-- The base point version of a homotopy between families of objects. -/
private lemma yonedaEquiv_symm_pair {f : K ⊗ Z ⟶ B} (e : K _⦋1⦌) (z : Z _⦋0⦌) :
    lift (yonedaEquiv.symm e) (const z) ≫ f = yonedaEquiv.symm (f.app _ (e, Z.σ 0 z)) := by
  apply yonedaEquiv.injective
  rw [yonedaEquiv_comp, Equiv.apply_symm_apply]
  have h : yonedaEquiv (lift (yonedaEquiv.symm e) (const z)) = (e, Z.σ 0 z) :=
    Prod.ext (yonedaEquiv.apply_symm_apply e) (σ_zero_eq_yonedaEquiv_const z).symm
  exact congrArg (f.app _) h

/-- **Marked edges define pushforwards.** -/
theorem markedFamily.isCoCartesianPushforward_evalAt {f : K ⊗ Z ⟶ B} {M : Set (K _⦋1⦌)}
    (g : W ⟶ markedFamily q f M) {z : Z _⦋0⦌} (hz : g ≫ ι q f M ≫ ihomFamily.π q f = const z)
    {k k' : K _⦋0⦌} (e : Edge k k') (he : e.edge ∈ M) {b b' : B _⦋0⦌} (ε : Edge b b')
    (hε : f.app _ (e.edge, Z.σ 0 z) = ε.edge) (g' : W ⟶ (fiber q b' : SSet))
    (hg' : g' ≫ (fiber q b').ι = g ≫ ι q f M ≫ ihomFamily.evalAt q f k') :
    IsCoCartesianPushforward q ε (g ≫ ι q f M ≫ ihomFamily.evalAt q f k) g' := by
  have h (k : K _⦋0⦌) : g ≫ ι q f M ≫ ihomFamily.evalAt q f k =
      CartesianMonoidalCategory.lift (const k) (𝟙 W) ≫ K ◁ (g ≫ ι q f M) ≫ ihomFamily.ev q f := by
    rw [← Category.assoc, ihomFamily.comp_evalAt, lift_whiskerLeft_assoc, Category.id_comp]
  refine ⟨.mk' (CartesianMonoidalCategory.lift (snd _ _ ≫ yonedaEquiv.symm e.edge) (fst _ _) ≫
    K ◁ (g ≫ ι q f M) ≫
    ihomFamily.ev q f) ?_ ?_, ?_, fun x ↦ ?_⟩
  · rw [h, ← Category.assoc, comp_lift, e.ι₀_snd_yonedaEquiv_symm_edge, ι₀_fst]
  · rw [hg', h, ← Category.assoc, comp_lift, e.ι₁_snd_yonedaEquiv_symm_edge, ι₁_fst]
  · rw [Homotopy.mk'_h, Category.assoc, Category.assoc, ihomFamily.ev_comp,
      ← MonoidalCategory.whiskerLeft_comp_assoc, Category.assoc, hz, lift_whiskerLeft_assoc,
      comp_const, ← hε, ← yonedaEquiv_symm_pair, comp_lift_assoc, comp_const]
  · refine (isCoCartesian_of_app g x e he).of_edge_eq ?_
    have h' : CartesianMonoidalCategory.lift (const x) (𝟙 Δ[1]) ≫ CartesianMonoidalCategory.lift
        (snd _ _ ≫ yonedaEquiv.symm e.edge) (fst _ _) =
          yonedaEquiv.symm e.edge ≫ CartesianMonoidalCategory.lift (𝟙 K) (const x) := by
      ext1 <;> simp
    rw [Edge.map_edge, Homotopy.mk'_h, reassoc_of% h', yonedaEquiv_comp, Equiv.apply_symm_apply]
    rfl

/-- **Free functors are given by pushforwards.** -/
theorem Coreflection.isCoCartesianPushforward_freeFunctor_evalAt {i : L ⟶ P} (R : Coreflection i)
    (c : UnitalCleavage q) (β : P ⊗ Z ⟶ B) (g : W ⟶ ihomFamily q (i ▷ Z ≫ β)) {z : Z _⦋0⦌}
    (hz : g ≫ ihomFamily.π q _ = const z) (x : P _⦋0⦌) {b b' : B _⦋0⦌} (ε : Edge b b')
    (hε : β.app _ ((R.counit.component x).edge, Z.σ 0 z) = ε.edge) (g' : W ⟶ (fiber q b' : SSet))
    (hg' : g' ≫ (fiber q b').ι = g ≫ R.freeFunctor c β ≫ ihomFamily.evalAt q β x) :
    IsCoCartesianPushforward q ε (g ≫ ihomFamily.evalAt q _ (R.right.app _ x)) g' := by
  refine ⟨.mk' (lift (const x) g ▷ Δ[1] ≫ (R.freeHomotopy c β).h) ?_ ?_, ?_, fun w ↦ ?_⟩
  · rw [ι₀_comp_assoc, (R.freeHomotopy c β).h₀, ihomFamily.comp_evalAt, ← Category.assoc,
      comp_lift, lift_fst_assoc, lift_snd, const_comp]
  · rw [ι₁_comp_assoc, (R.freeHomotopy c β).h₁, hg', ← Category.assoc g, ihomFamily.comp_evalAt,
      lift_whiskerLeft_assoc]
  · rw [Homotopy.mk'_h, Category.assoc, R.freeHomotopy_h_comp, ← hε, ← yonedaEquiv_symm_pair]
    have h' : lift (const x) g ▷ Δ[1] ≫ lift (fst _ _ ≫ fst _ _) (snd _ _) =
        snd _ _ ≫ lift (const x) (𝟙 Δ[1]) := by
      ext1 <;> simp
    refine (Category.assoc _ _ _).symm.trans (.trans ?_ (Category.assoc _ _ _))
    refine congrArg (· ≫ β) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
    · rw [Category.assoc, lift_fst, reassoc_of% h', Category.assoc, lift_fst,
        Homotopy.component_edge, Equiv.symm_apply_apply]
    · rw [Category.assoc, lift_snd, Category.assoc, lift_snd, whiskerRight_fst_assoc,
        lift_snd_assoc, hz, comp_const, comp_const]
  · refine (R.isCoCartesian_freeHomotopy_component c β (x, g.app _ w)).of_edge_eq ?_
    rw [Homotopy.component_edge, Homotopy.mk'_h, lift_whiskerRight_assoc, comp_lift, comp_const,
      const_comp]
    rfl

end SSet
