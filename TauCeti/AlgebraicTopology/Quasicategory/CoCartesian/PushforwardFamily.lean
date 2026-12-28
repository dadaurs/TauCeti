/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.Homotopy.Component
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Equivalence

/-!
# Pushforward and pullback of families of objects

Let `p : X ⟶ S` be a map of simplicial sets and `e` an edge of `S`. A family `v : A ⟶ X` of objects
over the target of `e` is a pushforward of a family `u : A ⟶ X` of objects over the source if they
are joined by a homotopy over `e` with coCartesian components. It is the composite of `u` with the
functor of fibres associated to `e`, up to equivalence. Dually, `u` is a pullback of `v` if they are
joined by a homotopy over `e` with Cartesian components.

These relations are convenient to compare the functors of fibres of different fibrations, because
they are preserved by every map which preserves coCartesian edges.

## Main definitions

* `SSet.IsPushforward p e u v`: the family `v` is the pushforward of `u` along `e`.
* `SSet.IsPullbackFamily p e u v`: the family `u` is the pullback of `v` along `e`.

## References

* J. Lurie, *Higher Topos Theory*, §3.1.2 and §5.2.1.
-/

public section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial

namespace SSet

variable {X X' S S' A B : SSet.{u}}

/-- The family `v` of objects of `X` is obtained from `u` by coCartesian pushforward along the edge
`e` of `S`. -/
@[expose]
def IsPushforward (p : X ⟶ S) (e : S _⦋1⦌) (u v : A ⟶ X) : Prop :=
  ∃ H : Homotopy u v, H.h ≫ p = snd _ _ ≫ yonedaEquiv.symm e ∧
    ∀ a, (H.component a).IsCoCartesian p

/-- The family `u` of objects of `X` is obtained from `v` by Cartesian pullback along the edge `e`
of `S`. -/
@[expose]
def IsPullbackFamily (p : X ⟶ S) (e : S _⦋1⦌) (u v : A ⟶ X) : Prop :=
  ∃ H : Homotopy u v, H.h ≫ p = snd _ _ ≫ yonedaEquiv.symm e ∧
    ∀ a, (H.component a).IsCartesian p

variable {p : X ⟶ S} {e : S _⦋1⦌} {u v : A ⟶ X}

lemma IsPushforward.precomp (h : IsPushforward p e u v) (f : B ⟶ A) :
    IsPushforward p e (f ≫ u) (f ≫ v) := by
  obtain ⟨H, hp, hc⟩ := h
  refine ⟨H.precomp f, by rw [Homotopy.precomp_h, Category.assoc, hp, whiskerRight_snd_assoc],
    fun a ↦ ?_⟩
  rw [Homotopy.component_precomp]
  exact hc _

lemma IsPullbackFamily.precomp (h : IsPullbackFamily p e u v) (f : B ⟶ A) :
    IsPullbackFamily p e (f ≫ u) (f ≫ v) := by
  obtain ⟨H, hp, hc⟩ := h
  refine ⟨H.precomp f, by rw [Homotopy.precomp_h, Category.assoc, hp, whiskerRight_snd_assoc],
    fun a ↦ ?_⟩
  rw [Homotopy.component_precomp]
  exact hc _

/-- Pushforward of families is preserved by maps which preserve coCartesian edges. -/
lemma IsPushforward.map (h : IsPushforward p e u v) {p' : X' ⟶ S'} {F : X ⟶ X'} {b : S ⟶ S'}
    (w : F ≫ p' = p ≫ b) (hF : ∀ {x y : X _⦋0⦌} (f : X.Edge x y), f.IsCoCartesian p →
      (f.map F).IsCoCartesian p') : IsPushforward p' (b.app _ e) (u ≫ F) (v ≫ F) := by
  obtain ⟨H, hp, hc⟩ := h
  refine ⟨H.postcomp F, ?_, fun a ↦ ?_⟩
  · rw [Homotopy.postcomp_h, Category.assoc, w, reassoc_of% hp, yonedaEquiv_symm_comp]
  · rw [Homotopy.component_postcomp]
    exact hF _ (hc a)

private lemma exists_homotopy_self (b : S _⦋0⦌) (hu : u ≫ p = const b) :
    ∃ H : Homotopy u u, H.h ≫ p = snd _ _ ≫ yonedaEquiv.symm (S.σ 0 b) ∧
      ∀ a, H.component a = Edge.id _ := by
  let H : Homotopy u u := .mk' (fst _ _ ≫ u) (by simp) (by simp)
  refine ⟨H, ?_, fun a ↦ H.component_eq_id rfl a⟩
  have : yonedaEquiv.symm (S.σ 0 b) = const b := by
    rw [σ_zero_eq_yonedaEquiv_const, Equiv.symm_apply_apply]
  rw [Homotopy.mk'_h, Category.assoc, hu, this, comp_const, comp_const]

/-- A family of objects over a vertex is its own pushforward along the identity. -/
lemma IsPushforward.refl [Quasicategory S] [InnerFibration p] (b : S _⦋0⦌)
    (hu : u ≫ p = const b) : IsPushforward p (S.σ 0 b) u u := by
  obtain ⟨H, hp, hc⟩ := exists_homotopy_self b hu
  exact ⟨H, hp, fun a ↦ hc a ▸ (Edge.isEquivalence_id _).isCoCartesian p⟩

/-- A family of objects over a vertex is its own pullback along the identity. -/
lemma IsPullbackFamily.refl [Quasicategory S] [InnerFibration p] (b : S _⦋0⦌)
    (hu : u ≫ p = const b) : IsPullbackFamily p (S.σ 0 b) u u := by
  obtain ⟨H, hp, hc⟩ := exists_homotopy_self b hu
  exact ⟨H, hp, fun a ↦ hc a ▸ (Edge.isEquivalence_id _).isCartesian p⟩

/-- The functor of fibres associated to an edge computes the pushforward. -/
lemma CoCartesianTransport.isPushforward {s t : S _⦋0⦌} {e : S.Edge s t}
    (T : CoCartesianTransport p e) :
    IsPushforward p e.edge (fiber p s).ι (T.functor ≫ (fiber p t).ι) :=
  ⟨.mk' T.homotopy T.ι₀_homotopy T.ι₁_homotopy, T.homotopy_comp, fun a ↦
    (T.isCoCartesian a).of_edge_eq (by rw [Homotopy.component_edge]; rfl)⟩

end SSet
