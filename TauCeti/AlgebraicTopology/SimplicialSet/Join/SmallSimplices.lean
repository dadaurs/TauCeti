/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Join.Basic
public import Mathlib.Logic.Small.Defs
import TauCeti.AlgebraicTopology.SimplicialSet.SmallSimplices

/-!
# Joins of simplicial sets with small sets of simplices

If the sets of simplices of `K` and `L` are small, then so is the set of simplices of `K ⋆ L`.
-/

public section

open CategoryTheory Simplicial

universe w u

namespace SSet.join

/-- The join of two simplicial sets with small sets of simplices has a small set of simplices. -/
instance small_sigma (K L : SSet.{u}) [Small.{w} (Σ n : ℕ, K _⦋n⦌)]
    [Small.{w} (Σ n : ℕ, L _⦋n⦌)] : Small.{w} (Σ n : ℕ, (join K L) _⦋n⦌) := by
  have (n : ℕ) : Small.{w} ((join K L) _⦋n⦌) := by
    have : Small.{w} ((Δ[n] : SSet.{u}) ⟶ Δ[1]) := by
      have := small_sigma_stdSimplex.{w, u} 1
      have := small_obj_of_small_sigma.{w} (Δ[1] : SSet.{u}) n
      exact small_map yonedaEquiv
    have hΔ := small_sigma_stdSimplex.{w, u} n
    have (p : (Δ[n] : SSet.{u}) ⟶ Δ[1]) (e : Fin 2) :
        Small.{w} (Σ m : ℕ, (joinFiber p e : SSet) _⦋m⦌) :=
      small_of_injective (f := fun x ↦ (⟨x.1, x.2.val⟩ : Σ m : ℕ, (Δ[n] : SSet.{u}) _⦋m⦌)) (by
        rintro ⟨m, x⟩ ⟨m', x'⟩ h
        obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 h
        exact Sigma.ext rfl (heq_of_eq (Subtype.ext (eq_of_heq h))))
    refine small_of_injective (β := Σ p : (Δ[n] : SSet.{u}) ⟶ Δ[1],
      ((Σ m : ℕ, (joinFiber p 0 : SSet) _⦋m⦌) → Σ m : ℕ, K _⦋m⦌) ×
        ((Σ m : ℕ, (joinFiber p 1 : SSet) _⦋m⦌) → Σ m : ℕ, L _⦋m⦌))
      (f := fun x ↦ ⟨(objEquiv x).p, fun s ↦ ⟨s.1, (objEquiv x).left.app _ s.2⟩,
        fun s ↦ ⟨s.1, (objEquiv x).right.app _ s.2⟩⟩) fun x y h ↦ objEquiv.injective ?_
    dsimp only at h
    generalize objEquiv x = a at h
    generalize objEquiv y = b at h
    obtain ⟨p, l, r⟩ := a
    obtain ⟨p', l', r'⟩ := b
    obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 h
    obtain ⟨hl, hr⟩ := Prod.ext_iff.1 (eq_of_heq h)
    have hext {A B : SSet.{u}} (f g : A ⟶ B) (h : (fun s : Σ m : ℕ, A _⦋m⦌ ↦
        (⟨s.1, f.app _ s.2⟩ : Σ m : ℕ, B _⦋m⦌)) = fun s ↦ ⟨s.1, g.app _ s.2⟩) : f = g := by
      ext ⟨m⟩ s
      induction m using SimplexCategory.rec with | _ m
      exact eq_of_heq (Sigma.mk.inj_iff.1 (congrFun h ⟨m, s⟩)).2
    cases hext l l' hl
    cases hext r r' hr
    rfl
  infer_instance

end SSet.join
