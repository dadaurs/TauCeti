/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Join.Op
public import TauCeti.AlgebraicTopology.SimplicialSet.Join.StdSimplex
public import Mathlib.Logic.Small.Basic

/-!
# Joins of small simplicial sets

If the sets of `m`-simplices of `K` and `L` are small in a universe `w`, so is the set of
`m`-simplices of `K ⋆ L` (`SSet.join.small_obj`). Indeed, every `m`-simplex of `K ⋆ L` comes from
`L`, or is the image of an `m`-simplex of `Δ[m] ⋆ L` under the map induced by an `m`-simplex of
`K`. This reduces the claim to the case where `K` is a standard simplex, by duality to the case
where both factors are, and `Δ[m] ⋆ Δ[m]` is again a standard simplex.

Thus cones over and under small diagrams are again small diagrams (`SSet.join.small_sigma`).
-/

public section

universe w u

open CategoryTheory Opposite Simplicial

namespace SSet.join

variable {K L : SSet.{u}}

private lemma small_obj_of_stdSimplex {m : ℕ} [Small.{w} (K _⦋m⦌)] [Small.{w} (L _⦋m⦌)]
    [Small.{w} ((join (Δ[m] : SSet.{u}) L) _⦋m⦌)] : Small.{w} ((join K L) _⦋m⦌) := by
  let f : L _⦋m⦌ ⊕ (join (Δ[m] : SSet.{u}) L) _⦋m⦌ × K _⦋m⦌ → (join K L) _⦋m⦌ :=
    Sum.elim ((inr K L).app _) fun x ↦ (map (yonedaEquiv.symm x.2) (𝟙 L)).app _ x.1
  refine small_of_surjective (f := f) fun s ↦ ?_
  obtain ⟨l, hl⟩ | ⟨t, g, h⟩ := exists_eq_comp_inr_or_exists_eq_comp_map (yonedaEquiv.symm s)
  · refine ⟨.inl (yonedaEquiv l), ?_⟩
    rw [Equiv.symm_apply_eq] at hl
    exact ((yonedaEquiv_comp _ _).symm.trans hl.symm)
  · refine ⟨.inr (yonedaEquiv t, yonedaEquiv g), ?_⟩
    rw [Equiv.symm_apply_eq] at h
    change (map (yonedaEquiv.symm (yonedaEquiv g)) (𝟙 L)).app _ (yonedaEquiv t) = s
    rw [Equiv.symm_apply_apply]
    exact ((yonedaEquiv_comp _ _).symm.trans h.symm)

private lemma small_stdSimplex_obj (n m : ℕ) : Small.{w} ((Δ[n] : SSet.{u}) _⦋m⦌) :=
  small_of_injective stdSimplex.objEquiv.injective

private lemma small_obj_of_iso {X Y : SSet.{u}} (e : X ≅ Y) {m : ℕ} [Small.{w} (Y _⦋m⦌)] :
    Small.{w} (X _⦋m⦌) :=
  small_of_injective (f := e.hom.app (op ⦋m⦌)) fun a b h ↦ by
    simpa using congrArg (e.inv.app (op ⦋m⦌)) h

/-- The `m`-simplices of `K ⋆ L` form a small type if those of `K` and `L` do. -/
instance small_obj (K L : SSet.{u}) (m : ℕ) [Small.{w} (K _⦋m⦌)] [Small.{w} (L _⦋m⦌)] :
    Small.{w} ((join K L) _⦋m⦌) := by
  have := small_stdSimplex_obj.{w, u} m m
  have : Small.{w} ((join (Δ[m] : SSet.{u}) L) _⦋m⦌) := by
    have h₁ : Small.{w} (L.op _⦋m⦌) := small_of_injective L.opObjEquiv.injective
    have h₂ : Small.{w} ((Δ[m] : SSet.{u}).op _⦋m⦌) :=
      small_of_injective (opObjEquiv (X := (Δ[m] : SSet.{u}))).injective
    have h₃ : Small.{w} ((join (Δ[m] : SSet.{u}) Δ[m]) _⦋m⦌) := by
      have := small_stdSimplex_obj.{w, u} (m + m + 1) m
      exact small_obj_of_iso (stdSimplexIso m m)
    have h₄ : Small.{w} ((join (Δ[m] : SSet.{u}) (Δ[m] : SSet.{u}).op) _⦋m⦌) :=
      small_of_injective (f := (map (𝟙 _) (stdSimplex.opIso ⦋m⦌).hom).app (op ⦋m⦌))
        fun a b h ↦ by
          have h' := congrArg ((map (𝟙 _) (stdSimplex.opIso ⦋m⦌).inv).app (op ⦋m⦌)) h
          simpa [← NatTrans.comp_app_apply, ← map_comp] using h'
    have h₅ : Small.{w} ((join L.op (Δ[m] : SSet.{u}).op) _⦋m⦌) := small_obj_of_stdSimplex
    have h₆ : Small.{w} ((join (Δ[m] : SSet.{u}) L).op _⦋m⦌) := small_obj_of_iso (opIso _ _)
    exact small_of_injective (opObjEquiv (X := join (Δ[m] : SSet.{u}) L)).symm.injective
  exact small_obj_of_stdSimplex

/-- The join of two simplicial sets with small types of simplices has a small type of
simplices. -/
instance small_sigma (K L : SSet.{u}) [Small.{w} (Σ n : ℕ, K _⦋n⦌)]
    [Small.{w} (Σ n : ℕ, L _⦋n⦌)] : Small.{w} (Σ n : ℕ, (join K L) _⦋n⦌) := by
  have (n : ℕ) : Small.{w} (K _⦋n⦌) := small_of_injective (f := Sigma.mk (β := fun n ↦ K _⦋n⦌) n)
    sigma_mk_injective
  have (n : ℕ) : Small.{w} (L _⦋n⦌) := small_of_injective (f := Sigma.mk (β := fun n ↦ L _⦋n⦌) n)
    sigma_mk_injective
  infer_instance

end SSet.join
