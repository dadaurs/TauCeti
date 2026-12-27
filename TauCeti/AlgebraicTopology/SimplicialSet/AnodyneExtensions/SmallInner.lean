/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.Basic
public import Mathlib.Logic.Small.Defs
import TauCeti.AlgebraicTopology.SimplicialSet.SmallFactorization
import TauCeti.AlgebraicTopology.SimplicialSet.SmallSimplices

/-!
# Small replacements by quasicategories

A simplicial set with a small set of simplices has an inner anodyne extension to a quasicategory
with a small set of simplices (`SSet.exists_small_innerAnodyneExtensions`). This is the small object
argument for the inner horn inclusions, carried out in the small universe.

## References

* J. Lurie, *Higher Topos Theory*, Proposition A.1.2.5 and Section 2.3.2.
-/

public section

open CategoryTheory Limits MorphismProperty Simplicial

universe w u

namespace SSet

/-- **Small replacements by quasicategories.** A simplicial set with a small set of simplices has an
inner anodyne extension to a quasicategory with a small set of simplices. -/
theorem exists_small_innerAnodyneExtensions (K : SSet.{max w u})
    [Small.{w} (Σ n : ℕ, K _⦋n⦌)] :
    ∃ (K' : SSet.{max w u}) (_ : K'.Quasicategory) (_ : Small.{w} (Σ n : ℕ, K' _⦋n⦌))
      (i : K ⟶ K'), innerAnodyneExtensions i := by
  obtain ⟨A, ⟨a⟩⟩ := exists_iso_uliftFunctor_obj.{w, u} K
  let ι : Type w := ULift.{w} (Σ n : ℕ, {i : Fin (n + 1) // 0 < i ∧ i < Fin.last n})
  have hΔ (n : ℕ) := small_sigma_stdSimplex.{w, max w u} n
  have hΛ (j : ι) := small_sigma_subcomplex.{w} (Λ[j.down.1, j.down.2.val] : Subcomplex _)
  obtain ⟨E, k, p, -, hp, hk⟩ := exists_small_factorization.{w, u}
    (fun j : ι ↦ (Λ[j.down.1, j.down.2.val] : Subcomplex _).ι) (fun _ _ ↦ True)
    (stdSimplex.isTerminalObj₀.from A)
  have hE : innerFibrations (uliftFunctor.{u}.map p) := by
    rintro _ _ _ ⟨i, h₀, hn⟩
    exact ⟨fun {s b} sq ↦ hp ⟨_, i, h₀, hn⟩ b trivial s sq⟩
  refine ⟨uliftFunctor.{u}.obj E,
    (quasicategory_iff_of_isTerminal (uliftFunctor.{u}.map p)
      stdSimplex.isTerminalUliftFunctorObj₀).2 ⟨hE⟩,
    small_sigma_uliftFunctor E, a.inv ≫ uliftFunctor.{u}.map k, ?_⟩
  refine (innerAnodyneExtensions.{max w u}.cancel_left_of_respectsIso _ _).2 ?_
  rw [innerAnodyneExtensions_eq_llp_rlp]
  intro M N π hπ
  refine ⟨fun {s t} sq ↦ hk (𝟙 _) π
    (stdSimplex.isTerminalUliftFunctorObj₀.from N) (fun j b _ s t sq _ ↦ ?_) s t sq
    (stdSimplex.isTerminalUliftFunctorObj₀.hom_ext _ _)⟩
  have := hπ _ (horn_ι_mem_innerHornInclusions j.down.2.property.1 j.down.2.property.2)
  infer_instance

end SSet
