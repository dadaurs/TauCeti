/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.WeakHomotopyEquivalence
public import TauCeti.AlgebraicTopology.SimplicialSet.SmallFactorization
public import TauCeti.AlgebraicTopology.SimplicialSet.SmallModelEquivalence
public import TauCeti.AlgebraicTopology.SimplicialSet.SmallSimplices

/-!
# Weak homotopy equivalences and universe lifts

The universe lift of a weak homotopy equivalence is a weak homotopy equivalence
(`SSet.isWeakHomotopyEquivalence_uliftFunctor_map`). For Kan complexes this holds since weak
homotopy equivalences are homotopy equivalences. In general, one replaces source and target by Kan complexes:
the small object argument gives an anodyne extension `X ⟶ X'` into a Kan complex whose universe lift
is again anodyne (`SSet.exists_kanComplex_anodyneExtensions_uliftFunctor_map`).
-/

public section

open CategoryTheory Simplicial HomotopicalAlgebra

universe v u

namespace SSet

open modelCategoryQuillen

/-- Every simplicial set has an anodyne extension to a Kan complex in the same universe whose
universe lift is again an anodyne extension. -/
theorem exists_kanComplex_anodyneExtensions_uliftFunctor_map (X : SSet.{u}) :
    ∃ (E : SSet.{u}) (k : X ⟶ E), KanComplex E ∧ anodyneExtensions k ∧
      anodyneExtensions (uliftFunctor.{v}.map k) := by
  let ι : Type u := ULift.{u} (Σ n : ℕ, Fin (n + 2))
  let S : ι → SSet.{max u v} := fun h ↦ Λ[h.down.1 + 1, h.down.2]
  let T : ι → SSet.{max u v} := fun h ↦ Δ[h.down.1 + 1]
  have (h : ι) : Small.{u} (Σ n : ℕ, (T h) _⦋n⦌) := small_sigma_stdSimplex _
  have (h : ι) : Small.{u} (Σ n : ℕ, (S h) _⦋n⦌) :=
    have := small_sigma_stdSimplex.{u, max u v}
    small_sigma_subcomplex _
  obtain ⟨E, k, p, -, hp, hk⟩ := exists_small_factorization.{u, v} (X := S) (Y := T)
    (fun h ↦ Λ[h.down.1 + 1, h.down.2].ι) (fun _ _ ↦ True)
    (stdSimplex.isTerminalObj₀.{u}.from X)
  have hE : Fibration (uliftFunctor.{v}.map p) := by
    rw [modelCategoryQuillen.fibration_iff, rlp_J_iff]
    exact fun n i ↦ ⟨fun {s t} sq ↦ hp ⟨⟨n, i⟩⟩ t trivial s sq⟩
  have hE : KanComplex E := (isFibrant_iff_of_isTerminal p stdSimplex.isTerminalObj₀).2
    ((fibration_uliftFunctor_map_iff p).1 hE)
  have h : anodyneExtensions (uliftFunctor.{v}.map k) := by
    intro M N π hπ
    have : Fibration π := (HomotopicalAlgebra.fibration_iff π).2 hπ
    exact ⟨fun {s t} sq ↦ hk (stdSimplex.isTerminalObj₀.from _) π (stdSimplex.isTerminalObj₀.from _)
      (fun h b _ s t sq _ ↦ have : HasLiftingProperty Λ[h.down.1 + 1, h.down.2].ι π :=
        anodyneExtensions.horn_ι h.down.2 π hπ
        inferInstance) s t sq (stdSimplex.isTerminalObj₀.hom_ext _ _)⟩
  refine ⟨E, k, hE, ?_, h⟩
  intro M N π hπ
  have : Fibration π := (HomotopicalAlgebra.fibration_iff π).2 hπ
  refine ⟨fun {s t} sq ↦ ?_⟩
  have := h _ ((HomotopicalAlgebra.fibration_iff _).1
    (inferInstance : Fibration (uliftFunctor.{v}.map π)))
  have sq' := sq.map uliftFunctor.{v}
  exact ⟨⟨uliftFunctor.{v}.preimage sq'.lift,
    uliftFunctor.{v}.map_injective (by simp),
    uliftFunctor.{v}.map_injective (by simp)⟩⟩

/-- **Universe lifts preserve weak homotopy equivalences.** -/
theorem isWeakHomotopyEquivalence_uliftFunctor_map {X Y : SSet.{u}} (f : X ⟶ Y)
    [IsWeakHomotopyEquivalence f] : IsWeakHomotopyEquivalence (uliftFunctor.{v}.map f) := by
  obtain ⟨X', i, _, hi, hi'⟩ := exists_kanComplex_anodyneExtensions_uliftFunctor_map.{v} X
  obtain ⟨Y', j, _, hj, hj'⟩ := exists_kanComplex_anodyneExtensions_uliftFunctor_map.{v} Y
  have := hi.isWeakHomotopyEquivalence
  have := hj.isWeakHomotopyEquivalence
  have := hi'.isWeakHomotopyEquivalence
  have := hj'.isWeakHomotopyEquivalence
  obtain ⟨g, hg⟩ : ∃ g : X' ⟶ Y', i ≫ g = f ≫ j := by
    have hp := (isFibrant_iff_of_isTerminal (stdSimplex.isTerminalObj₀.from Y')
      stdSimplex.isTerminalObj₀).1 ‹KanComplex Y'›
    have := hi _ ((HomotopicalAlgebra.fibration_iff _).1 hp)
    have sq : CommSq (f ≫ j) i (stdSimplex.isTerminalObj₀.from Y')
      (stdSimplex.isTerminalObj₀.from X') := ⟨stdSimplex.isTerminalObj₀.hom_ext _ _⟩
    exact ⟨sq.lift, sq.fac_left⟩
  have : IsWeakHomotopyEquivalence (i ≫ g) := by rw [hg]; infer_instance
  have := IsWeakHomotopyEquivalence.of_precomp i g
  have := IsWeakHomotopyEquivalence.ulift.{v} g
  have : IsWeakHomotopyEquivalence (uliftFunctor.{v}.map f ≫ uliftFunctor.{v}.map j) := by
    rw [← Functor.map_comp, ← hg, Functor.map_comp]
    infer_instance
  exact .of_postcomp _ (uliftFunctor.{v}.map j)

end SSet
