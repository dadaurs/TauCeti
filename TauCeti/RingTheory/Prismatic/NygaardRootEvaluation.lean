/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardPerfectoidCoordinates

/-!
# Universal property of completed coordinates

For a finite set of variables and a `p`-adically complete target algebra,
maps from the completed ring of coordinates correspond to choices of
compatible systems of roots. This identifies the evaluation map used for
the coordinate base change in Bhatt–Scholze, Proposition 12.8.
-/

public noncomputable section

open Ideal

universe u

namespace TauCeti.Prismatic.Nygaard.Coordinate

variable {p : ℕ} [NeZero p] {R T : Type u} [CommRing R] [CommRing T] [Algebra R T]
  {ι : Type} [DecidableEq ι]

local notation "M" => (ι → exponents p)
local notation "P" => AddMonoidAlgebra R (M)
local notation "C" => rootRing p R ι

/-- A multiplicative map on the exponents is determined on the roots
of the individual coordinates. -/
theorem monomial_ext [Finite ι] {g h : Multiplicative (M) →* T}
    (he : ∀ (i : ι) n, g (.ofAdd (Pi.single i (fraction p n 1))) =
      h (.ofAdd (Pi.single i (fraction p n 1)))) : g = h := by
  let := Fintype.ofFinite ι
  have hs (i : ι) (x : exponents p) :
      g (.ofAdd (Pi.single i x)) = h (.ofAdd (Pi.single i x)) := by
    obtain ⟨n, a, rfl⟩ := exists_fraction p x
    have e : (Pi.single i (fraction p n a) : M) = a • Pi.single i (fraction p n 1) := by
      ext j
      by_cases hj : j = i
      · subst j
        simp [fraction_eq_nsmul p n a]
      · simp [Pi.single_eq_of_ne hj]
    rw [e, ofAdd_nsmul, map_pow, map_pow, he]
  apply MonoidHom.ext
  intro x
  have he' : x = ∏ i, Multiplicative.ofAdd (Pi.single i (x.toAdd i) : M) := by
    apply Multiplicative.toAdd.injective
    rw [toAdd_prod]
    ext j
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · simp
    · intro i _ hi
      simp [Pi.single_eq_of_ne (Ne.symm hi)]
    · simp
  rw [he', map_prod, map_prod]
  exact Finset.prod_congr rfl fun i _ ↦ hs i _

/-- Ring maps of the completed algebra are determined on all variable
roots, without a separate continuity hypothesis. -/
theorem rootRing_ext [Finite ι] [IsHausdorff (span {(p : T)}) T] {g h : C →ₐ[R] T}
    (he : ∀ i n, g (root R p i n) = h (root R p i n)) : g = h := by
  have hle (φ : C →ₐ[R] T) : (span {(p : P)}).map (algebraMap P C) ≤
      (span {(p : T)}).comap φ.toRingHom := by
    rw [← Ideal.map_le_iff_le_comap, Ideal.map_span, Set.image_singleton, map_natCast,
      Ideal.map_span, Set.image_singleton, map_natCast]
  have h' : g.comp (IsScalarTower.toAlgHom R P C) = h.comp (IsScalarTower.toAlgHom R P C) := by
    apply (AddMonoidAlgebra.lift R T (M)).symm.injective
    exact monomial_ext he
  exact AlgHom.toRingHom_injective (AdicCompletion.ringHom_ext
    (Submodule.fg_span_singleton _) (hle g) (hle h) (RingHom.ext fun x ↦
      DFunLike.congr_fun h' x))

variable [Fintype ι] [IsAdicComplete (span {(p : T)}) T]

/-- Evaluation respects the coefficient algebra structure. -/
def evaluateAlg (R : Type u) [CommRing R] [Algebra R T] (v : ι → Perfection T p) :
    rootRing p R ι →ₐ[R] T where
  __ := evaluate R v
  commutes' x := by
    change evaluate R v (algebraMap R (rootRing p R ι) x) = _
    rw [IsScalarTower.algebraMap_apply R (AddMonoidAlgebra R (ι → exponents p))]
    unfold evaluate completedEvaluation
    rw [AdicCompletion.liftOfComplete_algebraMap, evalRoots_algebraMap]

/-- Universal property of the completed root ring. -/
def rootRingHomEquiv :
    (C →ₐ[R] T) ≃ (ι → Perfection T p) where
  toFun g i := ⟨fun n ↦ g (root R p i n), fun n ↦ by rw [← map_pow, root_pow]⟩
  invFun := evaluateAlg R
  left_inv g := by
    apply rootRing_ext
    intro i n
    exact evaluate_root (fun j ↦ ⟨fun k ↦ g (root R p j k),
      fun k ↦ by rw [← map_pow, root_pow]⟩) i n
  right_inv v := by
    funext i
    exact Subtype.ext (funext fun n ↦ evaluate_root v i n)

/-- Evaluation carries the extended coordinate ideal to the ideal of
the chosen elements, independently of all higher roots. -/
theorem map_rootIdeal (v : ι → Perfection T p) (l : List ι) :
    (ofList (l.map fun i ↦ root R p i 0)).map (evaluate R v) =
      ofList (l.map fun i ↦ (v i).val 0) := by
  rw [Ideal.map_ofList, List.map_map]
  simp only [Function.comp_def, evaluate_root]

/-- Evaluation on quotients by the original coordinates. -/
@[expose]
def evaluateQuotient (R : Type u) [CommRing R] [Algebra R T] (v : ι → Perfection T p)
    (l : List ι) :
    (rootRing p R ι ⧸ ofList (l.map fun i ↦ root R p i 0)) →+*
      (T ⧸ ofList (l.map fun i ↦ (v i).val 0)) :=
  Ideal.quotientMap _ (evaluate R v) (Ideal.map_le_iff_le_comap.mp (map_rootIdeal v l).le)

theorem evaluateQuotient_mk (v : ι → Perfection T p) (l : List ι) (x : C) :
    evaluateQuotient R v l (Ideal.Quotient.mk _ x) =
      Ideal.Quotient.mk _ (evaluate R v x) := rfl

end TauCeti.Prismatic.Nygaard.Coordinate
