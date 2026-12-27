/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardCoordinateQuotient
public import TauCeti.RingTheory.Prismatic.NygaardRootExponents
public import TauCeti.RingTheory.Perfectoid.Integral.MonoidAlgebra

/-!
# Perfectoid coordinates and derived completed evaluation

For finitely many variables, the `p`-adic completion of the monoid algebra
on `ℕ[1/p]`-valued exponents models the ring obtained by adjoining all
`p`-power roots of the variables. Over a `p`-torsion-free integral perfectoid
ring it is integral perfectoid. For a system of elements with compatible
roots in a `p`-complete, `p`-torsion-free target we calculate the derived
completed base change of the quotient by the variables, assuming weak
regularity of the elements modulo `p`. This is the ring-level coordinate
reduction of Bhatt–Scholze, Proposition 12.8.
-/

public noncomputable section

open CategoryTheory DerivedCategory RingTheory.Sequence Ideal
open TauCeti.Perfectoid

universe w w' u

namespace TauCeti.Prismatic.Nygaard.Coordinate

variable {p : ℕ} {R T : Type u} [CommRing R] [CommRing T] {ι : Type}

instance (p : ℕ) : AddCancelCommMonoid (exponents p) where
  add_left_cancel x y z h := Subtype.ext (add_left_cancel
    (show (x : ℚ) + y.val = x.val + z.val from congrArg Subtype.val h))

/-- The completed ring of coordinates with compatible roots. -/
abbrev rootRing (p : ℕ) (R : Type u) [CommRing R] (ι : Type) :=
  completed p R ι (exponents p)

theorem rootRing_perfectoid [Fact p.Prime] [IsIntegralPerfectoid p R]
    (hp : IsSMulRegular R (p : R)) (ι : Type) :
    IsIntegralPerfectoid p (rootRing p R ι) := by
  apply IsIntegralPerfectoid.adicCompletion_natCast_addMonoidAlgebra
    (isRegular_iff_mem_nonZeroDivisors.mp (isLeftRegular_iff_isRegular.mp hp))
  constructor
  · intro x y h
    exact funext fun i ↦ (bijective_nsmul p).1 (congrFun h i)
  · intro y
    choose x hx using fun i ↦ (bijective_nsmul p).2 (y i)
    exact ⟨x, funext hx⟩

variable [NeZero p] [DecidableEq ι]

/-- The `n`th root of the `i`th coordinate. -/
abbrev root (R : Type u) [CommRing R] (p : ℕ) [NeZero p] (i : ι) (n : ℕ) :=
  coord p R (fraction p n 1) i

theorem root_pow (i : ι) (n : ℕ) : root R p i (n + 1) ^ p = root R p i n := by
  unfold root coord
  rw [← map_pow, variableAt_pow, smul_fraction]

theorem rootQuotient_regular_p (hp : IsSMulRegular R (p : R)) (l : List ι) (hl : l.Nodup) :
    IsSMulRegular (rootRing p R ι ⧸ ofList (l.map fun i ↦ root R p i 0)) (p : rootRing p R ι) :=
  regular_p_quotient p hp (fraction p 0 1) l hl

variable [Fintype ι] [Algebra R T] (v : ι → Perfection T p)

/-- Evaluation at a compatible system of roots on each variable. -/
def evalRoots (R : Type u) [CommRing R] [Algebra R T] (v : ι → Perfection T p) :
    AddMonoidAlgebra R (ι → exponents p) →+* T :=
  (AddMonoidAlgebra.lift R T _ (evaluateMonomial v)).toRingHom

omit [DecidableEq ι] [NeZero p] in
theorem evalRoots_algebraMap (x : R) :
    evalRoots R v (algebraMap R _ x) = algebraMap R T x :=
  (AddMonoidAlgebra.lift R T _ (evaluateMonomial v)).commutes x

theorem evalRoots_variableAt (i : ι) (n : ℕ) :
    evalRoots R v (variableAt R (fraction p n 1) i) = (v i).val n := by
  change AddMonoidAlgebra.lift R T _ (evaluateMonomial v) (AddMonoidAlgebra.of' _ _ _) = _
  rw [AddMonoidAlgebra.lift_of', evaluateMonomial_single, value_fraction, pow_one]

variable [IsAdicComplete (span {(p : T)}) T]

/-- Evaluation extends to a map of completed rings. -/
abbrev evaluate (R : Type u) [CommRing R] [Algebra R T] (v : ι → Perfection T p) :
    rootRing p R ι →+* T :=
  completedEvaluation p (evalRoots R v)

theorem evaluate_root (i : ι) (n : ℕ) : evaluate R v (root R p i n) = (v i).val n := by
  unfold evaluate completedEvaluation root coord
  rw [AdicCompletion.liftOfComplete_algebraMap, evalRoots_variableAt]

variable [HasDerivedCategory.{w} (ModuleCat.{u} (rootRing p R ι))]
  [HasDerivedCategory.{w'} (ModuleCat.{u} T)]

/-- Completed derived evaluation of the quotient by the original variables
preserves discreteness and gives the quotient by the specified values. -/
def rootQuotientIso (hp : IsSMulRegular R (p : R)) (ht : IsSMulRegular T (p : T))
    (l : List ι) (hl : l.Nodup)
    (hy : IsWeaklyRegular (QuotSMulTop (p : T) T) (l.map fun i ↦ (v i).val 0)) :
    (transport (derivedCompletedBaseChange (span {(p : T)}) (Submodule.fg_span_singleton _)
      (evaluate R v))).obj (.of (rootRing p R ι)
        (rootRing p R ι ⧸ ofList (l.map fun i ↦ root R p i 0))) ≅
          (singleFunctor _ 0).obj (.of T (T ⧸ ofList (l.map fun i ↦ (v i).val 0))) := by
  have he : evalRoots R v ∘ variableAt R (fraction p 0 1) = fun i ↦ (v i).val 0 :=
    funext fun i ↦ evalRoots_variableAt v i 0
  rw [← he] at hy ⊢
  exact quotientIso p (evalRoots R v) hp ht (fraction p 0 1) l hl hy

end TauCeti.Prismatic.Nygaard.Coordinate
