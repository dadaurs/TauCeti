/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardTransportLowerBound
public import TauCeti.RingTheory.Prismatic.NygaardConjugateComparison
import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle

/-!
# Regularity and cokernels under transport of conjugate steps

A lower bound on the transported special fibre gives injectivity of multiplication by
the prime on degree-zero cohomology. A comparison of steps also identifies degree-zero
cohomology of the transported cokernel with the actual cokernel of the target step.
Together these results allow saturation to be proved after completed base change.
-/

public noncomputable section

open CategoryTheory DerivedCategory DerivedCategory.TStructure Ideal

universe w w' u

namespace TauCeti.Prismatic.Nygaard

variable {A B : Type u} [CommRing A] [CommRing B]
  [HasDerivedCategory.{w} (ModuleCat.{u} A)] [HasDerivedCategory.{w'} (ModuleCat.{u} B)]
  (F : DerivedCategory (ModuleCat.{u} A) ⥤ DerivedCategory (ModuleCat.{u} B))
  [F.CommShift ℤ] [F.IsTriangulated]

/-- Vanishing of negative cohomology after transporting the reduction gives
regularity on H⁰, by the connecting morphism from degree minus one. -/
theorem regular_transportH0_of_mod (p : ℕ) (X : ModuleCat.{u} A)
    (hx : IsSMulRegular X (p : A))
    (hm : ((transport F).obj (.of A (QuotSMulTop (p : A) X))).IsGE 0) :
    IsSMulRegular ((transportH0 F).obj X) (p : B) := by
  have h := F.map_distinguished _ (actComplex_shortExact X hx).singleTriangle_distinguished
  have hi : Mono ((transportH0 F).map (act X (p : A))) :=
    Pretriangulated.Triangle.mono_homologyFunctor_map_mor₁_of_isGE _ h hm le_rfl
  rw [act_natCast, Functor.map_nsmul, CategoryTheory.Functor.map_id, ← act_natCast] at hi
  exact (ModuleCat.mono_iff_injective _).mp hi

namespace StepComparison

variable {F} [F.RightTExact t t]
  {φ : A →+* A} {ψ : B →+* B} {d : A} {b : B}
  {a : FrobeniusTransport (transportH0 F) φ ψ d b} {hd : IsRegular d}
  {C : Submodule A (twist φ (A ⧸ span {d}))} {D : Submodule B (twist ψ (B ⧸ span {b}))}
  (e : StepComparison a hd C D)

local notation "G" => transportH0 F
local notation "V" => twist φ (A ⧸ span (singleton d))
local notation "W" => twist ψ (B ⧸ span (singleton b))

include e in
private theorem exact_cokernel :
    Function.Exact ((G).map (ModuleCat.ofHom C.subtype)).hom
      (D.mkQ.comp (a.modEquiv hd).toLinearMap) := by
  intro x
  rw [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  change a.modEquiv hd x ∈ (D : Set W) ↔ _
  rw [← e.range]
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨y, (a.modEquiv hd).injective hy⟩
  · rintro ⟨y, rfl⟩
    exact ⟨y, rfl⟩

/-- H⁰ of the transported quotient is the quotient by the target step. -/
def cokernelH0Equiv : (G).obj (.of A (V ⧸ C)) ≃ₗ[B] W ⧸ D :=
  transportCokernelEquiv F C.shortExact_quotientShortComplex
    (D.mkQ.comp (a.modEquiv hd).toLinearMap) (D.mkQ_surjective.comp (a.modEquiv hd).surjective)
    e.exact_cokernel

/-- The cokernel comparison is induced by the identification of twisted reductions. -/
theorem cokernelH0Equiv_apply (x : (G).obj V) :
    e.cokernelH0Equiv ((G).map (ModuleCat.ofHom C.mkQ) x) = D.mkQ (a.modEquiv hd x) :=
  transportCokernelEquiv_apply F C.shortExact_quotientShortComplex _ _ e.exact_cokernel x

/-- With discrete transported cokernel, the comparison lifts to the derived category. -/
def cokernelIso (hq : ((transport F).obj (.of A (V ⧸ C))).IsGE 0) :
    (transport F).obj (.of A (V ⧸ C)) ≅ (singleFunctor _ 0).obj (.of B (W ⧸ D)) :=
  have := hq
  have := isLE_transport F (.of A (V ⧸ C))
  isoSingleFunctorHomology _ 0 ≪≫ (singleFunctor _ 0).mapIso e.cokernelH0Equiv.toModuleIso

end StepComparison

end TauCeti.Prismatic.Nygaard
