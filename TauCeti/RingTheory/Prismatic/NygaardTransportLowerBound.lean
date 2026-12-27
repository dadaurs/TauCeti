/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardRegularTransport
public import TauCeti.RingTheory.AdicCompletion.DerivedComplete.RightTExact
import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle

/-!
# Lower cohomological bounds from a special fibre calculation

In the base change and detection arguments of Bhatt–Scholze,
Proposition 12.8, the lower bounds on transport can be checked on
modules killed by a power of the ideal of definition. We first lift
a bound from reduction modulo a regular parameter using derived
Nakayama on each negative cohomology group.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits DerivedCategory DerivedCategory.TStructure Ideal
open scoped Pointwise

universe w w' u

namespace TauCeti.Prismatic.Nygaard

variable {A B : Type u} [CommRing A] [CommRing B]
  [HasDerivedCategory.{w} (ModuleCat.{u} A)] [HasDerivedCategory.{w'} (ModuleCat.{u} B)]
  {J : Ideal B} (hJ : J.FG) (f : A →+* B) (p : ℕ) (hp : (p : B) ∈ J)

local notation "T" => derivedCompletedBaseChange J hJ f

omit [HasDerivedCategory (ModuleCat A)] [HasDerivedCategory (ModuleCat B)] in
theorem act_natCast (X : ModuleCat.{u} A) :
    act X (p : A) = p • 𝟙 X := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (p : A) • x = p • x
  exact Nat.cast_smul_eq_nsmul _ _ _

include hp in
/-- If multiplication by `p` is surjective after completed transport on
one cohomology group, that group vanishes. -/
theorem isZero_homology_of_epi_natCast (X : ModuleCat.{u} A) (i : ℤ)
    (he : Epi (((transport T) ⋙ homologyFunctor (ModuleCat B) i).map (act X (p : A)))) :
    IsZero ((homologyFunctor (ModuleCat B) i).obj ((transport T).obj X)) := by
  let Y := (transport T).obj X
  let N := (homologyFunctor (ModuleCat B) i).obj Y
  have hc : IsDerivedComplete J N :=
    derivedComplete_iff_isDerivedComplete_homology.mp
      (derivedComplete_derivedCompletion_obj J hJ _) i
  rw [act_natCast, Functor.map_nsmul, CategoryTheory.Functor.map_id] at he
  apply ModuleCat.isZero_iff_subsingleton.mpr
  apply (hc.of_le ((span_singleton_le_iff_mem _).mpr hp)).subsingleton_of_smul_top_eq_top
    (Submodule.fg_span_singleton _)
  rw [eq_top_iff, Submodule.ideal_span_singleton_smul]
  intro y _
  obtain ⟨x, hx⟩ := (ModuleCat.epi_iff_surjective _).mp he y
  refine ⟨x, Submodule.mem_top, ?_⟩
  change (p : B) • (show N from x) = y
  rw [Nat.cast_smul_eq_nsmul]
  exact hx

include hp in
/-- A lower bound lifts from the ordinary reduction of a module on
which the parameter acts injectively. -/
theorem isGE_transport_of_mod (X : ModuleCat.{u} A) (hx : IsSMulRegular X (p : A))
    (hm : ((transport T).obj (.of A (QuotSMulTop (p : A) X))).IsGE 0) :
    ((transport T).obj X).IsGE 0 := by
  have h := (T).map_distinguished _ (actComplex_shortExact X hx).singleTriangle_distinguished
  refine (isGE_iff _ _).mpr fun i hi ↦ isZero_homology_of_epi_natCast hJ f p hp X i ?_
  exact (HomologySequence.epi_homologyMap_mor₁_iff _ h i).mpr
    ((isZero_of_isGE ((transport T).obj (.of A (QuotSMulTop (p : A) X))) 0 i hi).eq_of_tgt _ _)

include hp in
/-- For a module killed by a second parameter and with bounded
`p`-power torsion, one needs only lower bounds on modules killed by
both the second parameter and a power of `p`. -/
theorem isGE_transport_of_bounded (e : A)
    (htors : ∀ (N : ModuleCat.{u} A) (k : ℕ), (∀ x : N, (p : A) ^ k • x = 0) →
      (∀ x : N, e • x = 0) → ((transport T).obj N).IsGE 0)
    (X : ModuleCat.{u} A) (he : ∀ x : X, e • x = 0)
    (k : ℕ) (hk : ∀ x : X, (p : A) ^ (k + 1) • x = 0 → (p : A) ^ k • x = 0) :
    ((transport T).obj X).IsGE 0 := by
  let K := LinearMap.ker (act X ((p : A) ^ k)).hom
  have hK := htors (.of A K) k (fun x ↦ Subtype.ext x.property)
    (fun x ↦ Subtype.ext (he x.val))
  have hreg : IsSMulRegular (X ⧸ K) (p : A) := by
    apply (isSMulRegular_quotient_iff_mem_of_smul_mem _ _).mpr
    intro x hx
    apply hk
    rw [pow_succ, mul_smul]
    exact hx
  have hQ : ((transport T).obj (.of A (X ⧸ K))).IsGE 0 := by
    apply isGE_transport_of_mod hJ f p hp _ hreg
    apply htors _ 1
    · rintro x
      obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ x
      rw [pow_one, ← map_smul]
      exact Submodule.Quotient.mk_eq_zero _ |>.mpr ⟨y, Submodule.mem_top, rfl⟩
    · intro x
      obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ x
      obtain ⟨z, rfl⟩ := K.mkQ_surjective y
      rw [← map_smul, ← map_smul, he, map_zero, map_zero]
  exact t.isGE₂ _ ((T).map_distinguished _
    K.shortExact_quotientShortComplex.singleTriangle_distinguished) 0 hK hQ

end TauCeti.Prismatic.Nygaard
