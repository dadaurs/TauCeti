/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardWeightInduction
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.RingTheory.Flat.Basic

/-!
# The ordinary residue span of the divided image

Reduction modulo both parameters changes the twisted coefficient
action by a surjective map. The reduced image is then the ordinary
coefficient span of the low weights. If the divided values form a
basis, both this span and its quotient are flat over the residue base.
-/

public noncomputable section

open Ideal
open scoped Pointwise

namespace TauCeti.Prismatic.Nygaard

variable {R K D ι : Type*} [CommRing R] [CommRing K] [CommRing D]
  [Algebra R D] {θ : D →+* D} {r d : D} (hd : IsRegular d)
  (hr : θ r = r) [Algebra K (D ⧸ (span {r} ⊔ span {d}))]
  (σ : R →+* K) (hsur : Function.Surjective σ)
  (hσ : ∀ a : R, algebraMap K (D ⧸ (span {r} ⊔ span {d})) (σ a) =
    Ideal.Quotient.mk (span {r} ⊔ span {d}) (θ (algebraMap R D a)))

local notation "I" => (span (singleton r) ⊔ span (singleton d))
local notation "N" => fil θ (span (singleton d))

include hr hsur hσ in
theorem residue_span (n : ℕ) (v : ι → N n)
    (hs : SpansStep R (filtration θ (span {d})) r n (fun a ↦ (v a).val)) :
    Set.range (residueDivided hd (N) (fun _ ↦ le_rfl) r n) =
      (Submodule.span K (Set.range (fun a ↦ residueDivided hd (N) (fun _ ↦ le_rfl) r n
        (v a))) : Set (D ⧸ I)) := by
  rw [SpansStep, filtration_ideal] at hs
  let l := residueDivided hd (N) (fun _ ↦ le_rfl) r n
  have hlin (a : R) (x : N n) : l (algebraMap R D a • x) = σ a • l x :=
    residueDivided_algebra_smul hd (N) (fun _ ↦ le_rfl) σ hσ n x a
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨a, ha, b, hb, he⟩ := Submodule.mem_sup.mp (hs x.property)
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp ha
    let t : N n := ∑ j ∈ c.support, algebraMap R D (c j) • v j
    have ht : (t : D) = a := by
      unfold t
      rw [Submodule.coe_sum]
      simpa only [Finsupp.sum, Submodule.coe_smul_of_tower, Algebra.smul_def,
        smul_eq_mul, Algebra.algebraMap_self_apply] using hc
    have ht' : (x - t).val ∈ stepError (N) r n := by
      change x.val - t.val ∈ _
      rwa [ht, ← he, add_sub_cancel_left]
    have hz : l (x - t) = 0 :=
      residueDivided_stepError hd hr (N) (fun _ ↦ le_rfl) n _ ht'
    rw [map_sub, sub_eq_zero] at hz
    change l x ∈ Submodule.span K (Set.range (fun a ↦ l (v a)))
    rw [hz]
    unfold t
    rw [map_sum]
    apply Submodule.sum_mem
    intro j _
    rw [hlin]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · intro hy
    change y ∈ Submodule.span K (Set.range (fun a ↦ l (v a))) at hy
    change y ∈ Set.range l
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, rfl⟩ := hx
      exact ⟨v a, rfl⟩
    | zero => exact ⟨0, map_zero l⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := hy
      exact ⟨a + b, map_add l _ _⟩
    | smul c x _ hx =>
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := hsur c
      exact ⟨_, hlin b a⟩

variable {V : Type*} [AddCommGroup V] [Module K V]

theorem flat_span_image {v : ι → V} (hi : LinearIndependent K v) (s : Set ι) :
    Module.Flat K (Submodule.span K (v '' s)) := by
  have he : v '' s = Set.range (fun a : s ↦ v a) := by
    ext x
    simp
  rw [he]
  have : Module.Free K (Submodule.span K (Set.range (fun a : s ↦ v a))) :=
    Module.Free.of_basis (Module.Basis.span (hi.comp (fun a : s ↦ a.val) Subtype.val_injective))
  infer_instance

theorem flat_quotient_span_image {v : ι → V} (hi : LinearIndependent K v)
    (hs : Submodule.span K (Set.range v) = ⊤) (s : Set ι) :
    Module.Flat K (V ⧸ Submodule.span K (v '' s)) := by
  have hc := hi.isCompl_span_image hs (isCompl_compl : IsCompl s sᶜ)
  have := flat_span_image hi sᶜ
  exact Module.Flat.of_linearEquiv (Submodule.quotientEquivOfIsCompl _ _ hc)

local notation "T" => twist θ (D ⧸ span (singleton d))

/-- Forget the scalar twist and reduce the target by the other parameter. -/
@[expose] def residueMap (θ : D →+* D) (r d : D) :
    twist θ (D ⧸ span {d}) →+ D ⧸ (span {r} ⊔ span {d}) :=
  (Ideal.Quotient.factor (le_sup_right : span {d} ≤ span {r} ⊔ span {d})).toAddMonoidHom

theorem residueMap_surj : Function.Surjective (residueMap θ r d) := by
  intro y
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  exact ⟨Ideal.Quotient.mk (span {d}) x, rfl⟩

include hr in
theorem residueMap_zero_iff (x : T) :
    residueMap θ r d x = 0 ↔ ∃ y : T, r • y = x := by
  obtain ⟨w, hw⟩ := Ideal.Quotient.mk_surjective (show D ⧸ span {d} from x)
  constructor
  · intro hx
    have h : Ideal.Quotient.mk I w = 0 := (congrArg (residueMap θ r d) hw).trans hx
    obtain ⟨a, ha, b, hb, he⟩ := Submodule.mem_sup.mp (Ideal.Quotient.eq_zero_iff_mem.mp h)
    obtain ⟨u, rfl⟩ := mem_span_singleton.mp ha
    refine ⟨Ideal.Quotient.mk (span {d}) u, ?_⟩
    change Ideal.Quotient.mk (span {d}) (θ r) * Ideal.Quotient.mk (span {d}) u = _
    rw [hr, ← hw, ← he, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hb, add_zero, map_mul]
  · rintro ⟨y, rfl⟩
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (show D ⧸ span {d} from y)
    change Ideal.Quotient.factor (le_sup_right : span {d} ≤ I)
      (Ideal.Quotient.mk _ (θ r) * (show D ⧸ span {d} from y)) = 0
    rw [hr, ← ha, map_mul]
    exact mul_eq_zero_of_left (Ideal.Quotient.eq_zero_iff_mem.mpr
      (show r ∈ I from mem_sup_left (mem_span_singleton_self _))) _

include hσ in
theorem residueMap_smul (a : R) (x : T) :
    residueMap θ r d (algebraMap R D a • x) = σ a • residueMap θ r d x := by
  change Ideal.Quotient.factor (le_sup_right : span {d} ≤ I)
    (Ideal.Quotient.mk _ (θ (algebraMap R D a)) * (show D ⧸ span {d} from x)) = _
  rw [map_mul, Algebra.smul_def, hσ]
  rfl

theorem residueMap_range (n : ℕ) :
    residueMap θ r d '' ((gradeToTwist θ hd n).hom.range : Set (T)) =
      Set.range (residueDivided hd (N) (fun _ ↦ le_rfl) r n) := by
  ext y
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    induction x using Submodule.Quotient.induction_on with
    | H x =>
      refine ⟨x, ?_⟩
      change _ = residueMap θ r d (grDividedFrobenius θ hd n (Submodule.Quotient.mk x))
      rw [residueDivided_apply, grDividedFrobenius_mk]
      rfl
  · rintro ⟨x, rfl⟩
    refine ⟨_, ⟨Submodule.Quotient.mk x, rfl⟩, ?_⟩
    change residueMap θ r d (grDividedFrobenius θ hd n (Submodule.Quotient.mk x)) = _
    rw [residueDivided_apply, grDividedFrobenius_mk]
    rfl

include hr hsur hσ in
theorem residueMap_weighted {e : R} (he : θ (algebraMap R D e) = d)
    (w : ι → ℕ) (u U : ι → D) (hU : ∀ a, d ^ w a * U a = θ (u a))
    (n : ℕ) (hs : SpansStep R (filtration θ (span {d})) r n (weighted e w u n)) :
    residueMap θ r d '' ((gradeToTwist θ hd n).hom.range : Set (T)) =
      (Submodule.span K ((fun a ↦ Ideal.Quotient.mk I (U a)) '' {a | w a ≤ n}) :
        Set (D ⧸ I)) := by
  rw [residueMap_range, residue_span hd hr σ hsur hσ n
    (fun a ↦ ⟨_, weighted_fil_mem he w u U hU n a⟩) hs]
  simp_rw [residueDivided_weighted hd he (N) (fun _ ↦ le_rfl) w u U hU]
  congr 2
  ext x
  simp

end TauCeti.Prismatic.Nygaard
