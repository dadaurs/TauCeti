/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.Exact
public import Mathlib.RingTheory.Ideal.Span
public import TauCeti.Condensed.Light.Solid.Product

import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Condensed.Light.Epi
import Mathlib.RingTheory.PrincipalIdealDomain
import TauCeti.Condensed.Light.Basic
import TauCeti.Condensed.Light.ProductCoordinates

/-!
# Kernels of endomorphisms of the countable product of discrete coefficients

Let `R` be a quotient of `ℤ` and let `∏_ℕ R` be the countable product of discrete copies of `R` in
light condensed modules. The kernel of every endomorphism of `∏_ℕ R` is a quotient of `∏_ℕ R`
(`TauCeti.exists_exact_pi_endomorphism`).

An endomorphism of `∏_ℕ R` is given by a matrix with finitely supported rows, so its kernel is
the module `K` of solutions of a system of linear equations in finitely many variables each. For
each `m` the values at `m` of the elements of `K` that vanish below `m` form an ideal of `R`, which
is principal. Choose `u_m` in `K`, vanishing below `m`, whose value at `m` generates this ideal.
Successive elimination of coordinates writes each `x` in `K` as `∑_m a_m u_m`, where `a_m` only
depends on `x_0, …, x_m`. The sum is finite in each coordinate, so `(a_m) ↦ ∑_m a_m u_m` is a map
from `∏_ℕ R` onto `K`. The coefficients of a family of elements of `K` with locally constant
coordinates are locally constant, so the map is surjective on sections over every light profinite
set.
-/

public section

universe u

open CategoryTheory Limits LightCondensed LightProfinite Opposite

namespace TauCeti

section Elimination

variable {R : Type*} [CommRing R] (K : Submodule R (ℕ → R))

/-- The elements of `K` that vanish below `m`. -/
private def vanishing (m : ℕ) : Submodule R (ℕ → R) :=
  K ⊓ ⨅ k ∈ Set.Iio m, LinearMap.ker (LinearMap.proj k)

private lemma mem_vanishing {m : ℕ} {x : ℕ → R} :
    x ∈ vanishing K m ↔ x ∈ K ∧ ∀ k < m, x k = 0 := by
  simp [vanishing]

variable [IsPrincipalIdealRing R]

private lemma exists_generator (m : ℕ) :
    ∃ u ∈ vanishing K m, ∀ x ∈ vanishing K m, ∃ a, x m = a * u m := by
  obtain ⟨d, hd⟩ := (IsPrincipalIdealRing.principal
    ((vanishing K m).map (LinearMap.proj (R := R) (φ := fun _ : ℕ ↦ R) m))).principal
  obtain ⟨u, hu, rfl⟩ := (Submodule.mem_map (p := vanishing K m)).1
    (hd ▸ Submodule.mem_span_singleton_self d)
  refine ⟨u, hu, fun x hx ↦ ?_⟩
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 (hd ▸ Submodule.mem_map_of_mem hx)
  exact ⟨a, ha.symm⟩

/-- Successive elimination in a submodule `K` of `R^ℕ` over a principal ideal ring: there are
elements `u m` of `K`, vanishing below `m`, such that every element of `K` is a combination of
them whose coefficient at `m` only depends on the coordinates up to `m`. -/
private lemma exists_elimination :
    ∃ (u : ℕ → ℕ → R) (a : (ℕ → R) → ℕ → R), (∀ m, u m ∈ K) ∧ (∀ m, ∀ k < m, u m k = 0) ∧
      (∀ x y m, (∀ k ≤ m, x k = y k) → a x m = a y m) ∧
      ∀ x ∈ K, ∀ k, x k = ∑ m ∈ Finset.range (k + 1), a x m * u m k := by
  classical
  choose u hu hgen using exists_generator K
  -- The quotient of `r` by the generator at `m`, when it exists.
  let q (m : ℕ) (r : R) : R := if h : ∃ b, r = b * u m m then h.choose else 0
  have hq (m : ℕ) (r : R) (h : ∃ b, r = b * u m m) : r = q m r * u m m := by
    simpa only [q, h, dite_true] using h.choose_spec
  let a (x : ℕ → R) (m : ℕ) : R := Nat.strongRecOn m fun m a ↦
    q m (x m - ∑ i : Fin m, a i i.isLt * u i m)
  have ha (x : ℕ → R) (m : ℕ) : a x m = q m (x m - ∑ i ∈ Finset.range m, a x i * u i m) := by
    rw [← Fin.sum_univ_eq_sum_range (fun i ↦ a x i * u i m)]
    exact Nat.strongRecOn_eq _ _
  refine ⟨u, a, fun m ↦ ((mem_vanishing K).1 (hu m)).1, fun m ↦ ((mem_vanishing K).1 (hu m)).2,
    fun x y m ↦ ?_, fun x hx ↦ ?_⟩
  · induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro h
      rw [ha, ha, h m le_rfl]
      congr 2
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi := Finset.mem_range.1 hi
      rw [ih i hi fun k hk ↦ h k (hk.trans hi.le)]
  · -- After subtracting the first `n` terms the remainder vanishes below `n`.
    have hrem (n : ℕ) : x - ∑ i ∈ Finset.range n, a x i • u i ∈ vanishing K n := by
      induction n with
      | zero => simpa [mem_vanishing] using hx
      | succ n ih =>
        have hn := hq n _ (hgen n _ ih)
        rw [Finset.sum_range_succ, ← sub_sub]
        have h₁ := (mem_vanishing K).1 ih
        have h₂ := (mem_vanishing K).1 (hu n)
        refine (mem_vanishing K).2 ⟨K.sub_mem h₁.1 (K.smul_mem _ h₂.1), fun k hk ↦ ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
        · rw [Pi.sub_apply, h₁.2 k hk, Pi.smul_apply, h₂.2 k hk, smul_zero, sub_zero]
        · rw [Pi.sub_apply, hn, Pi.smul_apply, smul_eq_mul, sub_eq_zero, ha]
          simp [Finset.sum_apply]
    intro k
    have h := ((mem_vanishing K).1 (hrem (k + 1))).2 k k.lt_succ_self
    simpa [sub_eq_zero, Finset.sum_apply] using h

end Elimination

variable {R : Type u} [CommRing R]

local notation "D" => LightCondMod.LocallyConstant.functor R

/-- The endomorphism of `∏_ℕ R` given by a matrix with finitely supported rows. -/
private noncomputable def piMatrix (A : ℕ → ℕ →₀ R) :
    (∏ᶜ fun _ : ℕ ↦ (D).obj (ModuleCat.of R R)) ⟶ ∏ᶜ fun _ : ℕ ↦ (D).obj (ModuleCat.of R R) :=
  Pi.lift fun j ↦ ∑ k ∈ (A j).support, Pi.π _ k ≫
    (D).map (ModuleCat.ofHom (LinearMap.toSpanSingleton R R (A j k)))

private lemma lightPiCoord_piMatrix (A : ℕ → ℕ →₀ R) {S : LightProfinite.{u}}
    (x : (∏ᶜ fun _ : ℕ ↦ (D).obj (ModuleCat.of R R)).obj.obj (op S)) (j : ℕ) (s : S) :
    lightPiCoord j ((piMatrix A).hom.app (op S) x) s =
      ∑ k ∈ (A j).support, lightPiCoord k x s * A j k := by
  obtain ⟨g, rfl⟩ := S.freeModuleHomEquiv.surjective x
  rw [← LightProfinite.freeModuleHomEquiv_postcomp, lightPiCoord_freeModuleHomEquiv, Category.assoc,
    piMatrix, Pi.lift_comp_π, Preadditive.comp_sum, map_sum, map_sum]
  rw [sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Category.assoc, freeModuleHomEquiv_postcomp,
    ModuleCat.lightLocallyConstantSectionsEquiv_map_app_apply, lightPiCoord_freeModuleHomEquiv]
  rfl

/-- Every endomorphism of `∏_ℕ R` is given by a matrix with finitely supported rows. -/
private lemma exists_eq_piMatrix (hR : Function.Surjective (Int.cast : ℤ → R))
    (f : (∏ᶜ fun _ : ℕ ↦ (D).obj (ModuleCat.of R R)) ⟶
      ∏ᶜ fun _ : ℕ ↦ (D).obj (ModuleCat.of R R)) : ∃ A, f = piMatrix A := by
  classical
  choose F a h using fun j ↦ exists_pi_hom_eq_sum hR (ModuleCat.of R R) (f ≫ Pi.π _ j)
  refine ⟨fun j ↦ Finsupp.onFinset (F j) (fun k ↦ if k ∈ F j then a j k else 0)
    (by simp +contextual),
    Pi.hom_ext _ _ fun j ↦ ?_⟩
  rw [h, piMatrix, Pi.lift_comp_π]
  symm
  refine (Finset.sum_subset Finsupp.support_onFinset_subset fun k _ hk' ↦ ?_).trans
    (Finset.sum_congr rfl fun k hk ↦ ?_)
  · rw [Finsupp.notMem_support_iff.1 hk', LinearMap.toSpanSingleton_zero, ModuleCat.ofHom_zero,
      Functor.map_zero, comp_zero]
  · simp [hk]

/-- For a quotient `R` of `ℤ`, the kernel of every endomorphism of the countable product of discrete
copies of `R` is a quotient of that product. -/
theorem exists_exact_pi_endomorphism (hR : Function.Surjective (Int.cast : ℤ → R))
    (f : (∏ᶜ fun _ : ℕ ↦ (D).obj (ModuleCat.of R R)) ⟶
      ∏ᶜ fun _ : ℕ ↦ (D).obj (ModuleCat.of R R)) :
    ∃ (g : (∏ᶜ fun _ : ℕ ↦ (D).obj (ModuleCat.of R R)) ⟶
      ∏ᶜ fun _ : ℕ ↦ (D).obj (ModuleCat.of R R)) (w : g ≫ f = 0),
        (ShortComplex.mk g f w).Exact := by
  classical
  have : IsPrincipalIdealRing R := .of_surjective (Int.castRingHom R) hR
  obtain ⟨A, rfl⟩ := exists_eq_piMatrix hR f
  let K : Submodule R (ℕ → R) :=
    { carrier := {x | ∀ j, ∑ k ∈ (A j).support, x k * A j k = 0}
      add_mem' hx hy j := by simp [add_mul, Finset.sum_add_distrib, hx j, hy j]
      zero_mem' j := by simp
      smul_mem' r x hx j := by simp [mul_assoc, ← Finset.mul_sum, hx j] }
  obtain ⟨u, a, huK, hu, ha, haK⟩ := exists_elimination K
  let B (k : ℕ) : ℕ →₀ R := Finsupp.onFinset (Finset.range (k + 1))
    (fun m ↦ if m < k + 1 then u m k else 0) (by simp +contextual)
  have hB {S : LightProfinite.{u}} (y : (∏ᶜ fun _ : ℕ ↦ (D).obj (ModuleCat.of R R)).obj.obj (op S))
      (k : ℕ) (s : S) : lightPiCoord k ((piMatrix B).hom.app (op S) y) s =
        ∑ m ∈ Finset.range (k + 1), lightPiCoord m y s * u m k := by
    rw [lightPiCoord_piMatrix]
    refine (Finset.sum_subset Finsupp.support_onFinset_subset fun m _ hm ↦ ?_).trans
      (Finset.sum_congr rfl fun m hm ↦ ?_)
    · rw [Finsupp.notMem_support_iff.1 hm, mul_zero]
    · simp [B, Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)]
  have w : piMatrix B ≫ piMatrix A = 0 := by
    refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun S ↦ ModuleCat.hom_ext
      (LinearMap.ext fun y ↦ lightPiCoord_ext fun j s ↦ ?_)))
    refine (lightPiCoord_piMatrix A _ j s).trans ?_
    obtain ⟨N, hN⟩ := (A j).support.exists_nat_subset_range
    have h (k) (hk : k ∈ (A j).support) : lightPiCoord k ((piMatrix B).hom.app S y) s =
        ∑ m ∈ Finset.range N, lightPiCoord m y s * u m k := by
      refine (hB y k s).trans (Finset.sum_subset (Finset.range_subset_range.2
        (Finset.mem_range.1 (hN hk))) fun m _ hm ↦ ?_)
      rw [hu m k (by simpa using hm), mul_zero]
    refine (Finset.sum_congr rfl fun k hk ↦ congrArg (· * A j k) (h k hk)).trans ?_
    simp_rw [Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    refine (Finset.sum_eq_zero fun m _ ↦ ?_).trans
      (congrArg (· s) (map_zero (lightPiCoord j))).symm
    rw [← Finset.mul_sum, huK m j, mul_zero]
  refine ⟨piMatrix B, w, (ShortComplex.exact_iff_epi_kernel_lift _).2
    ((LightCondMod.epi_iff_locallySurjective_on_lightProfinite R _).2 fun S y ↦ ?_)⟩
  let x := (kernel.ι (piMatrix A)).hom.app (op S) y
  have hx (s : S) : (fun k ↦ lightPiCoord k x s) ∈ K := fun j ↦ by
    have hx₀ : (piMatrix A).hom.app (op S) x = 0 :=
      (NatTrans.comp_app_apply _ _ _ _).symm.trans
        (congrArg (fun φ : kernel (piMatrix A) ⟶ _ ↦ φ.hom.app (op S) y)
          (kernel.condition (piMatrix A)))
    rw [← lightPiCoord_piMatrix, hx₀, map_zero, zero_apply]
  let c (m : ℕ) : LocallyConstant S R :=
    { toFun s := a (fun k ↦ lightPiCoord k x s) m
      isLocallyConstant := (IsLocallyConstant.iff_eventually_eq _).2 fun s ↦ by
        have h : ∀ᶠ t in nhds s, ∀ k ∈ Finset.range (m + 1),
            lightPiCoord k x t = lightPiCoord k x s :=
          (Finset.eventually_all _).2 fun k _ ↦
            (lightPiCoord k x).isLocallyConstant.eventually_eq s
        exact h.mono fun t ht ↦ ha _ _ m fun k hk ↦
          ht k (Finset.mem_range.2 (Nat.lt_succ_of_le hk)) }
  obtain ⟨z, hz⟩ := exists_lightPiCoord_eq c
  refine ⟨S, 𝟙 S, Function.surjective_id, z, ?_⟩
  have hzx : (piMatrix B).hom.app (op S) z = x := lightPiCoord_ext fun k s ↦ by
    rw [hB, haK _ (hx s) k]
    exact Finset.sum_congr rfl fun m _ ↦ congrArg (· * u m k) (congrArg (· s) (hz m))
  -- Sections over `S` are maps out of the free module on `S`, so the inclusion of the kernel is
  -- injective on them.
  obtain ⟨z, rfl⟩ := S.freeModuleHomEquiv.surjective z
  obtain ⟨y, rfl⟩ := S.freeModuleHomEquiv.surjective y
  refine Eq.trans ?_ (congrArg (fun φ : (kernel (piMatrix A)).obj.obj (op S) ⟶ _ ↦
    φ.hom (S.freeModuleHomEquiv y))
    ((kernel (piMatrix A)).obj.map_id (op S))).symm
  refine (freeModuleHomEquiv_postcomp _ _).symm.trans (congrArg _ ?_)
  rw [← cancel_mono (kernel.ι (piMatrix A)), Category.assoc, kernel.lift_ι]
  apply S.freeModuleHomEquiv.injective
  rw [freeModuleHomEquiv_postcomp, hzx, freeModuleHomEquiv_postcomp]

end TauCeti
