/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.Away.Basic
public import TauCeti.Algebra.Category.BKFModule.Basic

/-!
# Rank-one Breuil–Kisin–Fargues modules and twists

For a unit `u` of `L`, the free module `A` of rank one with Frobenius `a ↦ u • (1 ⊗ φ(a))` is a
Breuil–Kisin–Fargues module (`TauCeti.BKFModule.rankOne`), the one of the F-crystal
`TauCeti.Prismatic.FCrystal.OverPrism.rankOne`. In the bases `1 ⊗ 1` of `L ⊗_{A,φ} A` and
`L ⊗_A A` its linearized Frobenius is multiplication by `u`. For `u = 1` it is the unit object
`(A, φ)` (`TauCeti.BKFModule.unit`).

A morphism from the module of `u` to the module of `v` is multiplication by an element `a` of `A`
with `a u = v φ(a)` in `L` (`TauCeti.BKFModule.rankOneHomEquiv`), and it is an isomorphism exactly
when `a` is a unit (`TauCeti.BKFModule.nonempty_rankOne_iso_iff`).

When `L = A[1/d]`, the **twist** `A{n}` for `n ∈ ℤ` (`TauCeti.BKFModule.twist`) is the rank-one
module with `u = d ^ (-n)`: on the chosen basis of `A{1}` the linearized Frobenius is multiplication
by `d⁻¹`, not by `1` or by `d`. This is the convention for the Breuil–Kisin–Fargues twist
`A_inf{1}` of Bhatt, Morrow and Scholze, Example 4.24, for `d = ξ̃`. If `d` is a non-zero-divisor and
not a unit, the twists are pairwise non-isomorphic (`TauCeti.BKFModule.nonempty_twist_iso_iff`).

## Main definitions

* `TauCeti.BKFModule.rankOne ϖ u`: the rank-one module with Frobenius `a ↦ u • (1 ⊗ φ(a))`.
* `TauCeti.BKFModule.unit φ L ϖ`: the unit object `(A, φ)`.
* `TauCeti.BKFModule.rankOneHomEquiv`: the morphisms between rank-one modules.
* `TauCeti.BKFModule.twist φ L ϖ d n`: the twist `A{n}`, for `L = A[1/d]`.

## Main results

* `TauCeti.BKFModule.rankOne_linearization_hom_oneTmul_one` and
  `TauCeti.BKFModule.twist_linearization_hom_oneTmul_one`: the linearized Frobenius on the basis.
* `TauCeti.BKFModule.nonempty_rankOne_iso_iff`: when two rank-one modules are isomorphic.
* `TauCeti.BKFModule.nonempty_twist_iso_iff`: `A{m} ≅ A{n}` only for `m = n`.

## References

* B. Bhatt, M. Morrow and P. Scholze, *Integral `p`-adic Hodge theory*, arXiv:1602.03148v3,
  Definition 4.22 and Example 4.24.
-/

public section

noncomputable section

open CategoryTheory
open scoped ChangeOfRings nonZeroDivisors

universe u

namespace TauCeti.BKFModule

open Prismatic.FCrystal (OverPrism)

variable {A : Type u} [CommRing A] {φ : A →+* A} {L : Type u} [CommRing L] [Algebra A L] (ϖ : A)

section RankOne

variable (φ) in
/-- The **rank-one Breuil–Kisin–Fargues module** with Frobenius `a ↦ u • (1 ⊗ φ(a))` on the free
module `A`, for a unit `u` of `L`. -/
@[expose] def rankOne (u : Lˣ) : BKFModule φ L ϖ :=
  haveI : Module.Free A (OverPrism.rankOne φ L u).carrier := inferInstanceAs (Module.Free A A)
  ofFCrystal ϖ (OverPrism.rankOne φ L u)

variable (u v : Lˣ)

@[simp] theorem rankOne_carrier : (rankOne φ ϖ u).carrier = ModuleCat.of A A := (rfl)

theorem isFree_rankOne : isFree φ L ϖ (rankOne φ ϖ u) := inferInstanceAs (Module.Free A A)

@[simp]
theorem rankOne_frobenius_apply (a : A) :
    (rankOne φ ϖ u).frobenius a =
      (u : L) • ModuleCat.ExtendScalars.oneTmul (algebraMap A L) (ModuleCat.of A A) (φ a) :=
  haveI : Module.Free A (OverPrism.rankOne φ L u).carrier := inferInstanceAs (Module.Free A A)
  (LinearMap.congr_fun (ofFCrystal_frobenius (ϖ := ϖ) (OverPrism.rankOne φ L u)) a).trans
    (OverPrism.rankOne_frobenius_apply φ L u a)

/-- In the bases `1 ⊗ 1`, the linearized Frobenius of the rank-one module of `u` is multiplication
by `u`. -/
theorem rankOne_linearization_hom_oneTmul_one :
    (rankOne φ ϖ u).linearization.hom
        (ModuleCat.ExtendScalars.oneTmul ((algebraMap A L).comp φ) (ModuleCat.of A A) (1 : A)) =
      (u : L) • ModuleCat.ExtendScalars.oneTmul (algebraMap A L) (ModuleCat.of A A) (1 : A) := by
  refine ((rankOne φ ϖ u).linearization_hom_oneTmul (1 : A)).trans ?_
  rw [rankOne_frobenius_apply, map_one]

variable (φ L) in
/-- The **unit Breuil–Kisin–Fargues module** `(A, φ)`, with Frobenius `a ↦ 1 ⊗ φ(a)`. -/
abbrev unit : BKFModule φ L ϖ :=
  rankOne φ ϖ 1

theorem unit_frobenius_apply (a : A) :
    (unit φ L ϖ).frobenius a =
      ModuleCat.ExtendScalars.oneTmul (algebraMap A L) (ModuleCat.of A A) (φ a) := by
  rw [rankOne_frobenius_apply, Units.val_one, one_smul]

/-- `1 ⊗ a` is a multiple of the basis vector `1 ⊗ 1` of `L ⊗_A A`. -/
private theorem oneTmul_eq_smul (a : A) :
    ModuleCat.ExtendScalars.oneTmul (algebraMap A L) (ModuleCat.of A A) a =
      algebraMap A L a • ModuleCat.ExtendScalars.oneTmul (algebraMap A L) (ModuleCat.of A A)
        (1 : A) := by
  rw [← map_smulₛₗ, smul_eq_mul, mul_one]

/-- The basis vector `1 ⊗ 1` of `L ⊗_A A` has no torsion. -/
private theorem smul_oneTmul_one_inj {s t : L} :
    s • ModuleCat.ExtendScalars.oneTmul (algebraMap A L) (ModuleCat.of A A) (1 : A) =
        t • ModuleCat.ExtendScalars.oneTmul (algebraMap A L) (ModuleCat.of A A) (1 : A) ↔
      s = t := by
  let b := ModuleCat.ExtendScalars.basis (algebraMap A L) (M := ModuleCat.of A A)
    (Module.Basis.singleton Unit A)
  have hb : ModuleCat.ExtendScalars.oneTmul (algebraMap A L) (ModuleCat.of A A) (1 : A) =
      b () := by
    rw [ModuleCat.ExtendScalars.basis_apply, Module.Basis.singleton_apply]
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  rw [hb] at h
  simpa using congrArg (fun x ↦ b.repr x ()) h

variable {u v} in
/-- Multiplication by `a` on `A` commutes with the linearized Frobenii of the rank-one modules of
`u` and `v` exactly when `a u = v φ(a)` in `L`. -/
theorem map_toSpanSingleton_comp_rankOne_linearization_hom_iff (a : A) :
    (ModuleCat.extendScalars ((algebraMap A L).comp φ)).map
          (ModuleCat.ofHom (LinearMap.toSpanSingleton A A a)) ≫ (rankOne φ ϖ v).linearization.hom =
        (rankOne φ ϖ u).linearization.hom ≫ (ModuleCat.extendScalars (algebraMap A L)).map
          (ModuleCat.ofHom (LinearMap.toSpanSingleton A A a)) ↔
      algebraMap A L a * u = v * algebraMap A L (φ a) := by
  refine (map_comp_linearization_hom_iff (M := rankOne φ ϖ u) (N := rankOne φ ϖ v)
    (ModuleCat.ofHom (LinearMap.toSpanSingleton A A a))).trans ?_
  have key (m : A) : (ModuleCat.extendScalars (algebraMap A L)).map
        (ModuleCat.ofHom (LinearMap.toSpanSingleton A A a)) ((rankOne φ ϖ u).frobenius m) =
      (rankOne φ ϖ v).frobenius (ModuleCat.ofHom (LinearMap.toSpanSingleton A A a) m) ↔
      algebraMap A L (φ m) * (algebraMap A L a * u) =
        algebraMap A L (φ m) * (v * algebraMap A L (φ a)) := by
    rw [rankOne_frobenius_apply, rankOne_frobenius_apply, map_smul]
    refine (Eq.congr (congrArg _ (ModuleCat.ExtendScalars.map_oneTmul _ _ _)) rfl).trans ?_
    simp only [ConcreteCategory.hom_ofHom, LinearMap.toSpanSingleton_apply,
      smul_eq_mul]
    rw [oneTmul_eq_smul, oneTmul_eq_smul (φ (m * a)), smul_smul, smul_smul, smul_oneTmul_one_inj]
    simp only [map_mul]
    refine Eq.congr ?_ ?_ <;> ring
  exact ⟨fun h ↦ by simpa using (key 1).mp (h (1 : A)), fun h m ↦ (key m).mpr (by rw [h])⟩

variable {u v} in
/-- The underlying linear map of a morphism of rank-one modules, as an endomorphism of `A`. -/
private abbrev toEnd (f : rankOne φ ϖ u ⟶ rankOne φ ϖ v) : A →ₗ[A] A :=
  f.hom.hom.hom

variable {u v} in
private theorem algebraMap_toEnd_one (f : rankOne φ ϖ u ⟶ rankOne φ ϖ v) :
    algebraMap A L (toEnd ϖ f 1) * u = v * algebraMap A L (φ (toEnd ϖ f 1)) := by
  rw [← map_toSpanSingleton_comp_rankOne_linearization_hom_iff ϖ]
  have h : ModuleCat.ofHom (LinearMap.toSpanSingleton A A (toEnd ϖ f 1)) = f.hom.hom :=
    ModuleCat.hom_ext (LinearMap.ext_ring (one_smul A _))
  rw [h]
  exact comm f

/-- Morphisms of rank-one Breuil–Kisin–Fargues modules, from that of `u` to that of `v`, are the
elements `a` of `A` with `a u = v φ(a)` in `L`: a morphism `f` corresponds to `f 1`. -/
def rankOneHomEquiv :
    (rankOne φ ϖ u ⟶ rankOne φ ϖ v) ≃
      {a : A // algebraMap A L a * u = v * algebraMap A L (φ a)} where
  toFun f := ⟨f.hom.hom.hom (1 : A), algebraMap_toEnd_one ϖ f⟩
  invFun a := homMk (ModuleCat.ofHom (LinearMap.toSpanSingleton A A a.val))
    ((map_toSpanSingleton_comp_rankOne_linearization_hom_iff ϖ a.val).mpr a.property)
  left_inv _ := hom_ext ((homMk_hom_hom _ _).trans
    (ModuleCat.hom_ext (LinearMap.ext_ring (one_smul A _))))
  right_inv a := Subtype.ext ((congrArg (fun f : ModuleCat.of A A ⟶ ModuleCat.of A A ↦
    f.hom (1 : A)) (homMk_hom_hom _ _)).trans (one_smul A a.val))

@[simp]
theorem rankOneHomEquiv_apply_coe (f : rankOne φ ϖ u ⟶ rankOne φ ϖ v) :
    (rankOneHomEquiv ϖ u v f : A) = f.hom.hom.hom (1 : A) := (rfl)

/-- The morphism of rank-one modules given by `a` is multiplication by `a`. -/
@[simp]
theorem rankOneHomEquiv_symm_hom_hom
    (a : {a : A // algebraMap A L a * u = v * algebraMap A L (φ a)}) :
    ((rankOneHomEquiv ϖ u v).symm a).hom.hom =
      ModuleCat.ofHom (LinearMap.toSpanSingleton A A a.val) :=
  homMk_hom_hom _ _

/-- The rank-one modules of `u` and `v` are isomorphic exactly when `a u = v φ(a)` for some unit
`a` of `A`. -/
theorem nonempty_rankOne_iso_iff :
    Nonempty (rankOne φ ϖ u ≅ rankOne φ ϖ v) ↔
      ∃ a : Aˣ, algebraMap A L a * u = v * algebraMap A L (φ a) := by
  refine ⟨fun ⟨e⟩ ↦ ?_, fun ⟨a, ha⟩ ↦ ?_⟩
  · -- The inverse of `e 1` is the value at `1` of the inverse of `e`.
    have h : toEnd ϖ e.inv (toEnd ϖ e.hom 1) = 1 :=
      ((forget φ L ϖ).mapIso e).hom_inv_id_apply (1 : A)
    have hfg : toEnd ϖ e.hom 1 * toEnd ϖ e.inv 1 = 1 := by
      rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one, h]
    exact ⟨.mkOfMulEqOne _ _ hfg, algebraMap_toEnd_one ϖ e.hom⟩
  · let f := (rankOneHomEquiv ϖ u v).symm ⟨a, ha⟩
    have hf : IsIso ((forget φ L ϖ).map f) := by
      rw [forget_map, rankOneHomEquiv_symm_hom_hom]
      exact (ConcreteCategory.isIso_iff_bijective _).mpr (Units.mulRight_bijective a)
    have := isIso_of_reflects_iso f (forget φ L ϖ)
    exact ⟨asIso f⟩

end RankOne

/-! ### Twists -/

section Twist

variable (φ L) (d : A) [IsLocalization.Away d L]

/-- The **twist** `A{n}`, for `L = A[1/d]`: the free module of rank one with Frobenius
`a ↦ d ^ (-n) • (1 ⊗ φ(a))`. For `A = A_inf` and `d = ξ̃` this is the Breuil–Kisin–Fargues twist
`A_inf{n}` on its chosen basis (Bhatt, Morrow and Scholze, Example 4.24). -/
@[expose] def twist (n : ℤ) : BKFModule φ L ϖ :=
  rankOne φ ϖ ((IsLocalization.Away.algebraMap_isUnit (S := L) d).unit ^ (-n))

variable {φ L}

/-- On the basis of `A{n}`, the linearized Frobenius is multiplication by `d ^ (-n)`. -/
theorem twist_linearization_hom_oneTmul_one (n : ℤ) :
    (twist φ L ϖ d n).linearization.hom
        (ModuleCat.ExtendScalars.oneTmul ((algebraMap A L).comp φ) (ModuleCat.of A A) (1 : A)) =
      (((IsLocalization.Away.algebraMap_isUnit (S := L) d).unit ^ (-n) : Lˣ) : L) •
        ModuleCat.ExtendScalars.oneTmul (algebraMap A L) (ModuleCat.of A A) (1 : A) :=
  rankOne_linearization_hom_oneTmul_one ϖ _

theorem isFree_twist (n : ℤ) : isFree φ L ϖ (twist φ L ϖ d n) := isFree_rankOne ϖ _

/-- The zeroth twist is the unit object. -/
@[simp]
theorem twist_zero : twist φ L ϖ d 0 = unit φ L ϖ := by
  rw [twist, neg_zero, zpow_zero]

/-- The linearized Frobenius of `A{1}` on the basis is `d⁻¹`: multiplied by `d` it is the
identity on the basis. -/
theorem smul_twist_one_linearization_hom_oneTmul_one :
    algebraMap A L d • (twist φ L ϖ d 1).linearization.hom
        (ModuleCat.ExtendScalars.oneTmul ((algebraMap A L).comp φ) (ModuleCat.of A A) (1 : A)) =
      ModuleCat.ExtendScalars.oneTmul (algebraMap A L) (ModuleCat.of A A) (1 : A) := by
  have h : algebraMap A L d *
      (((IsLocalization.Away.algebraMap_isUnit (S := L) d).unit ^ (-1 : ℤ) : Lˣ) : L) = 1 := by
    rw [zpow_neg_one, IsUnit.mul_val_inv]
  refine (congrArg _ (twist_linearization_hom_oneTmul_one ϖ d 1)).trans ?_
  exact (smul_smul _ _ _).trans ((congrArg (· • _) h).trans (one_smul L _))

/-- If `d` is a non-zero-divisor and not a unit, no nonzero power of `d` in `A[1/d]` is the image of
a unit of `A`. -/
private theorem eq_zero_of_unit_zpow_eq_map (hd : d ∈ A⁰) (hd' : ¬ IsUnit d) {k : ℤ} {c : Aˣ}
    (h : (IsLocalization.Away.algebraMap_isUnit (S := L) d).unit ^ k =
      Units.map (algebraMap A L).toMonoidHom c) : k = 0 := by
  have hinj : Function.Injective (algebraMap A L) :=
    IsLocalization.injective L (Submonoid.powers_le.mpr hd)
  have key (n : ℕ) (c : Aˣ) (h : (IsLocalization.Away.algebraMap_isUnit (S := L) d).unit ^ n =
      Units.map (algebraMap A L).toMonoidHom c) : n = 0 := by
    by_contra hn
    have h' : d ^ n = c := hinj (by simpa using congrArg Units.val h)
    exact hd' ((isUnit_pow_iff hn).mp (h' ▸ c.isUnit))
  obtain ⟨n, rfl | rfl⟩ := k.eq_nat_or_neg
  · exact_mod_cast key n c (by simpa using h)
  · rw [neg_eq_zero]
    exact_mod_cast key n c⁻¹ (by rw [map_inv, ← h, zpow_neg, inv_inv, zpow_natCast])

/-- If `d` is a non-zero-divisor and not a unit, the twists `A{n}` are pairwise non-isomorphic. In
particular `A{1}` is not the unit object. -/
theorem nonempty_twist_iso_iff (hd : d ∈ A⁰) (hd' : ¬ IsUnit d) {m n : ℤ} :
    Nonempty (twist φ L ϖ d m ≅ twist φ L ϖ d n) ↔ m = n := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ ⟨Iso.refl _⟩⟩
  obtain ⟨a, ha⟩ := (nonempty_rankOne_iso_iff ϖ _ _).mp h
  have ha' : Units.map (algebraMap A L).toMonoidHom a *
        (IsLocalization.Away.algebraMap_isUnit (S := L) d).unit ^ (-m) =
      (IsLocalization.Away.algebraMap_isUnit (S := L) d).unit ^ (-n) *
        Units.map (algebraMap A L).toMonoidHom (Units.map φ.toMonoidHom a) := Units.ext ha
  have hk := eq_zero_of_unit_zpow_eq_map (k := n - m) (c := Units.map φ.toMonoidHom a * a⁻¹)
    d hd hd' (L := L) (by
      rw [map_mul, map_inv, eq_mul_inv_iff_mul_eq, ← inv_mul_eq_iff_eq_mul.mpr ha', zpow_sub,
        zpow_neg, zpow_neg, inv_inv]
      exact (mul_right_comm _ _ _).trans (mul_assoc _ _ _))
  lia

end Twist

end TauCeti.BKFModule
