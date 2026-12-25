module

public import PD
public import Mathlib.RingTheory.AdicCompletion.Basic
import TauCeti.RingTheory.AdicCompletion.Basic

public section

open CategoryTheory ModuleCat Bicategory Opposite
open scoped ChangeOfRings TensorProduct Pseudofunctor.StrongTrans

universe u v w t
set_option profiler true
set_option profiler.threshold 1000

namespace TauCeti.vect

variable {C : Type w} [Category.{v} C]

/-- thick -/
structure IsPadicLift {R R' : Cᵒᵖ ⥤ CommRingCat.{u}} (ρ : R ⟶ R') (p : ℕ) : Prop where
  surjective (Y : C) : Function.Surjective (ρ.app (op Y)).hom
  dvd (Y : C) (a : R.obj (op Y)) : (ρ.app (op Y)).hom a = 0 → (p : R.obj (op Y)) ∣ a
  natCast_eq_zero (Y : C) : (p : R'.obj (op Y)) = 0
  isAdicComplete (Y : C) : IsAdicComplete (Ideal.span {(p : R.obj (op Y))}) (R.obj (op Y))
  dvd_of_pow_mul (k : ℕ) : (∀ Y : C, (p : R.obj (op Y)) ^ k = 0) ∨
    ∀ (Y : C) (a b : R.obj (op Y)), (p : R.obj (op Y)) ^ k * a = (p : R.obj (op Y)) ^ (k + 1) * b →
      (p : R.obj (op Y)) ∣ a

variable {R R' : Cᵒᵖ ⥤ CommRingCat.{u}} {ρ : R ⟶ R'} {p : ℕ}
  {ι : Type t} {S : C} {X : ι → C} {f : ∀ i, X i ⟶ S} {D : (vect R).DescentData f}
  {N : (vect R').obj (.mk (op S))}
  (e : ((vect R').toDescentData f).obj N ≅ ((mapNat ρ).mapDescentData f).obj D)

variable (D) in
/-- inv mod -/
@[expose]
def InvMod (p k : ℕ) (x : ∀ i, mod (D.obj i)) : Prop :=
  ∀ ⦃Y : C⦄ (q : Y ⟶ S) ⦃i j : ι⦄ (u : Y ⟶ X i) (v : Y ⟶ X j) (hu : u ≫ f i = q)
    (hv : v ≫ f j = q), ∃ a, lin (D.hom q u v hu hv) (pl u _ (x i)) - pl v _ (x j) = p ^ k • a

variable (D) in
/-- inv -/
@[expose]
def IsInv (x : ∀ i, mod (D.obj i)) : Prop :=
  ∀ ⦃Y : C⦄ (q : Y ⟶ S) ⦃i j : ι⦄ (u : Y ⟶ X i) (v : Y ⟶ X j) (hu : u ≫ f i = q)
    (hv : v ≫ f j = q), lin (D.hom q u v hu hv) (pl u _ (x i)) = pl v _ (x j)

variable (hρ : IsPadicLift ρ p)
include hρ

theorem IsPadicLift.exists_eq_nsmul_of_theta {Y : C} (q : Y ⟶ S) {i : ι} (u : Y ⟶ X i)
    (hu : u ≫ f i = q) {y} (hy : theta ρ e q u hu y = 0) : ∃ z, y = p • z := by
  obtain ⟨z, hz⟩ := theta_eq_zero ρ e (hρ.dvd Y) q u hu hy
  exact ⟨z, hz.trans (Nat.cast_smul_eq_nsmul _ _ _)⟩

theorem IsPadicLift.theta_nsmul {Y : C} (q : Y ⟶ S) {i : ι} (u : Y ⟶ X i)
    (hu : u ≫ f i = q) (y) : theta ρ e q u hu (p • y) = 0 := by
  rw [map_nsmul, ← Nat.cast_smul_eq_nsmul (R'.obj (op Y)), hρ.natCast_eq_zero, zero_smul]

theorem IsPadicLift.invMod_one {n : mod N} {x : ∀ i, mod (D.obj i)}
    (hx : ∀ i, lin (cmp (mapNat ρ) e i) (rd ρ _ (x i)) = pl (f i) N n) : InvMod D p 1 x := by
  intro Y q i j u v hu hv
  rw [pow_one]
  refine hρ.exists_eq_nsmul_of_theta e q v hv ?_
  rw [map_sub, theta_hom, theta_pl, theta_pl, hx, hx, rs_pl, rs_pl, sub_self]

theorem IsPadicLift.theta_eq_of_pow_nsmul_eq {k : ℕ}
    (hG : ∀ (Y : C) (a b : R.obj (op Y)),
      (p : R.obj (op Y)) ^ k * a = (p : R.obj (op Y)) ^ (k + 1) * b → (p : R.obj (op Y)) ∣ a)
    {Y : C} (q : Y ⟶ S) {i : ι} (u : Y ⟶ X i) (hu : u ≫ f i = q) {y y'}
    (h : p ^ k • y = p ^ k • y') : theta ρ e q u hu y = theta ρ e q u hu y' := by
  obtain ⟨c, hc⟩ := exists_eq_nsmul (hG Y) (a := y - y') (b := 0) (by
    rw [nsmul_sub, h, sub_self, nsmul_zero])
  rw [← sub_eq_zero, ← map_sub, hc, hρ.theta_nsmul]

/-- cocycle -/
theorem IsPadicLift.exists_theta_eq_sub (hf : SplitsCocycles R' f) {k : ℕ}
    (hG : ∀ (Y : C) (a b : R.obj (op Y)),
      (p : R.obj (op Y)) ^ k * a = (p : R.obj (op Y)) ^ (k + 1) * b → (p : R.obj (op Y)) ∣ a)
    {x : ∀ i, mod (D.obj i)}
    {a : ∀ ⦃Y : C⦄ (q : Y ⟶ S) ⦃i j : ι⦄ (u : Y ⟶ X i) (v : Y ⟶ X j), u ≫ f i = q → v ≫ f j = q →
      mod (((vect R).map v.op.toLoc).toFunctor.obj (D.obj j))}
    (ha : ∀ ⦃Y : C⦄ (q : Y ⟶ S) ⦃i j : ι⦄ (u : Y ⟶ X i) (v : Y ⟶ X j) (hu : u ≫ f i = q)
      (hv : v ≫ f j = q),
      lin (D.hom q u v hu hv) (pl u _ (x i)) - pl v _ (x j) = p ^ k • a q u v hu hv) :
    ∃ z : ∀ i, mod (((vect R').map (f i).op.toLoc).toFunctor.obj N), ∀ ⦃Y : C⦄ (q : Y ⟶ S)
      ⦃i j : ι⦄ (u : Y ⟶ X i) (v : Y ⟶ X j) (hu : u ≫ f i = q) (hv : v ≫ f j = q),
      theta ρ e q v hv (a q u v hu hv) = rs (f j) v q hv N (z j) - rs (f i) u q hu N (z i) := by
  refine hf.exists_eq_sub N (fun Y q i j u v hu hv ↦ theta ρ e q v hv (a q u v hu hv)) ?_ ?_
  · intro Y Z q i j u v hu hv g
    rw [← theta_rs ρ e q v hv g (g ≫ q) rfl (g ≫ v) rfl (by simp [hv])]
    refine hρ.theta_eq_of_pow_nsmul_eq e hG _ _ _ ?_
    rw [← map_nsmul, ← ha, ← ha, map_sub, rs_pl,
      ← lin_hom_rs D q u v hu hv g rfl rfl rfl (by simp [hu]) (by simp [hv]), rs_pl]
  · intro Y q i j l u v w hu hv hw
    rw [← theta_hom ρ e q v w hv hw, ← map_add]
    refine hρ.theta_eq_of_pow_nsmul_eq e hG _ _ _ ?_
    rw [nsmul_add, ← map_nsmul, ← ha, ← ha, ← ha, map_sub, ← lin_comp, D.hom_comp]
    abel

include e in
theorem IsPadicLift.exists_invMod_succ (hf : SplitsCocycles R' f) {k : ℕ}
    {x : ∀ i, mod (D.obj i)} (hx : InvMod D p k x) :
    ∃ z : ∀ i, mod (D.obj i), InvMod D p (k + 1) fun i ↦ x i + p ^ k • z i := by
  choose a ha using hx
  rcases hρ.dvd_of_pow_mul k with h0 | hG
  · refine ⟨0, fun Y q i j u v hu hv ↦ ⟨0, ?_⟩⟩
    simp only [Pi.zero_apply, nsmul_zero, add_zero]
    rw [ha,
      ← Nat.cast_smul_eq_nsmul (R.obj (op Y)), Nat.cast_pow, h0, zero_smul]
  obtain ⟨z', hz'⟩ := hρ.exists_theta_eq_sub e hf hG ha
  choose z hz using fun i ↦ exists_cmp_rd_eq ρ e (hρ.surjective (X i)) (z' i)
  refine ⟨z, fun Y q i j u v hu hv ↦ ?_⟩
  obtain ⟨c, hc⟩ := hρ.exists_eq_nsmul_of_theta e q v hv
    (y := a q u v hu hv + (lin (D.hom q u v hu hv) (pl u _ (z i)) - pl v _ (z j))) (by
      rw [map_add, map_sub, theta_hom, theta_pl, theta_pl, hz, hz, hz']
      abel)
  refine ⟨c, ?_⟩
  rw [pow_succ, mul_nsmul', ← hc, nsmul_add, ← ha, nsmul_sub, ← map_nsmul, ← map_nsmul,
    ← map_nsmul, map_add, map_add, map_add]
  abel

end TauCeti.vect
