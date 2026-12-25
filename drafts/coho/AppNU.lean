import CoreNU
import TauCeti.RingTheory.Flat.Amitsur.Indexed
import TauCeti.RingTheory.RingHom.VCover

universe u

open TensorProduct

namespace TauCeti.Amitsur

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]

section Contraction

variable {W : Type u} [CommRing W] [Algebra A W] (ψ : B →ₐ[A] W) (M : Type u) [AddCommGroup M]
  [Module A M]

/-- absorb a factor `B` into `W` along `ψ` -/
noncomputable def absorb : W ⊗[A] (B ⊗[A] M) →ₗ[A] W ⊗[A] M :=
  (LinearMap.rTensor M ((LinearMap.mul' A W) ∘ₗ ψ.toLinearMap.lTensor W)) ∘ₗ
    (TensorProduct.assoc A W B M).symm.toLinearMap

@[simp] lemma absorb_tmul (w : W) (b : B) (m : M) :
    absorb ψ M (w ⊗ₜ (b ⊗ₜ m)) = (w * ψ b) ⊗ₜ m := by simp [absorb]

include ψ in
lemma injective_aug : Function.Injective ((TensorProduct.mk A B M 1).lTensor W) := by
  refine Function.LeftInverse.injective (g := absorb ψ M) fun x ↦ ?_
  have : absorb ψ M ∘ₗ (TensorProduct.mk A B M 1).lTensor W = LinearMap.id := by ext; simp
  exact DFunLike.congr_fun this x

lemma absorb_comp_zero :
    absorb ψ (B ⊗[A] M) ∘ₗ (differential (R := A) B M 0).lTensor W =
      LinearMap.id - (TensorProduct.mk A B M 1).lTensor W ∘ₗ absorb ψ M := by
  ext w b m
  simp [d₀_tmul, tmul_sub]

lemma absorb_comp_succ (n : ℕ) :
    absorb ψ (cochain (R := A) B M (n + 1)) ∘ₗ (differential (R := A) B M (n + 1)).lTensor W =
      LinearMap.id - (differential (R := A) B M n).lTensor W ∘ₗ
        absorb ψ (cochain (R := A) B M n) := by
  ext w b x
  change absorb ψ (cochain (R := A) B M (n + 1)) (w ⊗ₜ[A]
    (differential (R := A) B M (n + 1) (b ⊗ₜ[A] x))) =
    w ⊗ₜ (b ⊗ₜ x) - (differential (R := A) B M n).lTensor W
      (absorb ψ (cochain (R := A) B M n) (w ⊗ₜ (b ⊗ₜ x)))
  rw [differential_succ_tmul, tmul_sub, map_sub]
  simp

include ψ in
lemma exact_zero : Function.Exact ((TensorProduct.mk A B M 1).lTensor W)
    ((differential (R := A) B M 0).lTensor W) := by
  intro y
  constructor
  · intro hy
    have h := DFunLike.congr_fun (absorb_comp_zero ψ M) y
    simp only [LinearMap.comp_apply, hy, map_zero, LinearMap.sub_apply, LinearMap.id_apply] at h
    exact ⟨_, (sub_eq_zero.mp h.symm).symm⟩
  · rintro ⟨x, rfl⟩
    rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, differential_zero, LinearMap.neg_comp,
      d₀_comp_mk_one]
    simp

include ψ in
lemma exact_succ (n : ℕ) : Function.Exact ((differential (R := A) B M n).lTensor W)
    ((differential (R := A) B M (n + 1)).lTensor W) := by
  intro y
  constructor
  · intro hy
    have h := DFunLike.congr_fun (absorb_comp_succ ψ M n) y
    simp only [LinearMap.comp_apply, hy, map_zero, LinearMap.sub_apply, LinearMap.id_apply] at h
    exact ⟨_, (sub_eq_zero.mp h.symm).symm⟩
  · rintro ⟨x, rfl⟩
    rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, differential_comp, LinearMap.lTensor_zero]
    simp

end Contraction

section Complex

variable (A B)

/-- The augmented Amitsur complex, with a zero term in front. -/
noncomputable def augK : ℕ → Type u
  | 0 => PUnit
  | 1 => A
  | n + 2 => ⨂[A] _ : Fin (n + 1), B

noncomputable instance : ∀ n, CommRing (augK A B n)
  | 0 => inferInstanceAs (CommRing PUnit)
  | 1 => inferInstanceAs (CommRing A)
  | n + 2 => inferInstanceAs (CommRing (⨂[A] _ : Fin (n + 1), B))

noncomputable instance : ∀ n, Algebra A (augK A B n)
  | 0 => inferInstanceAs (Algebra A PUnit)
  | 1 => inferInstanceAs (Algebra A A)
  | n + 2 => inferInstanceAs (Algebra A (⨂[A] _ : Fin (n + 1), B))

noncomputable def augD : ∀ n, augK A B n →ₗ[A] augK A B (n + 1)
  | 0 => 0
  | 1 => Algebra.linearMap A (⨂[A] _ : Fin 1, B)
  | n + 2 => tensorPowerDifferential (R := A) B n

/-- the augmentation in tensor coordinates -/
lemma tensorPowerEquiv_mk_one (a : A) :
    tensorPowerEquiv (R := A) B 0 (1 ⊗ₜ a) = algebraMap A (⨂[A] _ : Fin 1, B) a := by
  have h := tensorPowerEquiv_pureCochain (R := A) B 0 (fun _ ↦ 1) a
  simp only [pureCochain] at h
  rw [h, Algebra.algebraMap_eq_smul_one]
  rfl

lemma tensorPowerDifferential_mem (n : ℕ) : tensorPowerDifferential (R := A) B n ∈
    AddSubgroup.closure {f : (⨂[A] _ : Fin (n + 1), B) →ₗ[A] (⨂[A] _ : Fin (n + 2), B) |
      ∀ x y, f (x * y) = f x * f y} :=
  sum_mem fun j _ ↦ zsmul_mem (AddSubgroup.subset_closure fun x y ↦ by
    simp only [AlgHom.toLinearMap_apply, map_mul]) _

lemma tensorPowerDifferential_algebraMap (a : A) :
    tensorPowerDifferential (R := A) B 0 (algebraMap A (⨂[A] _ : Fin 1, B) a) = 0 := by
  rw [← tensorPowerEquiv_mk_one, ← tensorPowerEquiv_differential, differential_zero,
    LinearMap.neg_apply]
  have := DFunLike.congr_fun (d₀_comp_mk_one (R := A) B A) a
  simp only [LinearMap.comp_apply, TensorProduct.mk_apply, LinearMap.zero_apply] at this
  rw [this]; simp

lemma tensorPowerDifferential_comp (n : ℕ) (x : ⨂[A] _ : Fin (n + 1), B) :
    tensorPowerDifferential (R := A) B (n + 1) (tensorPowerDifferential (R := A) B n x) = 0 := by
  obtain ⟨x, rfl⟩ := (tensorPowerEquiv (R := A) B n).surjective x
  rw [← tensorPowerEquiv_differential, ← tensorPowerEquiv_differential]
  have := DFunLike.congr_fun (differential_comp (R := A) B A n) x
  simp only [LinearMap.comp_apply, LinearMap.zero_apply] at this
  rw [this, map_zero]

noncomputable def augComplex : AlgComplex A where
  K := augK A B
  d := augD A B
  d_mem
    | 0 => zero_mem _
    | 1 => AddSubgroup.subset_closure fun x y ↦ map_mul (algebraMap A (⨂[A] _ : Fin 1, B)) x y
    | n + 2 => tensorPowerDifferential_mem A B n
  d_d
    | 0, _ => map_zero (augD A B 1)
    | 1, x => tensorPowerDifferential_algebraMap A B x
    | n + 2, x => tensorPowerDifferential_comp A B n x

variable {A B} in
/-- over an algebra `W` receiving a map from `B` the complex is exact -/
lemma exact_of_algHom {W : Type u} [CommRing W] [Algebra A W] (ψ : B →ₐ[A] W) :
    ∀ n, Function.Exact ((augComplex A B).dR W n) ((augComplex A B).dR W (n + 1)) := by
  let E (n : ℕ) := LinearEquiv.lTensor W (tensorPowerEquiv (R := A) B n)
  have hE (n : ℕ) : (tensorPowerDifferential (R := A) B n).lTensor W ∘ₗ (E n).toLinearMap =
      (E (n + 1)).toLinearMap ∘ₗ (differential (R := A) B A n).lTensor W := by
    refine TensorProduct.ext' fun w x ↦ ?_
    exact congrArg (fun y ↦ w ⊗ₜ[A] y) (tensorPowerEquiv_differential (R := A) B n x).symm
  have hE0 : (Algebra.linearMap A (⨂[A] _ : Fin 1, B)).lTensor W =
      (E 0).toLinearMap ∘ₗ (TensorProduct.mk A B A 1).lTensor W := by
    refine TensorProduct.ext' fun w a ↦ ?_
    exact congrArg (fun y ↦ w ⊗ₜ[A] y) (tensorPowerEquiv_mk_one A B a).symm
  rintro (_ | _ | n)
  · have hinj : Function.Injective ((Algebra.linearMap A (⨂[A] _ : Fin 1, B)).lTensor W) := by
      rw [hE0]
      exact (E 0).injective.comp (injective_aug ψ A)
    intro y
    constructor
    · intro hy
      exact ⟨0, (map_zero _).trans (hinj (hy.trans (map_zero _).symm)).symm⟩
    · rintro ⟨x, rfl⟩
      exact AlgComplex.dR_dR _ W 0 x
  · have H := Function.Exact.of_ladder_linearEquiv_of_exact
      (g₁₂ := (Algebra.linearMap A (⨂[A] _ : Fin 1, B)).lTensor W)
      (e₁ := LinearEquiv.refl A _) (e₂ := E 0) (e₃ := E 1)
      ((LinearMap.comp_id _).trans hE0) (hE 0) (exact_zero ψ A)
    exact H
  · have H := Function.Exact.of_ladder_linearEquiv_of_exact (hE n) (hE (n + 1))
      (exact_succ (W := W) ψ A n)
    exact H

end Complex

/-- for a v-cover the augmented complex is exact over every valuation ring -/
lemma valExact (p : ℕ) (h : (algebraMap A B).IsVCover) : (augComplex A B).ValExact p := by
  intro V _ _ _ _ n
  suffices Function.Exact ((augComplex A B).dR V n) ((augComplex A B).dR V (n + 1)) from
    fun z hz ↦ ⟨0, by simpa using (this z).mp hz⟩
  obtain ⟨W, _, _, _, e, ψ, he, _, hψ⟩ := h V (algebraMap A V)
  let _ : Algebra V W := e.toAlgebra
  let _ : Algebra A W := (e.comp (algebraMap A V)).toAlgebra
  have : IsScalarTower A V W := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : Module.FaithfullyFlat V W :=
    RingHom.faithfullyFlat_algebraMap_iff.mp (.of_injective_of_isLocalHom he)
  let ψ' : B →ₐ[A] W := { ψ with commutes' := fun a ↦ RingHom.congr_fun hψ a }
  apply Module.FaithfullyFlat.lTensor_reflects_exact V W
  let E (n : ℕ) := (TensorProduct.AlgebraTensorModule.cancelBaseChange A V V W
    ((augComplex A B).K n))
  have hE (n : ℕ) : (E (n + 1)).toLinearMap ∘ₗ ((augComplex A B).dR V n).lTensor W =
      ((augComplex A B).dR W n).restrictScalars V ∘ₗ (E n).toLinearMap := by
    refine TensorProduct.ext' fun w x ↦ ?_
    induction x with
    | tmul v x => simp [E]
    | add x y hx hy => rw [TensorProduct.tmul_add, map_add, map_add, hx, hy]
  exact (Function.Exact.iff_of_ladder_linearEquiv (hE n).symm (hE (n + 1)).symm).mp
    (exact_of_algHom ψ' n)

/-- **Amitsur cocycles of a v-cover are coboundaries up to Frobenius.** -/
theorem exists_differential_eq_pow (p : ℕ) [Fact p.Prime] (hp : (p : A) = 0)
    (h : (algebraMap A B).IsVCover) (n : ℕ) (z : ⨂[A] _ : Fin (n + 2), B)
    (hz : tensorPowerDifferential (R := A) B (n + 1) z = 0) :
    ∃ (e : ℕ) (y : ⨂[A] _ : Fin (n + 1), B), tensorPowerDifferential (R := A) B n y = z ^ p ^ e :=
  (augComplex A B).exists_pow_mem_range p (n + 2) hp (inferInstanceAs (Subsingleton PUnit))
    (valExact p h) z hz

theorem isNilpotent_of_algebraMap (p : ℕ) [Fact p.Prime] (hp : (p : A) = 0)
    (h : (algebraMap A B).IsVCover) (a : A) (ha : algebraMap A (⨂[A] _ : Fin 1, B) a = 0) :
    ∃ e, a ^ p ^ e = 0 := by
  obtain ⟨e, y, hy⟩ := (augComplex A B).exists_pow_mem_range p 0 hp
    (inferInstanceAs (Subsingleton PUnit)) (valExact p h) a ha
  exact ⟨e, hy.symm⟩

theorem exists_algebraMap_eq_pow (p : ℕ) [Fact p.Prime] (hp : (p : A) = 0)
    (h : (algebraMap A B).IsVCover) (z : ⨂[A] _ : Fin 1, B)
    (hz : tensorPowerDifferential (R := A) B 0 z = 0) :
    ∃ (e : ℕ) (a : A), algebraMap A (⨂[A] _ : Fin 1, B) a = z ^ p ^ e :=
  (augComplex A B).exists_pow_mem_range p 1 hp (inferInstanceAs (Subsingleton PUnit))
    (valExact p h) z hz

#print axioms exists_differential_eq_pow
#print axioms isNilpotent_of_algebraMap
#print axioms exists_algebraMap_eq_pow

end TauCeti.Amitsur
