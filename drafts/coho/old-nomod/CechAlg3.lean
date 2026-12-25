import Alg3
import Mathlib

open CategoryTheory Limits Opposite AlgebraicGeometry TopologicalSpace TauCeti

universe u
noncomputable section

/-- alternating sums over iterated faces cancel -/
lemma sum_sum_succAbove_eq_zero {G : Type*} [AddCommGroup G] {m : ℕ}
    (g : (Fin (m + 1) → Fin (m + 3)) → G) :
    ∑ i : Fin (m + 3), ∑ j : Fin (m + 2), (-1 : ℤ) ^ ((i : ℕ) + (j : ℕ)) •
      g (i.succAbove ∘ j.succAbove) = 0 := by
  rw [← Fintype.sum_prod_type' (f := fun (i : Fin (m + 3)) (j : Fin (m + 2)) ↦
    (-1 : ℤ) ^ ((i : ℕ) + (j : ℕ)) • g (i.succAbove ∘ j.succAbove))]
  refine Finset.sum_involution (fun ij _ ↦ (ij.1.succAbove ij.2, ij.2.predAbove ij.1)) ?_ ?_ ?_ ?_
  · rintro ⟨i, j⟩ -
    have h : (i.succAbove j).succAbove ∘ (j.predAbove i).succAbove = i.succAbove ∘ j.succAbove :=
      funext fun k ↦ Fin.succAbove_succAbove_succAbove_predAbove i j k
    rw [h, Fin.neg_one_pow_succAbove_add_predAbove, neg_smul, add_neg_cancel]
  · rintro ⟨i, j⟩ - - h
    exact Fin.succAbove_ne i j (congrArg Prod.fst h)
  · exact fun _ _ ↦ Finset.mem_univ _
  · rintro ⟨i, j⟩ -
    refine Prod.ext (Fin.succAbove_succAbove_predAbove i j) ?_
    exact Fin.predAbove_predAbove_succAbove i j

namespace Cech3
variable {X : Scheme.{u}} {W : X.Opens} {A : Type u} [CommRing A] (r : A →+* Γ(X, W))
  {ι : Type u} (U : ι → X.Opens)

/-- restriction maps -/
abbrev rs {V V' : X.Opens} (h : V ≤ V') : Γ(X, V') →+* Γ(X, V) := (X.presheaf.map (homOfLE h).op).hom

lemma rs_rs {V V' V'' : X.Opens} (h : V ≤ V') (h' : V' ≤ V'') (x : Γ(X, V'')) :
    rs h (rs h' x) = rs (h.trans h') x := by
  simp only [rs, ← CommRingCat.comp_apply, ← Functor.map_comp, ← op_comp, homOfLE_comp]

lemma rs_refl {V : X.Opens} (x : Γ(X, V)) : rs le_rfl x = x :=
  congrArg (fun g ↦ g x) (congrArg CommRingCat.Hom.hom (X.presheaf.map_id (op V)))

/-- cochains `∏ Γ(U (σ 0) ⊓ … ⊓ U (σ m))`, as an `A`-algebra -/
@[nolint unusedArguments]
def CC (_ : A →+* Γ(X, W)) (U : ι → X.Opens) (_ : ∀ j, U j ≤ W) (m : ℕ) : Type u :=
  ∀ σ : Fin (m + 1) → ι, Γ(X, ⨅ k, U (σ k))

variable (hU : ∀ j, U j ≤ W)

instance (m : ℕ) : CommRing (CC r U hU m) :=
  inferInstanceAs (CommRing (∀ σ : Fin (m + 1) → ι, Γ(X, ⨅ k, U (σ k))))

variable {r U hU} in
@[ext] lemma CC.ext {m : ℕ} {x y : CC r U hU m} (h : ∀ σ, x σ = y σ) : x = y := funext h

/-- coordinates -/
def ev (m : ℕ) (σ : Fin (m + 1) → ι) : CC r U hU m →+* Γ(X, ⨅ k, U (σ k)) :=
  Pi.evalRingHom (fun σ : Fin (m + 1) → ι ↦ Γ(X, ⨅ k, U (σ k))) σ

instance (m : ℕ) : Algebra A (CC r U hU m) := RingHom.toAlgebra <|
  RingHom.pi fun σ ↦ (rs ((iInf_le (fun k ↦ U (σ k)) 0).trans (hU _))).comp r

lemma ev_algebraMap (m : ℕ) (σ : Fin (m + 1) → ι) (a : A) : ev r U hU m σ (algebraMap A _ a) =
    rs ((iInf_le (fun k ↦ U (σ k)) 0).trans (hU _)) (r a) := rfl

lemma CC.ext' {m : ℕ} {x y : CC r U hU m} (h : ∀ σ, ev r U hU m σ x = ev r U hU m σ y) : x = y :=
  funext h

/-- a face map -/
def face (m : ℕ) (j : Fin (m + 2)) : CC r U hU m →ₐ[A] CC r U hU (m + 1) :=
  { (RingHom.pi fun τ : Fin (m + 2) → ι ↦
      (rs (le_iInf fun k ↦ iInf_le (fun k ↦ U (τ k)) (j.succAbove k))).comp
        (ev r U hU m (τ ∘ j.succAbove)) : CC r U hU m →+* CC r U hU (m + 1)) with
    commutes' := fun _ ↦ CC.ext fun _ ↦ rs_rs _ _ _ }

/-- the Čech differential -/
def D (m : ℕ) : CC r U hU m →ₗ[A] CC r U hU (m + 1) :=
  ∑ j : Fin (m + 2), (-1 : ℤ) ^ (j : ℕ) • (face r U hU m j).toLinearMap

lemma ev_D (m : ℕ) (x : CC r U hU m) (τ : Fin (m + 2) → ι) : ev r U hU (m + 1) τ (D r U hU m x) =
      ∑ j : Fin (m + 2), (-1 : ℤ) ^ (j : ℕ) •
        rs (le_iInf fun k ↦ iInf_le (fun k ↦ U (τ k)) (j.succAbove k))
          (ev r U hU m (τ ∘ j.succAbove) x) := by
  rw [D, LinearMap.sum_apply, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ map_zsmul _ _ _

lemma D_D (m : ℕ) (x : CC r U hU m) : D r U hU (m + 1) (D r U hU m x) = 0 := by
  refine CC.ext' _ _ _ fun τ ↦ ?_
  rw [ev_D, map_zero, ← sum_sum_succAbove_eq_zero (m := m) fun θ ↦
    rs (le_iInf fun k ↦ iInf_le (fun k ↦ U (τ k)) (θ k)) (ev r U hU m (τ ∘ θ) x)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ev_D, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_zsmul, rs_rs, smul_smul, ← pow_add]
  rfl

lemma D_algebraMap (a : A) : D r U hU 0 (algebraMap A _ a) = 0 := by
  refine CC.ext' _ _ _ fun τ ↦ ?_
  rw [ev_D, Fin.sum_univ_two, ev_algebraMap, ev_algebraMap, rs_rs, rs_rs, map_zero]
  simp

/-- terms: `0`, `A`, `∏ Γ(U j)`, `∏ Γ(U j ⊓ U k)`, … -/
def CK : ℕ → Type u
  | 0 => PUnit
  | 1 => A
  | m + 2 => CC r U hU m

instance : ∀ n, CommRing (CK r U hU n)
  | 0 => inferInstanceAs (CommRing PUnit)
  | 1 => inferInstanceAs (CommRing A)
  | m + 2 => inferInstanceAs (CommRing (CC r U hU m))

instance : ∀ n, Algebra A (CK r U hU n)
  | 0 => inferInstanceAs (Algebra A PUnit)
  | 1 => inferInstanceAs (Algebra A A)
  | m + 2 => inferInstanceAs (Algebra A (CC r U hU m))

/-- the augmented Čech complex of the structure sheaf as an `AlgComplex` -/
def cechAlg : AlgComplex.{u, u} A where
  K := CK r U hU
  d
    | 0 => 0
    | 1 => (Algebra.ofId A (CC r U hU 0)).toLinearMap
    | m + 2 => D r U hU m
  d_mem
    | 0 => zero_mem _
    | 1 => (Algebra.ofId A (CC r U hU 0)).toLinearMap_mem_intSpan
    | m + 2 => sum_mem fun j _ ↦ zsmul_mem (face r U hU m j).toLinearMap_mem_intSpan _
  d_d
    | 0, _ => map_zero _
    | 1, x => D_algebraMap r U hU x
    | m + 2, x => D_D r U hU m x

section Contraction
variable {U hU} {j₀ : ι} (h : W ≤ U j₀)

include h hU in
lemma le_cons (m : ℕ) (σ : Fin (m + 1) → ι) :
    (⨅ k, U (σ k)) ≤ ⨅ k, U ((Fin.cons j₀ σ : Fin (m + 2) → ι) k) :=
  le_iInf fun k ↦ Fin.cases (((iInf_le (fun k ↦ U (σ k)) 0).trans (hU _)).trans h)
    (fun k ↦ iInf_le (fun k ↦ U (σ k)) k) k

/-- contraction in positive degrees -/
def sC (m : ℕ) : CC r U hU (m + 1) →ₐ[A] CC r U hU m :=
  { (RingHom.pi fun σ : Fin (m + 1) → ι ↦ (rs (le_cons (hU := hU) h m σ)).comp
      (ev r U hU (m + 1) (Fin.cons j₀ σ)) : CC r U hU (m + 1) →+* CC r U hU m) with
    commutes' := fun _ ↦ CC.ext fun _ ↦ rs_rs _ _ _ }

lemma ev_sC (m : ℕ) (x : CC r U hU (m + 1)) (σ : Fin (m + 1) → ι) :
    ev r U hU m σ (sC r h m x) = rs (le_cons (hU := hU) h m σ) (ev r U hU (m + 1) (Fin.cons j₀ σ) x) := rfl

lemma ev_congr {m : ℕ} (x : CC r U hU m) {V : X.Opens} {σ σ' : Fin (m + 1) → ι} (h : σ = σ')
    (hV : V ≤ ⨅ k, U (σ k)) : rs hV (ev r U hU m σ x) = rs (h ▸ hV) (ev r U hU m σ' x) := by
  subst h; rfl

lemma D_sC (m : ℕ) (x : CC r U hU (m + 1)) :
    D r U hU m (sC r h m x) + sC r h (m + 1) (D r U hU (m + 1) x) = x := by
  refine CC.ext' _ _ _ fun σ ↦ ?_
  rw [map_add, ev_D, ev_sC, ev_D, Fin.sum_univ_succ (n := m + 2), map_add, map_sum]
  simp only [map_zsmul, ev_sC, rs_rs, Fin.val_zero, pow_zero, one_smul]
  rw [ev_congr r x (σ := (Fin.cons j₀ σ : Fin (m + 3) → ι) ∘ (0 : Fin (m + 3)).succAbove) (σ' := σ)
    (funext fun k ↦ by simp), rs_refl, add_left_comm, ← Finset.sum_add_distrib,
    Finset.sum_eq_zero, add_zero]
  intro j _
  rw [ev_congr r x (σ := (Fin.cons j₀ σ : Fin (m + 3) → ι) ∘ j.succ.succAbove)
    (σ' := Fin.cons j₀ (σ ∘ j.succAbove)) (funext fun k ↦ by
      refine Fin.cases ?_ (fun k ↦ ?_) k <;> simp)]
  simp [pow_succ]

end Contraction

/-- contraction when one member is everything -/
theorem cechAlg_contraction (hr : Function.Bijective r) (j₀ : ι) (h : W ≤ U j₀) :
    ∃ s : ∀ n, (cechAlg r U hU).K (n + 1) →ₗ[A] (cechAlg r U hU).K n, ∀ n x,
      (cechAlg r U hU).d n (s n x) + s (n + 1) ((cechAlg r U hU).d (n + 1) x) = x := by
  let R := RingEquiv.ofBijective r hr
  have h₀ : W ≤ ⨅ k, U ((fun _ : Fin 1 ↦ j₀) k) := le_iInf fun _ ↦ h
  let s₁ : CC r U hU 0 →ₐ[A] A :=
    { (R.symm : _ →+* A).comp ((rs h₀).comp (ev r U hU 0 fun _ ↦ j₀)) with
      commutes' := fun a ↦ (congrArg R.symm ((rs_rs _ _ _).trans (rs_refl _))).trans
        (R.symm_apply_apply a) }
  have hs₁ (x) : r (s₁ x) = rs h₀ (ev r U hU 0 (fun _ ↦ j₀) x) := R.apply_symm_apply _
  let s : ∀ n, CK r U hU (n + 1) →ₗ[A] CK r U hU n
    | 0 => 0
    | 1 => s₁.toLinearMap
    | m + 2 => (sC r h m).toLinearMap
  refine ⟨s, fun n x ↦ ?_⟩
  match n with
  | 0 => exact (zero_add _).trans (s₁.commutes x)
  | 1 =>
    change CC r U hU 0 at x
    change algebraMap A (CC r U hU 0) (s₁ x) + sC r h 0 (D r U hU 0 x) = x
    refine CC.ext' _ _ _ fun σ ↦ ?_
    rw [map_add, ev_algebraMap, hs₁, ev_sC, ev_D, Fin.sum_univ_two]
    simp only [map_add, map_zsmul, rs_rs]
    rw [ev_congr r x (σ := (Fin.cons j₀ σ : Fin 2 → ι) ∘ (0 : Fin 2).succAbove) (σ' := σ)
      (funext fun k ↦ by simp),
      ev_congr r x (σ := (Fin.cons j₀ σ : Fin 2 → ι) ∘ (1 : Fin 2).succAbove) (σ' := fun _ ↦ j₀)
      (funext fun k ↦ by obtain rfl : k = 0 := Fin.fin_one_eq_zero k; rfl), rs_refl]
    simp
  | m + 2 => exact D_sC r h m x

end Cech3
#print axioms Cech3.cechAlg_contraction
