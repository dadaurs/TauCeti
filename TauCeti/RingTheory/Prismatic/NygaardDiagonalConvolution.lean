/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardDiagonalTensor

/-!
# Closed tensor product formula for the Nygaard filtration

The tensor product over a perfect coefficient prism is computed in a
completed square with transversal target. A pair of diagonal bases
suffices to identify the closure of every extended convolution ideal.
No flatness of the tensor map or completion of an ordinary isomorphism
is used.
-/

public noncomputable section

open Ideal TensorProduct

namespace TauCeti.Prismatic.Nygaard

variable {R A S B ι κ : Type*} [CommRing R] [CommRing A] [CommRing S] [CommRing B]
  [Algebra R A] [Algebra R S] [Algebra R B]

theorem weightLift_tensor_mem (F : AlgFiltration A) (G : AlgFiltration S)
    (g : A ⊗[R] S →ₐ[R] B) {e : R} (t : ι → ℕ) (w : κ → ℕ) (u : ι → A) (v : κ → S)
    (he : algebraMap R A e ∈ F.ideal 1) (hu : ∀ a, u a ∈ F.ideal (t a))
    (hv : ∀ b, v b ∈ G.ideal (w b)) (n : ℕ) (z : ι × κ) :
    weightLift e (weightSum t w) (tensorFamily g u v) n z ∈ tensorIdeal F G g n := by
  by_cases hz : weightSum t w z ≤ n
  · exact weighted_tensor_mem F G g t w u v he hu hv n ⟨z, hz⟩
  · rw [weightLift, Nat.sub_eq_zero_of_le (le_of_not_ge hz), pow_zero, one_smul]
    exact pure_mem_tensorIdeal F G g (le_of_not_ge hz) (hu z.1) (hv z.2)

end TauCeti.Prismatic.Nygaard

universe u

namespace TauCeti.Prism.Hom

open Prismatic.Nygaard

variable {p : ℕ} [Fact p.Prime] {R S A B : Type u}
  [CommRing R] [CommRing S] [CommRing A] [CommRing B]
  [DeltaRing p R] [DeltaRing p S] [DeltaRing p A] [DeltaRing p B]
  {P₀ : Prism p R} {Q₀ : Prism p S} {P : Prism p A} {Q : Prism p B}
  (f : Hom P Q) {i : Hom P₀ P} {j : Hom Q₀ Q} {k : Hom P₀ Q₀}
  {h : f.toRingHom.comp i.toRingHom = j.toRingHom.comp k.toRingHom}
  (hs : IsCompleteSquare (span {(p : A)} ⊔ P.ideal) h)
  (d : P₀.Orientation)
  [Algebra R A] [Algebra R S] [Algebra S B] [Algebra R B]
  {ι κ : Type*} {e : R} {t : ι → ℕ} {u : ι → A} {ρ : ι ≃ ι} {c : ι → Rˣ}
  {w : κ → ℕ} {v : κ → S} {τ : κ ≃ κ} {l : κ → Rˣ}
  (b : i.DiagonalBasis d e t u ρ c) (a : k.DiagonalBasis d e w v τ l)
  (hj : j.toRingHom = algebraMap S B)
  (hb : (j.comp k).toRingHom = algebraMap R B)


local notation "δ" => d.map i
local notation "η" => d.map k
local notation "γ" => d.map (j.comp k)
local notation "φ" => DeltaRing.frobenius p A
local notation "ψ" => DeltaRing.frobenius p S
local notation "θ" => DeltaRing.frobenius p B

/-- The canonical ordinary tensor map into the completed square. -/
def diagonalTensorMap : A ⊗[R] S →ₐ[R] B := by
  let F : A →ₐ[R] B :=
    { f.toRingHom with
      commutes' := fun r ↦ by
        rw [← b.base, ← hb]
        exact (RingHom.congr_fun h r).trans (comp_apply j k r).symm }
  let G : S →ₐ[R] B :=
    { j.toRingHom with
      commutes' := fun r ↦ by
        rw [← a.base, ← hb]
        exact (comp_apply j k r).symm }
  exact Algebra.TensorProduct.lift F G (fun _ _ ↦ .all _ _)

local notation "g" => f.diagonalTensorMap (h := h) d b a hb

omit [Algebra S B] in
theorem diagonalTensorMap_tmul (x : A) (y : S) : g (x ⊗ₜ[R] y) = f x * j y := by
  rw [diagonalTensorMap, Algebra.TensorProduct.lift_tmul]
  rfl

local notation "M" => convolution R φ ψ (Orientation.gen δ) (Orientation.gen η)
local notation "J" => (span (singleton (p : B)) ⊔ span (singleton (Orientation.gen γ)))
local notation "H" => (span (singleton (p : B)) ⊔ span (singleton (algebraMap R B e)))

variable (hR : DeltaRing.IsPerfect p R) (ht : Q.IsTransversal)

include ht hR hs hj in
theorem fil_le_closedConvolution_of_diagonal (n : ℕ) :
    fil θ Q.ideal n ≤ closedConvolution (g).toRingHom φ ψ (δ).gen (η).gen (p : B) (γ).gen n := by
  have hd := (f.diagonalBasis_tensor hs d b a hj hb).presentation
  have he : φ (algebraMap R A e) = (δ).gen := b.presentation.image_preimage
  have him : Ideal.map θ (H) = J := by
    rw [Ideal.map_sup, Ideal.map_span, Ideal.map_span, Set.image_singleton,
      Set.image_singleton, map_natCast, hd.image_preimage]
  have hle : H ≤ (J).radical := him ▸
    (DeltaRing.isFrobeniusLift_frobenius p B).le_radical_map
      (I := H) (mem_sup_left (mem_span_singleton_self _))
  obtain ⟨r, hr⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hle
    ((Submodule.fg_span_singleton _).sup (Submodule.fg_span_singleton _))
  have hv : Submodule.span R (Set.range
      (weightLift e (weightSum t w) (fun z ↦ f (u z.1) * j (v z.2)) n)) ≤
      (((M).ideal n).map (g).toRingHom).restrictScalars R := by
    apply Submodule.span_le.mpr
    rintro _ ⟨z, rfl⟩
    have he' : algebraMap R A e ∈ (filtration φ (span {(δ).gen})).ideal 1 := by
      rw [filtration_ideal, mem_fil_span_singleton_iff, he, pow_one]
    have hm := weightLift_tensor_mem (filtration φ (span {(δ).gen}))
      (filtration ψ (span {(η).gen})) g t w u v he'
      (fun x ↦ by
        rw [filtration_ideal]
        exact mem_fil_span_singleton_iff.mpr ⟨_, b.frobenius x⟩)
      (fun y ↦ by
        rw [filtration_ideal]
        exact mem_fil_span_singleton_iff.mpr ⟨_, a.frobenius y⟩) n z
    simp only [weightLift, tensorFamily, diagonalTensorMap_tmul, tensorIdeal] at hm
    exact hm
  intro x hx
  have hx' : x ∈ (fil θ Q.ideal n).restrictScalars R := hx
  rw [hd.ideal_formula hR ht, Submodule.mem_iInf] at hx'
  rw [closedConvolution, Submodule.mem_iInf]
  intro m
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp (hx' (r * m))
  have hpow : H ^ (r * m) ≤ J ^ m := by rw [pow_mul]; exact Ideal.pow_right_mono hr m
  exact Submodule.mem_sup.mpr ⟨_, hv hy, _, hpow hz, rfl⟩

include ht hR hs hj in
/-- The closed tensor-product filtration equals the ideal Nygaard filtration. -/
theorem closedConvolution_eq_fil_of_diagonal :
    closedConvolution (g).toRingHom φ ψ (δ).gen (η).gen (p : B) (γ).gen = fil θ Q.ideal := by
  funext n
  refine le_antisymm ?_ (f.fil_le_closedConvolution_of_diagonal hs d b a hj hb hR ht n)
  have hθ := Q.le_comap_frobenius
  rw [(γ).ideal_eq] at hθ ⊢
  have hh (r : R) : f (i r) = (j.comp k) r :=
    (RingHom.congr_fun h r).trans (comp_apply j k r).symm
  refine closedConvolution_le_fil (g).toRingHom ?_ ?_ ?_ (γ).isRegular
    (dvd_pow_mul_of_transverse ((γ).dvd_of_transversal ht)) hθ
    (Q.isDerivedComplete.of_le le_sup_left) n
  · intro x y
    change θ (g (x ⊗ₜ[R] y)) = g (φ x ⊗ₜ[R] ψ y)
    rw [diagonalTensorMap_tmul, diagonalTensorMap_tmul, map_mul, f.map_frobenius,
      j.map_frobenius]
  · change g (i d.gen ⊗ₜ[R] (1 : S)) = (j.comp k) d.gen
    rw [diagonalTensorMap_tmul, map_one, mul_one, hh]
  · change g ((1 : A) ⊗ₜ[R] k d.gen) = (j.comp k) d.gen
    rw [diagonalTensorMap_tmul, map_one, one_mul, comp_apply]

end TauCeti.Prism.Hom
