/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DoldKan.DoldPuppe.ExteriorDecalage
import TauCeti.AlgebraicTopology.DoldKan.ModuleCat

/-!
# Connectivity of exterior powers of reduced simplicial modules

Let `X` be a simplicial module with `X₀ = 0`. In weights at least two, every
decomposable wedge in degree one bounds. Indeed, lifting its first vector by `σ₁`
and all the others by `σ₀` gives a chain with both outer faces zero. Its boundary
is the negative of the given wedge. In particular the strict exterior square on
`Γ₀(M[1])` has homology only in degree two, over any base ring.
-/

public noncomputable section

universe u

open CategoryTheory Limits SimplicialObject HomologicalComplex
open scoped Simplicial DoldKan

namespace AlgebraicTopology.DoldKan.SingleOne

variable {R : Type u} [CommRing R] {X : SimplicialObject (ModuleCat.{u} R)}
  (hX : IsZero (X _⦋0⦌))

include hX in
lemma δ_zero_σ_one (x : X _⦋1⦌) : X.δ (0 : Fin 3) (X.σ 1 x) = 0 := by
  have h : X.σ (1 : Fin 2) ≫ X.δ 0 = 0 := by
    have h := X.δ_comp_σ_of_le (show (0 : Fin 2) ≤ (0 : Fin 1).castSucc by decide)
    rw [hX.eq_of_tgt (X.δ (0 : Fin 2)) 0, zero_comp] at h
    exact h
  exact ConcreteCategory.congr_hom h x

include hX in
lemma δ_two_σ_zero (x : X _⦋1⦌) : X.δ (2 : Fin 3) (X.σ 0 x) = 0 := by
  have h : X.σ (0 : Fin 2) ≫ X.δ 2 = 0 := by
    have h := X.δ_comp_σ_of_gt (show (0 : Fin 1).castSucc < (1 : Fin 2) by decide)
    rw [hX.eq_of_tgt (X.δ (1 : Fin 2)) 0, zero_comp] at h
    exact h
  exact ConcreteCategory.congr_hom h x

lemma δ_one_σ (i : Fin 2) (x : X _⦋1⦌) : X.δ (1 : Fin 3) (X.σ i x) = x := by
  have h : X.σ i ≫ X.δ (1 : Fin 3) = 𝟙 _ := by
    fin_cases i
    · exact X.δ_comp_σ_succ (i := 0)
    · exact X.δ_comp_σ_self (i := 1)
  exact ConcreteCategory.congr_hom h x

/-- A levelwise exterior power on a general simplicial module. -/
private abbrev power (X : SimplicialObject (ModuleCat.{u} R)) (n : ℕ) :
    SimplicialObject (ModuleCat.{u} R) :=
  X ⋙ ModuleCat.exteriorPower.functor R n

include hX in
/-- The two outer faces vanish and the middle face appears with a minus sign. -/
lemma exterior_d_two_mixed {n : ℕ} (v : Fin n → X _⦋1⦌) (a : Fin n → Fin 2)
    (ha : Function.Surjective a) :
    K[X ⋙ ModuleCat.exteriorPower.functor R n].d 2 1
      (ModuleCat.exteriorPower.mk (fun i ↦ X.σ (a i) (v i))) =
        -ModuleCat.exteriorPower.mk v := by
  let w := fun i ↦ X.σ (a i) (v i)
  have face (j : Fin 3) : (power X n).δ j (ModuleCat.exteriorPower.mk w) =
      ModuleCat.exteriorPower.mk (X.δ j ∘ w) :=
    ModuleCat.exteriorPower.map_mk (X.δ j) w
  have h₀ : (power X n).δ (0 : Fin 3) (ModuleCat.exteriorPower.mk w) = 0 := by
    rw [face]
    obtain ⟨i, hi⟩ := ha 1
    exact (exteriorPower.ιMulti R n).map_coord_zero i (by simp [w, hi, δ_zero_σ_one hX])
  have h₂ : (power X n).δ (2 : Fin 3) (ModuleCat.exteriorPower.mk w) = 0 := by
    rw [face]
    obtain ⟨i, hi⟩ := ha 0
    exact (exteriorPower.ιMulti R n).map_coord_zero i (by simp [w, hi, δ_two_σ_zero hX])
  have h₁ : (power X n).δ (1 : Fin 3) (ModuleCat.exteriorPower.mk w) =
      ModuleCat.exteriorPower.mk v := by
    rw [face, show X.δ (1 : Fin 3) ∘ w = v from funext fun i ↦ δ_one_σ _ _]
  refine ((power X n).alternatingFaceMapComplex_d_apply (n := 1) (ModuleCat.exteriorPower.mk w)).trans ?_
  simp only [Nat.reduceAdd, Fin.sum_univ_three]
  erw [h₀, h₁, h₂]
  simp only [smul_zero, zero_add, add_zero, Fin.val_one, pow_one]
  exact neg_one_smul ℤ (ModuleCat.exteriorPower.mk v)

include hX in
/-- In weights at least two the exterior differential onto degree one is surjective. -/
theorem exterior_d_two_surjective {n : ℕ} (hn : 2 ≤ n) :
    Function.Surjective (K[X ⋙ ModuleCat.exteriorPower.functor R n].d 2 1) := by
  let f := (K[power X n].d 2 1).hom
  have h : LinearMap.range f = ⊤ := by
    apply top_unique
    change (⊤ : Submodule R (⋀[R]^n (X _⦋1⦌))) ≤ _
    rw [← exteriorPower.ιMulti_span R n (X _⦋1⦌)]
    apply Submodule.span_le.mpr
    rintro _ ⟨v, rfl⟩
    let a : Fin n → Fin 2 := fun i ↦ if i.val = 0 then 1 else 0
    have ha : Function.Surjective a := by
      intro j
      fin_cases j
      · exact ⟨⟨1, hn⟩, rfl⟩
      · exact ⟨⟨0, by omega⟩, rfl⟩
    refine ⟨-ModuleCat.exteriorPower.mk (fun i ↦ X.σ (a i) (v i)), ?_⟩
    refine (map_neg f (ModuleCat.exteriorPower.mk (fun i ↦ X.σ (a i) (v i)))).trans ?_
    exact (congrArg Neg.neg (exterior_d_two_mixed hX v a ha)).trans (neg_neg _)
  exact LinearMap.range_eq_top.mp h

include hX in
/-- The exterior powers of weight at least two of a reduced simplicial module
have vanishing first homology. -/
theorem isZero_homology_one_of_reduced {n : ℕ} (hn : 2 ≤ n) :
    IsZero (K[X ⋙ ModuleCat.exteriorPower.functor R n].homology 1) :=
  (ExactAt.isZero_homology <| ((power X n).alternatingFaceMapComplex_exactAt_succ_iff
    (n := 0)).mpr fun z _ ↦ exterior_d_two_surjective hX hn z)

variable (M : ModuleCat.{u} R)

lemma isZero_model_zero : IsZero ((model M) _⦋0⦌) := by
  apply (coordIso M 0).isZero_iff.mpr
  exact ModuleCat.isZero_iff_subsingleton.mpr (inferInstanceAs (Subsingleton (Fin 0 → M)))

/-- In positive weight the exterior power of the degree-zero term is zero. -/
lemma isZero_exterior_zero {n : ℕ} (hn : 0 < n) : IsZero ((exterior M n) _⦋0⦌) := by
  have hs := ModuleCat.isZero_iff_subsingleton.mp (isZero_model_zero M)
  apply ModuleCat.isZero_iff_subsingleton.mpr
  exact exteriorPower.subsingleton_of_span_eq_top_of_card_lt
    (R := R) (fun _ : Fin 0 ↦ (0 : (model M) _⦋0⦌)) (Subsingleton.elim _ _) n (by simpa)

/-- The exterior square of the strict model of a shifted module has homology
concentrated in degree two. -/
theorem isZero_homology_exterior_square {k : ℕ} (hk : k ≠ 2) :
    IsZero (K[exterior M 2].homology k) := by
  match k with
  | 0 => exact (ExactAt.of_isZero (K := K[exterior M 2]) (i := 0)
      (isZero_exterior_zero M (show 0 < 2 by decide))).isZero_homology
  | 1 => exact isZero_homology_one_of_reduced (isZero_model_zero M) (n := 2) le_rfl
  | k + 2 => exact isZero_homology_exterior_of_lt M (by omega)

end AlgebraicTopology.DoldKan.SingleOne
