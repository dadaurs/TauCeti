/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardGrMul

/-!
# Semilinear functoriality of Nygaard graded modules

An equivariant ring homomorphism carrying one ideal into another induces
semilinear maps of the Nygaard quotients compatible with multiplication.
Injectivity in all degrees is equivalent to reflection of the filtration.
This holds, for example, when the map reflects the powers of the two ideals.
-/

public noncomputable section

namespace TauCeti.Prismatic.Nygaard

open Ideal

variable {A B D : Type*} [CommRing A] [CommRing B] [CommRing D]
  {φ : A →+* A} {ψ : B →+* B} {χ : D →+* D} {I : Ideal A} {J : Ideal B} {K : Ideal D}
  {f : A →+* B} {g : B →+* D} (hf : f.comp φ = ψ.comp f) (hIJ : I.map f ≤ J)
  {i j : ℕ}

include hf hIJ

/-- The restriction of an equivariant map to a step of the Nygaard filtration. -/
def filMap (i : ℕ) : fil φ I i →ₛₗ[f] fil ψ J i where
  toFun x := ⟨f x, fil_le_comap_fil hf hIJ i x.property⟩
  map_add' x y := Subtype.ext (map_add f (x : A) (y : A))
  map_smul' a x := Subtype.ext (map_mul f a (x : A))

@[simp]
theorem filMap_apply (x : fil φ I i) : (filMap hf hIJ i x : B) = f x := by rfl

/-- The induced semilinear map of Nygaard graded pieces. -/
def grMap (i : ℕ) : gr φ I i →ₛₗ[f] gr ψ J i :=
  Submodule.mapQ _ _ (filMap hf hIJ i) fun _ hx ↦ fil_le_comap_fil hf hIJ (i + 1) hx

@[simp]
theorem grMap_mk (x : fil φ I i) :
    grMap hf hIJ i (Submodule.Quotient.mk x) = Submodule.Quotient.mk (filMap hf hIJ i x) := by
  rfl

omit hf hIJ in
@[simp]
theorem grMap_id (φ : A →+* A) (I : Ideal A) (i : ℕ) (x : gr φ I i) :
    grMap (ψ := φ) (J := I) (f := RingHom.id A) (by rfl) (by rw [map_id]) i x = x := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rfl

theorem grMap_comp (hg : g.comp ψ = χ.comp g) (hJK : J.map g ≤ K) (x : gr φ I i) :
    grMap (φ := φ) (ψ := χ) (f := g.comp f) (I := I) (J := K)
      (by rw [RingHom.comp_assoc, hf, ← RingHom.comp_assoc, hg, RingHom.comp_assoc])
      (by rw [← Ideal.map_map]; exact (map_mono hIJ).trans hJK) i x =
      grMap hg hJK i (grMap hf hIJ i x) := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rfl

theorem grMap_grMul (x : gr φ I i) (y : gr φ I j) :
    grMap hf hIJ (i + j) (grMul i j x y) = grMul i j (grMap hf hIJ i x) (grMap hf hIJ j y) := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  rw [grMul_mk, grMap_mk, grMap_mk, grMap_mk, grMul_mk]
  exact congrArg Submodule.Quotient.mk (Subtype.ext (map_mul f (x : A) (y : A)))

/-- Injectivity on one graded piece only tests reflection of the next step
on the preceding one. -/
theorem grMap_injective_iff (i : ℕ) :
    Function.Injective (grMap hf hIJ i) ↔
      ∀ x ∈ fil φ I i, f x ∈ fil ψ J (i + 1) → x ∈ fil φ I (i + 1) := by
  rw [injective_iff_map_eq_zero]
  constructor
  · intro h x hx he
    have hz := h (Submodule.Quotient.mk (⟨x, hx⟩ : fil φ I i))
      (by rw [grMap_mk, Submodule.Quotient.mk_eq_zero]; exact he)
    rw [Submodule.Quotient.mk_eq_zero] at hz
    exact hz
  · intro h x hx
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [grMap_mk, Submodule.Quotient.mk_eq_zero] at hx
    exact (Submodule.Quotient.mk_eq_zero _).mpr (h x x.property hx)

/-- Simultaneous injectivity of the graded maps detects reflection of the filtration. -/
theorem forall_grMap_injective_iff :
    (∀ i, Function.Injective (grMap hf hIJ i)) ↔
      ∀ i, fil φ I i = (fil ψ J i).comap f := by
  constructor
  · intro h i
    induction i with
    | zero => rw [fil_zero, fil_zero, comap_top]
    | succ i ih =>
      refine le_antisymm (fil_le_comap_fil hf hIJ _) fun x hx ↦ ?_
      exact (grMap_injective_iff hf hIJ i).mp (h i) x
        (by rw [ih]; exact fil_antitone (Nat.le_succ _) hx) hx
  · intro h i
    refine (grMap_injective_iff hf hIJ i).mpr fun x _ hx ↦ ?_
    rwa [h, mem_comap]

/-- Reflection of powers on the target of Frobenius suffices. -/
theorem grMap_injective_of_comap_pow (h : ∀ i : ℕ, (J ^ i).comap f = I ^ i) (i : ℕ) :
    Function.Injective (grMap hf hIJ i) := by
  refine (forall_grMap_injective_iff hf hIJ).mpr (fun j ↦ ?_) i
  rw [fil_def, fil_def, ← h, comap_comap, hf, comap_comap]

/-- Retractions of equivariant ideal-preserving maps give retractions on each grade. -/
theorem grMap_leftInverse {s : B →+* A} (hs : s.comp ψ = φ.comp s) (hJI : J.map s ≤ I)
    (h : Function.LeftInverse s f) (i : ℕ) :
    Function.LeftInverse (grMap hs hJI i) (grMap hf hIJ i) := by
  intro x
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [grMap_mk, grMap_mk]
  exact congrArg Submodule.Quotient.mk (Subtype.ext (h x))

/-- Surjectivity in grade i means that each filtered element lifts up to
one step higher. No surjectivity of the ambient ring map is assumed. -/
theorem grMap_surjective_iff (i : ℕ) :
    Function.Surjective (grMap hf hIJ i) ↔
      ∀ y ∈ fil ψ J i, ∃ x ∈ fil φ I i, f x - y ∈ fil ψ J (i + 1) := by
  constructor
  · intro h y hy
    obtain ⟨x, hx⟩ := h (Submodule.Quotient.mk (⟨y, hy⟩ : fil ψ J i))
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [grMap_mk, Submodule.Quotient.eq] at hx
    exact ⟨x, x.property, hx⟩
  · intro h y
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    obtain ⟨x, hx, he⟩ := h y y.property
    exact ⟨Submodule.Quotient.mk (⟨x, hx⟩ : fil φ I i),
      by rw [grMap_mk, Submodule.Quotient.eq]; exact he⟩

end TauCeti.Prismatic.Nygaard
