/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardImageBaseChange
public import TauCeti.RingTheory.Prismatic.NygaardImageDescent

/-!
# Faithful descent of the image comparison

Suppose a candidate for the image of graded divided Frobenius is an
additive subgroup of the reduction stable under Frobenius scalars.
Its Frobenius-twisted extension along a faithfully flat Frobenius
pushout contracts back to it. Hence equality to the actual comparison
image can be tested over the cover.
-/

public noncomputable section

namespace TauCeti.Prismatic.Nygaard

open Ideal TensorProduct

variable {A B T : Type*} [CommRing A] [CommRing B] [CommRing T]
  {φ : A →+* A} {ψ : B →+* B} {d : A} {e : B}

/-- Extend a subgroup of the reduction using the new Frobenius scalars. -/
def extendImage (ψ : B →+* B) (ρ : T →+* B ⧸ span {e}) (L : AddSubgroup T) :
    AddSubgroup (B ⧸ span {e}) :=
  AddSubgroup.closure {z | ∃ b y, y ∈ L ∧ Ideal.Quotient.mk (span {e}) (ψ b) * ρ y = z}

theorem map_mem_extendImage (ψ : B →+* B) (ρ : T →+* B ⧸ span {e}) (L : AddSubgroup T)
    {x : T} (hx : x ∈ L) : ρ x ∈ extendImage ψ ρ L :=
  AddSubgroup.subset_closure ⟨1, x, hx, by rw [map_one, map_one, one_mul]⟩

variable [Algebra A B] [Module.FaithfullyFlat A B]

local notation "π" => Ideal.Quotient.mk (span {(e : B)})

private theorem mem_of_mem_extendImage_aux [Algebra A T]
    (f : T →+* B) (E : B ⊗[A] T ≃+* B) (hE : ∀ b t, E (b ⊗ₜ[A] t) = ψ b * f t)
    {w : T} (he : f w = e) (ρ : T ⧸ span {w} →+* B ⧸ span {e})
    (hρ : ∀ t, ρ (Ideal.Quotient.mk (span {w}) t) = π (f t))
    (L : AddSubgroup (T ⧸ span {w}))
    (hL : ∀ a : A, ∀ x ∈ L, Ideal.Quotient.mk (span {w}) (algebraMap A T a) * x ∈ L)
    (t : T) (ht : π (f t) ∈ extendImage ψ ρ L) :
    Ideal.Quotient.mk (span {w}) t ∈ L := by
  let μ := Ideal.Quotient.mk (span {w})
  let M : Submodule A T :=
    { L.comap μ.toAddMonoidHom with
      smul_mem' := fun a x hx ↦ by
        change μ (a • x) ∈ L
        rw [Algebra.smul_def, map_mul]
        exact hL a _ hx }
  let q := M.mkQ
  let F := (q.baseChange B).toAddMonoidHom.comp E.symm.toRingHom.toAddMonoidHom
  have hF (b : B) (x : T) : F (ψ b * f x) = b ⊗ₜ[A] q x := by
    change q.baseChange B (E.symm (ψ b * f x)) = _
    rw [← hE, RingEquiv.symm_apply_apply, LinearMap.baseChange_tmul]
  have hf (x : T) : F (f x) = 1 ⊗ₜ[A] q x := by simpa using hF 1 x
  have hker : extendImage ψ ρ L ≤ F.ker.map (π).toAddMonoidHom := by
    rw [extendImage, AddSubgroup.closure_le]
    rintro _ ⟨b, y, hy, rfl⟩
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hx : q x = 0 := (Submodule.Quotient.mk_eq_zero M).mpr hy
    refine ⟨ψ b * f x, ?_, ?_⟩
    · change F (ψ b * f x) = 0
      rw [hF, hx, tmul_zero]
    · change π (ψ b * f x) = _
      rw [map_mul, hρ]
  have hw (x : T) : q (w * x) = 0 := by
    apply (Submodule.Quotient.mk_eq_zero M).mpr
    change μ (w * x) ∈ L
    have hz : μ w = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (mem_span_singleton_self _)
    rw [map_mul, hz, zero_mul]
    exact L.zero_mem
  have hz (z : B) : F (e * z) = 0 := by
    obtain ⟨u, rfl⟩ := E.surjective z
    induction u using TensorProduct.inductionOn with
    | add u v hu hv => rw [map_add, mul_add, map_add, hu, hv, add_zero]
    | tmul b x =>
      rw [hE, ← he, mul_left_comm, ← map_mul, hF, hw, tmul_zero]
  obtain ⟨z, hz', hz''⟩ := hker ht
  obtain ⟨v, hv⟩ := mem_span_singleton.mp (Ideal.Quotient.eq.mp
    (show π (f t) = π z from hz''.symm))
  have H := congrArg F hv
  rw [map_sub, AddMonoidHom.mem_ker.mp hz', sub_zero, hz, hf] at H
  have ht' : q t = 0 := Module.FaithfullyFlat.tensorProduct_mk_injective (B := B) (T ⧸ M)
    (by rw [map_zero]; exact H)
  exact (Submodule.Quotient.mk_eq_zero M).mp ht'

local notation "ι" => algebraMap A B

variable (h : IsFrobeniusPushout φ ψ) (he : algebraMap A B d = e)
  (hJ : (span {d}).map (algebraMap A B) = span {e})
  (L : AddSubgroup (A ⧸ span {d}))
  (hL : ∀ a : A, ∀ x ∈ L, Ideal.Quotient.mk (span {d}) (φ a) * x ∈ L)

local notation "ρ" => Ideal.quotientMap (span {(e : B)}) ι
  (map_le_iff_le_comap.mp (le_of_eq hJ))

include h he hL

/-- Contracting the extension of any Frobenius-stable subgroup gives
back exactly the original subgroup. -/
theorem mem_extendImage_iff (x : A ⧸ span {d}) : ρ x ∈ extendImage ψ ρ L ↔ x ∈ L := by
  refine ⟨fun hx ↦ ?_, map_mem_extendImage _ _ _⟩
  obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [Ideal.quotientMap_mk] at hx
  obtain ⟨E, hE⟩ := h
  exact @mem_of_mem_extendImage_aux A B A _ _ _ ψ e _ _ φ.toAlgebra ι E hE d he ρ
    (fun _ ↦ Ideal.quotientMap_mk) L hL t hx

/-- Equality of the predicted and actual divided Frobenius images
in one degree is equivalent to equality after faithfully flat base change. -/
theorem range_grDividedFrobenius_eq_iff_map (hd : IsRegular d) (he' : IsRegular e) (n : ℕ) :
    (grDividedFrobenius φ hd n).toAddMonoidHom.range = L ↔
      (grDividedFrobenius ψ he' n).toAddMonoidHom.range = extendImage ψ ρ L := by
  constructor
  · intro hl
    rw [← hl, range_grDividedFrobenius_eq_closure h hd he' hJ he]
    rfl
  · intro hl
    subst e
    apply SetLike.ext
    intro x
    rw [← mem_extendImage_iff h rfl hJ L hL x, ← hl]
    change x ∈ Set.range (grDividedFrobenius φ hd n) ↔
      _ ∈ Set.range (grDividedFrobenius ψ he' n)
    exact (Set.ext_iff.mp (preimage_range_grDividedFrobenius hd h he' hJ.le n) x).symm

end TauCeti.Prismatic.Nygaard
