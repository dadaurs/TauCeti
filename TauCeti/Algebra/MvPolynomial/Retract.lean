/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.Algebra.Tower

/-!
# Composition of retracts of polynomial algebras

If both steps of a tower are retracts of polynomial extensions, so is their composite.
The variables of the two polynomial presentations combine by disjoint union.
-/

public section

universe u v v'

/-- Compose two polynomial retractions by applying the lower one to the coefficients of the
upper presentation. -/
theorem AlgHom.exists_retract_mvPolynomial_comp {A B C : Type u}
    [CommRing A] [CommRing B] [CommRing C] [Algebra A B] [Algebra A C] [Algebra B C]
    [IsScalarTower A B C] {σ : Type v} {τ : Type v'}
    (i : B →ₐ[A] MvPolynomial σ A) (r : MvPolynomial σ A →ₐ[A] B) (h : r.comp i = .id A B)
    (j : C →ₐ[B] MvPolynomial τ B) (s : MvPolynomial τ B →ₐ[B] C) (k : s.comp j = .id B C) :
    ∃ (u : C →ₐ[A] MvPolynomial (τ ⊕ σ) A) (v : MvPolynomial (τ ⊕ σ) A →ₐ[A] C),
      v.comp u = .id A C := by
  let e := MvPolynomial.sumAlgEquiv A τ σ
  refine ⟨(e.symm.toAlgHom.comp (MvPolynomial.mapAlgHom i)).comp (j.restrictScalars A),
    (s.restrictScalars A).comp ((MvPolynomial.mapAlgHom r).comp e.toAlgHom), ?_⟩
  apply AlgHom.ext
  intro c
  simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, AlgEquiv.coe_toAlgHom,
    AlgEquiv.apply_symm_apply, MvPolynomial.mapAlgHom_apply, MvPolynomial.map_map]
  change s (MvPolynomial.map (r.comp i) (j c)) = c
  rw [h]
  exact (congrArg s (MvPolynomial.map_id (j c))).trans (DFunLike.congr_fun k c)
