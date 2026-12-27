/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardDiagonalTransport
import Mathlib.RingTheory.AlgebraTower

-- Compare the defining quotient maps for the residue actions.
import all TauCeti.RingTheory.Prismatic.Hom
import all TauCeti.RingTheory.Prismatic.NygaardWeightPresentation

/-!
# Tensor products of diagonal bases

A completed square of prisms with diagonal coordinates on the two
factors has diagonal coordinates indexed by pairs. Their weights add,
the permutations act independently, and the two units multiply.
Only the original coefficient prism needs to be perfect for the
subsequent calculation of the Nygaard filtration.
-/

public noncomputable section

open Ideal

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

local notation "I" => (span (singleton (p : R)) ⊔ P₀.ideal)
local notation "K" => (span (singleton (p : S)) ⊔ Q₀.ideal)
local notation "γ" => Orientation.map (d.map k) j
local notation "L" => (span (singleton (p : B)) ⊔ span (singleton (Orientation.gen γ)))
local notation "q" => Ideal.Quotient.mk

attribute [local instance] weightResidueAlgebra

include a in
omit [Algebra R A] [Algebra S B] [Algebra R B] in
private theorem residue_basis_aux (J : Ideal S) (hJ : K = J) :
    let := (Ideal.quotientMap J k.toRingHom
      (Ideal.map_le_iff_le_comap.mp (k.map_completionIdeal.trans hJ).le)).toAlgebra
    LinearIndependent (R ⧸ I) (fun z ↦ q J (v z)) ∧
      Submodule.span (R ⧸ I) (Set.range (fun z ↦ q J (v z))) = ⊤ := by
  have hh : J = span {(p : S)} ⊔ span {(d.map k).gen} := by
    rw [← hJ, (d.map k).ideal_eq]
  revert hJ
  rw [hh]
  intro hJ
  exact ⟨a.independent, a.span⟩

include hs b a hj hb in
/-- The tensor product basis for a completed square. -/
theorem diagonalBasis_tensor :
    (j.comp k).DiagonalBasis d e (weightSum t w)
      (fun z ↦ f (u z.1) * j (v z.2)) (ρ.prodCongr τ)
      (fun z ↦ c z.1 * l z.2) := by
  have b' := f.diagonalBasis_baseChange hs d b hj
  let : Algebra (R ⧸ I) (S ⧸ K) := (Ideal.quotientMap K k.toRingHom
    (Ideal.map_le_iff_le_comap.mp k.map_completionIdeal.le)).toAlgebra
  let : Algebra (R ⧸ I) (B ⧸ L) := (j.comp k).weightResidueAlgebra d
  let : Algebra (S ⧸ K) (B ⧸ L) := j.weightResidueAlgebra (d.map k)
  let : IsScalarTower (R ⧸ I) (S ⧸ K) (B ⧸ L) := by
    refine IsScalarTower.of_algebraMap_eq fun x ↦ ?_
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    rfl
  obtain ⟨ha, ha'⟩ := residue_basis_aux d a K rfl
  let V := (Module.Basis.mk ha ha'.ge).smulTower'
    (Module.Basis.mk b'.independent b'.span.ge)
  have hV : ⇑V = fun z ↦ q L (f (u z.1) * j (v z.2)) := by
    funext z
    rw [show V z = q K (v z.2) • q L (f (u z.1)) by
          simp only [V, Module.Basis.smulTower'_apply, Module.Basis.coe_mk],
        j.weightResidue_smul (d.map k), mul_comm]
  refine ⟨hb, b.preimage, ?_, ?_, ?_⟩
  · have hh := V.linearIndependent
    rw [hV] at hh
    exact hh
  · have hh := V.span_eq
    rw [hV] at hh
    exact hh
  · intro z
    have hh (r : R) : f (i r) = j (k r) := RingHom.congr_fun h r
    simp only [weightSum, Equiv.prodCongr_apply, comp_apply, Units.val_mul, map_mul,
      ← f.map_frobenius, ← j.map_frobenius, b.frobenius, a.frobenius, map_pow, pow_add, hh]
    rw [show f (d.map i).gen = j (k d.gen) from hh d.gen]
    change j (k d.gen) ^ t z.1 * (j (k (c z.1)) * f (u (ρ z.1))) *
      (j (k d.gen) ^ w z.2 * (j (k (l z.2)) * j (v (τ z.2)))) = _
    ac_rfl

end TauCeti.Prism.Hom
