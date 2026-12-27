/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.InverseLimit.AdicLattice
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Inhomogeneous.RestrictionNaturality
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.AlternatingBasis
public import Mathlib.LinearAlgebra.StdBasis

/-!
# Alternating evaluation on the p-adic lattice

Restrict continuous cochains to the dense integer lattice and alternate
on its standard basis. This gives a natural map to the Koszul cochains
of the coordinate translations minus the identity.
-/

public noncomputable section

namespace TauCeti

theorem alternatingEval_comp {ι G H M : Type*} [LinearOrder ι] [AddCommGroup M]
    (g : ι → G) (φ : G → H) {n : ℕ} (f : (Fin n → H) → M) (J : Finset ι) :
    alternatingEval g n (fun t ↦ f (φ ∘ t)) J = alternatingEval (φ ∘ g) n f J := by
  induction n generalizing J with
  | zero =>
    rw [alternatingEval_zero, alternatingEval_zero, Subsingleton.elim (φ ∘ Fin.elim0) Fin.elim0]
  | succ n ih =>
    rw [alternatingEval_succ, alternatingEval_succ]
    refine Finset.sum_congr rfl fun i _ ↦ congrArg _ ?_
    have e (t : Fin n → G) : φ ∘ Fin.cons (g i) t = Fin.cons (φ (g i)) (φ ∘ t) :=
      funext fun j ↦ Fin.cases (by simp) (fun _ ↦ by simp) j
    simp only [e]
    exact ih (fun t ↦ f (Fin.cons (φ (g i)) t)) _

namespace IntegerLattice

open CategoryTheory TopRep

variable (p : ℕ) [Fact p.Prime] (d : ℕ) {R : Type} [CommRing R] [TopologicalSpace R]

local notation "Γ" => Multiplicative (Fin d → ℤ_[p])
local notation "L" => Multiplicative (Fin d → ℤ)

/-- The integral basis giving the coordinate translations. -/
abbrev directions : Module.Basis (Fin d) ℤ (Additive L) := Pi.basisFun ℤ (Fin d)

/-- The images of the standard generators in the p-adic lattice. -/
abbrev padicDirection (i : Fin d) : Γ := toPadic p d (directions d i).toMul

variable (X : TopRep.{0} R (Multiplicative (Fin d → ℤ_[p])))
  (hX : Continuous fun q : (Multiplicative (Fin d → ℤ_[p])) × X.V ↦ X.ρ q.1 q.2)

local notation "g" => (fun i ↦ Additive.toMul (directions d i))
local notation "hg" => (fun _ _ _ ↦ Commute.all ..)

/-- The coordinate Koszul complex in nonnegative degrees. -/
abbrev padicKoszul := actionKoszul (discreteRestrictionRep (toPadic p d) X) g hg

/-- Alternating evaluation on continuous cochains. -/
def continuousKoszulMap : continuousInhomogeneousCochains X hX ⟶ padicKoszul p d X :=
  restrictDiscreteSource (toPadic p d) X hX ≫
    alternatingMap (discreteRestrictionRep (toPadic p d) X) g hg

theorem continuousKoszulMap_apply (n : ℕ) (f : C(Fin n → Γ, X.V)) (J : Finset (Fin d)) :
    ((continuousKoszulMap p d X hX).f n f).val J =
      alternatingEval (padicDirection p d) n f J := by
  unfold continuousKoszulMap
  rw [HomologicalComplex.comp_f, ModuleCat.comp_apply]
  erw [alternatingMap_apply (discreteRestrictionRep (toPadic p d) X) g hg]
  have e : ((restrictDiscreteSource (toPadic p d) X hX).f n).hom f =
      fun t ↦ f (toPadic p d ∘ t) :=
    funext (restrictDiscreteSource_apply (toPadic p d) X hX n f)
  erw [e]
  exact alternatingEval_comp g (toPadic p d) f J

theorem quasiIso_continuousKoszulMap_iff :
    QuasiIso (continuousKoszulMap p d X hX) ↔
      QuasiIso (restrictDiscreteSource (toPadic p d) X hX) := by
  have := quasiIso_alternatingMap_basis (directions d) (discreteRestrictionRep (toPadic p d) X)
  exact quasiIso_iff_comp_right _
    (alternatingMap (discreteRestrictionRep (toPadic p d) X) g hg)

variable {X} {Y : TopRep.{0} R (Multiplicative (Fin d → ℤ_[p]))}
  (hY : Continuous fun q : (Multiplicative (Fin d → ℤ_[p])) × Y.V ↦ Y.ρ q.1 q.2)

theorem continuousKoszulMap_naturality (f : X ⟶ Y) :
    continuousInhomogeneousCochainsMap X Y (ContinuousMonoidHom.id Γ) f hX hY ≫
        continuousKoszulMap p d Y hY =
      continuousKoszulMap p d X hX ≫
        actionKoszulMap g hg (discreteRestrictionMap (toPadic p d) f) := by
  unfold continuousKoszulMap
  rw [← Category.assoc, restrictDiscreteSource_naturality, Category.assoc,
    Category.assoc]
  exact congrArg (_ ≫ ·) (alternatingMap_naturality g hg (discreteRestrictionMap (toPadic p d) f))

end IntegerLattice

end TauCeti
