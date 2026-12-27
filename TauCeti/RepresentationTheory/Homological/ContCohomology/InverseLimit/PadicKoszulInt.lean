/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.InverseLimit.PadicKoszul
public import Mathlib.Algebra.Homology.Embedding.ExtendHomology

/-!
# Integer-indexed p-adic Koszul comparison

Extend continuous cochains by zero to negative degrees. The target of
the extended comparison identifies with the full integer-indexed Koszul
complex of the coordinate action differences.
-/

public noncomputable section

namespace TauCeti.IntegerLattice

open CategoryTheory ComplexShape HomologicalComplex TopRep

variable (p : ℕ) [Fact p.Prime] (d : ℕ) {R : Type} [CommRing R] [TopologicalSpace R]
  (M : TopRep.{0} R (Multiplicative (Fin d → ℤ_[p])))
  (hM : Continuous fun q : Multiplicative (Fin d → ℤ_[p]) × M.V ↦ M.ρ q.1 q.2)

/-- The action of a p-adic coordinate generator minus the identity. -/
abbrev differences (i : Fin d) : Module.End R M.V :=
  (M.ρ (padicDirection p d i)).toLinearMap - 1

theorem commute :
    Pairwise fun i j ↦ Commute (differences p d M i) (differences p d M j) :=
  actionDifferences_pairwise (discreteRestrictionRep (toPadic p d) M)
    (fun i ↦ (directions d i).toMul) (fun _ _ _ ↦ Commute.all ..)

local notation "K" => koszulCochainComplex (differences p d M) (commute p d M)
local notation "C₁" => continuousInhomogeneousCochains M hM

/-- The signed evaluation chain map into the full Koszul complex. -/
def continuousKoszulMapInt : (C₁).extend embeddingUpNat ⟶ K :=
  extendMap (continuousKoszulMap p d M hM) embeddingUpNat ≫ (K).ιStupidTrunc embeddingUpNat

theorem quasiIso_continuousKoszulMapInt (h : QuasiIso (continuousKoszulMap p d M hM)) :
    QuasiIso (continuousKoszulMapInt p d M hM) := by
  have : (K).IsStrictlySupported embeddingUpNat := by
    constructor
    intro i hi
    rw [← embeddingUpIntGE_zero, notMem_range_embeddingUpIntGE_iff] at hi
    have : Subsingleton (koszulCochainsInt R (Fin d) M.V i) := by
      rw [koszulCochainsInt_eq_bot hi]
      infer_instance
    rw [koszulCochainComplex_X]
    exact ModuleCat.isZero_of_subsingleton _
  unfold continuousKoszulMapInt
  have q : QuasiIso ((K).ιStupidTrunc embeddingUpNat) := by infer_instance
  exact quasiIso_comp (extendMap (continuousKoszulMap p d M hM) embeddingUpNat)
    ((K).ιStupidTrunc embeddingUpNat) (hφ := inferInstance) (hφ' := q)

theorem continuousKoszulMapInt_apply (n : ℕ)
    (x : ((C₁).extend embeddingUpNat).X (n : ℤ)) (J : Finset (Fin d)) :
    ((continuousKoszulMapInt p d M hM).f (n : ℤ) x).val J =
      alternatingEval (padicDirection p d) n
        (((C₁).extendXIso embeddingUpNat (i := n) rfl).hom x) J := by
  unfold continuousKoszulMapInt
  erw [comp_f, extendMap_f _ embeddingUpNat (i := n) (i' := (n : ℤ)) rfl, ιStupidTrunc_f]
  erw [ιStupidTruncf_eq _ embeddingUpNat n]
  erw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id, ModuleCat.comp_apply]
  exact continuousKoszulMap_apply p d M hM n (((C₁).extendXIso embeddingUpNat (i := n) rfl).hom x) J

end TauCeti.IntegerLattice
