/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Inhomogeneous.GeneratorKoszul
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Inhomogeneous.ProcyclicOne

/-!
# Continuous procyclic cohomology via the one-operator Koszul complex

For any jointly continuous action of the p-adic integers on a complete adic
module, evaluation is a quasi-isomorphism to the integral Koszul complex of
the generator minus the identity. This is the one-generator comparison in
BMS1, Lemma 7.3.
-/

public section

namespace TopRep

open CategoryTheory HomologicalComplex CochainComplex ComplexShape TauCeti

variable {p : ℕ} [Fact p.Prime] {k : Type*} [CommRing k] [TopologicalSpace k]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {X : TopRep k G} [T2Space X.V] {I : Ideal k} [IsAdicComplete I X.V]
  (hX : Continuous fun q : G × X.V ↦ X.ρ q.1 q.2)
  (hM : (inferInstance : TopologicalSpace X.V) = I.adicModuleTopology X.V)
  (hI : I.FG) (hp : (p : k) ∈ I)
  (e : ℤ_[p] ≃ₜ G) (he : ∀ x y, e (x + y) = e x * e y)

local notation "K" => continuousInhomogeneousCochains X hX
local notation "L" => extend (K) embeddingUpNat
local notation "D" => generatorOperator X (e 1)
local notation "F" => generatorKoszulMap hX (e 1)
local notation "E" => extendXIso (K) embeddingUpNat (i := 1) (i' := 1) rfl

omit [T2Space X.V] in
private theorem closed_one_iff (x : (L).X 1) :
    (L).d 1 2 x = 0 ↔ (K).d 1 2 ((E).hom x) = 0 := by
  rw [extend_d_eq _ _ (i := 1) (j := 2) (i' := 1) (j' := 2) rfl rfl,
    ModuleCat.comp_apply, ModuleCat.comp_apply]
  exact ((ModuleCat.mono_iff_injective
    ((K).extendXIso embeddingUpNat (i := 2) (i' := 2) rfl).inv).mp inferInstance).eq_iff'
    (map_zero _)

include hM hI hp he in
theorem quasiIso_generatorKoszulMap [CompactSpace G] [T2Space G] : QuasiIso (F) := by
  apply quasiIso_to_twoTerm (F) _ (oneOperatorKoszul_subsingleton D)
  · constructor
    · intro x y h
      apply (extendedCochainEval_zero_bijective hX).injective
      rw [← generatorKoszulMap_zero hX (e 1), ← generatorKoszulMap_zero hX (e 1), h]
    · intro y
      obtain ⟨x, hx⟩ := (extendedCochainEval_zero_bijective hX).surjective (oneOperatorZero D y)
      exact ⟨x, (oneOperatorZero D).injective ((generatorKoszulMap_zero hX (e 1) x).trans hx)⟩
  · intro x hx h
    apply (ModuleCat.mono_iff_injective (E).hom).mp inferInstance
    rw [map_zero]
    apply continuousCocycle_eq_zero_of_generator hX (n := 0) _ ((closed_one_iff hX x).mp hx)
      (e 1) (denseRange_padic_generator e he)
    intro g
    rw [show (Fin.cons (e 1) g : Fin 1 → G) = fun _ ↦ e 1 by funext i; fin_cases i; rfl]
    have hh := generatorKoszulMap_one hX (e 1) x
    rw [h, map_zero, extendedCochainEval_apply] at hh
    exact hh.symm
  · intro y
    obtain ⟨z, hz⟩ := (generatorEval_bijective hX hM hI hp e he).surjective (oneOperatorOne D y)
    refine ⟨(E).inv ((K).iCycles 1 z), ?_, ?_⟩
    · rw [closed_one_iff, Iso.inv_hom_id_apply]
      exact (K).moduleCat_d_iCycles_apply 1 2 z
    · apply (oneOperatorOne D).injective
      rw [generatorKoszulMap_one, extendedCochainEval_apply]
      erw [Iso.inv_hom_id_apply]
      exact (generatorEval_apply hX (e 1) z).symm.trans hz
  · intro n h0 h1
    by_cases hn : n < 0
    · exact (K).extend_exactAt embeddingUpNat n fun i ↦
        ne_of_gt (hn.trans_le (Int.natCast_nonneg i))
    obtain ⟨j, rfl⟩ : ∃ j : ℕ, n = ↑(j + 2) := ⟨(n - 2).toNat, by omega⟩
    exact ((K).extend_exactAt_iff embeddingUpNat (j := j + 2) rfl).mpr
      (exactAt_padic_succ_succ hX hM hI hp e he j)

end TopRep
