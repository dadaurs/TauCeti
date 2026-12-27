/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Inhomogeneous.ProcyclicKoszul
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Inhomogeneous.DecalageCycles
public import TauCeti.RingTheory.KoszulComplex.Decalage

/-!
# Dividing the procyclic comparison

For a generator acting by `1 + a • D`, the divided complex of continuous
cochains maps to the Koszul complex of `D` by evaluation. For complete
adic coefficients this is a quasi-isomorphism (BMS1, Lemmas 7.3 and 7.9).
-/

public noncomputable section

namespace TopRep

open CategoryTheory HomologicalComplex CochainComplex ComplexShape TauCeti

universe u v w

variable {k : Type u} [CommRing k] [TopologicalSpace k] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {X : TopRep.{max v w} k G} {a : k}
  (hX : Continuous fun q : G × X.V ↦ X.ρ q.1 q.2) (ha : IsSMulRegular X.V a)
  (s : G) (D : Module.End k X.V) (hd : generatorOperator X s = a • D)

/-- Generator evaluation followed by division of the Koszul differential. -/
def dividedGeneratorMap : continuousDecalage hX ha ⟶ oneOperatorKoszul D :=
  principalDecalageMap (regular_continuousCochains_extend hX ha)
      (isSMulRegular_koszulCochainComplex_X (fun _ : Fin 1 ↦ generatorOperator X s)
        (fun _ _ _ ↦ Commute.refl _) ha) (generatorKoszulMap hX s) ≫
    (principalDecalageKoszulCochainComplexIso ha (fun _ _ _ ↦ Commute.refl _)
      (fun _ : Fin 1 ↦ D) (fun _ ↦ hd) (fun _ _ _ ↦ Commute.refl _)).hom

theorem dividedGeneratorMap_zero (x : (continuousDecalage hX ha).X 0) :
  oneOperatorZero D ((dividedGeneratorMap hX ha s D hd).f 0 x) =
      extendedCochainEval hX Fin.elim0 x.val := by
  rw [oneOperatorZero, oneOperatorCoord_apply, ← generatorKoszulMap_zero hX s x.val,
      oneOperatorZero, oneOperatorCoord_apply]
  rw [dividedGeneratorMap, HomologicalComplex.comp_f, ModuleCat.comp_apply]
  erw [principalDecalageKoszulCochainComplexIso_hom_f_apply]
  erw [principalDecalageMap_f_apply]

theorem dividedGeneratorMap_one (x : (continuousDecalage hX ha).X 1) :
  oneOperatorOne D ((dividedGeneratorMap hX ha s D hd).f 1 x) =
      extendedCochainEval hX (fun _ : Fin 1 ↦ s) x.val := by
  rw [oneOperatorOne, oneOperatorCoord_apply, ← generatorKoszulMap_one hX s x.val,
      oneOperatorOne, oneOperatorCoord_apply]
  rw [dividedGeneratorMap, HomologicalComplex.comp_f, ModuleCat.comp_apply]
  erw [principalDecalageKoszulCochainComplexIso_hom_f_apply]
  erw [principalDecalageMap_f_apply]

variable {p : ℕ} [Fact p.Prime] [T2Space X.V] {I : Ideal k} [IsAdicComplete I X.V]
  (hM : (inferInstance : TopologicalSpace X.V) = I.adicModuleTopology X.V)
  (hI : I.FG) (hp : (p : k) ∈ I)
  (e : ℤ_[p] ≃ₜ G) (he : ∀ x y, e (x + y) = e x * e y)

include hM hI hp he in
theorem quasiIso_dividedGeneratorMap [CompactSpace G] [T2Space G]
    (h : generatorOperator X (e 1) = a • D) :
    QuasiIso (dividedGeneratorMap hX ha (e 1) D h) := by
  have := quasiIso_generatorKoszulMap hX hM hI hp e he
  unfold dividedGeneratorMap
  infer_instance

end TopRep
