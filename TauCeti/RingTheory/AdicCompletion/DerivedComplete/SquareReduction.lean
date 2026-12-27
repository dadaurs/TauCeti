/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdicCompletion.DerivedComplete.Square

/-!
# Ordinary reductions of a completed extension square

The universal property against complete modules determines the ordinary
tensor after reduction by any map annihilating the ideal of definition.
Higher Tor groups on this fibre must be checked separately.
-/

public noncomputable section

open CategoryTheory

universe u

namespace TauCeti

variable {R S A B C K : Type u} [CommRing R] [CommRing S] [CommRing A] [CommRing B]
  [CommRing C] [CommRing K] {i : R →+* A} {I : Ideal A} {q : A →+* C}
  {X : ModuleCat.{u} R} {Y : ModuleCat.{u} A} {g : X ⟶ (ModuleCat.restrictScalars i).obj Y}
  (hs : IsCompleteExtension i I g) (hq : I ≤ RingHom.ker q)

local notation "E" => (ModuleCat.extendScalars q : ModuleCat A ⥤ ModuleCat C)
local notation "U" => ModuleCat.extendRestrictScalarsAdj i
local notation "V" => ModuleCat.extendRestrictScalarsAdj q

include hs hq in
theorem IsCompleteExtension.isIso_reduction :
    IsIso ((E).map (((U).homEquiv X Y).symm g)) := by
  let u := ((U).homEquiv X Y).symm g
  have hb (Z : ModuleCat.{u} C) :
      Function.Bijective (fun t : (E).obj Y ⟶ Z ↦ (E).map u ≫ t) := by
    have hc : IsDerivedComplete I ((ModuleCat.restrictScalars q).obj Z) := by
      apply IsDerivedComplete.of_pow_smul_eq_bot (k := 1)
      rw [pow_one, ← Submodule.le_annihilator_iff, Submodule.annihilator_top]
      refine fun a ha ↦ Module.mem_annihilator.mpr fun z ↦ ?_
      change q a • (show Z from z) = 0
      rw [RingHom.mem_ker.mp (hq ha), zero_smul]
    let e := ((V).homEquiv ((ModuleCat.extendScalars i).obj X) Z).trans
      ((U).homEquiv X ((ModuleCat.restrictScalars q).obj Z))
    suffices Function.Bijective (e ∘ (fun t : (E).obj Y ⟶ Z ↦ (E).map u ≫ t)) from
      (Function.Bijective.of_comp_iff' e.bijective _).mp this
    have he : e ∘ (fun t : (E).obj Y ⟶ Z ↦ (E).map u ≫ t) =
        (fun t ↦ g ≫ (ModuleCat.restrictScalars i).map t) ∘ (V).homEquiv Y Z := by
      funext t
      simp only [e, Function.comp_apply, Equiv.trans_apply]
      rw [(V).homEquiv_naturality_left, (U).homEquiv_naturality_right]
      simp only [u, Equiv.apply_symm_apply]
    rw [he]
    exact (hs _ hc).comp ((V).homEquiv Y Z).bijective
  obtain ⟨v, hv⟩ := (hb _).surjective (𝟙 _)
  change (E).map u ≫ v = 𝟙 _ at hv
  refine ⟨v, hv, (hb _).injective ?_⟩
  change (E).map u ≫ v ≫ (E).map u = (E).map u ≫ 𝟙 _
  rw [← Category.assoc, hv, Category.id_comp, Category.comp_id]

variable {j : S →+* B} {k : R →+* S} {f : A →+* B}
  {h : f.comp i = j.comp k} (hS : IsCompleteSquare I h)

/-- On the ordinary fibre, a completed square becomes a tensor square
of modules. The coefficient map may be factored through another ring. -/
def IsCompleteSquare.reductionIso (σ : R →+* K) (l : K →+* C) (hl : l.comp σ = q.comp i) :
    (E).obj (viaRing f) ≅ (ModuleCat.extendScalars l).obj
      ((ModuleCat.extendScalars σ).obj (viaRing k)) := by
  have hs' : IsCompleteExtension i I (squareLinear h) := hS
  have hi := hs'.isIso_reduction hq
  exact (asIso ((E).map (((U).homEquiv _ _).symm (squareLinear h)))).symm ≪≫
    ((ModuleCat.extendScalarsComp i q).app _).symm ≪≫
    eqToIso (congrArg (fun a ↦ (ModuleCat.extendScalars a).obj (viaRing k)) hl.symm) ≪≫
    (ModuleCat.extendScalarsComp σ l).app _

end TauCeti
