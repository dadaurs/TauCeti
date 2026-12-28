/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Inserter.Preadditive
public import TauCeti.Algebra.Category.BKFModule.EtaleRealization
public import TauCeti.Algebra.Category.FrobeniusModuleCat.Abelian
public import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings

/-!
# Addition and étale realization

Additivity of scalar extension gives a preadditive category of Breuil–Kisin–Fargues
modules. Both specialization and passage to Frobenius invariants preserve addition.
-/

public section

noncomputable section

open CategoryTheory

universe u v

namespace TauCeti.FrobeniusModuleCat

instance additiveFixedVectors {A : Type v} {S : Type u} [CommRing A] [CommRing S] {σ : S →+* S} (c : A →+* S)
    (hc : ∀ a, σ (c a) = c a) : (fixedVectors c hc).Additive where
  map_add {M N} f g := by
    ext x
    apply N.fixedVectorsι_injective c hc
    rw [ModuleCat.hom_add, LinearMap.add_apply, map_add]
    rw [fixedVectorsι_map, fixedVectorsι_map, fixedVectorsι_map, add_hom_f]
    rfl

end TauCeti.FrobeniusModuleCat

namespace TauCeti.BKFModule

variable {A L B : Type u} [CommRing A] [CommRing L] [Algebra A L] [CommRing B]
  {φ : A →+* A} {ψ : B →+* B} {ϖ : A}

instance additiveForget : (forget φ L ϖ).Additive where
  map_add := by intros; rfl

instance additiveEtaleModule (g : L →+* B)
    (hg : (g.comp (algebraMap A L)).comp φ = ψ.comp (g.comp (algebraMap A L))) :
    (etaleModule (ϖ := ϖ) g hg).Additive where
  map_add {M N} f h := by
    apply FrobeniusModuleCat.hom_ext
    simp only [etaleModule_map_hom_f, FrobeniusModuleCat.add_hom_f]
    exact (ModuleCat.extendScalars (g.comp (algebraMap A L))).map_add (f := f.hom.hom) (g := h.hom.hom)

instance additiveEtaleRealization {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p] [IsAlgClosed k]
    (g : L →+* WittVector p k)
    (hg : (g.comp (algebraMap A L)).comp φ =
      (WittVector.frobeniusEquiv p k).toRingHom.comp (g.comp (algebraMap A L))) :
    (etaleRealization (ϖ := ϖ) g hg).Additive := by
  unfold etaleRealization
  constructor
  intro M N f h
  simp only [Functor.comp_map, Functor.map_add]
  exact (FrobeniusModuleCat.additiveFixedVectors (WittVector.padicConstants p k)
    WittVector.frobenius_padicConstants).map_add

end TauCeti.BKFModule
