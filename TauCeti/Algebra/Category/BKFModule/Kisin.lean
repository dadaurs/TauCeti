/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.BKFModule.Basic
public import TauCeti.RingTheory.Prismatic.FCrystal.KisinModule

/-!
# Kisin modules as Breuil–Kisin–Fargues modules

Invert the height parameter `E` in the coefficients of Frobenius while keeping the
underlying integral lattice. The resulting functor is fully faithful when the coefficient
map is injective. The parameter `ϖ` in the BKF finiteness condition is independent of `E`.
For minuscule modules the two parameters are the twisted cyclotomic period and `p`.
-/

public section

noncomputable section

open CategoryTheory TauCeti.Prismatic.FCrystal

namespace TauCeti.KisinModule

universe u

variable {S : Type u} [CommRing S] (σ : S →+* S) {E : S} (L : Type u) [CommRing L]
  [Algebra S L] (ϖ : S) (hE : IsUnit (algebraMap S L E))

/-- Forget the integral height bound, retaining the underlying module and the
linearized Frobenius after scalar extension. -/
@[expose] def toBKF :
    KisinModule σ E ⥤ BKFModule σ L ϖ :=
  (IsBKFModule σ L ϖ).lift (toOverPrismFunctor σ L hE ⋙ (IsOverPrism σ L).ι)
    fun M ↦ haveI : Module.Free S (M.toOverPrism hE).carrier := M.free
      (BKFModule.ofFCrystal ϖ (M.toOverPrism hE)).property

instance : (toBKF σ L ϖ hE).Faithful :=
  Functor.Faithful.of_comp_iso (G := (IsBKFModule σ L ϖ).ι)
    (H := toOverPrismFunctor σ L hE ⋙ (IsOverPrism σ L).ι) (Iso.refl _)

instance [FaithfulSMul S L] : (toBKF σ L ϖ hE).Full :=
  Functor.Full.of_comp_faithful_iso (G := (IsBKFModule σ L ϖ).ι)
    (H := toOverPrismFunctor σ L hE ⋙ (IsOverPrism σ L).ι) (Iso.refl _)

variable {σ L}

@[simp]
theorem toBKF_obj_carrier (M : KisinModule σ E) :
    ((toBKF σ L ϖ hE).obj M).carrier = M.toModuleCat := (rfl)

/-- The image consists of finite free BKF modules. -/
theorem isFree_toBKF_obj (M : KisinModule σ E) :
    BKFModule.isFree σ L ϖ ((toBKF σ L ϖ hE).obj M) := M.free

@[simp]
theorem toBKF_obj_frobenius (M : KisinModule σ E) :
    ((toBKF σ L ϖ hE).obj M).frobenius = M.toOverPrismFrobenius L :=
  haveI : Module.Free S (M.toOverPrism hE).carrier := M.free
  (BKFModule.ofFCrystal_frobenius (ϖ := ϖ) (M.toOverPrism hE)).trans
    (M.toOverPrism_frobenius hE)

@[simp]
theorem toBKF_map_hom_hom {M N : KisinModule σ E} (f : M ⟶ N) :
    ((toBKF σ L ϖ hE).map f).hom.hom = ModuleCat.ofHom f.hom :=
  toOverPrismFunctor_map_hom_hom hE f

end TauCeti.KisinModule
