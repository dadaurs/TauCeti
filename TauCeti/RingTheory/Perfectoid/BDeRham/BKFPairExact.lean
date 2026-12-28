/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.BDeRham.BKFPair
import Mathlib.RingTheory.Flat.Equalizer

/-!
# Exactness of the two components of BKF lattice pairs

The lattice projection of the finite free BKF realization is naturally
isomorphic to scalar extension to the integral de Rham period ring.
The lattice projection sends short exact sequences of
underlying modules to short exact sequences.
-/

public section

noncomputable section

open scoped BDeRham TauCeti.Perfectoid.ACris TensorProduct
open Ideal (span)

universe u

namespace TauCeti.Perfectoid

open CategoryTheory BKFModule TauCeti.WittVector

variable {p : ℕ} [Fact p.Prime] {C : Type u} [Field C] [CharZero C] [IsAlgClosed C]
  {R : ValuationSubring C} [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R]
  {k : Type u} [Field k] [CharP k p] [IsAlgClosed k] [Algebra (PreTilt R p) k]
  [IsFractionRing (PreTilt R p) k] {ε : PreTilt R p}
  (hε : algebraMap (PreTilt R p) k ε ≠ 1)
  (hker : RingHom.ker (WittVector.fontaineTheta R p) = span {xi p ε})

/-- The integral de Rham lattice of a finite free BKF module is functorially
its scalar extension to the integral de Rham period ring. -/
def bkfPairFunctorLatticeIso :
    (BKFModule.isFree WittVector.frobenius (Localization.Away (xiTilde p ε))
      (p : WittVector p (PreTilt R p))).ι ⋙
        BKFModule.forget WittVector.frobenius (Localization.Away (xiTilde p ε))
          (p : WittVector p (PreTilt R p)) ⋙ ModuleCat.extendScalars (TauCeti.toBDeRhamPlus R p) ≅
      bkfPairFunctor hε hker ⋙ LatticePair.latticeFunctor := by
  let := (TauCeti.toBDeRhamPlus R p).toAlgebra
  refine NatIso.ofComponents (fun M ↦ ?_) ?_
  · haveI : Module.Free (WittVector p (PreTilt R p)) M.obj.carrier := M.property
    exact (bDeRhamEtaleLatticeEquiv hε hker M.obj).toModuleIso
  · intro M N f
    have : Module.Free (WittVector p (PreTilt R p)) M.obj.carrier := M.property
    have : Module.Free (WittVector p (PreTilt R p)) N.obj.carrier := N.property
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact (bDeRhamEtaleLatticeEquiv_naturality hε hker M.obj f.hom x).trans
      (LatticePair.coe_latticeMap_apply ((bkfPairFunctor hε hker).map f)
        (bDeRhamEtaleLatticeEquiv hε hker M.obj x)).symm

variable {M N P : (BKFModule.isFree WittVector.frobenius (Localization.Away (xiTilde p ε))
    (p : WittVector p (PreTilt R p))).FullSubcategory} (u : M ⟶ N) (v : N ⟶ P)

/-- Right exact pairs induce exact pairs on the de Rham lattices. -/
theorem bkfPairFunctor_lattice_exact_of_surjective
    (hex : Function.Exact u.hom.hom.hom v.hom.hom.hom) (hv : Function.Surjective v.hom.hom.hom) :
    let F := bkfPairFunctor hε hker ⋙ LatticePair.latticeFunctor
    Function.Exact (F.map u) (F.map v) := by
  intro F
  let := (TauCeti.toBDeRhamPlus R p).toAlgebra
  let e := bkfPairFunctorLatticeIso hε hker
  let G := ModuleCat.extendScalars (TauCeti.toBDeRhamPlus R p)
  refine Function.Exact.of_ladder_linearEquiv_of_exact
    (e₁ := (e.app M).toLinearEquiv) (e₂ := (e.app N).toLinearEquiv)
    (e₃ := (e.app P).toLinearEquiv)
    (f₁₂ := (G.map u.hom.hom.hom).hom) (f₂₃ := (G.map v.hom.hom.hom).hom)
    (g₁₂ := (F.map u).hom) (g₂₃ := (F.map v).hom)
    (congrArg ModuleCat.Hom.hom (e.hom.naturality u).symm)
    (congrArg ModuleCat.Hom.hom (e.hom.naturality v).symm) ?_
  exact lTensor_exact (BDeRhamPlus R p) (f := u.hom.hom.hom.hom)
    (g := v.hom.hom.hom.hom) hex hv

/-- A short exact sequence of underlying modules gives a short exact
sequence on the lattice projection of the BKF functor. -/
theorem bkfPairFunctor_lattice_shortExact
    (hu : Function.Injective u.hom.hom.hom) (hex : Function.Exact u.hom.hom.hom v.hom.hom.hom)
    (hv : Function.Surjective v.hom.hom.hom) :
    let F := bkfPairFunctor hε hker ⋙ LatticePair.latticeFunctor
    (ShortComplex.mk (F.map u) (F.map v)
      (ModuleCat.hom_ext
        (bkfPairFunctor_lattice_exact_of_surjective hε hker u v hex hv).linearMap_comp_eq_zero)
      ).ShortExact := by
  intro F
  let := (TauCeti.toBDeRhamPlus R p).toAlgebra
  let e := bkfPairFunctorLatticeIso hε hker
  let G := ModuleCat.extendScalars (TauCeti.toBDeRhamPlus R p)
  have : Module.Free (WittVector p (PreTilt R p)) P.obj.carrier := P.property
  have hi : Function.Injective (G.map u.hom.hom.hom) :=
    LinearMap.lTensor_injective_of_exact_of_flat v.hom.hom.hom.hom hv u.hom.hom.hom.hom hu hex
      (BDeRhamPlus R p)
  have hs : Function.Surjective (G.map v.hom.hom.hom) :=
    LinearMap.lTensor_surjective (BDeRhamPlus R p) (g := v.hom.hom.hom.hom) hv
  refine ModuleCat.shortComplex_shortExact _
    (bkfPairFunctor_lattice_exact_of_surjective hε hker u v hex hv) ?_ ?_
  · have he : F.map u ∘ (e.app M).hom = (e.app N).hom ∘ G.map u.hom.hom.hom :=
      funext fun x ↦ ConcreteCategory.congr_hom (e.hom.naturality u).symm x
    exact Function.Injective.of_comp_right (g := (e.app M).hom)
      (he.symm ▸ (e.app N).toLinearEquiv.injective.comp hi) (e.app M).toLinearEquiv.surjective
  · have he : F.map v ∘ (e.app N).hom = (e.app P).hom ∘ G.map v.hom.hom.hom :=
      funext fun x ↦ ConcreteCategory.congr_hom (e.hom.naturality v).symm x
    exact Function.Surjective.of_comp (g := (e.app N).hom)
      (he.symm ▸ (e.app P).toLinearEquiv.surjective.comp hs)

end TauCeti.Perfectoid
