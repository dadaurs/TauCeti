/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.BDeRham.EtaleComparison
public import TauCeti.RingTheory.Perfectoid.BDeRham.LatticePair

/-!
# The lattice pair of a finite free Breuil–Kisin–Fargues module

The étale realization together with the image of the de Rham comparison lattice
defines a faithful functor from finite free BKF modules to integral lattice pairs.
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

/-- The integral étale realization with its canonical de Rham lattice. -/
@[expose] def bkfPair (M : TauCeti.BKFModule WittVector.frobenius (Localization.Away (xiTilde p ε))
    (p : WittVector p (PreTilt R p))) [Module.Free (WittVector p (PreTilt R p)) M.carrier] :
    BDeRhamLatticePair.{u} p R :=
  let f := algebraMap (PreTilt R p) k
  let j := xiTildeWittMap p f hε
  let hj := xiTildeWittMap_frobenius p f hε
  LatticePair.of ((etaleRealization j hj).obj M) (bDeRhamEtaleLattice hε hker M)

/-- The lattice-pair functor on finite free BKF modules. -/
@[expose] def bkfPairFunctor :
    (BKFModule.isFree WittVector.frobenius (Localization.Away (xiTilde p ε))
      (p : WittVector p (PreTilt R p))).FullSubcategory ⥤ BDeRhamLatticePair.{u} p R where
  obj M :=
    haveI : Module.Free (WittVector p (PreTilt R p)) M.obj.carrier := M.property
    bkfPair hε hker M.obj
  map {M N} u :=
    haveI : Module.Free (WittVector p (PreTilt R p)) M.obj.carrier := M.property
    haveI : Module.Free (WittVector p (PreTilt R p)) N.obj.carrier := N.property
    let f := algebraMap (PreTilt R p) k
    let j := xiTildeWittMap p f hε
    let hj := xiTildeWittMap_frobenius p f hε
    LatticePair.ofHom ((etaleRealization j hj).map u.hom).hom
      (bDeRhamEtaleLattice_map hε hker M.obj u.hom)
  map_id M := by
    apply LatticePair.hom_ext
    exact congrArg ModuleCat.Hom.hom ((etaleRealization _ _).map_id M.obj)
  map_comp u v := by
    apply LatticePair.hom_ext
    exact congrArg ModuleCat.Hom.hom ((etaleRealization _ _).map_comp u.hom v.hom)

instance faithful_bkfPairFunctor : (bkfPairFunctor hε hker).Faithful where
  map_injective {M N} u v h := by
    have : Module.Free (WittVector p (PreTilt R p)) N.obj.carrier := N.property
    let f := algebraMap (PreTilt R p) k
    let j := xiTildeWittMap p f hε
    let hj := xiTildeWittMap_frobenius p f hε
    apply ObjectProperty.hom_ext
    refine etaleRealization_map_injective j hj ?_ ?_
    · rw [xiTildeWittMap_comp]
      exact WittVector.map_injective f (IsFractionRing.injective _ _)
    · exact ModuleCat.hom_ext (congrArg LatticePair.Hom.hom h)

/-- Forgetting the lattice recovers the étale realization on the free subcategory. -/
theorem bkfPairFunctor_comp_forget :
    let f := algebraMap (PreTilt R p) k
    let j := xiTildeWittMap p f hε
    let hj := xiTildeWittMap_frobenius p f hε
    bkfPairFunctor hε hker ⋙ LatticePair.forget =
      (BKFModule.isFree WittVector.frobenius (Localization.Away (xiTilde p ε))
        (p : WittVector p (PreTilt R p))).ι ⋙ etaleRealization j hj := by
  rfl

end TauCeti.Perfectoid
