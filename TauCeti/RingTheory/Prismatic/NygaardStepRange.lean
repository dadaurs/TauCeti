/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardConjugateComparison

/-!
# Constructing compatible comparison maps from divided images

If the transported step and quotient have no negative cohomology,
the inclusion on degree zero identifies the transport with its range.
The comparison preserves the inclusions of all nested steps.
-/

public noncomputable section

open CategoryTheory DerivedCategory DerivedCategory.TStructure Ideal

universe w w' u

namespace TauCeti.Prismatic.Nygaard

variable {A B : Type u} [CommRing A] [CommRing B]
  [HasDerivedCategory.{w} (ModuleCat.{u} A)] [HasDerivedCategory.{w'} (ModuleCat.{u} B)]
  {φ : A →+* A} {ψ : B →+* B} {d : A} {b : B}
  {F : DerivedCategory (ModuleCat.{u} A) ⥤ DerivedCategory (ModuleCat.{u} B)}
  [F.CommShift ℤ] [F.IsTriangulated] [F.RightTExact t t]

namespace StepComparison

variable (a : FrobeniusTransport (transportH0 F) φ ψ d b) (hd : IsRegular d)
  (C : Submodule A (twist φ (A ⧸ span {d}))) (D : Submodule B (twist ψ (B ⧸ span {b})))
  (hc : ((transport F).obj (.of A C)).IsGE 0)
  (hq : ((transport F).obj (.of A (twist φ (A ⧸ span {d}) ⧸ C))).IsGE 0)
  (hr : Set.range (fun x ↦ (show B ⧸ span {b} from
    a.modEquiv hd ((transportH0 F).map (ModuleCat.ofHom C.subtype) x))) =
      (D : Set (twist ψ (B ⧸ span {b}))))

/-- Realize the transported image as a comparison compatible with the
ambient twisted module. -/
def ofRange : StepComparison a hd C D := by
  have := isLE_transport F (.of A C)
  let g := (transportH0 F).map (ModuleCat.ofHom C.subtype) ≫ (a.modEquiv hd).toModuleIso.hom
  have hi : Function.Injective g.hom :=
    (a.modEquiv hd).injective.comp
      (shortExact_transportH0 F C.shortExact_quotientShortComplex hq).moduleCat_injective_f
  have he : g.hom.range = D := SetLike.coe_injective hr
  let e := ((LinearEquiv.ofInjective g.hom hi).trans (LinearEquiv.ofEq _ _ he)).toModuleIso
  refine ⟨isoSingleFunctorHomology _ 0 ≪≫ (singleFunctor _ 0).mapIso e, ?_⟩
  simp only [discreteH0, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom,
    homologyFunctor_map_isoSingleFunctorHomology_hom_comp]
  ext x
  rfl

variable {a hd C D} {C' : Submodule A (twist φ (A ⧸ span {d}))}
  {D' : Submodule B (twist ψ (B ⧸ span {b}))}

/-- The comparison on the steps respects all inclusions. -/
theorem naturality (e : StepComparison a hd C D) (e' : StepComparison a hd C' D')
    (hi : C ≤ C') (hj : D ≤ D') :
    (transport F).map (ModuleCat.ofHom (Submodule.inclusion hi)) ≫ e'.iso.hom =
      e.iso.hom ≫ (singleFunctor _ 0).map (ModuleCat.ofHom (Submodule.inclusion hj)) := by
  have := isLE_transport F (.of A C)
  let j := ModuleCat.ofHom D'.subtype
  have : Mono j := (ModuleCat.mono_iff_injective _).mpr D'.subtype_injective
  apply (homAddEquivOfIsLE _).injective
  rw [homAddEquivOfIsLE_comp, homAddEquivOfIsLE_apply, homAddEquivOfIsLE_apply,
    Functor.map_comp, Category.assoc]
  change (transportH0 F).map _ ≫ (discreteH0 e'.iso).hom =
    (discreteH0 e.iso).hom ≫ _
  apply (cancel_mono j).mp
  dsimp only [j]
  rw [Category.assoc, ← e'.comm, ← Category.assoc, ← Functor.map_comp, Category.assoc]
  exact e.comm

end StepComparison

end TauCeti.Prismatic.Nygaard
