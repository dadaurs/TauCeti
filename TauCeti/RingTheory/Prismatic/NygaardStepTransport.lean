/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardSuccessor
public import TauCeti.RingTheory.Prismatic.NygaardDerivedMap

-- The unit component of the canonical transport is computed on H⁰.
import all TauCeti.RingTheory.Prismatic.NygaardPrismBaseChange
import all TauCeti.RingTheory.Prismatic.NygaardCompletedFrobenius

/-!
# Completed base change from comparison of the conjugate steps

In Bhatt–Scholze, Proposition 12.8 (3), compatibility of the
inclusions into the twisted reduction gives injectivity on each
transported grade. Thus even the H⁰ comparison for the relative
Frobenius suffices. No faithful flatness, vanishing of higher Tor
for the whole Frobenius twist, or assumption on the transported
quotients by the steps is needed here.
-/

public noncomputable section

open CategoryTheory DerivedCategory DerivedCategory.TStructure Ideal

universe w w' u

namespace TauCeti.Prism.Hom

open Prismatic.Nygaard

variable {p : ℕ} [Fact p.Prime] {A B : Type u} [CommRing A] [CommRing B]
  [DeltaRing p A] [DeltaRing p B] {P : Prism p A} {Q : Prism p B}
  [HasDerivedCategory.{w} (ModuleCat.{u} A)] [HasDerivedCategory.{w'} (ModuleCat.{u} B)]
  (f : Hom P Q) (d : P.Orientation)
  [IsIso ((homologyFunctor (ModuleCat B) 0).map f.completedFrobenius)]

local notation "J" => (span (singleton (p : B)) ⊔ Q.ideal)
local notation "φ" => DeltaRing.frobenius p A
local notation "ψ" => DeltaRing.frobenius p B

local notation "T" => f.completedExtension
local notation "a" => f.nygaardTransport d
local notation "M" => fil φ P.ideal
local notation "N" => fil ψ Q.ideal
local notation "S" => singleFunctor (ModuleCat B) 0

variable {C : ℕ → Submodule A (twist (DeltaRing.frobenius p A) (A ⧸ span {d.gen}))}
  {D : ℕ → Submodule B (twist (DeltaRing.frobenius p B) (B ⧸ span {(d.map f).gen}))}
  (hc : ∀ i, (gradeToTwist (DeltaRing.frobenius p A) d.isRegular i).hom.range = C i)
  (e : ∀ i, StepComparison (f.nygaardTransport d) d.isRegular (C i) (D i))

include hc e in
theorem transportIdeal_span (n : ℕ) :
    transportIdeal T (a).unit (fil φ (span {d.gen}) n) = fil ψ (span {(d.map f).gen}) n := by
  induction n with
  | zero => rw [fil_zero, fil_zero, transportIdeal_top]
  | succ i ih =>
    exact (a).eq_fil_succ_of_step d.isRegular (d.map f).isRegular i ih (e i) (hc i)

include hc e in
/-- The target image is the conjugate step, in twisted scalars. -/
theorem image_of_step_comparison (n : ℕ) :
    (gradeToTwist ψ (d.map f).isRegular n).hom.range = D n := by
  apply SetLike.coe_injective
  rw [(a).range_grade_of_step d.isRegular (d.map f).isRegular n
    (f.transportIdeal_span d hc e n)]
  rw [← gradeStepIso_hom_comp_subtype d.isRegular C hc, Functor.map_comp]
  refine Eq.trans ?_ (e n).range
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨_, rfl⟩
  · rintro ⟨x, rfl⟩
    obtain ⟨z, rfl⟩ := ((transportH0 T).mapIso
      (gradeStepIso d.isRegular C hc n)).toLinearEquiv.surjective x
    exact ⟨z, rfl⟩

include hc e in
theorem transportIdeal_nygaard (n : ℕ) : transportIdeal T (a).unit (M n) = N n := by
  rw [d.ideal_eq, (d.map f).ideal_eq]
  exact f.transportIdeal_span d hc e n

include hc e in
theorem isGE_transport_nygaard_gr (n : ℕ) :
    ((transport T).obj (.of A (gr φ P.ideal n))).IsGE 0 := by
  rw [d.ideal_eq]
  exact isGE_transport_gr d.isRegular C hc (fun i ↦ (e i).isGE) n

local notation "U" => derivedCompletedBaseChangeUnitIso J
  (Submodule.FG.sup (Submodule.fg_span_singleton _) Q.fg_ideal) f.toRingHom Q.isDerivedComplete

/-- Completed base change of the Nygaard ideals from comparison of the
steps and the degree-zero relative Frobenius. -/
def nygaardStepIso (n : ℕ) :
    (transport T).obj (.of A (M n)) ≅ (S).obj (.of B (N n)) :=
  have hu : ((transport T).obj (.of A A)).IsGE 0 := t.isGE_of_iso (U).symm 0
  transportIdealIso T M fil_zero fil_antitone (f.isGE_transport_nygaard_gr d hc e)
    (a).unit hu n ≪≫
      (S).mapIso (LinearEquiv.ofEq _ _ (f.transportIdeal_nygaard d hc e n)).toModuleIso

local notation "E" => f.nygaardStepIso d hc e

/-- Compatibility with the inclusion into the underlying prism. -/
theorem nygaardStepIso_subtype (n : ℕ) :
    (E n).hom ≫ (S).map (ModuleCat.ofHom (N n).subtype) =
      (transport T).map (ModuleCat.ofHom (M n).subtype) ≫ (U).hom := by
  have hu : ((transport T).obj (.of A A)).IsGE 0 := t.isGE_of_iso (U).symm 0
  have he := f.transportIdeal_nygaard d hc e n
  have eq : (LinearEquiv.ofEq _ _ he).toModuleIso.hom ≫ ModuleCat.ofHom (N n).subtype =
      ModuleCat.ofHom (transportIdeal T (a).unit (M n)).subtype := by
    ext
    rfl
  have := isLE_transport T (.of A (M n))
  apply (homAddEquivOfIsLE (Y := (transport T).obj (.of A (M n)))
    (q := 0) (ModuleCat.of B B)).injective
  dsimp only [nygaardStepIso, Iso.trans_hom, Functor.mapIso_hom]
  rw [Category.assoc, ← Functor.map_comp, eq]
  refine (transportIdealIso_inclusion T M fil_zero fil_antitone
    (f.isGE_transport_nygaard_gr d hc e) (a).unit hu n).trans ?_
  rw [homAddEquivOfIsLE_apply, Functor.map_comp, Category.assoc]
  rfl

/-- Naturality for all pairs of nested steps. -/
theorem nygaardStepIso_naturality {m n : ℕ} (h : m ≤ n) :
    (transport T).map (ModuleCat.ofHom (Submodule.inclusion
      (show M n ≤ M m from fil_antitone h))) ≫ (E m).hom =
      (E n).hom ≫ (S).map (ModuleCat.ofHom (Submodule.inclusion
        (show N n ≤ N m from fil_antitone h))) := by
  have := isLE_transport T (.of A (M n))
  let j := ModuleCat.ofHom (N m).subtype
  have : Mono j := (ModuleCat.mono_iff_injective _).mpr (Submodule.subtype_injective _)
  apply (homAddEquivOfIsLE _).injective
  apply (cancel_mono j).mp
  rw [← homAddEquivOfIsLE_comp, ← homAddEquivOfIsLE_comp]
  congr 1
  dsimp only [j]
  rw [Category.assoc, nygaardStepIso_subtype, Category.assoc, ← Functor.map_comp,
    ← Category.assoc, ← Functor.map_comp]
  exact (f.nygaardStepIso_subtype d hc e n).symm

/-- The canonical map out of the uncompleted derived tensor product is the
unit followed by this isomorphism. -/
theorem derivedFilMap_eq_of_steps (n : ℕ) :
    derivedFilMap f.comp_frobenius f.map_ideal_le n =
      (derivedCompletionUnit J ((Submodule.fg_span_singleton _).sup Q.fg_ideal)).app _ ≫
        (E n).hom := by
  have ht : IsDerivedComplete J (N n) :=
    derivedComplete_singleFunctor_iff.mp ((derivedComplete J).prop_of_iso (E n)
      (derivedComplete_derivedCompletion_obj _ _ _))
  rw [derivedFilMap, ← unit_comp_lift ((Submodule.fg_span_singleton _).sup Q.fg_ideal)
    (Y := ModuleCat.of B (N n)) ht]
  congr 1
  have : ((T).obj ((singleFunctor _ 0).obj (.of A (M n)))).IsLE 0 :=
    isLE_transport T (.of A (M n))
  let j := ModuleCat.ofHom (N n).subtype
  have : Mono j := (ModuleCat.mono_iff_injective _).mpr (Submodule.subtype_injective _)
  apply (homAddEquivOfIsLE _).injective
  apply (cancel_mono j).mp
  rw [← homAddEquivOfIsLE_comp, ← homAddEquivOfIsLE_comp]
  congr 1
  dsimp only [j]
  rw [nygaardStepIso_subtype]
  refine (derivedCompletedLift_post f.toRingHom _ ht (filMap f.comp_frobenius f.map_ideal_le n)
    (Y' := ModuleCat.of B B) Q.isDerivedComplete (ModuleCat.ofHom (N n).subtype)).trans ?_
  rw [filMap_subtype]
  erw [← derivedCompletedLift_unit, Functor.comp_map, derivedCompletedLift_pre]

end TauCeti.Prism.Hom
