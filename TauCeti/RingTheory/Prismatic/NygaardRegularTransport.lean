/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardTransportGrade
public import Mathlib.RingTheory.Regular.RegularSequence

/-!
# Discrete transport along a regular sequence

For the coordinate quotient reduction of Bhatt–Scholze, Proposition 12.8,
we give a Tor criterion for derived transport of quotients. If transport
is discrete on a module and the given sequence is weakly regular both
before and after transport, the quotient transports to the corresponding
ordinary quotient. The proof uses the long exact cohomology sequence at
each step and keeps track of the action of all remaining coordinates.
-/

public noncomputable section

open CategoryTheory DerivedCategory DerivedCategory.TStructure RingTheory.Sequence
open scoped Pointwise

universe w w' u

namespace TauCeti.Prismatic.Nygaard

variable {A B : Type u} [CommRing A] [CommRing B]

/-- Scalar action on a module as a morphism. -/
abbrev act (X : ModuleCat.{u} A) (a : A) : X ⟶ X :=
  ModuleCat.ofHom (a • (LinearMap.id : X →ₗ[A] X))

/-- Projection to the quotient by an element. -/
abbrev modAct (X : ModuleCat.{u} A) (a : A) : X ⟶ ModuleCat.of A (QuotSMulTop a X) :=
  ModuleCat.ofHom (a • (⊤ : Submodule A X)).mkQ

theorem act_naturality {X X' : ModuleCat.{u} A} (g : X ⟶ X') (a : A) :
    act X a ≫ g = g ≫ act X' a := by
  ext x
  exact map_smul g.hom a x

/-- Multiplication followed by projection. -/
@[expose]
def actComplex (X : ModuleCat.{u} A) (a : A) : ShortComplex (ModuleCat.{u} A) :=
  ShortComplex.mk (act X a) (modAct X a) (by
    ext x
    change Submodule.Quotient.mk (a • x) = (0 : QuotSMulTop a X)
    rw [Submodule.Quotient.mk_eq_zero]
    exact ⟨x, Submodule.mem_top, rfl⟩)

theorem actComplex_shortExact (X : ModuleCat.{u} A) {a : A} (ha : IsSMulRegular X a) :
    (actComplex X a).ShortExact := by
  refine ModuleCat.shortComplex_shortExact _ ?_ ha (Submodule.mkQ_surjective _)
  change Function.Exact (act X a).hom (modAct X a).hom
  intro x
  change Submodule.Quotient.mk x = (0 : QuotSMulTop a X) ↔ ∃ y : X, a • y = x
  rw [Submodule.Quotient.mk_eq_zero]
  exact ⟨fun ⟨y, _, hy⟩ ↦ ⟨y, hy⟩, fun ⟨y, hy⟩ ↦ ⟨y, Submodule.mem_top, hy⟩⟩

variable [HasDerivedCategory.{w} (ModuleCat.{u} A)] [HasDerivedCategory.{w'} (ModuleCat.{u} B)]
  {f : A →+* B}
  {F : DerivedCategory (ModuleCat.{u} A) ⥤ DerivedCategory (ModuleCat.{u} B)}
  {X : ModuleCat.{u} A} {Y : ModuleCat.{u} B}

/-- A discrete transport calculation compatible with multiplication. -/
structure RegularTransport (f : A →+* B)
    (F : DerivedCategory (ModuleCat.{u} A) ⥤ DerivedCategory (ModuleCat.{u} B))
    (X : ModuleCat.{u} A) (Y : ModuleCat.{u} B) where
  ge : ((transport F).obj X).IsGE 0
  iso : (transportH0 F).obj X ≅ Y
  comm (a : A) : (transportH0 F).map (act X a) ≫ iso.hom = iso.hom ≫ act Y (f a)

namespace RegularTransport

variable (e : RegularTransport f F X Y)
local notation "G" => transportH0 F

/-- Change the presentation on either side. -/
def congr {U : ModuleCat.{u} A} {V : ModuleCat.{u} B} (s : U ≅ X) (t' : V ≅ Y) :
    RegularTransport f F U V where
  ge := by
    have := e.ge
    exact t.isGE_of_iso ((transport F).mapIso s).symm 0
  iso := (G).mapIso s ≪≫ e.iso ≪≫ t'.symm
  comm a := by
    dsimp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
    rw [← Category.assoc, ← Functor.map_comp, act_naturality, Functor.map_comp,
      Category.assoc, ← Category.assoc _ e.iso.hom, e.comm, Category.assoc,
      act_naturality, Category.assoc, Category.assoc]

section Mod

variable {a : A} (ha : IsSMulRegular X a) (hb : IsSMulRegular Y (f a))

include hb in
private theorem exact_comp :
    Function.Exact ((G).map (act X a)).hom (e.iso.hom ≫ modAct Y (f a)).hom := by
  intro x
  have h := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
    (actComplex_shortExact Y hb).exact (e.iso.hom x)
  refine h.trans ?_
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨z, rfl⟩ := e.iso.toLinearEquiv.surjective y
    refine ⟨z, e.iso.toLinearEquiv.injective ?_⟩
    exact (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (e.comm a)) z).trans hy
  · rintro ⟨y, rfl⟩
    exact ⟨e.iso.hom y, (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (e.comm a)) y).symm⟩

variable [F.CommShift ℤ] [F.IsTriangulated] [F.RightTExact t t]

private def modIso :
    (G).obj (.of A (QuotSMulTop a X)) ≅ ModuleCat.of B (QuotSMulTop (f a) Y) :=
  (transportCokernelEquiv F (actComplex_shortExact X ha) (e.iso.hom ≫ modAct Y (f a)).hom
    ((Submodule.mkQ_surjective _).comp e.iso.toLinearEquiv.surjective)
    (e.exact_comp hb)).toModuleIso

private theorem modIso_comm :
    (G).map (modAct X a) ≫ (e.modIso ha hb).hom = e.iso.hom ≫ modAct Y (f a) := by
  ext x
  exact transportCokernelEquiv_apply F (actComplex_shortExact X ha)
    (e.iso.hom ≫ modAct Y (f a)).hom _ (e.exact_comp hb) x

/-- Removing a common regular element preserves discrete transport. -/
def quotient :
    RegularTransport f F (.of A (QuotSMulTop a X)) (.of B (QuotSMulTop (f a) Y)) where
  ge := by
    refine isGE_transport_of_mono F (actComplex_shortExact X ha) e.ge e.ge ?_
    change Mono ((G).map (act X a))
    have : Mono (act Y (f a)) := (ModuleCat.mono_iff_injective _).mpr hb
    have hm : Mono (e.iso.hom ≫ act Y (f a)) := by infer_instance
    exact mono_of_mono_fac (e.comm a)
  iso := e.modIso ha hb
  comm b := by
    have : Epi ((G).map (modAct X a)) := (ModuleCat.epi_iff_surjective _).mpr
      (rightExact_transportH0 F (actComplex_shortExact X ha)).2
    apply (cancel_epi ((G).map (modAct X a))).mp
    rw [← Category.assoc, ← Functor.map_comp, ← act_naturality, Functor.map_comp,
      Category.assoc, e.modIso_comm, ← Category.assoc, e.comm, Category.assoc,
      act_naturality, ← Category.assoc _ (e.modIso ha hb).hom, e.modIso_comm,
      Category.assoc]

end Mod

variable [F.CommShift ℤ] [F.IsTriangulated] [F.RightTExact t t]

/-- Simultaneous quotient along any sequence weakly regular on both sides. -/
def quotientList (rs : List A) (hx : IsWeaklyRegular X rs)
    (hy : IsWeaklyRegular Y (rs.map f)) :
    RegularTransport f F (.of A (X ⧸ (Ideal.ofList rs • ⊤ : Submodule A X)))
      (.of B (Y ⧸ (Ideal.ofList (rs.map f) • ⊤ : Submodule B Y))) := by
  induction rs generalizing X Y with
  | nil =>
    exact e.congr (Submodule.quotEquivOfEqBot _ (by simp)).toModuleIso
      (Submodule.quotEquivOfEqBot _ (by simp)).toModuleIso
  | cons a rs ih =>
    rw [List.map_cons] at hy ⊢
    obtain ⟨hx, hx'⟩ := (isWeaklyRegular_cons_iff X a rs).mp hx
    obtain ⟨hy, hy'⟩ := (isWeaklyRegular_cons_iff Y (f a) (rs.map f)).mp hy
    exact (ih (e.quotient hx hy) hx' hy').congr
      (Submodule.quotOfListConsSMulTopEquivQuotSMulTopInner X a rs).toModuleIso
      (Submodule.quotOfListConsSMulTopEquivQuotSMulTopInner Y (f a) (rs.map f)).toModuleIso

/-- Recover the calculation in the derived category. -/
def derivedIso : (transport F).obj X ≅ (singleFunctor _ 0).obj Y := by
  have := e.ge
  have := isLE_transport F X
  exact isoSingleFunctorHomology _ 0 ≪≫ (singleFunctor _ 0).mapIso e.iso

end RegularTransport

end TauCeti.Prismatic.Nygaard
