/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import TauCeti.RingTheory.Prismatic.Envelope.Basic

/-!
# Maps of prismatic envelopes over a fixed ring

Bundle a chosen prismatic envelope together with its algebra structure over
the base. A map of pairs over that base induces a map of the chosen envelopes
as algebras over the base. The maps respect identities and composition even
when the choices of envelopes are unrelated.
-/

public noncomputable section

open CategoryTheory

namespace TauCeti.Prism

open DeltaRing

universe u v

variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A]

/-- A choice of prismatic envelope of a pair over a fixed base, with
`p ∈ J + φ(J)` so that the induced maps preserve prism ideals. -/
structure RelativeEnvelope (p : ℕ) [Fact p.Prime] (B : CommAlgCat.{v} A)
    [DeltaRing p B] (J : Ideal B) where
  /-- The relations satisfy the prism containment. -/
  mem_sup : (p : B) ∈ J ⊔ J.map (frobenius p B)
  /-- The algebra underlying the envelope. -/
  obj : CommAlgCat.{v} A
  /-- The delta structure on the envelope. -/
  [delta : DeltaRing p obj]
  /-- The map from the presented algebra. -/
  [algebra : Algebra B obj]
  /-- The map from the presented algebra is over the base. -/
  [tower : IsScalarTower A B obj]
  /-- The prism structure on the envelope. -/
  prism : Prism p obj
  /-- The envelope property. -/
  isEnvelope : IsEnvelope.{v, v, v} J prism

namespace RelativeEnvelope

attribute [instance] delta algebra tower

variable {B C D : CommAlgCat.{v} A} [DeltaRing p B] [DeltaRing p C] [DeltaRing p D]
  {I : Ideal B} {J : Ideal C} {K : Ideal D}
  (E : RelativeEnvelope p B I) (F : RelativeEnvelope p C J) (G : RelativeEnvelope p D K)

/-- The structure map as a morphism over the base. -/
@[expose] def unit : B ⟶ E.obj :=
  CommAlgCat.ofHom (IsScalarTower.toAlgHom A B E.obj)

theorem unit_apply (x : B) : E.unit.hom x = algebraMap B E.obj x := rfl

variable (f : B ⟶ C) (hf : IsDeltaMap p f.hom.toRingHom) (hI : I.map f.hom.toRingHom ≤ J)

/-- The induced map of envelopes, retaining the base algebra structure. -/
@[expose] def map : E.obj ⟶ F.obj :=
  CommAlgCat.ofHom {
    toRingHom := (E.isEnvelope.map E.mem_sup F.isEnvelope f.hom.toRingHom hf hI).toRingHom
    commutes' := fun a ↦ by
      rw [IsScalarTower.algebraMap_apply A B E.obj, IsScalarTower.algebraMap_apply A C F.obj]
      exact (E.isEnvelope.map_algebraMap E.mem_sup F.isEnvelope f.hom.toRingHom hf hI _).trans
        (congrArg (algebraMap C F.obj) (f.hom.commutes a)) }

theorem isDeltaMap_map : IsDeltaMap p (E.map F f hf hI).hom.toRingHom :=
  (E.isEnvelope.map E.mem_sup F.isEnvelope f.hom.toRingHom hf hI).isDeltaMap

theorem map_ideal_eq :
    E.prism.ideal.map (E.map F f hf hI).hom.toRingHom = F.prism.ideal :=
  (E.isEnvelope.map E.mem_sup F.isEnvelope f.hom.toRingHom hf hI).map_ideal_eq

@[simp] theorem map_algebraMap (x : B) :
    (E.map F f hf hI).hom (algebraMap B E.obj x) = algebraMap C F.obj (f.hom x) :=
  E.isEnvelope.map_algebraMap E.mem_sup F.isEnvelope f.hom.toRingHom hf hI x

@[reassoc] theorem unit_map : E.unit ≫ E.map F f hf hI = f ≫ F.unit := by
  ext x
  exact E.map_algebraMap F f hf hI x

@[simp] theorem map_id (h : IsDeltaMap p (𝟙 B : B ⟶ B).hom.toRingHom)
    (hi : I.map (𝟙 B : B ⟶ B).hom.toRingHom ≤ I) :
    E.map E (𝟙 B) h hi = 𝟙 E.obj := by
  ext x
  have h₁ := congrArg (fun g : Hom E.prism E.prism ↦ g x) (E.isEnvelope.map_id E.mem_sup)
  rw [Hom.id_apply] at h₁
  exact h₁

theorem map_comp (g : C ⟶ D) (hg : IsDeltaMap p g.hom.toRingHom)
    (hJ : J.map g.hom.toRingHom ≤ K) (hfg : IsDeltaMap p (f ≫ g).hom.toRingHom)
    (hK : I.map (f ≫ g).hom.toRingHom ≤ K) :
    E.map G (f ≫ g) hfg hK = E.map F f hf hI ≫ F.map G g hg hJ := by
  ext x
  have h₁ := congrArg (fun a : Hom E.prism G.prism ↦ a x)
      (E.isEnvelope.map_comp E.isEnvelope E.mem_sup F.isEnvelope G.isEnvelope hf hI hg hJ).symm
  rw [Hom.comp_apply] at h₁
  exact h₁

end RelativeEnvelope

end TauCeti.Prism
