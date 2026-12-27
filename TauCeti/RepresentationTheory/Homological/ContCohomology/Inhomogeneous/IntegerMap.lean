/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Inhomogeneous.Integer
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Inhomogeneous.Map

/-!
# Functoriality of integer-indexed continuous cochains

Restriction in the group variable and compatible coefficient maps induce
the usual map on continuous cohomology. Surjective coefficient maps with
discrete target lift cochains in every integer degree.
-/

public noncomputable section

namespace TopRep

open CategoryTheory Limits HomologicalComplex ComplexShape

universe u v w

variable {k : Type u} {G H : Type v} [Ring k] [TopologicalSpace k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  {X : TopRep.{max v w} k G} {Y : TopRep.{max v w} k H}
  (φ : H →ₜ* G) (f : res φ X ⟶ Y)
  (hX : Continuous fun p : G × X.V ↦ X.ρ p.1 p.2)
  (hY : Continuous fun p : H × Y.V ↦ Y.ρ p.1 p.2)

/-- Restriction and coefficient change on integer-indexed continuous cochains. -/
abbrev continuousCochainsIntMap :
    continuousCochainsInt X hX ⟶ continuousCochainsInt Y hY :=
  extendMap (continuousInhomogeneousCochainsMap X Y φ f hX hY) embeddingUpNat

theorem continuousCochainsIntMap_f (n : ℕ) :
    (continuousCochainsIntMap φ f hX hY).f n =
      (continuousCochainsIntXIso X hX n).hom ≫
        (continuousInhomogeneousCochainsMap X Y φ f hX hY).f n ≫
        (continuousCochainsIntXIso Y hY n).inv :=
  extendMap_f (continuousInhomogeneousCochainsMap X Y φ f hX hY)
    embeddingUpNat (i := n) rfl

@[reassoc]
theorem continuousCochainsIntHomologyIso_hom_naturality [LocallyCompactSpace G]
    [LocallyCompactSpace H] (n : ℕ) :
    homologyMap (continuousCochainsIntMap φ f hX hY) (n : ℤ) ≫
        (continuousCochainsIntHomologyIso Y hY n).hom =
      (continuousCochainsIntHomologyIso X hX n).hom ≫
        (forget₂ (TopModuleCat k) (ModuleCat k)).map (ContinuousCohomology.resMap φ f n) := by
  simp only [continuousCochainsIntMap, continuousCochainsIntHomologyIso, Iso.trans_hom,
    Category.assoc, extendHomologyIso_hom_naturality_assoc,
    continuousInhomogeneousCochainsHomologyIso_hom_naturality]

theorem continuousCochainsIntMap_f_surjective_of_discrete {Y : TopRep.{max v w} k G}
    [DiscreteTopology Y.V] (g : X ⟶ Y) (hg : Function.Surjective g.hom)
    (hY : Continuous fun p : G × Y.V ↦ Y.ρ p.1 p.2) (i : ℤ) :
    Function.Surjective
      ((continuousCochainsIntMap (ContinuousMonoidHom.id G) g hX hY).f i).hom := by
  by_cases hi : 0 ≤ i
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hi
    rw [continuousCochainsIntMap_f (ContinuousMonoidHom.id G) g hX hY,
      ModuleCat.hom_comp, ModuleCat.hom_comp]
    exact (ConcreteCategory.bijective_of_isIso (continuousCochainsIntXIso Y hY n).inv).2.comp
      ((continuousInhomogeneousCochainsMap_f_surjective_of_discrete g hg hX hY n).comp
        (ConcreteCategory.bijective_of_isIso (continuousCochainsIntXIso X hX n).hom).2)
  · have hz := isZero_continuousCochainsInt_X Y hY (lt_of_not_ge hi)
    rw [← ModuleCat.epi_iff_surjective]
    exact hz.epi _

end TopRep
