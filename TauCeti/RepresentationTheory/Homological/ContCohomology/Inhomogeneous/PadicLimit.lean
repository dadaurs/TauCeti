/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.GroupCohomologyIso.LimitEmbedding
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Inhomogeneous.PadicReductions

/-!
# Lattice comparison for limits of discrete p-primary coefficients

In degrees zero through two the restriction chain map computes the cohomology
of a limit of discrete continuous representations of a finite p-adic lattice.
One may take an inverse sequence killed stagewise by the corresponding
powers of p. No condition on the transition maps is imposed.
-/

public noncomputable section

namespace TopRep

open CategoryTheory Limits TauCeti.ContCohomology

universe u t s

variable {k G D : Type u} [CommRing k] [TopologicalSpace k] [Group G] [Group D]

/-- The ordinary representation obtained by restricting and forgetting topology. -/
abbrev ordinaryRep (X : TopRep.{u} k G) (φ : D →* G) : Rep k D :=
  Rep.of (X.ρ.toRepresentation.comp φ)

variable {p : ℕ} [Fact p.Prime] {ι : Type u} [Finite ι]
  {J : Type t} [Category.{s} J] [UnivLE.{t, u}]
  {F : J ⥤ TopRep.{u} k (Multiplicative (ι → ℤ_[p]))} {c : Cone F} (hc : IsLimit c)
  [∀ j, DiscreteTopology (F.obj j).V]
  (hF : ∀ j, Continuous fun x : Multiplicative (ι → ℤ_[p]) × (F.obj j).V ↦
    (F.obj j).ρ x.1 x.2)
  (hp : ∀ j (x : (F.obj j).V), ∃ m : ℕ, p ^ m • x = 0)

local notation "φ" => padicLatticeCast p ι
local notation "A" => ordinaryRep c.pt φ
local notation "hX" => continuous_ρ_of_isLimit hc hF
local notation "r" => toOrdinaryCochains c.pt A φ (LinearMap.id) (fun _ _ ↦ rfl) hX

include hp in
theorem quasiIsoAt_padicLimit (n : ℕ) (hn : n ≤ 2) : QuasiIsoAt r n :=
  quasiIsoAt_toOrdinaryCochains_of_reductions c.pt (coneProjections c)
    (isClosedEmbedding_coneProjections hc) hp A (LinearEquiv.refl k _) (fun _ _ ↦ rfl) hX n hn

/-- Low-degree comparison between the continuous cohomology of the limit
and the ordinary cohomology of the integer lattice on the same module. -/
def padicLimitIso (n : ℕ) (hn : n ≤ 2) :
    (forget₂ (TopModuleCat k) (ModuleCat k)).obj (continuousCohomology n c.pt) ≅
      groupCohomology A n :=
  letI : IsIso (toOrdinaryCohomology c.pt A φ LinearMap.id (fun _ _ ↦ rfl) hX n) :=
    (isIso_toOrdinaryCohomology_iff c.pt A φ LinearMap.id (fun _ _ ↦ rfl) hX n).mpr
      (quasiIsoAt_padicLimit hc hF hp n hn)
  asIso (toOrdinaryCohomology c.pt A φ (LinearMap.id) (fun _ _ ↦ rfl) hX n)

theorem padicLimitIso_hom (n : ℕ) (hn : n ≤ 2) :
    (padicLimitIso hc hF hp n hn).hom =
      toOrdinaryCohomology c.pt A φ (LinearMap.id) (fun _ _ ↦ rfl) hX n := (rfl)

@[reassoc]
theorem padicLimitIso_π (n : ℕ) (hn : n ≤ 2) :
    (continuousInhomogeneousCochains c.pt hX).homologyπ n ≫
      (continuousInhomogeneousCochainsHomologyIso c.pt hX n).hom ≫
      (padicLimitIso hc hF hp n hn).hom =
      HomologicalComplex.cyclesMap r n ≫ groupCohomology.π A n :=
  toOrdinaryCohomology_π c.pt A φ LinearMap.id (fun _ _ ↦ rfl) hX n

end TopRep
