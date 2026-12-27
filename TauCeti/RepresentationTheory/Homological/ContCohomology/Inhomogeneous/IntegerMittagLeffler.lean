/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Inhomogeneous.IntegerDerivedLimit
public import TauCeti.Algebra.Category.ModuleCat.Tower.MittagLeffler.Basic

/-!
# Mittag-Leffler towers of continuous cochains

For discrete coefficients every set-theoretic lift of a coefficient map
is continuous. Thus stabilization of the coefficient images passes to
the cochains, including when the group is infinite and the cochain modules
are infinite even for finite coefficients.
-/

public noncomputable section

namespace TopRep

open CategoryTheory Limits Opposite TauCeti

universe u v w z t

variable {R : Type u} [Ring R] [TopologicalSpace R] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G]
  {X Y Z : TopRep.{max v w} R G}
  (hX : Continuous fun p : G × X.V ↦ X.ρ p.1 p.2)
  (hY : Continuous fun p : G × Y.V ↦ Y.ρ p.1 p.2)
  (hZ : Continuous fun p : G × Z.V ↦ Z.ρ p.1 p.2)

local notation "e" => ContinuousMonoidHom.id G

theorem continuousCochainsIntMap_range_mono [DiscreteTopology X.V]
    (f : X ⟶ Z) (g : Y ⟶ Z) (h : Set.range f.hom ⊆ Set.range g.hom) (i : ℤ) :
    Set.range ((continuousCochainsIntMap e f hX hZ).f i).hom ⊆
      Set.range ((continuousCochainsIntMap e g hY hZ).f i).hom := by
  rintro _ ⟨x, rfl⟩
  by_cases hi : 0 ≤ i
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hi
    choose s hs using fun a : X.V ↦ show ∃ b, g.hom b = f.hom a from h ⟨a, rfl⟩
    have hc : Continuous s := continuous_of_discreteTopology
    let a : C(Fin n → G, X.V) := (continuousCochainsIntXIso X hX n).hom x
    let b : C(Fin n → G, Y.V) := ⟨s ∘ a, hc.comp a.continuous⟩
    refine ⟨(continuousCochainsIntXIso Y hY n).inv b, ?_⟩
    rw [continuousCochainsIntMap_f e f hX hZ, continuousCochainsIntMap_f e g hY hZ]
    erw [ModuleCat.comp_apply, ModuleCat.comp_apply, Iso.inv_hom_id_apply,
      ModuleCat.comp_apply, ModuleCat.comp_apply]
    apply congrArg ((continuousCochainsIntXIso Z hZ n).inv.hom)
    exact ContinuousMap.ext fun t ↦
      (continuousInhomogeneousCochainsMap_f_apply e g hY hZ n b t).trans
        ((hs (a t)).trans (continuousInhomogeneousCochainsMap_f_apply e f hX hZ n a t).symm)
  · have hz := isZero_continuousCochainsInt_X Z hZ (lt_of_not_ge hi)
    exact (ModuleCat.epi_iff_surjective _).mp (hz.epi _) _

variable {F : ℕᵒᵖ ⥤ TopRep.{max v w} R G}
  (hF : ∀ j, Continuous fun p : G × (F.obj j).V ↦ (F.obj j).ρ p.1 p.2)
  [∀ j, DiscreteTopology (F.obj j).V]
  (hm : (F ⋙ forget (TopRep R G)).IsMittagLeffler)

local notation "T" => continuousCochainsIntTower F hF

include hm in
theorem continuousCochainsIntTower_isMittagLeffler (i : ℤ) :
    ((T).term i).IsMittagLeffler := by
  intro j
  obtain ⟨k, f, hf⟩ := hm j
  exact ⟨k, f, fun l g ↦ continuousCochainsIntMap_range_mono (hF k) (hF l) (hF j)
    (F.map f) (F.map g) (hf g) i⟩

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem isMittagLeffler_forget_of_finite (F : ℕᵒᵖ ⥤ TopRep.{max v w} R G)
    [∀ j, Finite (F.obj j).V] : (F ⋙ forget (TopRep R G)).IsMittagLeffler :=
  Functor.isMittagLeffler_of_exists_finite_range _ fun j ↦
    ⟨j, 𝟙 j, Set.finite_range (fun x : (F.obj j).V ↦ (F.map (𝟙 j)).hom x)⟩

include hm in
theorem continuousCochainsIntTower_limOne_of_isMittagLeffler (i : ℤ) :
    Subsingleton ((T).term i).limOne :=
  ModuleTower.subsingleton_limOne_of_isMittagLeffler _
    (continuousCochainsIntTower_isMittagLeffler hF hm i)

variable {c : Cone F} (hc : IsLimit c)

local notation "hcρ" => continuous_ρ_of_isLimit (F := F) hc hF

include hm in
theorem quasiIso_continuousCochainsIntToHomotopyLimit_of_isMittagLeffler :
    QuasiIso (continuousCochainsIntToHomotopyLimit hF hc) :=
  (quasiIso_iff_comp_left (continuousCochainsIntTowerIso hF hc).hom
    (ModuleTower.homotopyLimitLift (T).complexOfTowers)).mpr
      ((T).quasiIso_homotopyLimitLift (continuousCochainsIntTower_limOne_of_isMittagLeffler hF hm))

variable [HasDerivedCategory.{z} (ModuleTower.{max v w} R)]
  [HasDerivedCategory.{t} (ModuleCat.{max v w} R)]

local notation "Q" => DerivedCategory.Q

/-- Compute the derived limit of a Mittag-Leffler tower of discrete coefficients
by taking continuous cochains of the limit representation. -/
def continuousCochainsIntDerivedLimitIsoOfML :
    (Q).obj (continuousCochainsInt c.pt hcρ) ≅
      (ModuleTower.derivedLimit R).obj ((Q).obj (T).complexOfTowers) :=
  (Q).mapIso (continuousCochainsIntTowerIso hF hc) ≪≫
    (T).limComplexIsoDerivedLimit (continuousCochainsIntTower_limOne_of_isMittagLeffler hF hm)

@[reassoc]
theorem continuousCochainsIntDerivedLimitIsoOfML_hom_π (n : ℕ) :
    (continuousCochainsIntDerivedLimitIsoOfML hF hm hc).hom ≫
        ModuleTower.derivedLimitπ (T).complexOfTowers n ≫
        (Q).map ((T).complexOfTowersEvalIso n).hom =
      (Q).map (continuousCochainsIntMap e (c.π.app (op n)) hcρ (hF (op n))) := by
  rw [continuousCochainsIntDerivedLimitIsoOfML, Iso.trans_hom, Functor.mapIso_hom, Category.assoc,
    ComplexTower.limComplexIsoDerivedLimit_hom_π, ← Functor.map_comp,
    continuousCochainsIntTowerIso_hom_π]
  rfl

end TopRep
