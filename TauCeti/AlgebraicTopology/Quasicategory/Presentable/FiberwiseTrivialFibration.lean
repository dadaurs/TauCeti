/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.FiberwiseCompact
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Cancellation
import TauCeti.AlgebraicTopology.Quasicategory.CategoricalEquivalence.Presentable
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Families
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.SegalProduct
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Uniqueness
import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.EquivalentFunctors
import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.FiberwiseRealizations
import TauCeti.AlgebraicTopology.Quasicategory.Limit.ColimitCoconeEquivalence

/-!
# Accessible fibres and trivial fibrations

Let `p : X ⟶ S` be a coCartesian fibration and `π : Y ⟶ X` a trivial fibration. An edge of `Y` is
`(π ≫ p)`-coCartesian exactly when its image in `X` is `p`-coCartesian, and the fibres of `π ≫ p`
map to the fibres of `p` by trivial fibrations. So `π ≫ p` has `κ`-accessible fibres if `p` does,
and an object of `Y` is fibrewise compact exactly when its image in `X` is.

## Main results

* `SSet.Edge.isCoCartesian_comp_iff_of_rlp`
* `SSet.fiber.rlp_map_of_rlp`
* `SSet.HasAccessibleFibers.comp_of_rlp`
* `SSet.isFiberwiseCompact_comp_iff_of_rlp`

## References

* J. Lurie, *Higher Topos Theory*, Proposition 2.4.1.3.
-/

public section

open CategoryTheory Limits MorphismProperty Opposite Simplicial

universe w u

namespace SSet

variable {X Y S : SSet.{u}} {p : X ⟶ S} {π : Y ⟶ X}

/-- Let `π : Y ⟶ X` be a trivial fibration. An edge of `Y` is coCartesian over `S` exactly when its
image in `X` is. -/
theorem Edge.isCoCartesian_comp_iff_of_rlp (hπ : (monomorphisms SSet.{u}).rlp π)
    {y z : Y _⦋0⦌} (e : Edge y z) : e.IsCoCartesian (π ≫ p) ↔ (e.map π).IsCoCartesian p := by
  refine ⟨fun h ↦ ?_, fun h ↦ (e.isCoCartesian_of_rlp hπ).comp h⟩
  refine isCoCartesian_of_hornFilling_zero _ p fun n σ₀ τ hσ₀ hτ ↦ ?_
  let j : Δ[1] ⟶ (Λ[n + 2, 0] : SSet.{u}) :=
    yonedaEquiv.symm (horn.edge (n + 2) 0 0 1 (Fin.zero_le _) (by simp))
  have hj : j ≫ Λ[n + 2, 0].ι = yonedaEquiv.symm (stdSimplex.edge (n + 2) 0 1 (Fin.zero_le _)) := by
    rw [yonedaEquiv_symm_comp]
    rfl
  have : Mono j := by
    have : Mono (j ≫ Λ[n + 2, 0].ι) := by
      rw [hj]
      have : stdSimplex.edge.{u} (n + 2) 0 1 (Fin.zero_le _) ∈ Δ[n + 2].nonDegenerate 1 := by
        rw [stdSimplex.mem_nonDegenerate_iff_strictMono]
        intro a b hab
        fin_cases a <;> fin_cases b <;> simp_all [stdSimplex.edge]
      exact Nonsingular.mono ⟨_, this⟩
    exact mono_of_mono _ Λ[n + 2, 0].ι
  have := hπ j (.infer_property _)
  have sq : CommSq (yonedaEquiv.symm e.edge) j π σ₀ := ⟨by
    rw [yonedaEquiv_symm_comp, yonedaEquiv_symm_comp, hσ₀, map_edge]⟩
  obtain ⟨σ, hσ, hσ'⟩ := h.exists_lift_horn_zero sq.lift (by
    have := congrArg yonedaEquiv sq.fac_left
    rwa [yonedaEquiv_symm_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this) τ (by
    rw [← Category.assoc, sq.fac_right, hτ])
  exact ⟨σ ≫ π, by rw [← Category.assoc, hσ, sq.fac_right], by rw [Category.assoc, hσ']⟩

namespace fiber

/-- A trivial fibration over `S` induces trivial fibrations of fibres. -/
theorem rlp_map_of_rlp (hπ : (monomorphisms SSet.{u}).rlp π) (s : S _⦋0⦌) :
    (monomorphisms SSet.{u}).rlp (fiber.map (q' := p) π rfl s) := by
  intro A B i hi
  have := hπ i hi
  refine ⟨fun {t b} sq ↦ ?_⟩
  have sq' : CommSq (t ≫ (fiber (π ≫ p) s).ι) i π (b ≫ (fiber p s).ι) :=
    ⟨by rw [Category.assoc, ← fiber.map_ι (q' := p) π rfl s, ← Category.assoc, sq.w,
      Category.assoc]⟩
  have hl : Subcomplex.range sq'.lift ≤ fiber (π ≫ p) s := by
    rw [range_le_fiber_iff, ← Category.assoc, sq'.fac_right, Category.assoc, fiber.ι_comp,
      comp_const]
  refine ⟨⟨⟨Subcomplex.lift _ hl, ?_, ?_⟩⟩⟩
  · rw [← cancel_mono (fiber (π ≫ p) s).ι, Category.assoc, Subcomplex.lift_ι, sq'.fac_left]
  · rw [← cancel_mono (fiber p s).ι, Category.assoc, fiber.map_ι, ← Category.assoc,
      Subcomplex.lift_ι, sq'.fac_right]

/-- A trivial fibration over `S` induces categorical equivalences of fibres. -/
theorem isCategoricalEquivalence_map_of_rlp [InnerFibration p] [InnerFibration (π ≫ p)]
    (hπ : (monomorphisms SSet.{u}).rlp π) (s : S _⦋0⦌) :
    QCat.IsCategoricalEquivalence (X := ⟨fiber (π ≫ p) s, inferInstance⟩)
      (Y := ⟨fiber p s, inferInstance⟩) (ObjectProperty.homMk (fiber.map (q' := p) π rfl s)) :=
  .of_rlp_monomorphisms (fiber.rlp_map_of_rlp hπ s)

end fiber

variable (κ : Cardinal.{w})

/-- Let `π : Y ⟶ X` be a trivial fibration. An object of `Y` is compact in its fibre over `S`
exactly when its image in `X` is. -/
theorem isFiberwiseCompact_comp_iff_of_rlp [InnerFibration p] [InnerFibration (π ≫ p)]
    (hπ : (monomorphisms SSet.{u}).rlp π) (y : Y _⦋0⦌) :
    IsFiberwiseCompact κ (π ≫ p) y ↔ IsFiberwiseCompact κ p (π.app _ y) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨s, z, rfl, hz⟩
    exact ⟨s, (fiber.map (q' := p) π rfl s).app _ z, fiber.coe_map_app _ _ _ _,
      ((fiber.isCategoricalEquivalence_map_of_rlp hπ s).isCardinalCompact_iff z κ).2 hz⟩
  · rintro ⟨s, z, hzy, hz⟩
    have hy : y ∈ (fiber (π ≫ p) s).obj _ := mem_fiber_of_app_eq_map _ _ _ (𝟙 _) (by
      have := fiber.app_coe_obj₀ p z
      rw [hzy] at this
      simpa using this)
    have h : (fiber.map (q' := p) π rfl s).app _ ⟨y, hy⟩ = z := 
      Subtype.ext ((fiber.coe_map_app _ _ _ _).trans hzy.symm)
    exact ⟨s, ⟨y, hy⟩, rfl, ((fiber.isCategoricalEquivalence_map_of_rlp hπ s).isCardinalCompact_iff
      _ κ).1 (h ▸ hz)⟩

variable {κ}

/-- If `p` has `κ`-accessible fibres, then so does its composite with a trivial fibration. -/
theorem HasAccessibleFibers.comp_of_rlp [CoCartesianFibration p] [CoCartesianFibration (π ≫ p)]
    (hp : HasAccessibleFibers κ p) (hπ : (monomorphisms SSet.{u}).rlp π) :
    HasAccessibleFibers κ (π ≫ p) := by
  have hF s := fiber.isCategoricalEquivalence_map_of_rlp (p := p) hπ s
  have hT {s t : S _⦋0⦌} {e : Edge s t} (T : CoCartesianTransport (π ≫ p) e)
      (U : CoCartesianTransport p e) :
      EquivalentFunctors (T.functor ≫ fiber.map (q' := p) π rfl t)
        (fiber.map (q' := p) π rfl s ≫ U.functor) :=
    EquivalentFunctors.iff_exists_edge.2 (T.exists_isEquivalence_fiberMap U π rfl
      fun _ _ g hg _ ↦ (g.isCoCartesian_comp_iff_of_rlp hπ).1 hg)
  refine ⟨fun s ↦ ?_, fun s ↦ ?_, fun {s t e} T {K} _ _ _ _ {φ} hφ ↦ ?_, fun {s t e} T z hz ↦ ?_⟩
  · have := hp.isCardinalAccessible s
    exact ((hF s).isCardinalAccessible_iff κ).2 this
  · have := hp.hasCardinalSmallColimits s
    exact (hF s).hasCardinalSmallColimits
  · obtain ⟨U⟩ := CoCartesianFibration.exists_transport p e
    refine ((hF t).isColimitCocone_comp_iff _).1 ?_
    have h := hp.isColimitCocone_comp U (((hF s).isColimitCocone_comp_iff _).2 hφ)
    rw [Category.assoc] at h ⊢
    obtain ⟨a, ha⟩ := EquivalentFunctors.iff_exists_edge.1 ((hT T U).comp_left φ)
    exact (isColimitCocone_iff_of_isEquivalence ha).2 h
  · obtain ⟨U⟩ := CoCartesianFibration.exists_transport p e
    refine ((hF t).isCardinalCompact_iff _ κ).1 ?_
    have h := hp.isCardinalCompact_app U _ (((hF s).isCardinalCompact_iff z κ).2 hz)
    obtain ⟨a, ha⟩ := EquivalentFunctors.iff_exists_edge.1 (hT T U)
    have hb := (ha.map (evalAt z _)).isCardinalCompact_iff (κ := κ)
    simp only [evalAt_app_ihomObj₀Equiv_symm] at hb
    exact hb.2 h

end SSet
