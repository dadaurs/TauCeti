/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Limit.DiagramTransport
public import TauCeti.AlgebraicTopology.Quasicategory.RightFibration.Fiberwise
import TauCeti.AlgebraicTopology.SimplicialSet.TrivialFibration

/-!
# Factoring cocones through an edge

Suppose postcomposition with an edge induces equivalences on the mapping
spaces out of all terms of a diagram. A cocone to the target then factors
through the edge. More generally one can extend a whole family of cocones
when restriction acts invertibly on the corresponding spaces of cones.
-/

public section

open CategoryTheory Limits Simplicial MorphismProperty

universe u

namespace SSet

variable {A B C K : SSet.{u}}

/-- A diagram lifts through a right fibration if the restriction to each
fibre it visits in the base of a further right fibration is a weak equivalence. -/
theorem RightFibration.exists_lift_of_isWeakHomotopyEquivalence_fiber_map
    (f : A ⟶ B) [RightFibration f] (p : B ⟶ C) [RightFibration p] {q : A ⟶ C}
    (hq : f ≫ p = q) (d : K ⟶ B)
    (h : ∀ k : K _⦋0⦌, IsWeakHomotopyEquivalence (fiber.map f hq ((d ≫ p).app _ k))) :
    ∃ g : K ⟶ A, g ≫ f = d := by
  have htriv : (monomorphisms SSet.{u}).rlp (pullback.snd f d) := by
    have : RightFibration (pullback.snd f d) := .of_isPullback (IsPullback.of_hasPullback f d)
    rw [rlp_monomorphisms_iff_isWeaklyContractible_fiber]
    intro k
    let x := (d ≫ p).app _ k
    let b : (fiber p x : SSet.{u}) _⦋0⦌ :=
      ⟨d.app _ k, by simp [x, SimplexCategory.const_eq_id]⟩
    have : RightFibration (fiber.map f hq x) := .of_isPullback (fiber.isPullback_map f hq x)
    have := fibration_of_kanComplex (fiber.map f hq x)
    have hr := (rlp_monomorphisms_iff_isWeakHomotopyEquivalence _).2 (h k)
    have hb := (rlp_monomorphisms_iff_isWeaklyContractible_fiber _).1 hr b
    let i := fiber.isoOfIsPullback (IsPullback.of_hasPullback f d) k
    let j := fiber.isoOfIsPullback (fiber.isPullback_map f hq x) b
    exact (isWeaklyContractible_iff_of_isWeakHomotopyEquivalence i.hom).2
      ((isWeaklyContractible_iff_of_isWeakHomotopyEquivalence j.hom).1 hb)
  have := isSplitEpi_of_rlp_monomorphisms htriv
  exact ⟨section_ (pullback.snd f d) ≫ pullback.fst f d, by
    rw [Category.assoc, pullback.condition, ← Category.assoc, IsSplitEpi.id, Category.id_comp]⟩

variable [Quasicategory C] {p : K ⟶ C}

/-- Extend a family of cocones with prescribed vertices whenever the
corresponding restriction on cones is invertible at every term of the diagram. -/
theorem coslice.exists_extension_of_isIso_restrictionClass (i : A ⟶ B) [Mono i]
    (j : B ⟶ C) (a : A ⟶ coslice p) (ha : i ≫ j = a ≫ π p)
    (h : ∀ k : K _⦋0⦌, IsIso (slice.restrictionClass i ha (p.app _ k))) :
    ∃ b : B ⟶ coslice p, i ≫ b = a ∧ b ≫ π p = j := by
  let d : K ⟶ slice (a ≫ π p) :=
    slice.homEquiv.symm ⟨(homEquiv a).val, (comp_π a).symm⟩
  have hd : d ≫ slice.π _ = p := by
    rw [slice.comp_π, show d = _ from rfl, Equiv.apply_symm_apply]
    exact (homEquiv a).property
  let f := slice.map i (𝟙 C) (show i ≫ j ≫ 𝟙 C = a ≫ π p by rw [Category.comp_id, ha])
  have : RightFibration f := (rightFibration_iff f).2
    ((slice.map_mem_iff rightFibrations _ _).2 (mem_rightFibrations _))
  have hf : f ≫ slice.π _ = slice.π j := by rw [show f = _ from rfl, slice.map_π, Category.comp_id]
  obtain ⟨g, hg⟩ := RightFibration.exists_lift_of_isWeakHomotopyEquivalence_fiber_map
    f _ hf d (fun k ↦ by
      rw [hd]
      have h' := h k
      rw [slice.restrictionClass_def, SpacesΔ.isIso_homotopyClass_iff] at h'
      exact h')
  have hgπ : g ≫ slice.π j = p := by rw [← hf, ← Category.assoc, hg, hd]
  let b : B ⟶ coslice p :=
    homEquiv.symm ⟨(slice.homEquiv g).val, (slice.comp_π g).symm.trans hgπ⟩
  refine ⟨b, ?_, ?_⟩
  · apply homEquiv.injective
    apply Subtype.ext
    rw [homEquiv_comp_coe, show b = _ from rfl, Equiv.apply_symm_apply]
    have H := congrArg (fun r ↦ (slice.homEquiv r).val) hg
    simpa only [f, d, slice.homEquiv_comp_map_coe, Category.comp_id, Equiv.apply_symm_apply]
      using H
  · rw [comp_π, show b = _ from rfl, Equiv.apply_symm_apply]
    exact (slice.homEquiv g).property

namespace coslice

variable {c : (coslice p) _⦋0⦌} {y : C _⦋0⦌}

/-- If postcomposition with an edge to the apex is invertible on spaces
of maps out of each term, the cocone factors through that edge. -/
theorem exists_edge_of_isIso_restrictionClass
    (e : Edge y ((π p).app _ c))
    (h : ∀ k : K _⦋0⦌, IsIso (slice.restrictionClass (p := yonedaEquiv.symm e.edge)
      (stdSimplex.δ (0 : Fin 2)) rfl (p.app _ k))) :
    ∃ (d : (coslice p) _⦋0⦌) (f : Edge d c), (π p).app _ f.edge = e.edge := by
  have ha : stdSimplex.δ 0 ≫ yonedaEquiv.symm e.edge = yonedaEquiv.symm c ≫ π p := by
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, e.tgt_eq, yonedaEquiv_symm_comp]
  have h' : ∀ k : K _⦋0⦌, IsIso (slice.restrictionClass _ ha (p.app _ k)) := by
    generalize hq : yonedaEquiv.symm c ≫ π p = q at ha ⊢
    clear hq
    subst q
    exact h
  obtain ⟨b, hb, hbπ⟩ := exists_extension_of_isIso_restrictionClass _ _ _ ha h'
  have hb₀ : (coslice p).δ 0 (yonedaEquiv b) = c := by
    apply yonedaEquiv.symm.injective
    rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply, hb]
  refine ⟨_, ⟨yonedaEquiv b, rfl, hb₀⟩, ?_⟩
  change (π p).app _ (yonedaEquiv b) = _
  rw [← yonedaEquiv_comp, hbπ, Equiv.apply_symm_apply]

open HomotopyCategory

/-- A map into a colimit has a section in the homotopy category if it
induces equivalences of mapping spaces out of every term. -/
theorem IsColimit.isSplitEpi_of_isIso_restrictionClass (hc : IsColimit p c)
    (e : Edge y ((π p).app _ c))
    (h : ∀ k : K _⦋0⦌, IsIso (slice.restrictionClass (p := yonedaEquiv.symm e.edge)
      (stdSimplex.δ (0 : Fin 2)) rfl (p.app _ k))) :
    IsSplitEpi (homMk e) := by
  obtain ⟨d, f, hf⟩ := exists_edge_of_isIso_restrictionClass e h
  obtain ⟨g⟩ := hc.nonempty_edge d
  obtain ⟨r, ⟨s⟩⟩ := Edge.exists_compStruct g f
  have : IsIso (homMk (g.map (π p)) ≫ homMk (f.map (π p))) := by
    rw [homMk_comp_homMk (s.map (π p))]
    exact ((hc.isEquivalence hc r).map (π p)).isIso_homotopyCategoryHomMk
  have hy : (π p).app _ d = y := by
    rw [← f.src_eq, δ_naturality_apply, hf, e.src_eq]
  subst y
  obtain rfl : f.map (π p) = e := Edge.ext hf
  exact ⟨⟨⟨inv (homMk (g.map (π p)) ≫ homMk (f.map (π p))) ≫ homMk (g.map (π p)),
    by rw [Category.assoc, IsIso.inv_hom_id]⟩⟩⟩

end coslice

end SSet
