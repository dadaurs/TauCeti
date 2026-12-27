/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Limit.PastingExistence
public import TauCeti.AlgebraicTopology.Quasicategory.GeometricSetup.Pointwise

/-!
# Geometric setups from the existence of base changes

A class of edges of a quasicategory which contains the equivalences, is closed under composition and
has right cancellation is a geometric setup as soon as its elements admit base changes in the class
(`SSet.IsGeometricSetup.of_admitsBaseChange`): since pullback squares over a cospan are unique up to
equivalence (`SSet.IsPullbackSquare.exists_isEquivalence`), it suffices to know one pullback square
whose projection lies in the class.
-/

public section

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory

namespace SSet

/-- The comparison edge between two pullback squares over the same cospan is an equivalence. -/
lemma IsPullbackSquare.exists_isEquivalence {X : SSet.{u}} [Quasicategory X]
    {σ τ : Δ[1] ⊗ Δ[1] ⟶ X} (hσ : IsPullbackSquare σ) (hτ : IsPullbackSquare τ)
    (h₁ : (square.edgeFst τ 1).edge = (square.edgeFst σ 1).edge)
    (h₂ : (square.edgeSnd τ 1).edge = (square.edgeSnd σ 1).edge)
    {v w a b : X _⦋0⦌} {u : X.Edge v a} {u' : X.Edge v b} {p : X.Edge w a} {p' : X.Edge w b}
    (hu : (square.edgeFst τ 0).edge = u.edge) (hu' : (square.edgeSnd τ 0).edge = u'.edge)
    (hp : (square.edgeFst σ 0).edge = p.edge) (hp' : (square.edgeSnd σ 0).edge = p'.edge) :
    ∃ e : X.Edge v w, e.IsEquivalence ∧
      Nonempty (Edge.CompStruct e p u) ∧ Nonempty (Edge.CompStruct e p' u') := by
  have hq := (square.cospan_def τ).symm.trans (square.cospan_eq_of_edge_eq h₁ h₂)
  let d : (slice (square.cospan σ)) _⦋0⦌ := slice.objEquiv.symm ⟨square.coneIso.hom ≫ τ, hq⟩
  have hd : slice.IsLimit _ d :=
    (isPullbackSquare_iff_isLimit (square.cospan_eq_of_edge_eq h₁ h₂)).1 hτ
  obtain ⟨η⟩ := slice.IsLimit.nonempty_edge ((isPullbackSquare_iff σ).1 hσ) d
  obtain ⟨e, he', he⟩ := square.exists_compStruct_of_edge η (square.objEquiv_cone σ)
    (congrArg Subtype.val (Equiv.apply_symm_apply _ _)) hu hu' hp hp'
  exact ⟨e, (Edge.isEquivalence_iff_of_edge_eq he').2
    ((hd.isEquivalence ((isPullbackSquare_iff σ).1 hσ) η).map _), he⟩

/-- A class of edges with right cancellation whose elements admit base changes in the class is a
geometric setup. -/
theorem IsGeometricSetup.of_admitsBaseChange {C : SSet.{u}} [Quasicategory C] {E : Set (C _⦋1⦌)}
    (he : ∀ {x y} (f : C.Edge x y), f.IsEquivalence → f.edge ∈ E)
    (hm : ∀ {x y z} {f : C.Edge x y} {g : C.Edge y z} {h : C.Edge x z},
      Edge.CompStruct f g h → f.edge ∈ E → g.edge ∈ E → h.edge ∈ E)
    (hr : ∀ {x y z} {f : C.Edge x y} {g : C.Edge y z} {h : C.Edge x z},
      Edge.CompStruct f g h → g.edge ∈ E → h.edge ∈ E → f.edge ∈ E)
    (hb : ∀ f ∈ E, AdmitsBaseChange E f) : IsGeometricSetup C E := by
  refine .of_rightCancellation he hm (fun q hq ↦ ?_) (fun {s} hs h ↦ ?_) hr
  · obtain ⟨s, h₁, h₂, -, hs⟩ := hb _ hq (yonedaEquiv (horn₂₂.ι₀₂ ≫ q)) (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc,
        ← Category.assoc, horn₂₂.isPushout.w])
    refine ⟨s, horn₂₂.isPushout.hom_ext ?_ ?_, hs⟩
    · rw [square.ι_one_comp_cospan]
      rw [square.edgeSnd_edge] at h₁
      exact yonedaEquiv.injective h₁
    · rw [square.ι_zero_comp_cospan]
      rw [square.edgeFst_edge] at h₂
      exact yonedaEquiv.injective h₂
  · obtain ⟨s', h₁, h₂, h₃, hs'⟩ := hb _ h (square.edgeSnd s 1).edge (by
      rw [(square.edgeSnd s 1).tgt_eq, (square.edgeFst s 1).tgt_eq])
    have hv : square.vertex s' 1 0 = square.vertex s 1 0 := by
      rw [← (square.edgeSnd s' 1).src_eq, h₁, (square.edgeSnd s 1).src_eq]
    have hv' : square.vertex s' 0 1 = square.vertex s 0 1 := by
      rw [← (square.edgeFst s' 1).src_eq, h₂, (square.edgeFst s 1).src_eq]
    obtain ⟨e, hee, ⟨t⟩, -⟩ := hs'.exists_isEquivalence hs h₂.symm h₁.symm
      (u := square.edgeFst s 0) (u' := square.edgeSnd s 0)
      (p := (square.edgeFst s' 0).ofEq rfl hv) (p' := (square.edgeSnd s' 0).ofEq rfl hv')
      rfl rfl (Edge.ofEq_edge _ _ _).symm (Edge.ofEq_edge _ _ _).symm
    exact hm t (he _ hee) (Set.mem_of_eq_of_mem (Edge.ofEq_edge _ _ _) h₃)

end SSet
