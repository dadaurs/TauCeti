/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.Reassembly
public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.TwistedLocalization

/-!
# Lifting natural equivalences through the correspondence construction

An equivalence between the twisted diagrams of two functors to correspondences
lifts to an equivalence of the original functors. The upper and lower interval
endpoints give ways of extending an invertible family to twisted arrows.
-/

@[expose] public section

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace SSet.corr

open spanAnima (run)
open relative

variable {X C : SSet.{u}} [Quasicategory C] {E : Set (C _⦋1⦌)}

omit [Quasicategory C] in
private lemma project_vertex {K : SSet.{u}} (k : K _⦋0⦌) (p : X ⊗ K ⟶ corr C E)
    (F : twistedArrow.obj X ⊗ K ⟶ C)
    (w : twist p = twistedArrow.obj X ◁ twistedArrowProjection.app K ≫ F) :
    toTwistedArrow (lift (𝟙 X) (const k) ≫ p) = lift (𝟙 _) (const k) ≫ F := by
  rw [twist_vertex, w, ← twistedArrow_const, lift_whiskerLeft_assoc,
    twistedArrowProjection.naturality]
  simp

private lemma admissible_project (hE : IsGeometricSetup C E)
    {p q : X ⟶ corr C E} (H : Homotopy (toTwistedArrow p) (toTwistedArrow q))
    (hv : ∀ (x : (twistedArrow.obj X) _⦋0⦌) (k : Δ[1] _⦋1⦌),
      (Edge.mk' (H.h.app _ ((const x).app _ k, k))).IsEquivalence) :
    IsAdmissible E (raw (twistedArrow.obj X ◁ twistedArrowProjection.app Δ[1] ≫ H.h)) := by
  rintro n ⟨x, k⟩
  obtain ⟨T, hT⟩ := Homotopy.exists_isCartesian_lift hv (run x)
    ((stdSimplex.contractionLast 1).precomp (run k ≫ twistedArrowProjection.app Δ[1]))
  rw [diagram_raw, lift_whiskerLeft_assoc]
  apply IsSimplex.of_isCartesian hE hT
  rw [comp_const, show Fin.last 1 = 1 from rfl, lift_const_one_eq_comp_ι₁,
    Category.assoc, H.h₁]
  exact isAdmissible_toTwistedArrow q n x

private lemma invertible_project (hE : IsGeometricSetup C E)
    {p q : X ⟶ corr C E} (H : Homotopy (toTwistedArrow p) (toTwistedArrow q))
    (hv : ∀ (x : (twistedArrow.obj X) _⦋0⦌) (k : Δ[1] _⦋1⦌),
      (Edge.mk' (H.h.app _ ((const x).app _ k, k))).IsEquivalence)
    (f : X ⊗ Δ[1] ⟶ corr C E)
    (w : twist f = twistedArrow.obj X ◁ twistedArrowProjection.app Δ[1] ≫ H.h)
    (x : X _⦋0⦌) (k : Δ[1] _⦋1⦌) :
    (Edge.mk' (f.app _ ((const x).app _ k, k))).IsEquivalence := by
  have hw (a : Δ[1] ⟶ shape.obj ⦋1⦌) :
      (Edge.mk' (yonedaEquiv (a ≫ (f.app _ ((const x).app _ k, k)).val))).IsEquivalence := by
    rw [← diagram_toTwistedArrow]
    change (Edge.mk' (yonedaEquiv (a ≫
      diagram (raw (twist f)) ((const x).app _ k, k)))).IsEquivalence
    rw [w, diagram_raw, run_const, comp_lift_assoc, comp_const]
    rw [lift_whiskerLeft_assoc]
    exact hv _ (yonedaEquiv (a ≫ run k ≫ twistedArrowProjection.app Δ[1]))
  exact isEquivalence_of_legs hE _ (hw left) (hw right)

private lemma iso_of_vert {Y : SSet.{u}} [Quasicategory Y] {p q : X ⟶ Y}
    (f : X ⊗ Δ[1] ⟶ Y) (h₀ : ι₀ ≫ f = p) (h₁ : ι₁ ≫ f = q)
    (hf : ∀ (x : X _⦋0⦌) (k : Δ[1] _⦋1⦌),
      (Edge.mk' (f.app _ ((const x).app _ k, k))).IsEquivalence) :
    Nonempty (HomotopyCategory.mk ((ihomObj₀Equiv _ _).symm p) ≅
      HomotopyCategory.mk ((ihomObj₀Equiv _ _).symm q)) := by
  refine HomotopyCategory.nonempty_iso_mk_iff.mpr
    ⟨(ihomEdgeEquiv _ _).symm (.mk' f h₀ h₁), ?_⟩
  rw [Edge.isEquivalence_iff_forall_isEquivalence_map_evalAt]
  intro x
  rw [← Edge.isEquivalence_mk'_edge_iff, ihomEdgeEquiv_symm_map_evalAt_edge,
    Homotopy.mk'_h, yonedaEquiv_comp, ← Category.id_comp (lift (const x) (𝟙 Δ[1])),
    yonedaEquiv_comp]
  exact hf x (yonedaEquiv (𝟙 Δ[1]))

theorem nonempty_iso_of_toTwistedArrow (hE : IsGeometricSetup C E)
    {p q : X ⟶ corr C E}
    (h : Nonempty (HomotopyCategory.mk ((ihomObj₀Equiv _ _).symm (toTwistedArrow p)) ≅
      HomotopyCategory.mk ((ihomObj₀Equiv _ _).symm (toTwistedArrow q)))) :
    Nonempty (HomotopyCategory.mk ((ihomObj₀Equiv _ _).symm p) ≅
      HomotopyCategory.mk ((ihomObj₀Equiv _ _).symm q)) := by
  have := quasicategory hE
  obtain ⟨e, he⟩ := HomotopyCategory.nonempty_iso_mk_iff.mp h
  let H := ihomEdgeEquiv (toTwistedArrow p) (toTwistedArrow q) e
  have hH : ((ihomEdgeEquiv _ _).symm H).IsEquivalence := by
    unfold H
    rwa [Equiv.symm_apply_apply]
  have hv (x : (twistedArrow.obj X) _⦋0⦌) (k : Δ[1] _⦋1⦌) :
      (Edge.mk' (H.h.app _ ((const x).app _ k, k))).IsEquivalence := by
    have ht : Subcomplex.range (lift (const x) (𝟙 Δ[1]) ≫ H.h) ≤ C.core := by
      rw [range_le_core_iff_isEquivalence_yonedaEquiv]
      have hx := (Edge.isEquivalence_iff_forall_isEquivalence_map_evalAt _).mp hH x
      rwa [← Edge.isEquivalence_mk'_edge_iff, ihomEdgeEquiv_symm_map_evalAt_edge] at hx
    exact (range_le_core_iff _).1 ht k
  let t := twistedArrow.obj X ◁ twistedArrowProjection.app Δ[1] ≫ H.h
  let f := ofTwistedArrow (raw t) (admissible_project hE H hv)
  have w : twist f = t := toTwistedArrow_ofTwistedArrow _ _
  have h₀ : ι₀ ≫ f = p := toTwistedArrow_injective
    ((project_vertex (stdSimplex.obj₀Equiv.symm 0) f H.h w).trans H.h₀)
  have h₁ : ι₁ ≫ f = q := toTwistedArrow_injective
    ((project_vertex (stdSimplex.obj₀Equiv.symm 1) f H.h w).trans H.h₁)
  exact iso_of_vert f h₀ h₁ (invertible_project hE H hv f w)

end SSet.corr
