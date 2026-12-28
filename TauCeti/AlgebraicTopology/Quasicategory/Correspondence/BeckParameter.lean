/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.BeckFamily
public import TauCeti.AlgebraicTopology.Quasicategory.GeometricSetup.CartesianTransport

/-!
# Varying a Beck–Chevalley grid over an anima

If a parameter acts by pointwise equivalences, it can be absorbed
into the covariant direction of the grid. Indeed over a parameter edge
one may contract that edge onto its target. The resulting equivalence
of diagrams transports admissibility and the Cartesian condition.
Consequently families over arbitrary Kan parameters transfer to actual
families of diagrams in the category of correspondences.
-/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace SSet.corr.IsGrid

variable {A X Y C : SSet.{u}} [Quasicategory C] {E : Set (C _⦋1⦌)}
  {s : A ⊗ (X ⊗ Y) ⟶ C}

private lemma moving_parameter {B : SSet.{u}}
    (he : ∀ (z : (X ⊗ Y : SSet) _⦋0⦌) (e : A _⦋1⦌),
      (Edge.mk' (s.app _ (e, (const z).app _ e))).IsEquivalence)
    (f : B ⟶ X ⊗ Y) (k : B ⟶ Δ[1]) (a : Δ[1] ⟶ A) :
    ∃ T : Homotopy (lift (k ≫ a) f ≫ s)
      (lift (const (a.app _ (stdSimplex.obj₀Equiv.symm 1))) f ≫ s), T.IsCartesian := by
  let t := (β_ (X ⊗ Y) A).hom ≫ s
  have ht : ∀ (z : (X ⊗ Y : SSet) _⦋0⦌) (e : A _⦋1⦌),
      (Edge.mk' (t.app _ ((const z).app _ e, e))).IsEquivalence := he
  have H := ((stdSimplex.contractionLast 1).precomp k).postcomp a
  rw [Category.comp_id, comp_const, const_comp] at H
  have w := Homotopy.exists_isCartesian_lift ht f H
  unfold t at w
  simp only at w
  exact w

/-- A parameter acting by equivalences can be treated covariantly. -/
theorem of_invertible_family (hE : IsGeometricSetup C E)
    (h : ∀ a : A _⦋0⦌, IsGrid E (lift (const a) (𝟙 _) ≫ s))
    (he : ∀ (z : (X ⊗ Y : SSet) _⦋0⦌) (e : A _⦋1⦌),
      (Edge.mk' (s.app _ (e, (const z).app _ e))).IsEquivalence) :
    IsGrid E ((α_ A X Y).hom ≫ s) where
  mem x y := by
    have hx : x = lift (x ≫ fst _ _) (x ≫ snd _ _) := by simp
    obtain ⟨T, hT⟩ := moving_parameter he (lift (x ≫ snd _ _) (const y)) (𝟙 _)
      (x ≫ fst _ _)
    have hw := (h ((x ≫ fst _ _).app _ (stdSimplex.obj₀Equiv.symm 1))).mem (x ≫ snd _ _) y
    rw [comp_lift_assoc, comp_const, Category.comp_id] at hw
    have ht := hT.mem hE (𝟙 _) (by rw [Category.id_comp]; exact hw)
    rw [Category.id_comp, Category.id_comp] at ht
    rw [hx, lift_lift_associator_hom_assoc]
    exact ht
  cartesian x y := by
    let f := lift (fst Δ[1] Δ[1] ≫ x ≫ snd _ _) (snd _ _ ≫ y)
    obtain ⟨T, hT⟩ := moving_parameter he f (fst _ _) (x ≫ fst _ _)
    have hw := (h ((x ≫ fst _ _).app _ (stdSimplex.obj₀Equiv.symm 1))).cartesian (x ≫ snd _ _) y
    rw [comp_lift_assoc, comp_const, Category.comp_id] at hw
    have ht := hT.isPullbackSquare (s := 𝟙 _) (by rw [Category.id_comp]; exact hw)
    rw [Category.id_comp] at ht
    have hx : x = lift (x ≫ fst _ _) (x ≫ snd _ _) := by simp
    rw [hx, comp_lift, lift_lift_associator_hom_assoc]
    exact ht

/-- Over a Kan parameter the objectwise grid condition suffices. -/
theorem of_kan_family [KanComplex A] (hE : IsGeometricSetup C E)
    (h : ∀ a : A _⦋0⦌, IsGrid E (lift (const a) (𝟙 _) ≫ s)) :
    IsGrid E ((α_ A X Y).hom ≫ s) :=
  of_invertible_family hE h fun z e ↦
    (range_le_core_iff _).mp (range_le_core_of_kanComplex (lift (𝟙 A) (const z) ≫ s)) e

/-- The transferred diagram in correspondences, including its parameter. -/
noncomputable def familyTransfer (h : IsGrid E ((α_ A X Y).hom ≫ s)) :
    A ⊗ (X ⊗ Y.op) ⟶ corr C E := (α_ A X Y.op).inv ≫ h.transfer

omit [Quasicategory C] in
/-- At each parameter vertex the family specializes to the exact pointwise transfer. -/
lemma familyTransfer_vertex (h : IsGrid E ((α_ A X Y).hom ≫ s)) (a : A _⦋0⦌)
    (ha : IsGrid E (lift (const a) (𝟙 _) ≫ s)) :
    lift (const a) (𝟙 _) ≫ h.familyTransfer = ha.transfer := by
  have hw := h.transfer_precomp (lift (const a) (𝟙 X)) (𝟙 Y)
  rw [opFunctor.map_id] at hw
  exact hw.symm

/-- A family of pullback squares indexed by an anima yields one simplicial
family of comparison squares in correspondences. -/
noncomputable def beckChevalleyFamily [KanComplex A] (hE : IsGeometricSetup C E)
    {p : A ⊗ (Δ[1] ⊗ Δ[1]) ⟶ C}
    (h : ∀ a : A _⦋0⦌, IsGrid E (lift (const a) (𝟙 _) ≫ p)) :
    A ⊗ (Δ[1] ⊗ Δ[1]) ⟶ corr C E :=
  A ◁ (Δ[1] ◁ (stdSimplex.opIso ⦋1⦌).inv) ≫ (of_kan_family hE h).familyTransfer

lemma beckChevalleyFamily_vertex [KanComplex A] (hE : IsGeometricSetup C E)
    {p : A ⊗ (Δ[1] ⊗ Δ[1]) ⟶ C}
    (h : ∀ a : A _⦋0⦌, IsGrid E (lift (const a) (𝟙 _) ≫ p)) (a : A _⦋0⦌) :
    lift (const a) (𝟙 _) ≫ beckChevalleyFamily hE h = (h a).beckChevalley := by
  rw [beckChevalleyFamily, lift_whiskerLeft_assoc, Category.id_comp, beckChevalley,
    ← familyTransfer_vertex (of_kan_family hE h) a (h a), comp_lift_assoc, comp_const,
    Category.comp_id]

end SSet.corr.IsGrid
