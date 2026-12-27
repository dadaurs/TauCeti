/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.Envelope.Diagram

/-!
# Invariance of prismatic envelope diagrams under isomorphisms of pairs

A natural isomorphism of the input delta algebras carrying each ideal onto
its counterpart induces an isomorphism of diagrams of envelopes. Applied to
the identity this removes dependence on the choices of envelopes.
-/

public noncomputable section

open CategoryTheory

namespace TauCeti.Prism.EnvelopeDiagram

open DeltaRing

universe u v

variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A]
  {C : Type*} [Category* C] {X Y : C ⥤ CommAlgCat.{v} A}
  [∀ i, DeltaRing p (X.obj i)] [∀ i, DeltaRing p (Y.obj i)]
  (E : EnvelopeDiagram p X) (F : EnvelopeDiagram p Y)

theorem map_retraction {a : X ⟶ Y} {b : Y ⟶ X} (hab : a ≫ b = 𝟙 X)
    (ha : ∀ i, IsDeltaMap p (a.app i).hom.toRingHom)
    (h : ∀ i, (E.ideal i).map (a.app i).hom.toRingHom ≤ F.ideal i)
    (hb : ∀ i, IsDeltaMap p (b.app i).hom.toRingHom)
    (k : ∀ i, (F.ideal i).map (b.app i).hom.toRingHom ≤ E.ideal i) :
    E.map F a ha h ≫ F.map E b hb k = 𝟙 E.diagram := by
  ext1
  funext i
  have e : a.app i ≫ b.app i = 𝟙 (X.obj i) := congrArg (fun f ↦ f.app i) hab
  have hd : IsDeltaMap p (a.app i ≫ b.app i).hom.toRingHom := (hb i).comp (ha i)
  have hi : (E.ideal i).map (a.app i ≫ b.app i).hom.toRingHom ≤ E.ideal i := by
    rw [e]
    exact (Ideal.map_id _).le
  refine ((E.term i).map_comp (F.term i) (E.term i) (a.app i) (ha i) (h i)
    (b.app i) (hb i) (k i) hd hi).symm.trans ?_
  exact ((E.term i).map_congr (E.term i) e hd hi (isDeltaMap_id p _) (Ideal.map_id _).le).trans
    ((E.term i).map_id _ _)

variable (e : X ≅ Y) (hd : ∀ i, IsDeltaMap p (e.hom.app i).hom.toRingHom)
  (hi : ∀ i, (E.ideal i).map (e.hom.app i).hom.toRingHom = F.ideal i)

private theorem comp_inv (i : C) :
    (e.inv.app i).hom.toRingHom.comp (e.hom.app i).hom.toRingHom = RingHom.id _ :=
  congrArg (fun f ↦ f.hom.toRingHom) (e.hom_inv_id_app i)

omit [Fact p.Prime] in
include hd in
theorem delta_inv (i : C) : IsDeltaMap p (e.inv.app i).hom.toRingHom := by
  have hs : Function.Surjective (e.hom.app i).hom.toRingHom := fun y ↦
    ⟨(e.inv.app i).hom y, ConcreteCategory.congr_hom (e.inv_hom_id_app i) y⟩
  rw [← (hd i).comp_iff_of_surjective hs, comp_inv]
  exact isDeltaMap_id p _

include hi in
theorem ideal_inv (i : C) : (F.ideal i).map (e.inv.app i).hom.toRingHom = E.ideal i := by
  rw [← hi i, Ideal.map_map, comp_inv, Ideal.map_id]

/-- Transport of a diagram of envelopes along an isomorphism of pairs. -/
@[expose] def mapIso : E.diagram ≅ F.diagram where
  hom := E.map F e.hom hd fun i ↦ (hi i).le
  inv := F.map E e.inv (delta_inv e hd) fun i ↦ (E.ideal_inv F e hi i).le
  hom_inv_id := E.map_retraction F e.hom_inv_id _ _ _ _
  inv_hom_id := F.map_retraction E e.inv_hom_id _ _ _ _

@[reassoc] theorem unit_mapIso :
    E.unit ≫ (E.mapIso F e hd hi).hom = e.hom ≫ F.unit :=
  E.unit_map F _ _ _

variable (G : EnvelopeDiagram p X) (h : ∀ i, E.ideal i = G.ideal i)

/-- Canonical comparison for different choices of the envelopes of a fixed
diagram of pairs. -/
@[expose] def choiceIso : E.diagram ≅ G.diagram :=
  E.mapIso G (Iso.refl X) (fun _ ↦ isDeltaMap_id p _)
    (fun i ↦ (Ideal.map_id _).trans (h i))

@[reassoc] theorem unit_choiceIso : E.unit ≫ (E.choiceIso G h).hom = G.unit :=
  (E.unit_mapIso G (Iso.refl X) _ _).trans (Category.id_comp G.unit)

@[simp] theorem choiceIso_refl (e : ∀ i, E.ideal i = E.ideal i) :
    E.choiceIso E e = Iso.refl _ := by
  apply Iso.ext
  exact E.map_id _ _

theorem choiceIso_trans (H : EnvelopeDiagram p X) (k : ∀ i, G.ideal i = H.ideal i) :
    E.choiceIso G h ≪≫ G.choiceIso H k = E.choiceIso H (fun i ↦ (h i).trans (k i)) := by
  apply Iso.ext
  ext1
  funext i
  have hd : IsDeltaMap p (𝟙 (X.obj i) : X.obj i ⟶ X.obj i).hom.toRingHom :=
    isDeltaMap_id p _
  have h₁ := ((Ideal.map_id _).trans (h i)).le
  have h₂ := ((Ideal.map_id _).trans (k i)).le
  have e : 𝟙 (X.obj i) ≫ 𝟙 (X.obj i) = 𝟙 (X.obj i) := Category.id_comp _
  have h₃ : (E.ideal i).map (𝟙 (X.obj i) ≫ 𝟙 (X.obj i)).hom.toRingHom ≤ H.ideal i := by
    rw [e]
    exact h₁.trans (k i).le
  refine ((E.term i).map_comp (G.term i) (H.term i) (𝟙 _) hd h₁ (𝟙 _) hd h₂
    (hd.comp hd) h₃).symm.trans ?_
  exact (E.term i).map_congr (H.term i) e _ _ _ _

end TauCeti.Prism.EnvelopeDiagram
