/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.Envelope.Relative

/-!
# Diagrams of prismatic envelopes

For a diagram of delta algebras with compatible ideals and a choice of
prismatic envelope in each degree, the universal maps assemble into a
diagram of algebras over the base. A natural transformation preserving
the delta structures and relations lifts naturally. In particular this
applies to the cofaces and codegeneracies of a Čech–Alexander diagram.
-/

public noncomputable section

open CategoryTheory

namespace TauCeti.Prism

open DeltaRing

universe u v

variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A]

namespace RelativeEnvelope

variable {B C D T : CommAlgCat.{v} A}
  [DeltaRing p B] [DeltaRing p C] [DeltaRing p D] [DeltaRing p T]
  {I : Ideal B} {J : Ideal C} {K : Ideal D} {L : Ideal T}
  (E : RelativeEnvelope p B I) (F : RelativeEnvelope p C J)
  (G : RelativeEnvelope p D K) (H : RelativeEnvelope p T L)

theorem map_congr {f g : B ⟶ T} (e : f = g)
    (hf : IsDeltaMap p f.hom.toRingHom) (hI : I.map f.hom.toRingHom ≤ L)
    (hg : IsDeltaMap p g.hom.toRingHom) (hJ : I.map g.hom.toRingHom ≤ L) :
    E.map H f hf hI = E.map H g hg hJ := by
  subst g
  rfl

/-- A commuting square of pairs over the base induces a commuting square
of their chosen prismatic envelopes. -/
theorem map_square {f : B ⟶ C} {g : C ⟶ T} {a : B ⟶ D} {b : D ⟶ T}
    (e : f ≫ g = a ≫ b)
    (hf : IsDeltaMap p f.hom.toRingHom) (hI : I.map f.hom.toRingHom ≤ J)
    (hg : IsDeltaMap p g.hom.toRingHom) (hJ : J.map g.hom.toRingHom ≤ L)
    (ha : IsDeltaMap p a.hom.toRingHom) (hK : I.map a.hom.toRingHom ≤ K)
    (hb : IsDeltaMap p b.hom.toRingHom) (hL : K.map b.hom.toRingHom ≤ L) :
    E.map F f hf hI ≫ F.map H g hg hJ = E.map G a ha hK ≫ G.map H b hb hL := by
  have h₁ : I.map (f ≫ g).hom.toRingHom ≤ L := by
    change I.map (g.hom.toRingHom.comp f.hom.toRingHom) ≤ L
    rw [← Ideal.map_map]
    exact (Ideal.map_mono hI).trans hJ
  have h₂ : I.map (a ≫ b).hom.toRingHom ≤ L := e ▸ h₁
  rw [← E.map_comp F H f hf hI g hg hJ (hg.comp hf) h₁,
    ← E.map_comp G H a ha hK b hb hL (hb.comp ha) h₂]
  exact E.map_congr H e _ _ _ _

end RelativeEnvelope

variable {C : Type*} [Category* C] {X Y : C ⥤ CommAlgCat.{v} A}
  [∀ i, DeltaRing p (X.obj i)] [∀ i, DeltaRing p (Y.obj i)]

/-- The data for applying prismatic envelopes to a diagram. Only the
input diagram and the envelopes of its individual terms need to be given. -/
structure EnvelopeDiagram (p : ℕ) [Fact p.Prime] (X : C ⥤ CommAlgCat.{v} A)
    [∀ i, DeltaRing p (X.obj i)] where
  /-- Relations at each term. -/
  ideal (i : C) : Ideal (X.obj i)
  /-- All arrows of the input diagram are delta maps. -/
  delta {i j : C} (f : i ⟶ j) : IsDeltaMap p (X.map f).hom.toRingHom
  /-- All arrows preserve the relations. -/
  stable {i j : C} (f : i ⟶ j) : (ideal i).map (X.map f).hom.toRingHom ≤ ideal j
  /-- Envelopes chosen independently in every degree. -/
  term (i : C) : RelativeEnvelope p (X.obj i) (ideal i)

namespace EnvelopeDiagram

variable (E : EnvelopeDiagram p X) (F : EnvelopeDiagram p Y)

/-- The diagram of envelopes with the maps induced by universality. -/
@[expose, simps] def diagram : C ⥤ CommAlgCat.{v} A where
  obj i := (E.term i).obj
  map {i j} f := (E.term i).map (E.term j) (X.map f) (E.delta f) (E.stable f)
  map_id i := by
    refine (RelativeEnvelope.map_congr _ _ (X.map_id i) _ _
      (isDeltaMap_id p _) (Ideal.map_id _).le).trans ?_
    exact (E.term i).map_id _ _
  map_comp {i j k} f g := by
    have hδ : IsDeltaMap p (X.map f ≫ X.map g).hom.toRingHom :=
      (E.delta g).comp (E.delta f)
    have hI : (E.ideal i).map (X.map f ≫ X.map g).hom.toRingHom ≤ E.ideal k := by
      rw [← X.map_comp]
      exact E.stable _
    refine (RelativeEnvelope.map_congr _ _ (X.map_comp f g) _ _ hδ hI).trans ?_
    exact (E.term i).map_comp (E.term j) (E.term k) _ _ _ _ _ _ _ _

/-- The maps from the input to the envelopes form a natural transformation. -/
@[expose, simps] def unit : X ⟶ E.diagram where
  app i := (E.term i).unit
  naturality _ _ f := ((E.term _).unit_map (E.term _) (X.map f) (E.delta f) (E.stable f)).symm

variable (a : X ⟶ Y) (ha : ∀ i, IsDeltaMap p (a.app i).hom.toRingHom)
  (h : ∀ i, (E.ideal i).map (a.app i).hom.toRingHom ≤ F.ideal i)

/-- The induced transformation of envelope diagrams. -/
@[expose, simps] def map : E.diagram ⟶ F.diagram where
  app i := (E.term i).map (F.term i) (a.app i) (ha i) (h i)
  naturality i j f := (E.term i).map_square (E.term j) (F.term i) (F.term j)
    (a.naturality f) (E.delta f) (E.stable f) (ha j) (h j) (ha i) (h i)
      (F.delta f) (F.stable f)

@[reassoc] theorem unit_map : E.unit ≫ E.map F a ha h = a ≫ F.unit := by
  ext1
  funext i
  exact (E.term i).unit_map (F.term i) (a.app i) (ha i) (h i)

@[simp] theorem map_id
    (hd : ∀ i, IsDeltaMap p ((𝟙 X : X ⟶ X).app i).hom.toRingHom)
    (hi : ∀ i, (E.ideal i).map ((𝟙 X : X ⟶ X).app i).hom.toRingHom ≤ E.ideal i) :
    E.map E (𝟙 X) hd hi = 𝟙 E.diagram := by
  ext1
  funext i
  exact (E.term i).map_id (hd i) (hi i)

variable {Z : C ⥤ CommAlgCat.{v} A} [∀ i, DeltaRing p (Z.obj i)] (G : EnvelopeDiagram p Z)

theorem map_comp (b : Y ⟶ Z) (hb : ∀ i, IsDeltaMap p (b.app i).hom.toRingHom)
    (hj : ∀ i, (F.ideal i).map (b.app i).hom.toRingHom ≤ G.ideal i)
    (hab : ∀ i, IsDeltaMap p ((a ≫ b).app i).hom.toRingHom)
    (hk : ∀ i, (E.ideal i).map ((a ≫ b).app i).hom.toRingHom ≤ G.ideal i) :
    E.map G (a ≫ b) hab hk = E.map F a ha h ≫ F.map G b hb hj := by
  ext1
  funext i
  exact (E.term i).map_comp (F.term i) (G.term i) (a.app i) (ha i) (h i)
    (b.app i) (hb i) (hj i) (hab i) (hk i)

end EnvelopeDiagram

end TauCeti.Prism
