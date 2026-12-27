/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardGammaStable
public import TauCeti.RingTheory.Prismatic.QPDPair

/-!
# The q-PD pair with first Nygaard ideal

For fixed q the first Nygaard ideal is the largest possible ideal of a
q-PD pair. Replacing the ideal by this one preserves the underlying prism.
Morphisms to such a pair correspond to morphisms of prisms preserving q.
-/

public section

namespace TauCeti.QCrys.QPDPair

open Ideal DeltaRing Prismatic.Nygaard

variable {p : ℕ} [Fact p.Prime] {D E : Type*} [CommRing D] [CommRing E]
  [DeltaRing p D] [DeltaRing p E] (P : QPDPair p D) (Q : QPDPair p E)

/-- Enlarge the q-PD ideal to the first Nygaard ideal. -/
def withNygaardIdeal : QPDPair p D where
  __ := P
  ideal := frobeniusPreimageIdeal p P.q
  sub_one_mem := P.le_frobeniusPreimageIdeal P.sub_one_mem
  isDerivedComplete_ideal := isDerivedComplete_frobeniusPreimageIdeal P.isDerivedComplete
  le_frobeniusPreimageIdeal := le_rfl
  gamma_mem := gamma_mem_frobeniusPreimageIdeal P.delta_q_eq_zero

@[simp]
theorem withNygaardIdeal_q : P.withNygaardIdeal.q = P.q := by rfl

@[simp]
theorem withNygaardIdeal_ideal :
    P.withNygaardIdeal.ideal = frobeniusPreimageIdeal p P.q := by rfl

theorem withNygaardIdeal_ideal_eq_fil :
    P.withNygaardIdeal.ideal = fil (DeltaRing.frobenius p D) P.prism.ideal 1 := by
  rw [prism_ideal, fil_one]
  ext x
  rw [withNygaardIdeal_ideal, mem_frobeniusPreimageIdeal, mem_comap, mem_span_singleton]

@[simp]
theorem withNygaardIdeal_prism : P.withNygaardIdeal.prism = P.prism :=
  Prism.ext (by rw [prism_ideal, prism_ideal, withNygaardIdeal_q])

@[simp]
theorem withNygaardIdeal_idem : P.withNygaardIdeal.withNygaardIdeal = P.withNygaardIdeal :=
  QPDPair.ext rfl rfl

/-- The new ideal contains every admissible q-PD ideal for the given parameter. -/
theorem ideal_le_withNygaardIdeal {P' : QPDPair p D} (h : P'.q = P.q) :
    P'.ideal ≤ P.withNygaardIdeal.ideal := by
  rw [withNygaardIdeal_ideal, ← h]
  exact P'.le_frobeniusPreimageIdeal

/-- A prism morphism preserving q carries any admissible source ideal into
the first Nygaard ideal. -/
def homToNygaard (g : Prism.Hom P.prism Q.prism) (hq : g P.q = Q.q) :
    Hom P Q.withNygaardIdeal where
  toRingHom := g.toRingHom
  isDeltaMap := g.isDeltaMap
  map_q := hq
  map_ideal_le := by
    refine map_le_iff_le_comap.mpr fun x hx ↦ ?_
    rw [mem_comap, withNygaardIdeal_ideal, mem_frobeniusPreimageIdeal, ← g.isDeltaMap.map_frobenius,
      ← hq, ← QCrys.map_qInteger]
    exact map_dvd g ((mem_frobeniusPreimageIdeal.mp (P.le_frobeniusPreimageIdeal hx)))

@[simp]
theorem homToNygaard_apply (g : Prism.Hom P.prism Q.prism) (hq : g P.q = Q.q) (x : D) :
    P.homToNygaard Q g hq x = g x := by rfl

/-- Morphisms to a pair with its largest admissible ideal are precisely
morphisms of the underlying prisms preserving q. -/
def homToNygaardEquiv :
    {g : Prism.Hom P.prism Q.prism // g P.q = Q.q} ≃ Hom P Q.withNygaardIdeal where
  toFun g := P.homToNygaard Q g.val g.property
  invFun f := ⟨⟨f.toRingHom, f.isDeltaMap, by
    rw [← Q.withNygaardIdeal_prism]
    have e : f.toPrismHom.toRingHom = f.toRingHom :=
      RingHom.ext fun x ↦ f.toPrismHom_apply x
    rw [← e]
    exact f.toPrismHom.map_ideal_le⟩, f.map_q⟩
  left_inv _ := by rfl
  right_inv _ := by rfl

/-- The identity on the ambient ring enlarges the q-PD ideal. -/
def toNygaard : Hom P P.withNygaardIdeal :=
  ⟨RingHom.id D, isDeltaMap_id p D, rfl, by rw [map_id]; exact P.le_frobeniusPreimageIdeal⟩

@[simp]
theorem toNygaard_apply (x : D) : P.toNygaard x = x := by rfl

/-- Every map to the enlarged pair factors uniquely through enlargement
of the source. -/
theorem existsUnique_desc (g : Hom P Q.withNygaardIdeal) :
    ∃! f : Hom P.withNygaardIdeal Q.withNygaardIdeal, f.comp P.toNygaard = g := by
  have h : P.withNygaardIdeal.ideal.map g.toRingHom ≤ Q.withNygaardIdeal.ideal := by
    refine map_le_iff_le_comap.mpr fun x hx ↦ ?_
    rw [mem_comap, withNygaardIdeal_ideal, mem_frobeniusPreimageIdeal, ← g.isDeltaMap.map_frobenius]
    have hq : g.toRingHom P.q = Q.q := g.map_q
    rw [← hq, ← QCrys.map_qInteger]
    exact map_dvd g.toRingHom (mem_frobeniusPreimageIdeal.mp hx)
  refine ⟨⟨g.toRingHom, g.isDeltaMap, g.map_q, h⟩, ?_, ?_⟩
  · apply Hom.ext
    rw [Hom.comp_toRingHom]
    exact RingHom.comp_id _
  · intro f hf
    have he := congrArg Hom.toRingHom hf
    rw [Hom.comp_toRingHom, show P.toNygaard.toRingHom = RingHom.id D from rfl,
      RingHom.comp_id] at he
    exact Hom.ext he

end TauCeti.QCrys.QPDPair
