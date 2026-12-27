/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdicCompletion.TopologicalBasis.DerivedComplete
public import TauCeti.RingTheory.Prismatic.NygaardQPDPair

/-!
# Transport a prism lifting property to q-PD pairs

A q-preserving prism morphism carries every admissible divided ideal
into the first Nygaard ideal of the target. This gives a lifting property
on the same ring maps, even for a nontransversal target.
-/

public section

namespace TauCeti.QCrys.QPDPair

variable {p : ℕ} [Fact p.Prime] {D E : Type*} [CommRing D] [CommRing E]
  [DeltaRing p D] [DeltaRing p E] (U : QPDPair p D) (V : QPDPair p E)

/-- Transfer a unique extension to the target equipped with its first
Nygaard ideal. The condition on the ring map forces preservation of q. -/
theorem existsUnique_toNygaard {P : Prism p D} (hP : U.prism = P)
    (F : (D →+* E) → Prop)
    (hF : ∀ g : D →+* E, F g → g U.q = V.q)
    (h : ∃! g : Prism.Hom P V.prism, F g.toRingHom) :
    ∃! g : Hom U V.withNygaardIdeal, F g.toRingHom := by
  subst P
  obtain ⟨g, hg, hu⟩ := h
  let k := U.homToNygaard V g (hF g.toRingHom hg)
  have he : k.toRingHom = g.toRingHom :=
    RingHom.ext fun x ↦ U.homToNygaard_apply V g (hF g.toRingHom hg) x
  refine ⟨k, (congrArg F he).mpr hg, fun f hf ↦ Hom.ext ?_⟩
  have hle : U.prism.ideal.map f.toRingHom ≤ V.prism.ideal := by
    have he' : f.toPrismHom.toRingHom = f.toRingHom :=
      RingHom.ext fun x ↦ f.toPrismHom_apply x
    rw [← he', ← V.withNygaardIdeal_prism]
    exact f.toPrismHom.map_ideal_le
  let G : Prism.Hom U.prism V.prism := ⟨f.toRingHom, f.isDeltaMap, hle⟩
  exact (congrArg Prism.Hom.toRingHom (hu G hf)).trans he.symm

/-- After solving a lifting problem for the Nygaard ideal, restricting
to a smaller ideal is equivalent to a single image containment. -/
theorem existsUnique_toIdeal_iff (F : (D →+* E) → Prop)
    (g : Hom U V.withNygaardIdeal) (hg : F g.toRingHom)
    (hu : ∀ k : Hom U V.withNygaardIdeal, F k.toRingHom → k = g) :
    (∃! k : Hom U V, F k.toRingHom) ↔ U.ideal.map g.toRingHom ≤ V.ideal := by
  have he (k : Hom U V) : (V.toNygaard.comp k).toRingHom = k.toRingHom := by
    ext x
    rw [Hom.coe_toRingHom, Hom.coe_toRingHom, Hom.comp_apply, toNygaard_apply]
  have h (k : Hom U V) (hk : F k.toRingHom) : k.toRingHom = g.toRingHom :=
    (he k).symm.trans (congrArg Hom.toRingHom (hu (V.toNygaard.comp k) (by rwa [he])))
  constructor
  · rintro ⟨k, hk, -⟩
    rw [← h k hk]
    exact k.map_ideal_le
  · intro hi
    exact ⟨⟨g.toRingHom, g.isDeltaMap, g.map_q.trans V.withNygaardIdeal_q, hi⟩, hg,
      fun k hk ↦ Hom.ext (h k hk)⟩

section Basis

open Ideal

variable {A B ι : Type*} [CommRing A] [CommRing B] [Algebra A B] [Algebra A E]

/-- A map of coefficient algebras takes the whole source ideal into the
q-PD ideal as soon as it does so on its topological basis. -/
theorem map_ideal_le_of_basis {I : Ideal A} (hI : I.FG)
    (he : I.map (algebraMap A E) = span {(p : E)} ⊔ span {qInteger V.q p})
    {L : Ideal B} (c : AdicBasis ι I L) (hL : IsDerivedComplete I L)
    (f : B →+* E) (hf : ∀ a, f (algebraMap A B a) = algebraMap A E a)
    (hb : ∀ i, f (c.b i) ∈ V.ideal) : L.map f ≤ V.ideal := by
  let F : L →ₗ[A] E :=
    { toFun := fun x ↦ f x
      map_add' := fun _ _ ↦ map_add f _ _
      map_smul' := by
        intro a x
        change f (a • (x : B)) = a • f x
        rw [Algebra.smul_def, map_mul, hf, Algebra.smul_def] }
  have h₁ : IsDerivedComplete I E := by
    rw [← isDerivedComplete_map_iff (S := E), he]
    exact V.isDerivedComplete
  have h₂ : IsDerivedComplete I V.ideal := by
    rw [← isDerivedComplete_map_iff (S := E), he]
    exact V.isDerivedComplete_ideal
  have h := c.range_le_of_isDerivedComplete hI hL h₁ F
    (P := V.ideal.restrictScalars A) h₂ hb
  exact map_le_iff_le_comap.mpr fun x hx ↦ h ⟨⟨x, hx⟩, rfl⟩

end Basis

end TauCeti.QCrys.QPDPair
