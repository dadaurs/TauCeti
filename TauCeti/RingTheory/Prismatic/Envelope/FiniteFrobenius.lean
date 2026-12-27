/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.Envelope.FiniteNaturality
public import TauCeti.RingTheory.Prismatic.Envelope.PDFrobenius

/-!
# Linearized Frobenius on finite quotients of envelope diagrams

The source of the linearization is the termwise scalar extension of the
finite quotient along the induced Frobenius of the base. At the first
level its formula on pure tensors is relative Frobenius. Comparisons
with completed divided power envelopes commute with the linearizations.
-/

public noncomputable section

open CategoryTheory

namespace TauCeti.Prism.EnvelopeDiagram

open DeltaRing periodPDEnvelopeOfIdeal

universe u

variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A] [DeltaRing p A]
  {C : Type*} [Category* C] {X Y : C ⥤ CommAlgCat.{u} A}
  [∀ i, DeltaRing p (X.obj i)] [∀ i, DeltaRing p (Y.obj i)]
  (E : EnvelopeDiagram p X) (hX : ∀ i, IsDeltaMap p (algebraMap A (X.obj i)))
  (n : ℕ)

local notation "φ" => frobenius p A
local notation "Q" => CommAlgCat.quotientNatCast n

/-- The linearization over the induced Frobenius on the quotient of the base. -/
@[expose] def finiteFrobenius :
    CommAlgCat.finiteExtension n (φ) E.diagram ⟶ E.diagram ⋙ (Q) :=
  CommAlgCat.finiteLinearization n (φ) (E.semilinearFrobenius hX)

@[reassoc] theorem unit_finiteFrobenius :
    CommAlgCat.finiteExtensionMap n (φ) E.unit ≫ E.finiteFrobenius hX n =
      CommAlgCat.finiteLinearization n (φ) (diagramFrobenius hX (fun _ _ f ↦ E.delta f)) ≫
        Functor.whiskerRight E.unit (Q) :=
  CommAlgCat.finiteLinearization_square _ _ _ _ _ _ (E.unit_semilinearFrobenius hX)

local notation "M" T:max => Ideal.span {(p : T)}
local notation "q" T:max => Ideal.Quotient.mk (M T)
local notation "R" => A ⧸ M A
local notation "σ" => Ideal.quotientMap (M A) (φ) Ideal.span_natCast_le_comap

/-- Relative Frobenius on the special fibre, on a tensor of residue classes. -/
theorem finiteFrobenius_tmul_mod (i : C) (b : A) (x : E.diagram.obj i) :
    ((E.finiteFrobenius hX p).app i).hom
      (@TensorProduct.tmul R _ R _ _ _ (σ).toAlgebra.toModule _ ((q A) b)
        (show (CommAlgCat.quotientNatCast p).obj (E.diagram.obj i) from
          (q (E.diagram.obj i)) x)) =
        (q (E.diagram.obj i)) (algebraMap A (E.diagram.obj i) b * x ^ p) := by
  refine (CommAlgCat.finiteLinearization_tmul p (φ) (E.semilinearFrobenius hX) i b x).trans ?_
  change (q (E.diagram.obj i)) (algebraMap A (E.diagram.obj i) b *
    frobenius p (E.diagram.obj i) x) = _
  rw [map_mul, map_mul]
  congr 1
  rw [Ideal.Quotient.eq, frobenius_sub_pow]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)

variable [∀ i, Algebra ℤ_[p] (Y.obj i)] (I : Completion.Relations Y)
  (hY : ∀ i, IsDeltaMap p (algebraMap A (Y.obj i)))
  (dY : ∀ ⦃i j⦄ (f : i ⟶ j), IsDeltaMap p (Y.map f).hom.toRingHom)
  [∀ i, DeltaRing p (Completion p (I.ideal i))]
  (hI : ∀ i, IsDeltaMap p (algebraMap (Y.obj i) (Completion p (I.ideal i))))

include hI in
/-- Compatibility with linearized Frobenius on the finite PD diagram. -/
@[reassoc] theorem finiteFrobenius_pd (a : E.diagram ⟶ Completion.diagram p I)
    (ha : ∀ i, IsDeltaMap p (show E.diagram.obj i →+* Completion p (I.ideal i) from
      (a.app i).hom.toRingHom)) :
    CommAlgCat.finiteExtensionMap n (φ) a ≫
        CommAlgCat.finiteLinearization n (φ) (Completion.diagramFrobenius p I hY dY) =
      E.finiteFrobenius hX n ≫ Functor.whiskerRight a (Q) :=
  CommAlgCat.finiteLinearization_square _ _ _ _ _ _ (E.map_pdFrobenius I hX hY dY hI a ha)

end TauCeti.Prism.EnvelopeDiagram
