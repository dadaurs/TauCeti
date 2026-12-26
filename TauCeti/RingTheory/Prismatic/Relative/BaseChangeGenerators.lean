/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Pushout
public import TauCeti.RingTheory.Prismatic.Relative.BaseChange

/-!
# Generators for a base-changed Čech–Alexander diagram

The images of the original generators still generate after a pushout of rings. Orientability
also passes to the target of a prism map. Thus we can construct the entire base-changed
cosimplicial prism from the original presentation and a base change, including the concrete
case of an algebraic tensor product.
-/

public noncomputable section

open CategoryTheory MvPolynomial
open scoped TensorProduct

universe u

variable {A B R S σ : Type u} [CommRing A] [CommRing B] [CommRing R] [CommRing S]
  [Algebra A R] [Algebra B S] {s : σ → R}

namespace TauCeti.Prism

variable {p : ℕ} [Fact p.Prime] [DeltaRing p A] [DeltaRing p B] {P : Prism p A} {Q : Prism p B}

/-- The image of a chosen generator of a prism ideal orients the target prism. -/
@[expose] def Orientation.mapHom (d : P.Orientation) (f : P.Hom Q) : Q.Orientation where
  gen := f d.gen
  ideal_eq := by
    rw [← f.map_ideal_eq, d.ideal_eq, Ideal.map_span, Set.image_singleton]
    rfl

/-- Orientability ascends along maps of prisms. -/
theorem IsOrientable.mapHom (h : P.IsOrientable) (f : P.Hom Q) : Q.IsOrientable :=
  (h.nonempty_orientation.some.mapHom f).isOrientable

namespace Relative.CechDiagram

variable (f : P.Hom Q) (k : R →+* S)
  (hp : IsPushout (CommRingCat.ofHom (algebraMap A R)) (CommRingCat.ofHom f.toRingHom)
    (CommRingCat.ofHom k) (CommRingCat.ofHom (algebraMap B S)))
  (hP : P.IsOrientable) (hs : Function.Surjective (aeval (R := A) s))

/-- The diagram for the images of the same generators after a pushout of rings. -/
def ofPushout : CechDiagram Q (k ∘ s) :=
  ofSurjective (hP.mapHom f) (surjective_aeval_of_isPushout hp hs)

include hp in
theorem baseChange_comm (a : A) : k (algebraMap A R a) = algebraMap B S (f a) :=
  DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hp.w) a

/-- The comparison of the two diagrams specified by the original generators. -/
@[expose] def pushoutMap : (ofSurjective hP hs).nerve.cosimplicial ⋙ forget P R ⟶
    (ofPushout f k hp hP hs).nerve.cosimplicial ⋙ forget Q S :=
  baseChangeMap f k (baseChange_comm f k hp) _ _

/-- Every square in the constructed comparison is a pushout of prisms. -/
theorem isPushout_pushoutMap (n : SimplexCategory) :
    IsPushout (show PrismCat.of P ⟶ ((ofSurjective hP hs).term n.len).obj.D from
        ((ofSurjective hP hs).term n.len).obj.base)
      (show PrismCat.of P ⟶ PrismCat.of Q from f) ((pushoutMap f k hp hP hs).app n)
      (show PrismCat.of Q ⟶ ((ofPushout f k hp hP hs).term n.len).obj.D from
        ((ofPushout f k hp hP hs).term n.len).obj.base) :=
  isPushout_baseChange f k (baseChange_comm f k hp) _ _ hp n

section TensorProduct

variable [Algebra A B] (hf : f.toRingHom = algebraMap A B)

include hf in
/-- The defining square of the algebraic base change. -/
theorem tensorSquare :
    IsPushout (CommRingCat.ofHom (algebraMap A R)) (CommRingCat.ofHom f.toRingHom)
      (CommRingCat.ofHom (S := B ⊗[A] R) Algebra.TensorProduct.includeRight.toRingHom)
      (CommRingCat.ofHom (algebraMap B (B ⊗[A] R))) := by
  rw [hf]
  exact (CommRingCat.isPushout_tensorProduct A B R).flip

/-- The base-changed Čech diagram over `B ⊗[A] R`, using the images of the generators of
the original presentation. -/
@[expose] def tensorDiagram : CechDiagram Q
    ((Algebra.TensorProduct.includeRight : R →ₐ[A] B ⊗[A] R) ∘ s) :=
  ofPushout f _ (tensorSquare f hf) hP hs

/-- Natural comparison from the given presentation to its algebraic base change. -/
@[expose] def tensorMap : (ofSurjective hP hs).nerve.cosimplicial ⋙ forget P R ⟶
    (tensorDiagram f hP hs hf).nerve.cosimplicial ⋙ forget Q (B ⊗[A] R) :=
  pushoutMap f _ (tensorSquare f hf) hP hs

/-- Algebraic tensor base change of the affine algebra gives termwise pushouts of prisms. -/
theorem isPushout_tensorMap (n : SimplexCategory) :
    IsPushout (show PrismCat.of P ⟶ ((ofSurjective hP hs).term n.len).obj.D from
        ((ofSurjective hP hs).term n.len).obj.base)
      (show PrismCat.of P ⟶ PrismCat.of Q from f) ((tensorMap f hP hs hf).app n)
      (show PrismCat.of Q ⟶ ((tensorDiagram f hP hs hf).term n.len).obj.D from
        ((tensorDiagram f hP hs hf).term n.len).obj.base) :=
  isPushout_pushoutMap f _ (tensorSquare f hf) hP hs n

end TensorProduct

end Relative.CechDiagram

end TauCeti.Prism
