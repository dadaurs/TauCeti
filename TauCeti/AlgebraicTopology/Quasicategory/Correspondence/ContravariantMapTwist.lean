/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.MappingAnima
public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.Functors
public import TauCeti.AlgebraicTopology.SimplicialSet.Op

/-!
# The two projections from twisted arrows

The doubled simplex operators are invariant under reversing the ordinal.
Consequently the twisted arrows on an opposite are canonically isomorphic
to the original twisted arrows. Both projections are weak equivalences.
The contravariant functor on correspondences is represented by the
projection to the upper endpoint.
-/

@[expose] public section

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace SSet.corr

namespace Double

variable (m : SimplexCategory)

lemma rev_lo (i : Fin (m.len + 1)) : (lo m i).rev = hi m i := by
  apply Fin.ext
  simp only [lo, hi, Fin.val_rev, Fin.val_castAdd, Fin.val_natAdd, ord]
  omega

lemma rev_hi (i : Fin (m.len + 1)) : (hi m i).rev = lo m i := by
  rw [← rev_lo, Fin.rev_rev]

lemma rev_map {m n : SimplexCategory} (f : m ⟶ n) :
    SimplexCategory.rev.map (map f) = map f := by
  apply Double.ext
  · intro i
    rw [SimplexCategory.rev_map_apply, rev_lo, map_hi, rev_hi, map_lo]
  · intro i
    rw [SimplexCategory.rev_map_apply, rev_hi, map_lo, rev_lo, map_hi]

end Double

variable {X Y C : SSet.{u}} {E : Set (C _⦋1⦌)}

/-- Taking opposites does not change the twisted-arrow shape. -/
def twistedArrowOpIso (X : SSet.{u}) : twistedArrow.obj X.op ≅ twistedArrow.obj X :=
  NatIso.ofComponents (fun n ↦ (opObjEquiv (X := X) (n := op (Double.ord n.unop))).toIso)
    (by
      intro n m f
      ext x
      let k := opObjEquiv (X := X) (n := op (Double.ord n.unop)) x
      change X.map (SimplexCategory.rev.map (Double.map f.unop)).op k =
        X.map (Double.map f.unop).op k
      rw [Double.rev_map])

/-- The projection taking the upper endpoint of each interval. -/
def upperProjection (X : SSet.{u}) : twistedArrow.obj X ⟶ X.op :=
  (twistedArrowOpIso X).inv ≫ twistedArrowProjection.app X.op

instance (X : SSet.{u}) : IsWeakHomotopyEquivalence (upperProjection X) := by
  unfold upperProjection
  infer_instance

lemma upperProjection_app {m : SimplexCategory} (k : X.obj (op (Double.ord m))) :
    opObjEquiv ((upperProjection X).app (op m) k) =
      X.map (SimplexCategory.rev.map (firstHalf.app m)).op k := rfl

lemma upper_chain_id (m : SimplexCategory) :
    stdSimplex.objEquiv ((upper.{u} (Double.ord m)).app (op m)
      (Double.chain (m := m) (𝟙 (Double.ord m)))) = firstHalf.app m := by
  ext i : 3
  exact Double.rev_hi m i

lemma toTwistedArrow_contravariant [Quasicategory C] (hE : IsGeometricSetup C E) :
    toTwistedArrow (contravariant hE) =
      (twistedArrowOpIso C).hom ≫ twistedArrowProjection.app C := by
  refine NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun k ↦ ?_)
  let z := opObjEquiv (X := C) (n := op (Double.ord m.unop)) k
  change (yonedaEquiv.symm z).app m
    ((upper (Double.ord m.unop)).app m (Double.chain (m := m.unop) (𝟙 (Double.ord m.unop)))) =
    C.map (firstHalf.app m.unop).op z
  erw [yonedaEquiv_symm_app, upper_chain_id]
  rfl

lemma twistedArrow_weakEquivalence_iff (f : X ⟶ Y) :
    IsWeakHomotopyEquivalence (twistedArrow.map f) ↔ IsWeakHomotopyEquivalence f := by
  have e : twistedArrow.map f ≫ twistedArrowProjection.app Y = twistedArrowProjection.app X ≫ f :=
    twistedArrowProjection.naturality f
  constructor
  · intro h
    have : IsWeakHomotopyEquivalence (twistedArrowProjection.app X ≫ f) := by
      rw [← e]
      infer_instance
    exact IsWeakHomotopyEquivalence.of_precomp (twistedArrowProjection.app X) f
  · intro h
    have : IsWeakHomotopyEquivalence (twistedArrow.map f ≫ twistedArrowProjection.app Y) := by
      rw [e]
      infer_instance
    exact IsWeakHomotopyEquivalence.of_postcomp (twistedArrow.map f) (twistedArrowProjection.app Y)


lemma upperProjection_stdSimplex (n : SimplexCategory) :
    twistedArrowIso.inv.app n ≫ upperProjection (stdSimplex.{u}.obj n) =
      upper n ≫ (stdSimplex.opIso n).inv := by
  rw [← cancel_mono (stdSimplex.opIso n).hom, Category.assoc, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]
  refine NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_)
  obtain ⟨f, rfl⟩ := (Double.chainEquiv (m := m.unop) (n := n)).surjective z
  apply stdSimplex.objEquiv.injective
  change SimplexCategory.rev.map (SimplexCategory.rev.map (firstHalf.app m.unop) ≫
    Double.chainEquiv.{u}.symm (Double.chainEquiv f)) = _
  erw [Equiv.symm_apply_apply, SimplexCategory.rev.map_comp, SimplexCategory.rev_map_rev_map]
  ext i : 3
  change (f.toOrderHom (Double.lo m.unop i).rev).rev =
    (f.toOrderHom (Double.hi m.unop i)).rev
  rw [Double.rev_lo]

lemma upperProjection_comp (p : X ⟶ C.op) :
    twistedArrow.map p ≫ (twistedArrowOpIso C).hom ≫ twistedArrowProjection.app C =
      upperProjection X ≫ (opEquivalence.toAdjunction.homEquiv X C).symm p := by
  refine NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun k ↦ ?_)
  let t := firstHalf.app m.unop
  have e := p.naturality_apply (SimplexCategory.rev.map t).op k
  rw [op_map, Quiver.Hom.unop_op, SimplexCategory.rev_map_rev_map] at e
  exact congrArg opObjEquiv e.symm

lemma upperProjection_tensor (X Y : SSet.{u}) :
    upperProjection (X ⊗ Y) = upperProjection X ⊗ₘ upperProjection Y := rfl

end SSet.corr
