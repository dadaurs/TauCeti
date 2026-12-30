/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Comma
public import TauCeti.AlgebraicTopology.Quasicategory.FullyFaithful
import TauCeti.AlgebraicTopology.Quasicategory.Limit.Edge
import TauCeti.AlgebraicTopology.Quasicategory.MappingSpace.LeftComparison
import TauCeti.AlgebraicTopology.Quasicategory.MappingSpace.RightComparison
import TauCeti.AlgebraicTopology.Quasicategory.RightFibration.CommaMap
import TauCeti.AlgebraicTopology.Quasicategory.RightFibration.Pairing
import TauCeti.AlgebraicTopology.Quasicategory.RightFibration.Whitehead

/-!
# Comma simplicial sets and fully faithful functors

Let `p : K ⟶ D` be a diagram in a quasicategory and `a` a vertex of `D`. The projection
`K ×_D D_{a/} ⟶ K` is the left fibration with fibres `Hom_D(a, p k)`. This file computes its total
space in two situations.

* If `j : D ⟶ C` is a functor of quasicategories which is fully faithful at `a` and the vertices
  `p k`, then `K ×_D D_{a/} ⟶ K ×_C C_{j a/}` is a weak homotopy equivalence
  (`SSet.comma.isWeakHomotopyEquivalence_postcomp`).
* If `p` is a right fibration, then the identity of `a` includes the fibre of `p` over `a` into
  `K ×_D D_{a/}`, and this inclusion is a weak homotopy equivalence
  (`SSet.comma.isWeakHomotopyEquivalence_ofFiber`).

## Main definitions

* `SSet.comma.postcomp p j a`: the map `K ×_D D_{a/} ⟶ K ×_C C_{j a/}` induced by `j : D ⟶ C`.
* `SSet.comma.ofFiber p a`: the inclusion of the fibre of `p` over `a` into `K ×_D D_{a/}`.

## Main results

* `SSet.leftMappingSpace.isWeakHomotopyEquivalence_map_iff`: a functor induces weak homotopy
  equivalences on left and on right mapping spaces together.

## References

* J. Lurie, *Higher Topos Theory*, §1.2.2 and §2.2.3.
-/

public section

open CategoryTheory Limits MorphismProperty Simplicial

universe u

namespace SSet

/-- A functor of quasicategories induces weak homotopy equivalences on left and on right mapping
spaces together. -/
theorem leftMappingSpace.isWeakHomotopyEquivalence_map_iff {X Y : SSet.{u}} [X.Quasicategory]
    [Y.Quasicategory] {f : X ⟶ Y} {x y : X _⦋0⦌} :
    IsWeakHomotopyEquivalence (leftMappingSpace.map x y f) ↔
      IsWeakHomotopyEquivalence (rightMappingSpace.map x y f) :=
  (IsWeakHomotopyEquivalence.iff_of_comm (leftMappingSpace.toMappingSpace_comp_map ..).symm
    inferInstance inferInstance).trans
    (IsWeakHomotopyEquivalence.iff_of_comm (rightMappingSpace.toMappingSpace_comp_map ..).symm
      inferInstance inferInstance).symm

namespace comma

variable {K D C : SSet.{u}} (p : K ⟶ D) (j : D ⟶ C) (a : D _⦋0⦌)

/-- A map `j : D ⟶ C` induces a map `K ×_D D_{a/} ⟶ K ×_C C_{j a/}` over `K`. -/
noncomputable def postcomp : comma p a ⟶ comma (p ≫ j) (j.app _ a) :=
  (isPullback (p ≫ j) (j.app _ a)).lift (π p a)
    (toCoslice p a ≫ coslice.map (𝟙 _) j (by rw [Category.id_comp, const_comp]))
    (by rw [Category.assoc, coslice.map_π, (isPullback p a).w_assoc])

@[reassoc (attr := simp)]
lemma postcomp_π : postcomp p j a ≫ π (p ≫ j) (j.app _ a) = π p a :=
  (isPullback _ _).lift_fst _ _ _

@[reassoc (attr := simp)]
lemma postcomp_toCoslice : postcomp p j a ≫ toCoslice (p ≫ j) (j.app _ a) =
    toCoslice p a ≫ coslice.map (𝟙 _) j (by rw [Category.id_comp, const_comp]) :=
  (isPullback _ _).lift_snd _ _ _

private lemma objEquiv_cosliceMap_cosliceModelIso_inv {X Y : SSet.{u}} {x : X _⦋0⦌} (f : X ⟶ Y)
    {q : Δ[0] ⟶ Y} (h : 𝟙 _ ≫ yonedaEquiv.symm x ≫ f = q) {n : ℕ}
    (s : (cosliceModel X x : SSet.{u}) _⦋n⦌) :
    (coslice.objEquiv ((coslice.map (𝟙 _) f h).app _ ((cosliceModelIso x).inv.app _ s))).val =
      (join.coneIso n).hom ≫ yonedaEquiv.symm (s.val : X _⦋n + 1⦌) ≫ f := by
  rw [coslice.objEquiv_map_app_coe, cosliceModelIso_inv_app_val, join.map_id, Category.id_comp,
    Category.assoc]

/-- On the fibre over a vertex `k` of `K`, the comparison map is the map
`Hom^L_D(a, p k) ⟶ Hom^L_C(j a, j (p k))` induced by `j`. -/
lemma toComma_postcomp (k : K _⦋0⦌) :
    leftMappingSpace.toComma p a rfl ≫ postcomp p j a =
      leftMappingSpace.map a (p.app _ k) j ≫
        leftMappingSpace.toComma (p ≫ j) (j.app _ a) (a := k) rfl := by
  apply (isPullback _ _).hom_ext
  · simp
  · rw [Category.assoc, postcomp_toCoslice, leftMappingSpace.toComma_toCoslice_assoc,
      Category.assoc, leftMappingSpace.toComma_toCoslice, coslice.map_comp]
    ext ⟨⟨n⟩⟩ s
    refine coslice.objEquiv.injective (Subtype.ext ?_)
    refine (objEquiv_cosliceMap_cosliceModelIso_inv _ _ _).trans
      (.trans ?_ (objEquiv_cosliceMap_cosliceModelIso_inv _ _ _).symm)
    rw [Category.id_comp, Category.comp_id]
    refine congrArg ((join.coneIso n).hom ≫ ·) ?_
    refine (congrArg (fun z : D _⦋n + 1⦌ ↦ yonedaEquiv.symm z ≫ j)
      (leftMappingSpace.toCosliceModel_app_val s)).trans ((yonedaEquiv_symm_comp _ _).trans ?_)
    exact congrArg (fun z : C _⦋n + 1⦌ ↦ yonedaEquiv.symm z)
      ((leftMappingSpace.map_app_coe j s).symm.trans
        (leftMappingSpace.toCosliceModel_app_val _).symm)

/-- If `j` induces weak homotopy equivalences on the mapping spaces from `a` to the vertices `p k`,
then `K ×_D D_{a/} ⟶ K ×_C C_{j a/}` induces weak homotopy equivalences on the fibres over `K`. -/
theorem isWeakHomotopyEquivalence_fiberMap_postcomp [D.Quasicategory] [C.Quasicategory]
    (k : K _⦋0⦌) (h : IsWeakHomotopyEquivalence (rightMappingSpace.map a (p.app _ k) j)) :
    IsWeakHomotopyEquivalence (fiber.map (postcomp p j a) (postcomp_π p j a) k) := by
  let e₁ := (leftMappingSpace.isPullback_toComma p a (a := k) rfl).isoIsPullback _ _
    (fiber.isPullback (π p a) k)
  let e₂ := (leftMappingSpace.isPullback_toComma (p ≫ j) (j.app _ a) (a := k) rfl).isoIsPullback _ _
    (fiber.isPullback (π (p ≫ j) (j.app _ a)) k)
  refine (IsWeakHomotopyEquivalence.iff_of_comm (a := e₁.hom) (b := e₂.hom)
    (f := leftMappingSpace.map a (p.app _ k) j) ?_ inferInstance inferInstance).1 ?_
  · rw [← cancel_mono (fiber (π (p ≫ j) (j.app _ a)) k).ι]
    simp [e₁, e₂, toComma_postcomp]
  · exact leftMappingSpace.isWeakHomotopyEquivalence_map_iff.2 h

/-- **Fully faithful functors and comma simplicial sets.** Let `j : D ⟶ C` be a functor of
quasicategories, `p : K ⟶ D` a diagram and `a` a vertex of `D`. If `j` induces weak homotopy
equivalences on the mapping spaces from `a` to the vertices `p k`, for instance if `j` is fully
faithful, then the map `K ×_D D_{a/} ⟶ K ×_C C_{j a/}` is a weak homotopy equivalence. -/
theorem isWeakHomotopyEquivalence_postcomp [D.Quasicategory] [C.Quasicategory]
    (h : ∀ k : K _⦋0⦌, IsWeakHomotopyEquivalence (rightMappingSpace.map a (p.app _ k) j)) :
    IsWeakHomotopyEquivalence (postcomp p j a) :=
  IsHomotopyEquivalenceOver.isWeakHomotopyEquivalence (p := π p a) (q := π (p ≫ j) (j.app _ a))
    ((LeftFibration.forall_isWeakHomotopyEquivalence_fiber_map_iff (postcomp_π p j a)).1
      fun k ↦ isWeakHomotopyEquivalence_fiberMap_postcomp p j a k (h k))

/-- The inclusion of the fibre over `a` of a right fibration `p : K ⟶ D` into `K ×_D D_{a/}`, given
by the identity of `a`. -/
noncomputable def ofFiber : (fiber p a : SSet.{u}) ⟶ comma p a :=
  (isPullback p a).lift (fiber p a).ι (const (coslice.idVertex a))
    (by rw [fiber.ι_comp, const_comp, coslice.π_app_idVertex])

@[reassoc (attr := simp)]
lemma ofFiber_π : ofFiber p a ≫ π p a = (fiber p a).ι :=
  (isPullback _ _).lift_fst _ _ _

@[reassoc (attr := simp)]
lemma ofFiber_toCoslice : ofFiber p a ≫ toCoslice p a = const (coslice.idVertex a) :=
  (isPullback _ _).lift_snd _ _ _

/-- For a right fibration `p : K ⟶ D` to a quasicategory, the inclusion of the fibre over `a` into
`K ×_D D_{a/}` is a weak homotopy equivalence. -/
theorem isWeakHomotopyEquivalence_ofFiber [D.Quasicategory] [RightFibration p] :
    IsWeakHomotopyEquivalence (ofFiber p a) := by
  have h := fiber.isWeakHomotopyEquivalence_toPairRight (coslice.π (const a : Δ[0] ⟶ D)) p
    (coslice.π_app_idVertex a) (coslice.isInitialVertex_idVertex a)
  let e := (IsPullback.of_hasPullback (coslice.π (const a : Δ[0] ⟶ D)) p).flip.isoIsPullback _ _
    (isPullback p a)
  have : ofFiber p a = fiber.toPairRight _ p (coslice.π_app_idVertex a) ≫ e.hom := by
    apply (isPullback _ _).hom_ext <;> simp [e]
  rw [this]
  infer_instance

end comma

end SSet
