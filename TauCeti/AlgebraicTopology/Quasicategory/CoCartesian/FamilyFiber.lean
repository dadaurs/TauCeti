/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Lifts
public import TauCeti.AlgebraicTopology.Quasicategory.MarkedFunctorFamily

/-!
# Fibres of families of functor categories

Let `q : X ⟶ B` be a map, `f : K × Z ⟶ B` a family of maps and `M` a set of edges of `K`. The
fibre over a vertex `z` of the family of functors which send the edges in `M` to coCartesian edges
consists of the functors `K ⟶ X` over `f(-, z)` with this property. We record its universal
property. If all edges are marked, the fibre is the simplicial set of coCartesian lifts of
`f(-, z)`.

## Main definitions

* `SSet.markedFamily.lift`: maps to the family of functors which preserve marked edges.
* `SSet.markedFamily.fiberLift`, `SSet.markedFamily.fiberEv`: the universal property of the fibres.
* `SSet.markedFamily.fiberEval`: the evaluation of the fibres at a vertex of the shape.
* `SSet.markedFamily.fiberIsoCoCartesianLifts`: the comparison with coCartesian lifts.

## References

* J. Lurie, *Higher Topos Theory*, §3.2.2.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace SSet

variable {X B K Z : SSet.{u}} {q : X ⟶ B} {f : K ⊗ Z ⟶ B} {M : Set (K _⦋1⦌)}

namespace ihomFamily

/-- The functors in a family given by `g : K × W ⟶ X` preserve marked edges if and only if the
restrictions of `g` to the vertices of `W` do. -/
lemma preservesMarked_app_iff {W : SSet.{u}} {g : W ⟶ ihomFamily q f} {w : W _⦋0⦌} :
    PreservesMarked M (g.app _ w) ↔ ∀ ⦃k k' : K _⦋0⦌⦄ (e : Edge k k'), e.edge ∈ M →
      (e.map (CartesianMonoidalCategory.lift (𝟙 K) (const w) ≫ K ◁ g ≫ ev q f)).IsCoCartesian
        q := by
  rw [preservesMarked_iff]
  refine forall_congr' fun k ↦ forall_congr' fun k' ↦ forall_congr' fun e ↦
    imp_congr_right fun _ ↦ ?_
  have h : ((e.tensor (Edge.id (g.app _ w))).map (ev q f)).edge = (e.map
      (CartesianMonoidalCategory.lift (𝟙 K) (const w) ≫ K ◁ g ≫ ev q f)).edge := by
    have h₁ : CartesianMonoidalCategory.lift (𝟙 K) (const w) ≫ K ◁ g ≫ ev q f =
        CartesianMonoidalCategory.lift (𝟙 K) (const (g.app _ w)) ≫ ev q f := by
      rw [lift_whiskerLeft_assoc, const_comp]
    rw [h₁]
    exact congrArg ((ev q f).app _) (lift_id_const_app_one (g.app _ w) _).symm
  exact ⟨fun H ↦ H.of_edge_eq h, fun H ↦ H.of_edge_eq h.symm⟩

end ihomFamily

namespace markedFamily

open ihomFamily (ev evalAt PreservesMarked)

variable {W : SSet.{u}}

/-- The map to the family of functors which preserve marked edges defined by a map to the
parameters and a map on the product with the shape. -/
noncomputable def lift (z : W ⟶ Z) (g : K ⊗ W ⟶ X) (h : g ≫ q = K ◁ z ≫ f)
    (hg : ∀ (w : W _⦋0⦌) ⦃k k' : K _⦋0⦌⦄ (e : Edge k k'), e.edge ∈ M →
      (e.map (CartesianMonoidalCategory.lift (𝟙 K) (const w) ≫ g)).IsCoCartesian q) :
    W ⟶ markedFamily q f M :=
  Subcomplex.lift (ihomFamily.lift z g h) ((range_le_fullEnhancedSubcategory_iff _ _).2 fun w ↦
    ihomFamily.preservesMarked_app_iff.2 (by rw [ihomFamily.whiskerLeft_lift_ev]; exact hg w))

@[reassoc (attr := simp)]
lemma lift_ι (z : W ⟶ Z) (g : K ⊗ W ⟶ X) (h : g ≫ q = K ◁ z ≫ f)
    (hg : ∀ (w : W _⦋0⦌) ⦃k k' : K _⦋0⦌⦄ (e : Edge k k'), e.edge ∈ M →
      (e.map (CartesianMonoidalCategory.lift (𝟙 K) (const w) ≫ g)).IsCoCartesian q) :
    lift z g h hg ≫ ι q f M = ihomFamily.lift z g h :=
  Subcomplex.lift_ι _ _

lemma isCoCartesian_of_app (g : W ⟶ markedFamily q f M) (w : W _⦋0⦌) {k k' : K _⦋0⦌}
    (e : Edge k k') (he : e.edge ∈ M) : (e.map (CartesianMonoidalCategory.lift (𝟙 K) (const w) ≫
      K ◁ (g ≫ ι q f M) ≫ ev q f)).IsCoCartesian q :=
  ihomFamily.preservesMarked_app_iff.1
    ((mem_fullEnhancedSubcategory_obj_zero_iff _ _).1 (g.app _ w).property) e he

variable {z : Z _⦋0⦌}

variable (q f M z) in
/-- The evaluation of the functors in a fibre. -/
noncomputable def fiberEv : K ⊗ (fiber (ι q f M ≫ ihomFamily.π q f) z : SSet) ⟶ X :=
  K ◁ ((fiber (ι q f M ≫ ihomFamily.π q f) z).ι ≫ ι q f M) ≫ ev q f

lemma fiberEv_eq : fiberEv q f M z =
    K ◁ ((fiber (ι q f M ≫ ihomFamily.π q f) z).ι ≫ ι q f M) ≫ ev q f := (rfl)

@[reassoc]
lemma fiberEv_comp :
    fiberEv q f M z ≫ q = fst _ _ ≫ CartesianMonoidalCategory.lift (𝟙 K) (const z) ≫ f := by
  rw [fiberEv, Category.assoc, ihomFamily.ev_comp, ← MonoidalCategory.whiskerLeft_comp_assoc,
    Category.assoc, fiber.ι_comp, ← Category.assoc]
  congr 1

lemma isCoCartesian_fiberEv (w : (fiber (ι q f M ≫ ihomFamily.π q f) z : SSet) _⦋0⦌)
    {k k' : K _⦋0⦌} (e : Edge k k') (he : e.edge ∈ M) :
    (e.map (CartesianMonoidalCategory.lift (𝟙 K) (const w) ≫ fiberEv q f M z)).IsCoCartesian q :=
  isCoCartesian_of_app _ w e he

/-- A map to a fibre is determined by the functors which it defines. -/
lemma fiber_hom_ext {g g' : W ⟶ fiber (ι q f M ≫ ihomFamily.π q f) z}
    (h : K ◁ g ≫ fiberEv q f M z = K ◁ g' ≫ fiberEv q f M z) : g = g' := by
  rw [← cancel_mono (fiber (ι q f M ≫ ihomFamily.π q f) z).ι, ← cancel_mono (ι q f M)]
  refine ihomFamily.hom_ext ?_ ?_
  · rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, fiber.ι_comp, comp_const,
      comp_const]
  · simpa only [fiberEv, ← MonoidalCategory.whiskerLeft_comp_assoc, Category.assoc] using h

private lemma fiberLift_aux {g : K ⊗ W ⟶ X}
    (h : g ≫ q = fst _ _ ≫ CartesianMonoidalCategory.lift (𝟙 K) (const z) ≫ f) :
    g ≫ q = K ◁ const z ≫ f := by
  rw [h, ← Category.assoc]
  congr 1

/-- The map to a fibre defined by a family of functors. -/
noncomputable def fiberLift (g : K ⊗ W ⟶ X)
    (h : g ≫ q = fst _ _ ≫ CartesianMonoidalCategory.lift (𝟙 K) (const z) ≫ f)
    (hg : ∀ (w : W _⦋0⦌) ⦃k k' : K _⦋0⦌⦄ (e : Edge k k'), e.edge ∈ M →
      (e.map (CartesianMonoidalCategory.lift (𝟙 K) (const w) ≫ g)).IsCoCartesian q) :
    W ⟶ fiber (ι q f M ≫ ihomFamily.π q f) z :=
  fiber.lift (lift (const z) g (fiberLift_aux h) hg) _ _ (by
    rw [lift_ι_assoc, ihomFamily.lift_π])

@[reassoc (attr := simp)]
lemma whiskerLeft_fiberLift_fiberEv (g : K ⊗ W ⟶ X)
    (h : g ≫ q = fst _ _ ≫ CartesianMonoidalCategory.lift (𝟙 K) (const z) ≫ f)
    (hg : ∀ (w : W _⦋0⦌) ⦃k k' : K _⦋0⦌⦄ (e : Edge k k'), e.edge ∈ M →
      (e.map (CartesianMonoidalCategory.lift (𝟙 K) (const w) ≫ g)).IsCoCartesian q) :
    K ◁ fiberLift g h hg ≫ fiberEv q f M z = g := by
  rw [fiberEv, ← MonoidalCategory.whiskerLeft_comp_assoc, fiberLift, fiber.lift_ι_assoc, lift_ι,
    ihomFamily.whiskerLeft_lift_ev]

variable (q f M) in
/-- The evaluation of a fibre at a vertex of the shape. -/
noncomputable def fiberEval (k : K _⦋0⦌) {b : B _⦋0⦌} (h : f.app _ (k, z) = b) :
    (fiber (ι q f M ≫ ihomFamily.π q f) z : SSet) ⟶ fiber q b :=
  fiber.lift (CartesianMonoidalCategory.lift (const k) (𝟙 _) ≫ fiberEv q f M z) q b (by
    rw [Category.assoc, fiberEv_comp, lift_fst_assoc, const_comp]
    exact congrArg const ((congrArg (f.app _) (lift_id_const_app_zero z k)).trans h))

@[reassoc (attr := simp)]
lemma fiberEval_ι (k : K _⦋0⦌) {b : B _⦋0⦌} (h : f.app _ (k, z) = b) :
    fiberEval q f M k h ≫ (fiber q b).ι =
      CartesianMonoidalCategory.lift (const k) (𝟙 _) ≫ fiberEv q f M z :=
  fiber.lift_ι _ _ _ _

@[reassoc]
lemma fiberEval_ι_eq_evalAt (k : K _⦋0⦌) {b : B _⦋0⦌} (h : f.app _ (k, z) = b) :
    fiberEval q f M k h ≫ (fiber q b).ι =
      (fiber (ι q f M ≫ ihomFamily.π q f) z).ι ≫ ι q f M ≫ ihomFamily.evalAt q f k := by
  rw [fiberEval_ι, fiberEv, lift_whiskerLeft_assoc, Category.id_comp, ← Category.assoc,
    ihomFamily.comp_evalAt]

variable (q f z) in
/-- If all edges are marked, the fibres consist of coCartesian lifts. -/
noncomputable def fiberIsoCoCartesianLifts :
    (fiber (ι q f Set.univ ≫ ihomFamily.π q f) z : SSet) ≅
      coCartesianLifts q (CartesianMonoidalCategory.lift (𝟙 K) (const z) ≫ f) where
  hom := coCartesianLifts.homEquiv.symm ⟨fiberEv q f _ z, fiberEv_comp,
    fun w _ _ e ↦ isCoCartesian_fiberEv w e (Set.mem_univ _)⟩
  inv := fiberLift (coCartesianLifts.universal q _) coCartesianLifts.universal_comp
    fun w _ _ e _ ↦ coCartesianLifts.isCoCartesian_universal w e
  hom_inv_id := fiber_hom_ext (by
    rw [MonoidalCategory.whiskerLeft_comp_assoc, whiskerLeft_fiberLift_fiberEv,
      ← coCartesianLifts.homEquiv_coe, Equiv.apply_symm_apply, MonoidalCategory.whiskerLeft_id,
      Category.id_comp])
  inv_hom_id := coCartesianLifts.hom_ext (by
    rw [MonoidalCategory.whiskerLeft_comp_assoc, ← coCartesianLifts.homEquiv_coe,
      Equiv.apply_symm_apply, whiskerLeft_fiberLift_fiberEv, MonoidalCategory.whiskerLeft_id,
      Category.id_comp])

@[reassoc]
lemma fiberIsoCoCartesianLifts_hom_eval (k : K _⦋0⦌) {b : B _⦋0⦌} (h : f.app _ (k, z) = b) :
    (fiberIsoCoCartesianLifts q f z).hom ≫ coCartesianLifts.eval q k
      ((congrArg (f.app _) (lift_id_const_app_zero z k)).trans h) = fiberEval q f _ k h := by
  rw [← cancel_mono (fiber q b).ι, Category.assoc, coCartesianLifts.eval_ι, fiberEval_ι,
    comp_lift_assoc, comp_const, Category.comp_id]
  have h₁ : K ◁ (fiberIsoCoCartesianLifts q f z).hom ≫ coCartesianLifts.universal q _ =
      fiberEv q f _ z := by
    rw [← coCartesianLifts.homEquiv_coe, fiberIsoCoCartesianLifts, Equiv.apply_symm_apply]
  rw [← h₁, lift_whiskerLeft_assoc, Category.id_comp]

end markedFamily

end SSet
