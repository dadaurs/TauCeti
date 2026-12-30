/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.SegalCondition
public import TauCeti.AlgebraicTopology.Quasicategory.MarkedFunctorFamily
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Families
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.FamilyFiber
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.FamilyRestriction
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.FiberwiseCriterion
import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.EquivalentFunctors
import TauCeti.AlgebraicTopology.Quasicategory.Product

/-!
# CoCartesian lifts of cones over Segal decompositions

Let `q : X ⟶ B` be a coCartesian fibration, `K` a simplicial set which contracts onto a vertex `v₀`,
and `f : K × Z ⟶ B` a family of maps. Let `e i : v₀ ⟶ v i` be edges of `K` such that for each `z`
the fibre of `q` over `f(v₀, z)` is the product of the fibres over the `f(v i, z)` by transport
along the edges `f(e i, z)`. Then the functors `K ⟶ X` over `f(-, z)` which send all edges to
coCartesian edges are determined by their values at the vertices `v i`: restriction to these
vertices is a trivial fibration of families over `Z`.

## Main definitions

* `SSet.points v`: the inclusion of a family of vertices, as a map from a discrete simplicial set.

## Main results

* `SSet.markedFamily.rlp_restr_points`: the restriction to the vertices `v i` is a trivial
  fibration.

## References

* J. Lurie, *Higher Algebra*, Definition 2.0.0.7.
-/

public section

universe u

open CategoryTheory Limits MorphismProperty MonoidalCategory CartesianMonoidalCategory Simplicial
  Opposite

namespace SSet

variable {X B K Z : SSet.{u}} {J : Type u}

/-- The map from a discrete simplicial set given by a family of vertices. -/
def points (v : J → K _⦋0⦌) : (Functor.const SimplexCategoryᵒᵖ).obj J ⟶ K where
  app n := ↾fun i ↦ K.map (n.unop.const _ 0).op (v i)
  naturality m n g := by
    ext i
    dsimp
    rw [← CategoryTheory.comp_apply, ← Functor.map_comp]
    rfl

lemma points_app (v : J → K _⦋0⦌) (n : SimplexCategoryᵒᵖ) (i : J) :
    (points v).app n i = K.map (n.unop.const _ 0).op (v i) := (rfl)

@[simp]
lemma points_app_zero (v : J → K _⦋0⦌) (i : J) : (points v).app (op ⦋0⦌) i = v i := by
  rw [points_app, Subsingleton.elim (⦋0⦌.const ⦋0⦌ 0) (𝟙 _)]
  simp

lemma mono_points {v : J → K _⦋0⦌} (hv : Function.Injective v) : Mono (points v) := by
  have (n : SimplexCategoryᵒᵖ) : Mono ((points v).app n) := by
    rw [mono_iff_injective]
    intro i j h
    have h' := congrArg (K.map (⦋0⦌.const n.unop 0).op) h
    rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply] at h'
    rwa [points_app_zero, points_app_zero, hv.eq_iff] at h'
  exact NatTrans.mono_of_mono_app _

namespace markedFamily

open ihomFamily (evalAt)

variable {q : X ⟶ B} {f : K ⊗ Z ⟶ B} {v : J → K _⦋0⦌} {z : Z _⦋0⦌}

variable (q f v z) in
private noncomputable def pointsEv :
    (Functor.const SimplexCategoryᵒᵖ).obj J ⊗ (∏ᶜ fun i ↦ (fiber q (f.app _ (v i, z)) : SSet)) ⟶
      X where
  app n := ↾fun p ↦ (Pi.π (fun i ↦ (fiber q (f.app _ (v i, z)) : SSet)) p.1 ≫
    (fiber q (f.app _ (v p.1, z))).ι).app n p.2
  naturality m n g := by
    ext p
    exact NatTrans.naturality_apply (Pi.π (fun i ↦ (fiber q (f.app _ (v i, z)) : SSet)) p.1 ≫
      (fiber q (f.app _ (v p.1, z))).ι) g p.2

private lemma lift_const_pointsEv (i : J) :
    CartesianMonoidalCategory.lift
      (const (X := ∏ᶜ fun i ↦ (fiber q (f.app _ (v i, z)) : SSet))
        (Y := (Functor.const SimplexCategoryᵒᵖ).obj J) i) (𝟙 _) ≫ pointsEv q f v z =
      Pi.π (fun i ↦ (fiber q (f.app _ (v i, z)) : SSet)) i ≫
        (fiber q (f.app _ (v i, z))).ι := rfl

private lemma pointsEv_comp : pointsEv q f v z ≫ q = fst _ _ ≫
    CartesianMonoidalCategory.lift (𝟙 _) (const z) ≫ points v ▷ Z ≫ f := by
  ext n p
  have h : (Pi.π (fun i ↦ (fiber q (f.app _ (v i, z)) : SSet)) p.1 ≫
      (fiber q (f.app _ (v p.1, z))).ι) ≫ q = const (f.app _ (v p.1, z)) := by
    rw [Category.assoc, fiber.ι_comp, comp_const]
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app h n) p.2).trans
    (NatTrans.naturality_apply f (n.unop.const _ 0).op
      ((v p.1, z) : (K ⊗ Z : SSet) _⦋0⦌)).symm

variable (f z) in
private lemma points_whiskerRight_app (v : J → K _⦋0⦌) (i : J) :
    (points v ▷ Z ≫ f).app (op ⦋0⦌) (i, z) = f.app _ (v i, z) :=
  congrArg (fun k ↦ f.app (op ⦋0⦌) (k, z)) (points_app_zero v i)

variable (q f v z) in
private noncomputable def pointsHom :
    (fiber (markedFamily.ι q (points v ▷ Z ≫ f) ∅ ≫ ihomFamily.π q _) z : SSet) ⟶
      ∏ᶜ fun i ↦ (fiber q (f.app _ (v i, z)) : SSet) :=
  Pi.lift fun i ↦ fiberEval q _ _ i (points_whiskerRight_app f z v i)

private lemma pointsHom_π (i : J) : pointsHom q f v z ≫ Pi.π _ i =
    fiberEval q _ _ i (points_whiskerRight_app f z v i) :=
  Pi.lift_comp_π _ _

variable (q f v z) in
private noncomputable def pointsInv : (∏ᶜ fun i ↦ (fiber q (f.app _ (v i, z)) : SSet)) ⟶
    (fiber (markedFamily.ι q (points v ▷ Z ≫ f) ∅ ≫ ihomFamily.π q _) z : SSet) :=
  fiberLift (pointsEv q f v z) pointsEv_comp fun _ _ _ _ h ↦ h.elim

private lemma whiskerLeft_pointsInv : (Functor.const SimplexCategoryᵒᵖ).obj J ◁ pointsInv q f v z ≫
    fiberEv q (points v ▷ Z ≫ f) ∅ z = pointsEv q f v z :=
  whiskerLeft_fiberLift_fiberEv _ _ _

private lemma whiskerLeft_pointsHom : (Functor.const SimplexCategoryᵒᵖ).obj J ◁ pointsHom q f v z ≫
    pointsEv q f v z = fiberEv q (points v ▷ Z ≫ f) ∅ z := by
  refine NatTrans.ext (funext fun n ↦ ?_)
  ext p
  have h : pointsHom q f v z ≫ Pi.π _ p.1 ≫ (fiber q (f.app _ (v p.1, z))).ι =
      CartesianMonoidalCategory.lift (const p.1) (𝟙 _) ≫ fiberEv q (points v ▷ Z ≫ f) ∅ z := by
    rw [← Category.assoc, pointsHom_π, fiberEval_ι]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h n) p.2

private lemma isIso_pointsHom : IsIso (pointsHom q f v z) := by
  refine ⟨pointsInv q f v z, fiber_hom_ext ?_, Pi.hom_ext _ _ fun i ↦ ?_⟩
  · rw [MonoidalCategory.whiskerLeft_comp_assoc, whiskerLeft_pointsInv, whiskerLeft_pointsHom,
      MonoidalCategory.whiskerLeft_id, Category.id_comp]
  · rw [Category.assoc, pointsHom_π, Category.id_comp, ← cancel_mono (fiber q _).ι,
      Category.assoc, fiberEval_ι, ← lift_const_pointsEv i, comp_lift_assoc, comp_const,
      Category.comp_id, ← whiskerLeft_pointsInv, lift_whiskerLeft_assoc, Category.id_comp]

/-- **Functors on a cone over a Segal decomposition.** Let `c` be a contraction of `K` onto a
vertex `v₀`, and let `e i : v₀ ⟶ v i` be edges such that `q` satisfies the Segal condition along the
edges `f(e i, z)` for every vertex `z` of `Z`. Then the functors which send all edges to
coCartesian edges are determined by their values at the vertices `v i`. -/
theorem rlp_restr_points [B.Quasicategory] [Z.Quasicategory] [CoCartesianFibration q]
    {v₀ : K _⦋0⦌} (c : K ⊗ Δ[1] ⟶ K) (hc₀ : ι₀ ≫ c = const v₀) (hc₁ : ι₁ ≫ c = 𝟙 _)
    (hc : CartesianMonoidalCategory.lift (const v₀) (𝟙 Δ[1]) ≫ c = const v₀)
    (hv : Function.Injective v) (e : ∀ i, Edge v₀ (v i))
    (h : ∀ z : Z _⦋0⦌, IsSegalAlong q fun i ↦ ((e i).tensor (Edge.id z)).map f) :
    (monomorphisms SSet.{u}).rlp (restr q (f := f) (points v) rfl (M := Set.univ) (M' := ∅)
      fun _ h ↦ h.elim) := by
  have := mono_points hv
  set t := restr q (f := f) (points v) rfl (M := Set.univ) (M' := ∅) fun _ h ↦ h.elim with ht
  have htπ : t ≫ markedFamily.ι q _ _ ≫ ihomFamily.π q _ =
      markedFamily.ι q f _ ≫ ihomFamily.π q f := by
    rw [ht, restr_ι_assoc, ihomFamily.restr_π]
  have hev (i : J) : t ≫ markedFamily.ι q _ _ ≫ ihomFamily.evalAt q (points v ▷ Z ≫ f) i =
      markedFamily.ι q f _ ≫ ihomFamily.evalAt q f (v i) := by
    rw [ht, restr_ι_assoc]
    congr 1
    rw [ihomFamily.comp_evalAt, ihomFamily.evalAt_eq, ← points_app_zero v i, ← const_comp]
    have h₁ := congrArg (CartesianMonoidalCategory.lift (const i) (𝟙 _) ≫ ·)
      (ihomFamily.whiskerLeft_restr_ev (q := q) (f := f) (points v) rfl)
    rwa [lift_whiskerLeft_assoc, Category.id_comp, lift_whiskerRight_assoc] at h₁
  have hfib (z : Z _⦋0⦌) : QCat.IsCategoricalEquivalence (X := ⟨fiber _ z, inferInstance⟩)
      (Y := ⟨fiber _ z, inferInstance⟩) (ObjectProperty.homMk (fiber.map t htπ z)) := by
    let T (i : J) : CoCartesianTransport q (((e i).tensor (Edge.id z)).map f) :=
      (CoCartesianFibration.exists_transport q _).some
    let E : (fiber (markedFamily.ι q f Set.univ ≫ ihomFamily.π q f) z : SSet) ⟶
        ∏ᶜ fun i ↦ (fiber q (f.app _ (v i, z)) : SSet) :=
      Pi.lift fun i ↦ fiberEval q f _ (v i) rfl
    have hE : fiber.map t htπ z ≫ pointsHom q f v z = E := by
      refine Pi.hom_ext _ _ fun i ↦ ?_
      rw [Category.assoc, pointsHom_π, Pi.lift_comp_π, ← cancel_mono (fiber q _).ι, Category.assoc,
        fiberEval_ι_eq_evalAt, fiberEval_ι_eq_evalAt, fiber.map_ι_assoc, hev]
    have h₀ : QCat.IsCategoricalEquivalence
        (X := ⟨fiber (markedFamily.ι q f Set.univ ≫ ihomFamily.π q f) z, inferInstance⟩)
        (Y := ⟨fiber q (f.app _ (v₀, z)), inferInstance⟩)
        (ObjectProperty.homMk (fiberEval q f _ v₀ rfl)) := by
      refine .of_rlp_monomorphisms ?_
      change (monomorphisms SSet.{u}).rlp (fiberEval q f _ v₀ rfl)
      rw [← fiberIsoCoCartesianLifts_hom_eval]
      exact comp_mem _ _ _ (rlp_of_isIso _ _) (coCartesianLifts.rlp_eval c hc₀ hc₁ hc _)
    have hET : EquivalentFunctors (fiberEval q f Set.univ v₀ rfl ≫
        CoCartesianTransport.piFunctor T) E := by
      refine EquivalentFunctors.iff_exists_edge.2 (exists_isEquivalence_of_forall_comp_π fun i ↦ ?_)
      rw [Category.assoc, CoCartesianTransport.piFunctor_π, Pi.lift_comp_π,
        ← fiberIsoCoCartesianLifts_hom_eval, ← fiberIsoCoCartesianLifts_hom_eval, Category.assoc]
      exact EquivalentFunctors.iff_exists_edge.1 (EquivalentFunctors.comp_left
        (EquivalentFunctors.iff_exists_edge.2
          (coCartesianLifts.exists_isEquivalence_eval (e i)
            (congrArg (f.app _) (lift_id_const_app_one z (e i).edge)) _ _ (T i))) _)
    obtain ⟨α, hα⟩ := EquivalentFunctors.iff_exists_edge.1 hET
    have h₁ := (h₀.comp ((h z).isCategoricalEquivalence_piFunctor T)).of_isEquivalence α hα
    refine QCat.IsCategoricalEquivalence.of_comp_right
      (X := ⟨fiber (markedFamily.ι q f Set.univ ≫ ihomFamily.π q f) z, inferInstance⟩)
      (Y := ⟨fiber (markedFamily.ι q (points v ▷ Z ≫ f) ∅ ≫ ihomFamily.π q _) z, inferInstance⟩)
      (Z := ⟨∏ᶜ fun i ↦ (fiber q (f.app _ (v i, z)) : SSet), inferInstance⟩)
      (g := ObjectProperty.homMk (pointsHom q f v z)) ?_ ?_
    · have := isIso_pointsHom (q := q) (f := f) (v := v) (z := z)
      refine .of_rlp_monomorphisms (rlp_of_isIso _ (pointsHom q f v z))
    · have h₂ : (ObjectProperty.homMk (fiber.map t htπ z) :
          (⟨fiber (markedFamily.ι q f Set.univ ≫ ihomFamily.π q f) z, inferInstance⟩ : QCat) ⟶
          ⟨fiber (markedFamily.ι q (points v ▷ Z ≫ f) ∅ ≫ ihomFamily.π q _) z, inferInstance⟩) ≫
          (ObjectProperty.homMk (pointsHom q f v z) : _ ⟶
            ⟨∏ᶜ fun i ↦ (fiber q (f.app _ (v i, z)) : SSet), inferInstance⟩) =
          ObjectProperty.homMk E := ObjectProperty.hom_ext _ hE
      rw [h₂]
      exact h₁
  refine rlp_monomorphisms_of_isWeakHomotopyEquivalence_fiber_map t htπ (fun G G' φ hφ ↦ ?_)
    (fun z x y ↦ (hfib z).isWeakHomotopyEquivalence_rightMappingSpace_map x y) fun G ↦ ?_
  · refine (isCoCartesian_iff_forall_evalAt _).2 fun i ↦
      ((isCoCartesian_iff_forall_evalAt φ).1 hφ (v i)).of_edge_eq ?_
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app (hev i) _) φ.edge).symm
  · let G₁ := fiber.basePoint (markedFamily.ι q (points v ▷ Z ≫ f) ∅ ≫ ihomFamily.π q _)
      (x := G) rfl
    obtain ⟨G₀, e₀, he₀⟩ := (hfib _).exists_isEquivalence G₁
    let e₁ : Edge (t.app _ G₀.val) G := Edge.mk (e₀.map (fiber _ _).ι).edge
      ((Edge.src_eq (e₀.map (fiber _ _).ι)).trans (fiber.coe_map_app t htπ _ G₀))
      ((Edge.tgt_eq _).trans (fiber.ι_app_basePoint _ rfl))
    obtain ⟨G', φ, -, hφ⟩ := CategoricalFibration.exists_isEquivalence_lift (p := t) G₀.val e₁
      ((Edge.isEquivalence_iff_of_edge_eq (e := e₀.map (fiber _ _).ι) (e' := e₁) rfl).1
        (he₀.map _))
    refine ⟨G', ?_⟩
    rw [← (φ.map t).tgt_eq, Edge.map_edge, hφ, e₁.tgt_eq]

end markedFamily

end SSet
