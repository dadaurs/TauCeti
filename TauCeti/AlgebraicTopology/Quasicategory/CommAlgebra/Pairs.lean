/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.MarkedFunctorFamily
public import TauCeti.AlgebraicTopology.Quasicategory.SymmetricMonoidal
public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.SegalRestriction
public import TauCeti.CategoryTheory.Category.Pointed.WedgeSquare
import TauCeti.AlgebraicTopology.Quasicategory.CategoricalEquivalence.Retract
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.FamilyRestriction
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.RestrictionHomotopy
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.SegalComposition
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.SegalProduct
import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.NatTrans

/-!
# Pairs of commutative algebras

Let `q : X ⟶ N(Fin_*)` be a symmetric monoidal quasicategory. A pair `(A, B)` of commutative
algebras defines a functor on `Fin_* × Fin_*` over the wedge sum, whose value at `(m, n)` is the
object `(A, …, A, B, …, B)` of the fibre over `⟨m⟩ ∨ ⟨n⟩`. We show that this is an equivalence
between the pairs of commutative algebras and the functors on `Fin_* × Fin_*` over the wedge sum
which send pairs of inert maps to coCartesian edges. This is the statement that the coproduct of the
commutative operad with itself is given by the category of pairs of finite pointed sets.

## Main definitions

* `SSet.algebraFunctors`: the commutative algebras, as functors on `Fin_*`.
* `SSet.algebraPairs`: the functors on `Fin_* × Fin_*` over the wedge sum.
* `SSet.algebraDoubles`: the pairs of commutative algebras, indexed by a set with two elements.
* `SSet.algebraPairs.toDoubles`: the restriction to the two factors.

## Main results

* `SSet.algebraPairs.isCategoricalEquivalence_toDoubles`.

## References

* J. Lurie, *Higher Algebra*, §2.4.3 and Proposition 3.2.4.7.
-/

public section

universe u

open CategoryTheory Limits MorphismProperty MonoidalCategory CartesianMonoidalCategory Simplicial
  Opposite TauCeti TauCeti.MarkedFinPointed TauCeti.FinPointed

namespace SSet

/-- The set of the two factors. -/
abbrev twoFactors : SSet.{u} := (Functor.const SimplexCategoryᵒᵖ).obj (ULift.{u} Bool)

/-- The pairs of inert maps. -/
@[expose]
def pairInertEdges : Set ((nerve (FinPointed.{u} × FinPointed.{u})) _⦋1⦌) :=
  {e | (ComposableArrows.hom e).1.IsInert ∧ (ComposableArrows.hom e).2.IsInert}

/-- The identity of `N(Fin_*)` as a family of maps with trivial parameters. -/
@[expose]
def algebraShape : nerve FinPointed.{u} ⊗ Δ[0] ⟶ nerve FinPointed.{u} := fst _ _

/-- The inert maps of finite pointed sets. -/
@[expose]
def algebraInertEdges : Set ((nerve FinPointed.{u}) _⦋1⦌) :=
  {e | (ComposableArrows.hom e).IsInert}

/-- The wedge sum as a family of maps to `N(Fin_*)`, with trivial parameters. -/
@[expose]
def wedgeShape : nerve (FinPointed.{u} × FinPointed.{u}) ⊗ Δ[0] ⟶ nerve FinPointed.{u} :=
  nerveMap wedge ▷ _ ≫ algebraShape

/-- The projection of two copies of `N(Fin_*)` to `N(Fin_*)`, with trivial parameters. -/
@[expose]
def doubleShape : (twoFactors.{u} ⊗ nerve FinPointed.{u}) ⊗ Δ[0] ⟶ nerve FinPointed.{u} :=
  fst _ _ ≫ snd _ _

/-- The inert maps in the two copies of `N(Fin_*)`. -/
@[expose]
def doubleInertEdges : Set ((twoFactors.{u} ⊗ nerve FinPointed.{u} : SSet.{u}) _⦋1⦌) :=
  {e | (ComposableArrows.hom e.2).IsInert}

/-- The inclusion of the two axes in `Fin_* × Fin_*`. -/
@[expose]
def axes : twoFactors.{u} ⊗ nerve FinPointed.{u} ⟶ nerve (FinPointed.{u} × FinPointed.{u}) where
  app _ := ↾fun p ↦ p.2 ⋙ wedgeLeg p.1

lemma doubleShape_eq : doubleShape.{u} = axes ▷ _ ≫ wedgeShape := by
  refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
  exact (congrArg (fun k ↦ (x.1.2 : (nerve FinPointed.{u}).obj n) ⋙ k)
    (wedgeLeg_comp_wedge x.1.1)).symm

lemma axes_mem {e : (twoFactors.{u} ⊗ nerve FinPointed.{u} : SSet.{u}) _⦋1⦌}
    (he : e ∈ doubleInertEdges) : axes.app _ e ∈ pairInertEdges :=
  isInert_wedgeSquare_map _ he he

variable {X : SSet.{u}} (q : X ⟶ nerve FinPointed.{u})

/-- The commutative algebras in the total space of `q`, as a family of functors with trivial
parameters. -/
noncomputable abbrev algebraFunctors : SSet.{u} := markedFamily q algebraShape algebraInertEdges

/-- The functors on `Fin_* × Fin_*` over the wedge sum which send pairs of inert maps to coCartesian
edges. -/
noncomputable abbrev algebraPairs : SSet.{u} := markedFamily q wedgeShape pairInertEdges

/-- The pairs of commutative algebras. -/
noncomputable abbrev algebraDoubles : SSet.{u} := markedFamily q doubleShape doubleInertEdges

namespace algebraPairs

/-- The restriction to the two factors. -/
noncomputable abbrev toDoubles : algebraPairs q ⟶ algebraDoubles q :=
  markedFamily.restr q axes doubleShape_eq fun _ h ↦ axes_mem h

private abbrev Q : Type u := ULift.{u} Bool × ULift.{u} Bool

private abbrev F₂ : SSet.{u} := nerve (FinPointed.{u} × FinPointed.{u})

private abbrev v (i : ULift.{u} Bool) : (nerve Q.{u}) _⦋0⦌ := nerveEquiv.symm (corner i)

private abbrev v₀ : (nerve Q.{u}) _⦋0⦌ := nerveEquiv.symm (.up false, .up false)

private noncomputable def σ : F₂.{u} ⊗ nerve Q.{u} ⟶ F₂ where
  app _ := ↾fun p ↦ p.1.prod' p.2 ⋙ wedgeSquare

private noncomputable abbrev ρ : F₂.{u} ⟶ F₂ ⊗ nerve Q.{u} := lift (𝟙 _) (const v₀)

private lemma ρ_σ : ρ.{u} ≫ σ = 𝟙 _ := by
  rfl

private noncomputable def t : F₂.{u} ⊗ twoFactors.{u} ⟶ twoFactors ⊗ nerve FinPointed.{u} where
  app _ := ↾fun p ↦ (p.2, p.1 ⋙ wedgeProj p.2)

private lemma t_axes : t.{u} ≫ axes = F₂ ◁ points v ≫ σ := by
  refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
  refine .trans ?_ (congrArg (fun y ↦ (σ.app n (x.1, y) : F₂.{u}.obj n)) (points_app v n _)).symm
  exact (congrArg (fun k ↦ (x.1 : F₂.{u}.obj n) ⋙ k) (sectL_corner_comp_wedgeSquare x.2)).symm

private noncomputable def r : twoFactors.{u} ⊗ nerve FinPointed.{u} ⟶ F₂ ⊗ twoFactors where
  app _ := ↾fun p ↦ (p.2 ⋙ wedgeLeg p.1, p.1)

private lemma r_t : r.{u} ≫ t = 𝟙 _ := by
  refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
  exact Prod.ext rfl (congrArg (fun k ↦ (x.2 : (nerve FinPointed.{u}).obj n) ⋙ k)
    (wedgeLeg_comp_wedgeProj x.1))

private noncomputable def isInitialQ : IsInitial ((.up false, .up false) : Q.{u}) :=
  IsInitial.ofUniqueHom (fun x ↦ (homOfLE (Bool.false_le x.1.down),
    homOfLE (Bool.false_le x.2.down))) fun _ _ ↦
      Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)

/-- The homotopy moving the vertex of the square to the corners. -/
private noncomputable def H : Homotopy (axes.{u} ≫ ρ) (r ≫ F₂ ◁ points v) :=
  .mk' (lift (fst _ _ ≫ axes)
      ((fst _ _ ≫ points v) ▷ _ ≫ isInitialQ.nerveContraction.h))
    (by
      refine CartesianMonoidalCategory.hom_ext _ _ rfl ?_
      rw [Category.assoc, lift_snd, ι₀_comp_assoc]
      exact (congrArg ((fst _ _ ≫ points v) ≫ ·) isInitialQ.nerveContraction.h₀).trans
        (comp_const _ _)) (by
      refine CartesianMonoidalCategory.hom_ext _ _ rfl ?_
      rw [Category.assoc, lift_snd, ι₁_comp_assoc, isInitialQ.nerveContraction.h₁]
      rfl)

private lemma H_σ : H.{u}.h ≫ σ = fst _ _ ≫ axes := by
  refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
  obtain ⟨⟨n⟩⟩ := n
  refine prod'_wedgeLeg_comp_wedgeSquare x.1.1 x.1.2 _ fun k ↦ ?_
  have h := isInitialQ.nerveContraction_h_app_obj
    (((fst _ _ ≫ points v) ▷ Δ[1]).app (op ⦋n⦌) x) k
  refine (congrArg (fun a ↦ Nonempty (a ⟶ corner x.1.1)) h).mpr ?_
  split_ifs
  · exact ⟨toCorner _⟩
  · exact ⟨eqToHom (congrArg (fun y : (nerve Q.{u}).obj (op ⦋n⦌) ↦ y.obj k)
      (points_app v _ x.1.1))⟩

private noncomputable def M : Set ((F₂.{u} ⊗ nerve Q.{u} : SSet.{u}) _⦋1⦌) :=
  {e | e.1 ∈ pairInertEdges}

private noncomputable def M' : Set ((F₂.{u} ⊗ twoFactors.{u} : SSet.{u}) _⦋1⦌) :=
  {e | e.1 ∈ pairInertEdges}

private lemma edge_id_mem (a : F₂.{u} _⦋0⦌) : (Edge.id a).edge ∈ pairInertEdges := by
  have h : ComposableArrows.hom ((Edge.id a).edge : F₂.{u} _⦋1⦌) = 𝟙 _ := a.map_id _
  change (ComposableArrows.hom ((Edge.id a).edge : F₂.{u} _⦋1⦌)).1.IsInert ∧ _
  rw [h]
  exact ⟨(inert_iff _).1 (inert.id_mem _), (inert_iff _).1 (inert.id_mem _)⟩

private lemma component_H_mem (k : (twoFactors.{u} ⊗ nerve FinPointed.{u} : SSet.{u}) _⦋0⦌) :
    (H.component k).edge ∈ M.{u} := by
  have h : ((H.component k).edge : (F₂.{u} ⊗ nerve Q.{u} : SSet.{u}) _⦋1⦌).1 =
      (Edge.id (axes.app _ k)).edge := by
    rw [Homotopy.component_edge]
    refine .trans ?_ (const_app_one (W := Δ[1]) (axes.app _ k) (yonedaEquiv (𝟙 _)))
    rfl
  change _ ∈ pairInertEdges
  rw [h]
  exact edge_id_mem _

private lemma σ_mem {e : (F₂.{u} ⊗ nerve Q.{u} : SSet.{u}) _⦋1⦌} (he : e ∈ M) :
    σ.app _ e ∈ pairInertEdges :=
  isInert_wedgeSquare_map _ he.1 he.2

private lemma t_mem {e : (F₂.{u} ⊗ twoFactors.{u} : SSet.{u}) _⦋1⦌} (he : e ∈ M') :
    t.app _ e ∈ doubleInertEdges := by
  obtain ⟨e, ⟨_ | _⟩⟩ := e
  · exact he.1
  · exact he.2

private noncomputable abbrev Y : SSet.{u} := markedFamily q (σ ▷ _ ≫ wedgeShape) M

private noncomputable abbrev Y' : SSet.{u} :=
  markedFamily q ((F₂ ◁ points v) ▷ _ ≫ σ ▷ _ ≫ wedgeShape) M'

private noncomputable abbrev toCorners : Y q ⟶ Y' q :=
  markedFamily.restr q (F₂ ◁ points v) rfl fun _ h ↦ h

private lemma shape_corners : (F₂.{u} ◁ points v) ▷ _ ≫ σ ▷ _ ≫ wedgeShape =
    t ▷ _ ≫ doubleShape := by
  rw [doubleShape_eq, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, t_axes]

private noncomputable abbrev fromDoubles : algebraDoubles q ⟶ Y' q :=
  markedFamily.restr q t shape_corners fun _ h ↦ t_mem h

/-- Restriction to the two corners is a trivial fibration. -/
private lemma rlp_toCorners [SymmetricMonoidal q] :
    (monomorphisms SSet.{u}).rlp (toCorners q) := by
  have hq : IsSegal q := SymmetricMonoidal.isSegal
  have : CoCartesianFibration q := SymmetricMonoidal.toCoCartesianFibration
  let hx := isInitialQ.{u}
  refine markedFamily.rlp_restr_whiskerLeft_points hx.nerveContraction.h hx.nerveContraction.h₀
    hx.nerveContraction.h₁ hx.lift_const_nerveContraction_h
    (nerveEquiv.symm.injective.comp corner_injective) (fun i ↦ nerve.edgeMk (toCorner i))
    (fun a z ↦ ?_) (fun a _ _ _ ↦ ?_) (fun _ h ↦ h) fun _ _ _ _ _ _ he ↦ .inr fun _ ↦ he
  · obtain ⟨n, rfl⟩ := nerveEquiv.symm.surjective a
    refine (hq.isSegalAlong_of_isInert (wedgeSplit n) (isInert_wedgeSplit n)
      (existsUnique_wedgeSplit n)).congr (nerveEquiv.injective rfl) fun i ↦ ?_
    refine ComposableArrows.ext₁ rfl rfl ?_
    refine .trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    rfl
  · exact edge_id_mem a

private noncomputable abbrev toY : algebraPairs q ⟶ Y q :=
  markedFamily.restr q σ rfl fun _ h ↦ σ_mem h

private lemma shape_ρ : wedgeShape.{u} = ρ ▷ _ ≫ σ ▷ _ ≫ wedgeShape := by
  rw [← comp_whiskerRight_assoc, ρ_σ, id_whiskerRight, Category.id_comp]

private noncomputable abbrev fromY : Y q ⟶ algebraPairs q :=
  markedFamily.restr q ρ shape_ρ fun _ h ↦ h

private lemma toY_fromY : toY q ≫ fromY q = 𝟙 _ :=
  (markedFamily.restr_restr (j'' := 𝟙 _) _ _ ρ_σ rfl shape_ρ
    (by rw [id_whiskerRight, Category.id_comp]) _ _ fun _ h ↦ h).trans
    (markedFamily.restr_id _ _)

private lemma toY_toCorners : toY q ≫ toCorners q = toDoubles q ≫ fromDoubles q :=
  (markedFamily.restr_restr (j'' := F₂ ◁ points v ≫ σ) _ _ rfl rfl rfl
    (by rw [comp_whiskerRight, Category.assoc]) _ _ fun _ h ↦ σ_mem h).trans
    (markedFamily.restr_restr (j'' := F₂ ◁ points v ≫ σ) _ _ t_axes doubleShape_eq shape_corners
      (by rw [comp_whiskerRight, Category.assoc]) _ _ fun _ h ↦ σ_mem h).symm

private lemma shape_r : doubleShape.{u} =
    (r ≫ F₂ ◁ points v) ▷ _ ≫ σ ▷ _ ≫ wedgeShape := by
  rw [← comp_whiskerRight_assoc, Category.assoc, ← t_axes, ← Category.assoc, r_t,
    Category.id_comp, doubleShape_eq]

private lemma equivalentFunctors_fst_snd [CoCartesianFibration q] :
    EquivalentFunctors (pullback.snd (toCorners q) (fromDoubles q))
      ((pullback.fst (toCorners q) (fromDoubles q) ≫ fromY q) ≫ toDoubles q) := by
  have h₁ : pullback.snd (toCorners q) (fromDoubles q) = pullback.fst _ _ ≫
      markedFamily.restr q (r ≫ F₂ ◁ points v) shape_r fun _ h ↦ axes_mem h := by
    have h : markedFamily.restr q (r ≫ F₂ ◁ points v) shape_r (fun _ h ↦ axes_mem h) =
        toCorners q ≫ markedFamily.restr q r
          (by rw [shape_r, comp_whiskerRight, Category.assoc]) fun _ h ↦ axes_mem h :=
      (markedFamily.restr_restr _ _ rfl _ _ _ _ _ _).symm
    rw [h, pullback.condition_assoc]
    refine (Category.comp_id _).symm.trans (congrArg (pullback.snd _ _ ≫ ·) ?_)
    exact ((markedFamily.restr_restr (j'' := 𝟙 _) _ _ r_t _ _
      (by rw [id_whiskerRight, Category.id_comp]) _ _ fun _ h ↦ h).trans
        (markedFamily.restr_id _ _)).symm
  have h₂ : fromY q ≫ toDoubles q = markedFamily.restr q (axes ≫ ρ)
      (by rw [doubleShape_eq, comp_whiskerRight, Category.assoc, ← shape_ρ])
        fun _ h ↦ axes_mem h :=
    markedFamily.restr_restr _ _ rfl _ _ _ _ _ _
  rw [Category.assoc, h₂, h₁]
  refine EquivalentFunctors.comp_left (.symm ?_) _
  refine markedFamily.equivalentFunctors_restr H ?_ component_H_mem _ _ _ _
  rw [doubleShape_eq, ← comp_whiskerRight_assoc, H_σ, comp_whiskerRight, Category.assoc]

private noncomputable abbrev P : SSet.{u} := pullback (toCorners q) (fromDoubles q)

private lemma rlp_snd [SymmetricMonoidal q] : (monomorphisms SSet.{u}).rlp
    (pullback.snd (toCorners q) (fromDoubles q)) :=
  MorphismProperty.pullback_snd _ _ (rlp_toCorners q)

/-- **Pairs of commutative algebras are functors on pairs of finite pointed sets.** -/
theorem isCategoricalEquivalence_toDoubles [SymmetricMonoidal q] :
    QCat.IsCategoricalEquivalence (X := ⟨algebraPairs q, inferInstance⟩)
      (Y := ⟨algebraDoubles q, inferInstance⟩) (ObjectProperty.homMk (toDoubles q)) := by
  have : CoCartesianFibration q := SymmetricMonoidal.toCoCartesianFibration
  have := (CategoricalFibration.of_rlp_monomorphisms (rlp_snd q)).toInnerFibration
  have : (P q).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd (toCorners q) (fromDoubles q))
  have hP := QCat.IsCategoricalEquivalence.of_rlp_monomorphisms (X := ⟨P q, inferInstance⟩)
    (Y := ⟨algebraDoubles q, inferInstance⟩) (p := ObjectProperty.homMk (pullback.snd _ _))
    (rlp_snd q)
  obtain ⟨α, hα⟩ := EquivalentFunctors.iff_exists_edge.1 (equivalentFunctors_fst_snd q)
  have hP' := hP.of_isEquivalence (X := ⟨P q, inferInstance⟩)
    (Y := ⟨algebraDoubles q, inferInstance⟩) (g := ObjectProperty.homMk
    ((pullback.fst (toCorners q) (fromDoubles q) ≫ fromY q) ≫ toDoubles q)) α hα
  refine QCat.IsCategoricalEquivalence.of_comp_of_section (X := ⟨algebraPairs q, inferInstance⟩)
    (Y := ⟨P q, inferInstance⟩) (Z := ⟨algebraDoubles q, inferInstance⟩)
    (s := ObjectProperty.homMk (pullback.lift (toY q) (toDoubles q) (toY_toCorners q)))
    (r := ObjectProperty.homMk (pullback.fst _ _ ≫ fromY q)) ?_ hP'
  refine ObjectProperty.hom_ext _ ?_
  exact (pullback.lift_fst_assoc _ _ _ _).trans (toY_fromY q)

end algebraPairs

end SSet
