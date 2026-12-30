/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.ModuleFamily.FunctorialityOver
public import TauCeti.AlgebraicTopology.Quasicategory.ModuleFamily.UnitModules
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.FamilyRestriction
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.FiberLimit
import TauCeti.AlgebraicTopology.Quasicategory.CommAlgebra.Sections
import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.FiberwiseRealizations
import TauCeti.AlgebraicTopology.Quasicategory.Comma.Edge
import TauCeti.AlgebraicTopology.Quasicategory.ModuleFamily.SelfSection

/-!
# The canonical functor from `C` to `Mod_A(C)`

Let `A` be a commutative algebra in a symmetric monoidal quasicategory `C` with fibrewise
realizations. The functor `F : C ⟶ Mod_A(C)`, `x ↦ A ⊗ x`, is symmetric monoidal and preserves
realizations. The unit of `Mod_A(C)` is `A`, as a commutative algebra, and the multiplication of `A`
gives a map `F A = A ⊗ A ⟶ A` of commutative algebras in `Mod_A(C)`. It is adjunct to the identity
of `A`.

## Main definitions

* `SSet.modulesOver.freeFunctor`: the symmetric monoidal functor `C ⟶ Mod_A(C)`.
* `SSet.modulesOver.unitAlgebra`: the unit algebra of `Mod_A(C)`.

## Main results

* `SSet.modulesOver.preservesFiberwiseRealizations_freeFunctor`
* `SSet.modulesOver.isUnit_unitAlgebra`
* `SSet.modulesOver.exists_algebraMap`: the map `A ⊗ A ⟶ A`.

## References

* J. Lurie, *Higher Algebra*, Sections 4.5.3 and 4.8.5.
* P. Scholze, *Geometry and Higher Category Theory*, Lecture III, Theorem 3.11.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite TauCeti
  TauCeti.MarkedFinPointed SSet.InfinityOperad

namespace SSet

open HomotopyCategory

/-- Degenerate edges are mutually inverse. -/
private lemma homMk_comp_eq_id_of_edge_eq {X : SSet.{u}} [X.Quasicategory] {x y : X _⦋0⦌}
    {f : Edge x y} {g : Edge y x} (hf : f.edge = (Edge.id x).edge)
    (hg : g.edge = (Edge.id x).edge) :
    homMk f ≫ homMk g = 𝟙 _ := by
  obtain rfl : y = x := by rw [← f.tgt_eq, hf, (Edge.id x).tgt_eq]
  obtain rfl := Edge.ext hf
  obtain rfl := Edge.ext hg
  rw [homMk_id, Category.comp_id]

section Sections

variable {X : SSet.{u}} {q : X ⟶ nerve FinPointed.{u}}

open modulesOver (algebraSection)
open moduleFamily (univAlgebra)

/-- The sections in the two models of the quasicategory of commutative algebras agree. -/
lemma algebraFunctors.toSection_toAlgebraFunctors (A : (commAlgebras q : SSet) _⦋0⦌) :
    toSection ((toAlgebraFunctors q).app _ A) = algebraSection A := by
  rw [toSection_def]
  refine .trans ?_ (congrArg (_ ≫ ·) (whiskerLeft_toAlgebraFunctors_ev (q := q)))
  rw [MonoidalCategory.whiskerLeft_comp_assoc, ← const_comp, lift_whiskerLeft_assoc,
    lift_whiskerLeft_assoc, lift_whiskerLeft_assoc]

/-- Commutative algebras are determined by their sections. -/
lemma algebraSection_injective :
    Function.Injective (algebraSection (q := q)) := by
  intro A B h
  rw [← algebraFunctors.toSection_toAlgebraFunctors, ← algebraFunctors.toSection_toAlgebraFunctors]
    at h
  have h' (A : (commAlgebras q : SSet) _⦋0⦌) :
      (ofAlgebraFunctors q).app _ ((toAlgebraFunctors q).app _ A) = A :=
    congrArg (fun f ↦ f.app (op ⦋0⦌) A) (commAlgebrasIso q).hom_inv_id
  rw [← h' A, ← h' B, algebraFunctors.toSection_injective h]

private lemma toAlgebraFunctors_ofAlgebraFunctors {n : ℕ} (A : (algebraFunctors q) _⦋n⦌) :
    (toAlgebraFunctors q).app _ ((ofAlgebraFunctors q).app _ A) = A :=
  congrArg (fun f ↦ f.app (op ⦋n⦌) A) (commAlgebrasIso q).inv_hom_id

lemma algebraSection_ofAlgebraFunctors (A : (algebraFunctors q) _⦋0⦌) :
    algebraSection ((ofAlgebraFunctors q).app _ A) = algebraFunctors.toSection A := by
  rw [← algebraFunctors.toSection_toAlgebraFunctors, toAlgebraFunctors_ofAlgebraFunctors]

/-- The values of a map of commutative algebras, in the two models. -/
lemma algebraFunctors.map_eval_edge {A B : (algebraFunctors q) _⦋0⦌} (φ : Edge A B)
    (k : (nerve FinPointed.{u}) _⦋0⦌) : (φ.map (eval q k)).edge =
      (univAlgebra q).app _ ((Edge.id k).edge, (φ.map (ofAlgebraFunctors q)).edge) := by
  rw [← whiskerLeft_toAlgebraFunctors_ev, ← markedFamily.map_map_evalAt_edge]
  exact congrArg ((eval q k).app _) (toAlgebraFunctors_ofAlgebraFunctors φ.edge).symm

/-- The section of the image of a commutative algebra. -/
lemma CoCartesianFunctor.algebraSection_mapAlgebras {X' : SSet.{u}} {q' : X' ⟶ nerve FinPointed.{u}}
    (T : CoCartesianFunctor q q') (A : (commAlgebras q : SSet) _⦋0⦌) :
    algebraSection (T.mapAlgebras.app _ A) = algebraSection A ≫ T.hom := by
  rw [Category.assoc, ← whiskerLeft_mapAlgebras_univAlgebra, lift_whiskerLeft_assoc, const_comp]

end Sections

namespace modulesOver

open moduleFamily

variable {X : SSet.{u}} {q : X ⟶ nerve FinPointed.{u}} [SymmetricMonoidal q]

/-- A shortcut: the general search first tries to derive this from other structures on `q`. -/
local instance (priority := high) coCartesianFibration_of_symmetricMonoidal'' :
    CoCartesianFibration q :=
  SymmetricMonoidal.toCoCartesianFibration

variable (A : (commAlgebras q : SSet) _⦋0⦌) (hq : HasFiberwiseRealizations q)
  (c : UnitalCleavage q) {s : X ⟶ bare A} (hs : s ≫ bareEval A = 𝟙 X)

/-- **The symmetric monoidal functor `C ⟶ Mod_A(C)`,** `x ↦ A ⊗ x`. It depends on a section of the
equivalence of the objects without action with `C^⊗`. -/
@[expose, simps]
noncomputable def freeFunctor : CoCartesianFunctor q (π A) where
  hom := s ≫ (freeTensorAdjunction A c).left
  hom_comp := by rw [Category.assoc, RelativeAdjunction.left_comp, ← bareEval_comp, reassoc_of% hs]
  isCoCartesian_map e he := by
    have hπ : CoCartesianFibration (π A) := coCartesianFibration_π A hq
    have : (modulesOver A).Quasicategory := quasicategory_of_innerFibration (π A)
    have hb : CoCartesianFibration (bareπ A) := coCartesianFibration_bareπ A
    exact (freeTensorAdjunction A c).isCoCartesian_map (isIso_zigzag_freeTensorAdjunction A c)
      (e := e.map s) ((isCoCartesian_map_bareEval_iff A).1 (he.of_edge_eq
        (congrArg (fun f ↦ f.app (op ⦋1⦌) e.edge) hs).symm))

/-- The functor `C ⟶ Mod_A(C)` preserves realizations. -/
theorem preservesFiberwiseRealizations_freeFunctor :
    (freeFunctor A hq c hs).PreservesFiberwiseRealizations := by
  have hi : InnerFibration q := inferInstance
  have : X.Quasicategory := quasicategory_of_innerFibration q
  have hπ : CoCartesianFibration (π A) := coCartesianFibration_π A hq
  have : (modulesOver A).Quasicategory := quasicategory_of_innerFibration (π A)
  have hb : CoCartesianFibration (bareπ A) := coCartesianFibration_bareπ A
  have : (bare A).Quasicategory := quasicategory_of_innerFibration (bareπ A)
  have hE := QCat.IsCategoricalEquivalence.of_rlp_monomorphisms
      (X := ⟨bare A, inferInstance⟩) (Y := ⟨X, inferInstance⟩)
      (p := ObjectProperty.homMk _) (rlp_bareEval A)
  refine CoCartesianFunctor.preservesFiberwiseRealizations_iff.2 fun n φ _ hφ ↦ ?_
  have h : IsColimitCocone (φ ≫ s) := (hE.isColimitCocone_comp_iff _).1 (by
    refine (congrArg IsColimitCocone ?_).mp hφ
    exact (Category.comp_id φ).symm.trans ((congrArg (φ ≫ ·) hs.symm).trans
      (Category.assoc _ _ _).symm))
  exact (congrArg IsColimitCocone (Category.assoc _ _ _)).mp
    (((freeTensorAdjunction A c).adjunction
      (isIso_zigzag_freeTensorAdjunction A c)).isColimitCocone_comp h)

/-- **The unit algebra of `Mod_A(C)`.** It is given by `A`. -/
noncomputable def unitAlgebra : (commAlgebras (π A) : SSet) _⦋0⦌ :=
  (ofAlgebraFunctors (π A)).app _ (selfAlgebra A hq)

lemma algebraSection_unitAlgebra : algebraSection (unitAlgebra A hq) = self A := by
  rw [unitAlgebra, algebraSection_ofAlgebraFunctors, algebraFunctors.toSection_def,
    lift_whiskerLeft_assoc, const_comp]
  exact lift_selfAlgebra_ev A hq

/-- The unit algebra of `Mod_A(C)` is a unit algebra. -/
theorem isUnit_unitAlgebra : IsUnit (unitAlgebra A hq) := by
  intro m n e
  rw [algebraSection_unitAlgebra]
  exact isCoCartesian_map_self_of_symmetricMonoidal A hq e

/-- **The map `A ⊗ A ⟶ A`** of commutative algebras in `Mod_A(C)` which is adjunct to the identity
of `A`. -/
theorem exists_algebraMap [X.Quasicategory] :
    ∃ φ : Edge ((freeFunctor A hq c hs).mapAlgebras.app _ A) (unitAlgebra A hq),
      ∀ (k : (nerve FinPointed.{u}) _⦋0⦌)
        (η : Edge ((algebraSection A).app _ k) ((forgetTensor A).app _
          ((algebraSection ((freeFunctor A hq c hs).mapAlgebras.app _ A)).app _ k)))
        (ε : Edge ((algebraSection ((freeFunctor A hq c hs).mapAlgebras.app _ A)).app _ k)
          ((self A).app _ k))
        (t : Edge ((forgetTensor A).app _ ((self A).app _ k)) ((algebraSection A).app _ k)),
        η.edge = (bareEval A).app _ ((freeTensorAdjunction A c).unit.component
          (s.app _ ((algebraSection A).app _ k))).edge →
        ε.edge = (univAlgebra (π A)).app _ ((Edge.id k).edge, φ.edge) →
        t.edge = (Edge.id ((algebraSection A).app _ k)).edge →
        (homMk η ≫ homMk (ε.map (forgetTensor A))) ≫ homMk t = 𝟙 _ := by
  have hπ : CoCartesianFibration (π A) := coCartesianFibration_π A hq
  have hi : InnerFibration (π A) := hπ.toInnerFibration
  have : (algebraFunctors (π A)).Quasicategory := inferInstance
  have : (algebraFunctors q).Quasicategory := inferInstance
  let B := (toAlgebraFunctors q).app _ A
  obtain ⟨B', e, he, hB', hk⟩ := exists_isUniversalArrow_algebraForget_of_section A hq c hs B
  have hB : algebraFunctors.toSection B = algebraSection A :=
    algebraFunctors.toSection_toAlgebraFunctors A
  have hF : (ofAlgebraFunctors (π A)).app _ B' = (freeFunctor A hq c hs).mapAlgebras.app _ A :=
    algebraSection_injective (by
      rw [algebraSection_ofAlgebraFunctors, hB', hB, CoCartesianFunctor.algebraSection_mapAlgebras,
        freeFunctor_hom])
  have hself := algebraForget_selfAlgebra A hq
  let i : Edge B ((algebraForget A hq).app _ (selfAlgebra A hq)) := (Edge.id B).ofEq rfl hself.symm
  have hi : i.edge = (Edge.id B).edge := Edge.ofEq_edge _ rfl hself.symm
  obtain ⟨φ₀, hφ₀⟩ := (he (selfAlgebra A hq)).2 (homMk i)
  obtain ⟨φ₀, rfl⟩ := homMk_surjective φ₀
  refine ⟨(φ₀.map (ofAlgebraFunctors (π A))).ofEq hF rfl, fun k η ε t hη hε ht ↦ ?_⟩
  have hBk : (algebraFunctors.eval q k).app _ B = (algebraSection A).app _ k := by
    rw [← algebraFunctors.toSection_app, hB]
  have hε' : ε.edge = (φ₀.map (algebraFunctors.eval (π A) k)).edge := by
    refine hε.trans (.trans ?_ (algebraFunctors.map_eval_edge φ₀ k).symm)
    exact congrArg (fun z ↦ (univAlgebra (π A)).app (op ⦋1⦌) ((Edge.id k).edge, z))
      (Edge.ofEq_edge (φ₀.map (ofAlgebraFunctors (π A))) hF rfl)
  have hev : homMk (e.map (algebraFunctors.eval q k)) ≫
      homMk ((φ₀.map (algebraForget A hq)).map (algebraFunctors.eval q k)) =
        homMk (i.map (algebraFunctors.eval q k)) :=
    ((mapHomotopyCategory (algebraFunctors.eval q k)).map_comp _ _).symm.trans
      (congrArg (mapHomotopyCategory (algebraFunctors.eval q k)).map hφ₀)
  have hs' : (forgetTensor A).app _ ((self A).app _ k) = (algebraSection A).app _ k :=
    congrArg (fun f ↦ f.app (op ⦋0⦌) k) (self_forgetTensor A)
  let i' := (Edge.id ((algebraSection A).app _ k)).ofEq rfl hs'.symm
  have hi' : i'.edge = (Edge.id ((algebraSection A).app _ k)).edge := Edge.ofEq_edge _ rfl hs'.symm
  have h : homMk η ≫ homMk (ε.map (forgetTensor A)) = homMk i' := by
    refine homMk_comp_homMk_eq_of_edge_eq ?_ ?_ ?_ hev
    · rw [hη, hk, hBk]
    · refine .trans ?_ (congrArg ((forgetTensor A).app (op ⦋1⦌)) hε').symm
      exact congrArg (fun f ↦ f.app (op ⦋1⦌) φ₀.edge) (algebraForget_evalAt A hq k)
    · rw [hi', Edge.map_edge, hi, ← Edge.map_edge, Edge.map_id, hBk]
  rw [h]
  exact homMk_comp_eq_id_of_edge_eq hi' ht

end modulesOver

end SSet
