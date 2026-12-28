/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.SmallSpaces.Yoneda
public import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.Op
public import TauCeti.AlgebraicTopology.Quasicategory.CategoricalEquivalence
public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.EquivalentFunctors
import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.Criterion
import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.UniversalArrow
import TauCeti.AlgebraicTopology.Quasicategory.RightFibration.Representable
import TauCeti.AlgebraicTopology.Quasicategory.Comma.LeftFibration
import TauCeti.AlgebraicTopology.Quasicategory.FullyFaithful.EquivalentFunctors
import TauCeti.AlgebraicTopology.Quasicategory.SmallSpaces.EquivalenceFibration
import TauCeti.AlgebraicTopology.Quasicategory.SmallSpaces.HomFunctorAdjunction
import TauCeti.CategoryTheory.Bicategory.Adjunction.Transport

/-!
# Adjunctions in two variables

Let `F : X × N ⟶ D` be a functor of small quasicategories such that `F(-, n) : X ⟶ D` has a right
adjoint for every `n`. We show that the right adjoints assemble to a functor `G : Nᵒᵖ × D ⟶ X` with
an equivalence `Map_D(F(x, n), d) ≃ Map_X(x, G(n, d))` which is natural in the three variables. The
functor `G` is obtained from the functor `(n, d) ↦ Map_D(F(-, n), d)` to presheaves of spaces on
`X`, whose values are representable, by the Yoneda lemma.

## Main results

* `SSet.exists_twoVariable_rightAdjoint`, `SSet.nonempty_adjunction_of_equivalentFunctors`
* `SSet.exists_leftAdjoint_of_equivalentFunctors`: `G` takes colimits in `N` to limits, in the
  form of an adjunction.

## References

* J. Lurie, *Higher Topos Theory*, Section 5.2.6.
-/

public section

universe v w

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
  MonoidalClosed

namespace SSet

open HomotopyCategory

/-- The opposite of a functor of two variables. The opposite of a product is by definition the
product of the opposites. -/
private def op₂ {X N D : SSet.{w}} (F : X ⊗ N ⟶ D) : X.op ⊗ N.op ⟶ D.op := opFunctor.map F

/-- The functor `(x, n, d) ↦ Map_D(F(x, n), d)`. -/
noncomputable def homFrom {X N D : SSet.{w + 1}} [Quasicategory D] [Small.{w} (Σ n : ℕ, D _⦋n⦌)]
    (F : X ⊗ N ⟶ D) : X.op ⊗ N.op ⊗ D ⟶ smallSpaces.{w} :=
  (α_ X.op N.op D).inv ≫ op₂ F ▷ D ≫ homFunctor D

/-- The functor `F(-, n)`. -/
noncomputable abbrev fixSnd {X N D : SSet.{w}} (F : X ⊗ N ⟶ D) (n : N _⦋0⦌) : X ⟶ D :=
  lift (𝟙 X) (const n) ≫ F

/-- The functor `G(n, -)`, for a vertex `n` of `N` seen in `Nᵒᵖ`. -/
noncomputable abbrev fixFst {X N D : SSet.{w}} (G : N.op ⊗ D ⟶ X) (n : N _⦋0⦌) : D ⟶ X :=
  lift (const (opObjEquiv.symm n)) (𝟙 D) ≫ G

variable {X D : QCat.{w + 1}} {N : SSet.{w + 1}}
  [Small.{w} (Σ n : ℕ, X.obj _⦋n⦌)] [Small.{w} (Σ n : ℕ, D.obj _⦋n⦌)]

omit [Small.{w} (Σ n : ℕ, X.obj _⦋n⦌)] in
private lemma whiskerLeft_homFrom (F : X.obj ⊗ N ⟶ D.obj) (n : N _⦋0⦌) :
    X.obj.op ◁ lift (const (opObjEquiv.symm n)) (𝟙 D.obj) ≫ homFrom F =
      (opFunctor.map (fixSnd F n) ⊗ₘ 𝟙 D.obj) ≫ homFunctor D.obj := by
  rw [homFrom, ← Category.assoc, ← Category.assoc, Category.assoc (X.obj.op ◁ _)]
  congr 1

omit [Small.{w} (Σ n : ℕ, X.obj _⦋n⦌)] in
private lemma lift_const_homFrom (F : X.obj ⊗ N ⟶ D.obj) (n : N _⦋0⦌) (d : D.obj _⦋0⦌) :
    lift (𝟙 X.obj.op) (const (X := X.obj.op) (Y := N.op ⊗ D.obj) (opObjEquiv.symm n, d)) ≫
      homFrom F = lift (𝟙 X.obj.op) (const d) ≫
        (opFunctor.map (fixSnd F n) ⊗ₘ 𝟙 D.obj) ≫ homFunctor D.obj := by
  rw [← whiskerLeft_homFrom, ← Category.assoc]
  congr 1

omit [Small.{w} (Σ n : ℕ, D.obj _⦋n⦌)] in
/-- If the functor `Map(x, G -)` is corepresentable, then there is a universal arrow from `x` to
`G`, with the corepresenting object as its target. -/
private lemma exists_isInitialVertex_comma {A B : SSet.{w + 1}} [Quasicategory A] [Quasicategory B]
    [Small.{w} (Σ n : ℕ, A _⦋n⦌)] (G : B ⟶ A) (x : A _⦋0⦌)
    {e : ((smallSpaces.fibration (lift (const (opObjEquiv.symm x)) G ≫ homFunctor A)).total :
      SSet) _⦋0⦌} (he : IsInitialVertex e) : ∃ z, (comma G x).IsInitialVertex z ∧
      (comma.π G x).app _ z = (smallSpaces.fibration _).proj.app _ e := by
  obtain ⟨i, hi, hi'⟩ := yonedaEmbedding.exists_isInitialVertex_homFunctor_left x
  have hG : G ≫ lift (const (opObjEquiv.symm x)) (𝟙 A) ≫ homFunctor A =
      lift (const (opObjEquiv.symm x)) G ≫ homFunctor A := by
    rw [comp_lift_assoc, comp_const, Category.comp_id]
  have sq := smallSpaces.isPullback_totalMap G _ hG
  obtain ⟨t⟩ := hi'.nonempty_edge ((smallSpaces.totalMap G _ hG).app _ e)
  let f := (t.map (smallSpaces.fibration _).proj).ofEq hi
    congr($(smallSpaces.totalMap_proj G _ hG).app _ e)
  obtain ⟨z, hz, hleg⟩ := comma.exists_leg_edge_eq (i := G) _ f
  exact ⟨z, (comma.isInitialVertex_iff_of_isPullback hi' hi sq t hz hleg).1 he, hz⟩

/-- **Adjunctions in two variables.** Let `F : X × N ⟶ D` be a functor of small quasicategories
such that `F(-, n)` has a right adjoint for every `n`. Then there is a functor `G : Nᵒᵖ × D ⟶ X`
such that `Map_D(F(x, n), d)` and `Map_X(x, G(n, d))` are equivalent as functors of `x`, `n` and
`d`. -/
theorem exists_twoVariable_rightAdjoint (F : X.obj ⊗ N ⟶ D.obj)
    (h : ∀ n, ∃ R : D ⟶ X, Nonempty (Bicategory.Adjunction
      (ObjectProperty.homMk (fixSnd F n) : X ⟶ D) R)) :
    ∃ G : N.op ⊗ D.obj ⟶ X.obj,
      EquivalentFunctors (X.obj.op ◁ G ≫ homFunctor X.obj) (homFrom F) := by
  choose R adj using h
  obtain ⟨G, hG⟩ := exists_equivalentFunctors_comp (yonedaEmbedding.isWeakHomotopyEquivalence_map)
    (curry (homFrom F)) (by
      rintro ⟨n, d⟩
      obtain ⟨n, rfl⟩ := opObjEquiv.symm.surjective n
      refine ⟨(R n).hom.app _ d, ?_⟩
      rw [yonedaEmbedding.yonedaEmbedding_app]
      have h₁ : (curry (homFrom F)).app _ (opObjEquiv.symm n, d) = (ihomObj₀Equiv _ _).symm
          (lift (𝟙 X.obj.op) (const (opObjEquiv.symm n, d)) ≫ homFrom F) := by
        rw [Equiv.eq_symm_apply, ihomObj₀Equiv_app, uncurry_curry]
      rw [h₁]
      refine EquivalentFunctors.trans (.of_eq ?_) (((adj n).some.equivalentFunctors_homFunctor.symm
        |>.comp_left (lift (𝟙 X.obj.op) (const d))).trans
          (.of_eq (lift_const_homFrom F n d).symm))
      rw [lift_map_assoc, Category.comp_id, const_comp])
  rw [yonedaEmbedding.comp_eq_curry, equivalentFunctors_curry_iff] at hG
  exact ⟨G, hG⟩

/-- In the situation of `SSet.exists_twoVariable_rightAdjoint`, the functor `G(n, -)` is right
adjoint to `F(-, n)`. -/
theorem nonempty_adjunction_of_equivalentFunctors {F : X.obj ⊗ N ⟶ D.obj}
    {G : N.op ⊗ D.obj ⟶ X.obj}
    (hG : EquivalentFunctors (X.obj.op ◁ G ≫ homFunctor X.obj) (homFrom F)) (n : N _⦋0⦌)
    {R : D ⟶ X} (adj : Bicategory.Adjunction (ObjectProperty.homMk (fixSnd F n) : X ⟶ D) R) :
    Nonempty (Bicategory.Adjunction (ObjectProperty.homMk (fixSnd F n) : X ⟶ D)
      (ObjectProperty.homMk (fixFst G n) : D ⟶ X)) := by
  have h₁ : EquivalentFunctors R.hom (fixFst G n) := by
    refine .of_comp_fullyFaithful (yonedaEmbedding.isWeakHomotopyEquivalence_map) ?_
    rw [yonedaEmbedding.comp_eq_curry, yonedaEmbedding.comp_eq_curry, equivalentFunctors_curry_iff]
    have h₂ := hG.comp_left (X.obj.op ◁ lift (const (opObjEquiv.symm n)) (𝟙 D.obj))
    rw [whiskerLeft_homFrom, ← whiskerLeft_comp_assoc] at h₂
    have h₃ := adj.equivalentFunctors_homFunctor
    rw [id_tensorHom] at h₃
    exact (h₂.trans h₃).symm
  obtain ⟨e, he⟩ := EquivalentFunctors.iff_exists_edge.1 h₁
  obtain ⟨i⟩ := QCat.nonempty_iso_of_isEquivalence
    (g := (ObjectProperty.homMk (fixFst G n) : D ⟶ X)) he
  exact ⟨adj.ofIsoRight i⟩

private lemma exists_universalArrow {N : QCat.{w + 1}}
    [Small.{w} (Σ n : ℕ, N.obj _⦋n⦌)] {F : X.obj ⊗ N.obj ⟶ D.obj} {G : N.obj.op ⊗ D.obj ⟶ X.obj}
    (hG : EquivalentFunctors (X.obj.op ◁ G ≫ homFunctor X.obj) (homFrom F)) (d : D.obj _⦋0⦌)
    (x : X.obj _⦋0⦌) {R : D ⟶ N} (adj : Bicategory.Adjunction
      (ObjectProperty.homMk (lift (const x) (𝟙 N.obj) ≫ F) : N ⟶ D) R) :
    ∃ z, (comma (lift (𝟙 N.obj.op) (const d) ≫ G) x).IsInitialVertex z ∧
      (comma.π _ x).app _ z = N.obj.opObjEquiv.symm (R.hom.app _ d) := by
  let c : N.obj.op ⟶ X.obj.op ⊗ N.obj.op ⊗ D.obj :=
    lift (const (opObjEquiv.symm x)) (lift (𝟙 N.obj.op) (const d))
  have h₁ : c ≫ X.obj.op ◁ G ≫ homFunctor X.obj =
      lift (const (opObjEquiv.symm x)) (lift (𝟙 N.obj.op) (const d) ≫ G) ≫ homFunctor X.obj := by
    rw [lift_whiskerLeft_assoc]
  have h₂ : c ≫ homFrom F = lift (𝟙 N.obj.op) (const d) ≫
      (opFunctor.map (lift (const x) (𝟙 N.obj) ≫ F) ⊗ₘ 𝟙 D.obj) ≫ homFunctor D.obj := by
    rw [homFrom, ← Category.assoc, ← Category.assoc, Category.assoc c, ← Category.assoc _ _
      (homFunctor D.obj)]
    congr 1
  have h₃ : lift (𝟙 N.obj.op) (const d) ≫ (𝟙 N.obj.op ⊗ₘ R.hom) ≫ homFunctor N.obj =
      lift (𝟙 N.obj.op) (const (R.hom.app _ d)) ≫ homFunctor N.obj := by
    rw [lift_map_assoc, Category.comp_id, const_comp]
  have h₄ := (hG.comp_left c).trans ((EquivalentFunctors.of_eq h₂).trans
    ((adj.equivalentFunctors_homFunctor.comp_left (lift (𝟙 N.obj.op) (const d))).trans (.of_eq h₃)))
  rw [h₁] at h₄
  obtain ⟨r, hr', hr⟩ := yonedaEmbedding.exists_isInitialVertex_homFunctor_right (R.hom.app _ d)
  obtain ⟨e, he', he⟩ := h₄.hasTrivialFibrationSpan.symm.exists_isInitialVertex hr
  obtain ⟨z, hz, hz'⟩ := exists_isInitialVertex_comma _ x he
  exact ⟨z, hz, hz'.trans (he'.trans hr')⟩

/-- A left adjoint of `G` sends `x` to the target of any universal arrow from `x` to `G`, up to
equivalence. -/
lemma nonempty_iso_of_isInitialVertex_comma {C E : QCat.{v}} {L : C ⟶ E} {G : E ⟶ C}
    (adj : Bicategory.Adjunction L G) (x : C.obj _⦋0⦌) {z : comma G.hom x _⦋0⦌}
    (hz : (comma G.hom x).IsInitialVertex z) :
    Nonempty (mk (L.hom.app _ x) ≅ mk ((comma.π G.hom x).app _ z)) := by
  obtain ⟨y, hy, hy'⟩ := adj.exists_isInitialVertex_comma x
  have i := (mapHomotopyCategory (comma.π G.hom x)).mapIso
    (hy.isInitialMk.uniqueUpToIso hz.isInitialMk)
  exact ⟨eqToIso (congrArg mk hy'.symm) ≪≫ i⟩

/-- **The right adjoint as a functor of the parameter.** In the situation of
`SSet.exists_twoVariable_rightAdjoint`, suppose that `F(x, -) : N ⟶ D` has a right adjoint for
every `x`. Then the functor `G(-, d) : Nᵒᵖ ⟶ X` has a left adjoint `L` for every `d`, and `L x` is
equivalent to the value at `d` of the right adjoint of `F(x, -)`. -/
theorem exists_leftAdjoint_of_equivalentFunctors {N : QCat.{w + 1}}
    [Small.{w} (Σ n : ℕ, N.obj _⦋n⦌)] {F : X.obj ⊗ N.obj ⟶ D.obj} {G : N.obj.op ⊗ D.obj ⟶ X.obj}
    (hG : EquivalentFunctors (X.obj.op ◁ G ≫ homFunctor X.obj) (homFrom F))
    (h : ∀ x, ∃ R : D ⟶ N, Nonempty (Bicategory.Adjunction
      (ObjectProperty.homMk (lift (const x) (𝟙 N.obj) ≫ F) : N ⟶ D) R)) (d : D.obj _⦋0⦌) :
    ∃ L : X ⟶ QCat.opposite N, Nonempty (Bicategory.Adjunction L
      (ObjectProperty.homMk (lift (𝟙 N.obj.op) (const d) ≫ G) : QCat.opposite N ⟶ X)) ∧
      ∀ (x : X.obj _⦋0⦌) (R : D ⟶ N), Nonempty (Bicategory.Adjunction
        (ObjectProperty.homMk (lift (const x) (𝟙 N.obj) ≫ F) : N ⟶ D) R) →
          Nonempty (mk (L.hom.app _ x) ≅ mk (N.obj.opObjEquiv.symm (R.hom.app _ d))) := by
  have key (x : X.obj _⦋0⦌) (R : D ⟶ N) (adj : Bicategory.Adjunction
      (ObjectProperty.homMk (lift (const x) (𝟙 N.obj) ≫ F) : N ⟶ D) R) :
      ∃ z, (comma (lift (𝟙 N.obj.op) (const d) ≫ G) x).IsInitialVertex z ∧
        (comma.π _ x).app _ z = N.obj.opObjEquiv.symm (R.hom.app _ d) :=
    exists_universalArrow hG d x adj
  obtain ⟨L, ⟨adj⟩⟩ := QCat.exists_adjunction_of_forall_isInitialVertex
    (ObjectProperty.homMk (lift (𝟙 N.obj.op) (const d) ≫ G) : QCat.opposite N ⟶ X) fun x ↦ by
      obtain ⟨R, ⟨adj⟩⟩ := h x
      obtain ⟨z, hz, -⟩ := key x R adj
      exact ⟨z, hz⟩
  refine ⟨L, ⟨adj⟩, fun x R ⟨adj'⟩ ↦ ?_⟩
  obtain ⟨z, hz, hz'⟩ := key x R adj'
  obtain ⟨i⟩ := nonempty_iso_of_isInitialVertex_comma (E := QCat.opposite N)
    (G := (ObjectProperty.homMk (lift (𝟙 N.obj.op) (const d) ≫ G) : QCat.opposite N ⟶ X))
    adj x (z := z) hz
  rw [← hz']
  exact ⟨i⟩

end SSet

end
