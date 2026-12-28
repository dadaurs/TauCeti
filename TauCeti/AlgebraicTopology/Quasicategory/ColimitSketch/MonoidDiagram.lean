/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.MultilinearOver
public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.Operators
public import TauCeti.AlgebraicTopology.Quasicategory.CorepresentableDiagram
public import Mathlib.CategoryTheory.Category.ULift
import TauCeti.AlgebraicTopology.Quasicategory.FullyFaithful.Precomposition
public import TauCeti.AlgebraicTopology.SimplicialSet.ElementwiseWeakEquivalence

/-!
# The diagram of multilinear functors of a commutative monoid

Let `M` be a functor from finite pointed sets to quasicategories. We think of `M` as a commutative
monoid up to coherent homotopy, with underlying quasicategory `M⟨1⟩`: the functors
`M⟨n⟩ ⟶ M⟨1⟩ ^ n` induced by the inert projections should be equivalences, and every map
`⟨n⟩ ⟶ ⟨1⟩` gives a functor `M⟨n⟩ ⟶ M⟨1⟩` of several variables.

Let `q : M⟨1⟩ ⟶ A` be a functor to a quasicategory `A`. We assume that the composites
`M⟨n⟩ ⟶ M⟨1⟩ ⟶ A` factor, up to equivalence, through functors `A ^ n ⟶ A` that preserve certain
colimits in each variable. Then the functors `M⟨n⟩ ⟶ Y` that are multilinear over the
projections `M⟨n⟩ ⟶ A` form a contravariant diagram, indexed by finite pointed sets, of copresheaves
on the simplicial category of multilinear functors. If restriction along `M⟨n⟩ ⟶ A ^ n` is an
equivalence from the multilinear functors on `A ^ n` to these functors, then the copresheaves
are corepresented by the sequences `(A, …, A)`.

There are two examples. If `q` is the identity of `M⟨1⟩`, the assumption says that the operations of
`M` preserve colimits in each variable. In the other example `q` is a universal functor, such as
the functor from a small quasicategory to its presheaves, and the operations of `M` are extended to
`A` by colimits.

## Main definitions

* `SSet.IsMultilinearMonoid K q`: the functors of several variables of `M` are multilinear over
  `q`.
* `SSet.IsMultilinearMonoid.diagram`: the diagram of copresheaves.
* `SSet.IsMultilinearMonoid.projections`: the corepresenting elements.

## Main results

* `SSet.IsMultilinearMonoid.isWeakHomotopyEquivalence_corepMap`
* `SSet.isWeakHomotopyEquivalence_toMultilinearOver_fiberProjections`: the assumption holds if `q`
  is the identity.

## References

* J. Lurie, *Higher Algebra*, §2.4.2 and §4.8.1.
-/

public section

universe w' u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite Simplicial
  SimplicialCategory TauCeti

namespace SSet

open MultilinearOperators

attribute [local instance] uliftCategory

variable {ι : Type w'} (K : ι → SSet.{u}) {M : FinPointed.{u} ⥤ SSet.{u}} {A : SSet.{u}}
  (q : M.obj (.mk 1) ⟶ A)

/-- The family of functors to `A` given by the inert projections at the elements of a fibre. -/
abbrev fiberProjections {m n : FinPointed.{u}} (α : m ⟶ n) (l : Fin n.len)
    (i : FinPointed.Hom.Over α l) : M.obj m ⟶ A :=
  M.map (FinPointed.ρ i.val) ≫ q

/-- Every component of `M⟨m⟩ ⟶ M⟨n⟩ ⟶ A ^ n` is a functor of the corresponding components of
`M⟨m⟩ ⟶ A ^ m` that preserves colimits of the shapes `K` in each variable. -/
@[expose]
def IsMultilinearMonoid : Prop :=
  ∀ ⦃m n : FinPointed.{u}⦄ (β : m ⟶ n) (j : Fin n.len),
    IsMultilinearOver K (fiberProjections q β j) (M.map β ≫ M.map (FinPointed.ρ j) ≫ q)

namespace IsMultilinearMonoid

variable {K q} (P : SSet.{u} → Prop) [IsColimitClass K P]

variable (K q) in
/-- The functors in the component `l` of an element over `α`. -/
abbrev component (n : FinPointed.{u}) (Y : MultilinearOperators K P) (α : n ⟶ Y.idx)
    (l : Fin Y.idx.len) : SSet.{u} :=
  multilinearOver K (Y.fam l) (fiberProjections q α l)

variable (K q) in
/-- The values of the copresheaves. -/
abbrev values (n : FinPointed.{u}) (Y : MultilinearOperators K P) : SSet.{u} :=
  sigmaObj fun α : n ⟶ Y.idx ↦ piObj (component K q P n Y α)

variable {P}

omit [IsColimitClass K P] in
/-- Elements over the same map are equal if their components are. -/
lemma values_ext {n : FinPointed.{u}} {Y : MultilinearOperators K P} {k : SimplexCategoryᵒᵖ}
    {α : n ⟶ Y.idx} {f g : ∀ l, (component K q P n Y α l).obj k}
    (h : ∀ l, (f l).val = (g l).val) : (⟨α, f⟩ : (values K q P n Y).obj k) = ⟨α, g⟩ :=
  congrArg (Sigma.mk α) (funext fun l ↦ Subtype.ext (h l))

/-- The action of a simplex of multilinear functors on an element. -/
@[expose]
def actSimplex {n : FinPointed.{u}} {Y Z : MultilinearOperators K P} {k : SimplexCategoryᵒᵖ}
    (f : (values K q P n Y).obj k) (g : (mapping Y Z).obj k) : (values K q P n Z).obj k :=
  have (l : Fin Y.idx.len) : (Y.fam l).Quasicategory := IsColimitClass.quasicategory K (Y.prop l)
  ⟨f.1 ≫ g.1, fun l ↦ ⟨(familyComp (M.obj n) (fun j : FinPointed.Hom.Over g.1 l ↦ Y.fam j.val)
      (Z.fam l)).app k (fun j ↦ (f.2 j.val).val, (g.2 l).val),
    familyComp_mem (q := fiberProjections q (f.1 ≫ g.1) l) (overIncl f.1 g.1 l)
      (bijective_overIncl f.1 g.1 l) (fun j ↦ (f.2 j.val).property) (g.2 l).property⟩⟩

variable (K q P) in
/-- The copresheaf of functors out of `M⟨n⟩` that are multilinear over the projections. -/
@[expose]
def copresheaf (n : FinPointed.{u}) : SimplicialCopresheaf (MultilinearOperators K P) where
  obj Y := values K q P n Y
  act Y Z :=
    { app k := ↾fun x ↦ actSimplex x.1 x.2
      naturality k k' f := by
        ext x
        refine Sigma.ext rfl (heq_of_eq (funext fun l ↦ Subtype.ext ?_))
        exact (map_familyComp_app (M.obj n) (fun j : FinPointed.Hom.Over x.2.1 l ↦ Y.fam j.val)
          (Z.fam l) f (fun j ↦ (x.1.2 j.val).val) (x.2.2 l).val).symm }
  act_id Y := by
    ext k x
    exact values_ext fun _ ↦ rfl
  act_comp Y Z W := by
    ext k x
    exact values_ext fun _ ↦ rfl

variable [A.Quasicategory] (hM : IsMultilinearMonoid K q)
include hM

/-- Restriction along a map of finite pointed sets. -/
@[expose]
def restrict {m n : FinPointed.{u}} (β : m ⟶ n) (Y : MultilinearOperators K P) :
    values K q P n Y ⟶ values K q P m Y where
  app k := ↾fun x ↦ ⟨β ≫ x.1, fun l ↦ ⟨((pre (M.map β)).app _).app k (x.2 l).val,
    pre_app_mem_multilinearOver (q' := fiberProjections q (β ≫ x.1) l) (overIncl β x.1 l)
      (bijective_overIncl β x.1 l) (M.map β) (fun j ↦ hM β j.val) (x.2 l).property⟩⟩
  naturality k k' f := by
    ext x
    refine Sigma.ext rfl (heq_of_eq (funext fun l ↦ Subtype.ext ?_))
    let φ := (pre (M.map β)).app (Y.fam l)
    have h := NatTrans.naturality_apply φ f (x.2 l).val
    exact h

variable (P) in
/-- The diagram of copresheaves. -/
@[expose]
def diagram : CopresheafDiagram (ULift.{u + 1} FinPointed.{u}) (MultilinearOperators K P) where
  obj n := copresheaf K q P n.down
  map β :=
    { app Y := hM.restrict β Y
      naturality Y Z := by
        ext k x
        refine values_ext fun l ↦ ?_
        exact pre_app_familyComp_app _ _ _ _ _ }
  map_id n Y := by
    ext k x
    refine values_ext fun l ↦ ?_
    refine Functor.functorHom_ext fun c a ↦ ?_
    ext z
    refine (pre_app_app_app _ _ _ _).trans (congrArg (Functor.HomObj.app (x.2 l).val c a) ?_)
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (M.map_id n.down) c) z
  map_comp f g Y := by
    ext k x
    refine values_ext fun l ↦ ?_
    refine Functor.functorHom_ext fun c a ↦ ?_
    ext z
    refine (pre_app_app_app _ _ _ _).trans (Eq.trans ?_
      ((pre_app_app_app _ _ _ _).trans (pre_app_app_app _ _ _ _)).symm)
    refine congrArg (Functor.HomObj.app (x.2 l).val c a) ?_
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (M.map_comp (X := _) f g) c) z

/-- The degree of an element: the underlying map of finite pointed sets. -/
@[expose]
def degree {n : FinPointed.{u}} {Y : MultilinearOperators K P} {k : SimplexCategoryᵒᵖ}
    (x : (values K q P n Y).obj k) : FinPointed.mk.{u + 1} n.len ⟶ (toFinPointed K P).obj Y :=
  .mk x.1.toFun x.1.map_zero

/-- Finite pointed sets in a larger universe. -/
@[expose]
def liftFinPointed : ULift.{u + 1} FinPointed.{u} ⥤ FinPointed.{u + 1} where
  obj n := .mk n.down.len
  map {m n} f := .mk (FinPointed.Hom.toFun (m := m.down) (n := n.down) f)
    (FinPointed.Hom.map_zero (m := m.down) (n := n.down) f)

variable (K) in
/-- The sequence `(A, …, A)` of length `n`. -/
@[expose, simps]
def constantSequence (hA : P A) (n : FinPointed.{u}) : MultilinearOperators K P where
  idx := n
  fam _ := A
  prop _ := hA

variable (K q) in
/-- The element of `M⟨n⟩ ⟶ (A, …, A)` given by the inert projections. -/
@[expose]
def projections (hA : P A) (n : FinPointed.{u}) :
    (values K q P n (constantSequence K hA n)) _⦋0⦌ :=
  have (l : Fin n.len) : Subsingleton (FinPointed.Hom.Over (𝟙 n) l) := inferInstance
  ⟨𝟙 n, fun l ↦ ⟨(ihomObj₀Equiv _ _).symm (M.map (FinPointed.ρ l) ≫ q),
    (mem_multilinearOver_obj_zero_iff _).2 ((congrArg (IsMultilinearOver K _)
      (Equiv.apply_symm_apply _ _)).mpr
        (isMultilinearOver_self (I := FinPointed.Hom.Over (𝟙 n) (show Fin n.len from l)) K
          (fiberProjections q (𝟙 n) l) ⟨l, rfl⟩))⟩⟩

/-- The map from the corepresentable copresheaf given by the projections is a coproduct of products
of comparison maps. -/
lemma corepMap_projections (hA : P A) (n : FinPointed.{u})
    (Y : MultilinearOperators K P) :
    CopresheafDiagram.Cograph.corepMap (hM.diagram P) (l := .up n) (projections K q hA n) Y =
      sigmaObj.map fun α ↦ piObj.map fun l ↦
        toMultilinearOver K (Y.fam l) (fiberProjections q α l) := by
  ext k x
  refine (CopresheafDiagram.Cograph.corepMap_app_apply _ _ _).trans ?_
  refine values_ext fun l ↦ ?_
  exact familyComp_app_symm_eq_toMultilinearOver (K := K) (D := Y.fam l)
    (q := fiberProjections q x.1 l) (x.2 l)

/-- **Corepresentability.** Suppose that restriction along the projections `M⟨n⟩ ⟶ A ^ S`, for the
fibres `S` of maps out of `⟨n⟩`, is an equivalence from the multilinear functors to the
functors that are multilinear over the projections. Then the copresheaf of functors out of `M⟨n⟩`
that are multilinear over the projections is corepresented by the sequence `(A, …, A)`. -/
theorem isWeakHomotopyEquivalence_corepMap (hA : P A) (n : FinPointed.{u})
    (hq : ∀ ⦃m : FinPointed.{u}⦄ (α : n ⟶ m) (l : Fin m.len) ⦃D : SSet.{u}⦄, P D →
      IsWeakHomotopyEquivalence (toMultilinearOver K D (fiberProjections q α l)))
    (Y : MultilinearOperators K P) :
    IsWeakHomotopyEquivalence
      (CopresheafDiagram.Cograph.corepMap (hM.diagram P) (l := .up n)
        (projections K q hA n) Y) := by
  rw [corepMap_projections]
  have (l : Fin Y.idx.len) : (Y.fam l).Quasicategory := IsColimitClass.quasicategory K (Y.prop l)
  have h (α : n ⟶ Y.idx) (l) := hq α l (Y.prop l)
  have h' (α : n ⟶ Y.idx) := piObj.isWeakHomotopyEquivalence_map fun l ↦
    toMultilinearOver K (Y.fam l) (fiberProjections q α l)
  have h'' := sigmaObj.isWeakHomotopyEquivalence_map (S := n ⟶ Y.idx) fun α ↦
    piObj.map fun l ↦ toMultilinearOver K (Y.fam l) (fiberProjections q α l)
  exact h''

end IsMultilinearMonoid

/-- Suppose that the functors `M⟨n⟩ ⟶ A ^ n` are equivalences, where `A = M⟨1⟩`, and that `A` has an
initial object. Then restriction along `M⟨n⟩ ⟶ A ^ S`, for the fibres `S` of maps out of `⟨n⟩`, is
an equivalence from the multilinear functors to the functors that are multilinear over the
projections. -/
theorem isWeakHomotopyEquivalence_toMultilinearOver_fiberProjections
    [∀ n, Quasicategory (M.obj n)] {a : (M.obj (.mk 1)) _⦋0⦌}
    (ha : (M.obj (.mk 1)).IsInitialVertex a) {n : FinPointed.{u}}
    (hn : QCat.IsCategoricalEquivalence (X := ⟨M.obj n, inferInstance⟩)
      (Y := ⟨piObj fun _ : Fin n.len ↦ M.obj (.mk 1), inferInstance⟩)
        (ObjectProperty.homMk (piObj.lift fun i ↦ M.map (FinPointed.ρ i))))
    {m : FinPointed.{u}} (α : n ⟶ m) (l : Fin m.len) (D : SSet.{u}) [D.Quasicategory] :
    IsWeakHomotopyEquivalence
      (toMultilinearOver K D (fiberProjections (𝟙 (M.obj (.mk 1))) α l)) := by
  refine isWeakHomotopyEquivalence_toMultilinearOver
    fun (x y : ((ihom (piObj fun _ ↦ M.obj (.mk 1))).obj D) _⦋0⦌) _ _ ↦ ?_
  have h₀ : piObj.lift (fiberProjections (𝟙 (M.obj (.mk 1))) α l) =
      piObj.lift (fun i ↦ M.map (FinPointed.ρ i)) ≫
        piObj.reindex (Subtype.val : FinPointed.Hom.Over α l → _) fun _ ↦ M.obj (.mk 1) :=
    piObj.hom_ext fun i ↦ Category.comp_id (M.map (FinPointed.ρ i.val))
  have h₁ : (pre (piObj.lift (fiberProjections (𝟙 (M.obj (.mk 1))) α l))).app D =
      (pre (piObj.reindex (Subtype.val : FinPointed.Hom.Over α l → _)
        fun _ ↦ M.obj (.mk 1))).app D ≫
          (pre (piObj.lift fun i ↦ M.map (FinPointed.ρ i))).app D := by
    rw [h₀, pre_map]
    rfl
  have h₂ := isWeakHomotopyEquivalence_map_pre_reindex (E := D) ha
    (fun i : Fin n.len ↦ α.toFun i.succ = l.succ) x y
  have h₃ := (hn.pre_app D).isWeakHomotopyEquivalence_rightMappingSpace_map
    (((pre (piObj.reindex Subtype.val fun _ ↦ M.obj (.mk 1))).app D).app _ x)
    (((pre (piObj.reindex Subtype.val fun _ ↦ M.obj (.mk 1))).app D).app _ y)
  have h₄ : IsWeakHomotopyEquivalence (rightMappingSpace.map x y
      ((pre (piObj.lift (fiberProjections (𝟙 (M.obj (.mk 1))) α l))).app D)) := by
    rw [h₁, rightMappingSpace.map_comp]
    exact @IsWeakHomotopyEquivalence.comp _ _ _ _ _ h₂ h₃
  exact h₄

end SSet

end
