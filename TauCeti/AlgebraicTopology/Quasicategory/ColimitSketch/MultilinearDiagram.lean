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
# Diagrams of quasicategories with multilinear functors

Let `L` be a small category and let `M` be a functor from `L` to quasicategories, together with a
functor `index` from `L` to finite pointed sets and a map `proj l i : M l ⟶ factor l` for each
element `i` of the finite set `index l`. We think of `M l` as a power of the simplicial set
`factor l`. Suppose that for every `f : l ⟶ l'` the components of `M f` are functors of several
variables which preserve certain colimits in each variable. Then the functors `M l ⟶ Y` that are
multilinear over the projections form a contravariant diagram, indexed by `L`, of copresheaves on
the simplicial category of multilinear functors. If `M l` is the power of `factor l`, the
copresheaf at `l` is corepresented by the sequence `(factor l, …, factor l)`.

The principal examples are commutative monoids, with `L` the category of finite pointed sets, and
families of commutative monoids.

## Main definitions

* `SSet.MultilinearDiagram L`: a diagram with an index functor and projections.
* `SSet.MultilinearDiagram.IsMultilinear K M`: the functors of several variables are multilinear.
* `SSet.MultilinearDiagram.IsMultilinear.diagram`: the diagram of copresheaves.
* `SSet.MultilinearDiagram.projections`: the corepresenting elements.

## Main results

* `SSet.MultilinearDiagram.IsMultilinear.isWeakHomotopyEquivalence_corepMap`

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

/-- A diagram of simplicial sets on `L` with an index functor to finite pointed sets and with
projections, indexed by the elements of the finite sets, from its values. -/
structure MultilinearDiagram (L : Type u) [SmallCategory L] where
  /-- The index functor. -/
  index : L ⥤ FinPointed.{u}
  /-- The diagram. -/
  functor : L ⥤ SSet.{u}
  /-- The values are thought of as products of the factors. -/
  factor (l : L) (i : Fin (index.obj l).len) : SSet.{u}
  /-- The projections to the factors. -/
  proj (l : L) (i : Fin (index.obj l).len) : functor.obj l ⟶ factor l i

namespace MultilinearDiagram

variable {ι : Type w'} (K : ι → SSet.{u}) {L : Type u} [SmallCategory L]
  (M : MultilinearDiagram L)

/-- The family of projections at the elements of a fibre. -/
abbrev fiberProjections {l : L} {n : FinPointed.{u}} (α : M.index.obj l ⟶ n) (j : Fin n.len)
    (i : FinPointed.Hom.Over α j) : M.functor.obj l ⟶ M.factor l i.val :=
  M.proj l i.val

/-- Every component of `M β : M l ⟶ M l'` is a functor of the corresponding components of `M l`
that preserves colimits of the shapes `K` in each variable. -/
@[expose]
def IsMultilinear : Prop :=
  ∀ ⦃l l' : L⦄ (β : l ⟶ l') (j : Fin (M.index.obj l').len),
    IsMultilinearOver K (M.fiberProjections (M.index.map β) j) (M.functor.map β ≫ M.proj l' j)


variable {K M} (P : SSet.{u} → Prop) [IsColimitClass K P]

variable (K M) in
/-- The functors in the component `l` of an element over `α`. -/
abbrev component (n : L) (Y : MultilinearOperators K P) (α : M.index.obj n ⟶ Y.idx)
    (l : Fin Y.idx.len) : SSet.{u} :=
  multilinearOver K (Y.fam l) (M.fiberProjections α l)

variable (K M) in
/-- The values of the copresheaves. -/
abbrev values (n : L) (Y : MultilinearOperators K P) : SSet.{u} :=
  sigmaObj fun α : M.index.obj n ⟶ Y.idx ↦ piObj (component K M P n Y α)

variable {P}

omit [IsColimitClass K P] in
/-- Elements over the same map are equal if their components are. -/
lemma values_ext {n : L} {Y : MultilinearOperators K P} {k : SimplexCategoryᵒᵖ}
    {α β : M.index.obj n ⟶ Y.idx} {f : ∀ l, (component K M P n Y α l).obj k}
    {g : ∀ l, (component K M P n Y β l).obj k} (hα : α = β) (h : ∀ l, (f l).val = (g l).val) :
    (⟨α, f⟩ : (values K M P n Y).obj k) = ⟨β, g⟩ := by
  subst hα
  exact congrArg (Sigma.mk α) (funext fun l ↦ Subtype.ext (h l))

/-- The action of a simplex of multilinear functors on an element. -/
@[expose]
def actSimplex {n : L} {Y Z : MultilinearOperators K P} {k : SimplexCategoryᵒᵖ}
    (f : (values K M P n Y).obj k) (g : (mapping Y Z).obj k) : (values K M P n Z).obj k :=
  have (l : Fin Y.idx.len) : (Y.fam l).Quasicategory := IsColimitClass.quasicategory K (Y.prop l)
  ⟨f.1 ≫ g.1, fun l ↦ ⟨(familyComp (M.functor.obj n)
      (fun j : FinPointed.Hom.Over g.1 l ↦ Y.fam j.val)
      (Z.fam l)).app k (fun j ↦ (f.2 j.val).val, (g.2 l).val),
    familyComp_mem (q := M.fiberProjections (f.1 ≫ g.1) l) (overIncl f.1 g.1 l)
      (bijective_overIncl f.1 g.1 l) (fun j ↦ (f.2 j.val).property) (g.2 l).property⟩⟩

variable (K M P) in
/-- The copresheaf of functors out of `M⟨n⟩` that are multilinear over the projections. -/
@[expose]
def copresheaf (n : L) : SimplicialCopresheaf (MultilinearOperators K P) where
  obj Y := values K M P n Y
  act Y Z :=
    { app k := ↾fun x ↦ actSimplex x.1 x.2
      naturality k k' f := by
        ext x
        refine Sigma.ext rfl (heq_of_eq (funext fun l ↦ Subtype.ext ?_))
        exact (map_familyComp_app (M.functor.obj n)
          (fun j : FinPointed.Hom.Over x.2.1 l ↦ Y.fam j.val)
          (Z.fam l) f (fun j ↦ (x.1.2 j.val).val) (x.2.2 l).val).symm }
  act_id Y := by
    ext k x
    exact values_ext rfl fun _ ↦ rfl
  act_comp Y Z W := by
    ext k x
    exact values_ext rfl fun _ ↦ rfl

/-- The degree of an element: the underlying map of finite pointed sets. -/
@[expose]
def degree {n : L} {Y : MultilinearOperators K P} {k : SimplexCategoryᵒᵖ}
    (x : (values K M P n Y).obj k) :
    FinPointed.mk.{u + 1} (M.index.obj n).len ⟶ (toFinPointed K P).obj Y :=
  .mk x.1.toFun x.1.map_zero

variable (M) in
/-- The index functor to finite pointed sets in a larger universe. -/
@[expose]
def liftIndex : ULift.{u + 1} L ⥤ FinPointed.{u + 1} where
  obj n := .mk (M.index.obj n.down).len
  map {X Y} f := .mk (M.index.map (X := X.down) (Y := Y.down) f).toFun
    (M.index.map (X := X.down) (Y := Y.down) f).map_zero
  map_id X := FinPointed.hom_ext fun i ↦
    (congrFun (congrArg FinPointed.Hom.toFun (M.index.map_id X.down)) i :)
  map_comp {X Y Z} f g := FinPointed.hom_ext fun i ↦ (congrFun (congrArg FinPointed.Hom.toFun
    (M.index.map_comp (X := X.down) (Y := Y.down) (Z := Z.down) f g)) i :)

namespace IsMultilinear

variable [∀ l i, Quasicategory (M.factor l i)] (hM : M.IsMultilinear K)
include hM

/-- Restriction along a map of finite pointed sets. -/
@[expose]
def restrict {m n : L} (β : m ⟶ n) (Y : MultilinearOperators K P) :
    values K M P n Y ⟶ values K M P m Y where
  app k := ↾fun x ↦ ⟨M.index.map β ≫ x.1, fun l ↦
    ⟨((pre (M.functor.map β)).app _).app k (x.2 l).val,
      pre_app_mem_multilinearOver (q' := M.fiberProjections (M.index.map β ≫ x.1) l)
        (overIncl (M.index.map β) x.1 l) (bijective_overIncl (M.index.map β) x.1 l)
          (M.functor.map β) (fun j ↦ hM β j.val) (x.2 l).property⟩⟩
  naturality k k' f := by
    ext x
    refine Sigma.ext rfl (heq_of_eq (funext fun l ↦ Subtype.ext ?_))
    let φ := (pre (M.functor.map β)).app (Y.fam l)
    have h := NatTrans.naturality_apply φ f (x.2 l).val
    exact h

variable (P) in
/-- The diagram of copresheaves. -/
@[expose]
def diagram : CopresheafDiagram (ULift.{u + 1} L) (MultilinearOperators K P) where
  obj n := copresheaf K M P n.down
  map β :=
    { app Y := hM.restrict β Y
      naturality Y Z := by
        ext k x
        refine values_ext rfl fun l ↦ ?_
        exact pre_app_familyComp_app _ _ _ _ _ }
  map_id n Y := by
    ext k x
    refine values_ext ((congrArg (· ≫ x.1) (M.index.map_id n.down)).trans
      (Category.id_comp _)) fun l ↦ ?_
    refine Functor.functorHom_ext fun c a ↦ ?_
    ext z
    refine (pre_app_app_app _ _ _ _).trans (congrArg (Functor.HomObj.app (x.2 l).val c a) ?_)
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (M.functor.map_id n.down) c) z
  map_comp f g Y := by
    ext k x
    refine values_ext ((congrArg (· ≫ x.1) (M.index.map_comp (X := _) f g)).trans
      (Category.assoc _ _ _)) fun l ↦ ?_
    refine Functor.functorHom_ext fun c a ↦ ?_
    ext z
    refine (pre_app_app_app _ _ _ _).trans (Eq.trans ?_
      ((pre_app_app_app _ _ _ _).trans (pre_app_app_app _ _ _ _)).symm)
    refine congrArg (Functor.HomObj.app (x.2 l).val c a) ?_
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (M.functor.map_comp (X := _) f g) c) z

end IsMultilinear

variable (K M) in
/-- The sequence of the factors of `M l`, indexed by the finite set of `l`. -/
@[expose, simps]
def sequence (hP : ∀ l i, P (M.factor l i)) (l : L) : MultilinearOperators K P where
  idx := M.index.obj l
  fam := M.factor l
  prop := hP l

variable (K M) in
/-- The element of `M l ⟶ (factor l 0, …, factor l n)` given by the projections. -/
@[expose]
def projections (hP : ∀ l i, P (M.factor l i)) (l : L) :
    (values K M P l (sequence K M hP l)) _⦋0⦌ :=
  have (j : Fin (M.index.obj l).len) :
    Subsingleton (FinPointed.Hom.Over (𝟙 (M.index.obj l)) j) := inferInstance
  ⟨𝟙 (M.index.obj l), fun j ↦ ⟨(ihomObj₀Equiv _ _).symm (M.proj l j),
    (mem_multilinearOver_obj_zero_iff _).2 ((congrArg (IsMultilinearOver K _)
      (Equiv.apply_symm_apply _ _)).mpr
        (isMultilinearOver_self
          (I := FinPointed.Hom.Over (𝟙 (M.index.obj l)) (show Fin (M.index.obj l).len from j)) K
            (M.fiberProjections (𝟙 (M.index.obj l)) j) ⟨j, rfl⟩))⟩⟩

namespace IsMultilinear

variable [∀ l i, Quasicategory (M.factor l i)] (hM : M.IsMultilinear K)
include hM

/-- The map from the corepresentable copresheaf given by the projections is a coproduct of products
of comparison maps. -/
lemma corepMap_projections (hP : ∀ l i, P (M.factor l i)) (l : L) (Y : MultilinearOperators K P) :
    CopresheafDiagram.Cograph.corepMap (hM.diagram P) (l := .up l) (projections K M hP l) Y =
      sigmaObj.map fun α ↦ piObj.map fun j ↦
        toMultilinearOver K (Y.fam j) (M.fiberProjections α j) := by
  ext k x
  refine (CopresheafDiagram.Cograph.corepMap_app_apply _ _ _).trans ?_
  refine values_ext rfl fun j ↦ ?_
  exact familyComp_app_symm_eq_toMultilinearOver (K := K) (D := Y.fam j)
    (q := M.fiberProjections x.1 j) (x.2 j)

/-- **Corepresentability.** Suppose that the projections give an equivalence from `M l` to the
product of its factors, and that the factors have initial objects. Then the copresheaf of functors
out of `M l` that are multilinear over the projections is corepresented by the sequence of the
factors. -/
theorem isWeakHomotopyEquivalence_corepMap (hP : ∀ l i, P (M.factor l i)) (l : L)
    [Quasicategory (M.functor.obj l)]
    {a : ∀ i, (M.factor l i) _⦋0⦌} (ha : ∀ i, (M.factor l i).IsInitialVertex (a i))
    (hn : QCat.IsCategoricalEquivalence (X := ⟨M.functor.obj l, inferInstance⟩)
      (Y := ⟨piObj (M.factor l), inferInstance⟩)
        (ObjectProperty.homMk (piObj.lift (M.proj l))))
    (Y : MultilinearOperators K P) :
    IsWeakHomotopyEquivalence
      (CopresheafDiagram.Cograph.corepMap (hM.diagram P) (l := .up l)
        (projections K M hP l) Y) := by
  rw [corepMap_projections]
  have (j : Fin Y.idx.len) : (Y.fam j).Quasicategory := IsColimitClass.quasicategory K (Y.prop j)
  have h (α : M.index.obj l ⟶ Y.idx) (j) : IsWeakHomotopyEquivalence
      (toMultilinearOver K (Y.fam j) (M.fiberProjections α j)) := by
    refine isWeakHomotopyEquivalence_toMultilinearOver fun x y ↦ ?_
    have h₁ : (pre (piObj.lift (M.fiberProjections α j))).app (Y.fam j) =
        (pre (piObj.reindex Subtype.val (M.factor l))).app (Y.fam j) ≫
          (pre (piObj.lift (M.proj l))).app (Y.fam j) :=
      NatTrans.congr_app (pre_map (piObj.lift (M.proj l))
        (piObj.reindex (Subtype.val : FinPointed.Hom.Over α j → _) (M.factor l))) _
    rw [h₁, rightMappingSpace.map_comp]
    have h₂ := isWeakHomotopyEquivalence_map_pre_reindex (E := Y.fam j) ha
      (fun i : Fin (M.index.obj l).len ↦ α.toFun i.succ = j.succ) x y
    have h₃ := (hn.pre_app (Y.fam j)).isWeakHomotopyEquivalence_rightMappingSpace_map
      (((pre (piObj.reindex Subtype.val (M.factor l))).app (Y.fam j)).app _ x)
      (((pre (piObj.reindex Subtype.val (M.factor l))).app (Y.fam j)).app _ y)
    exact @IsWeakHomotopyEquivalence.comp _ _ _ _ _ h₂ h₃
  have h' (α : M.index.obj l ⟶ Y.idx) := piObj.isWeakHomotopyEquivalence_map fun j ↦
    toMultilinearOver K (Y.fam j) (M.fiberProjections α j)
  have h'' := sigmaObj.isWeakHomotopyEquivalence_map (S := M.index.obj l ⟶ Y.idx) fun α ↦
    piObj.map fun j ↦ toMultilinearOver K (Y.fam j) (M.fiberProjections α j)
  exact h''

end IsMultilinear

end MultilinearDiagram

end SSet

end
