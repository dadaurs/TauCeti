/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.MultilinearDiagram
public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.CoCartesian
import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.InertLift

/-!
# The functor associated with a diagram of multilinear functors

Let `M` be a diagram of quasicategories on a small category `L`, whose value at `l` is a power
`A ^ n` of a quasicategory `A` with an initial object, and which acts by functors of several
variables that preserve certain colimits in each variable. We show that `M` gives a functor from
the nerve of `L` to the simplicial nerve of the category of multilinear functors, which sends `l`
to the sequence `(A, …, A)`. It lies strictly over the functor from `L` to finite pointed sets.

## Main definitions

* `SSet.MultilinearDiagram.Represents`: a morphism of sequences represents a map of the diagram.
* `SSet.MultilinearDiagram.IsMultilinear.IsAssociated`: the functor is associated with the diagram,
  which characterizes it by a universal property.

## Main results

* `SSet.MultilinearDiagram.IsMultilinear.exists_isAssociated`

## References

* J. Lurie, *Higher Algebra*, Proposition 2.4.2.5 and §4.8.1.
-/

public section

universe w' u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite Simplicial
  SimplicialCategory SimplicialNerve TauCeti

namespace SSet

open MultilinearOperators HomotopyCategory

attribute [local instance] uliftCategory

namespace MultilinearDiagram

variable {ι : Type w'} {K : ι → SSet.{u}} {L : Type u} [SmallCategory L]
  {M : MultilinearDiagram L} {P : SSet.{u} → Prop}

/-- A morphism `g` between the sequences of the factors of `M l` and `M l'` represents the map `M β`
if its components are equivalent to those of `M β`. -/
@[expose]
def Represents (hP : ∀ l i, P (M.factor l i)) {l l' : L} (β : l ⟶ l')
    (g : sequence K M hP l ⟶ sequence K M hP l') : Prop :=
  g.1 = M.index.map β ∧ ∀ j, Nonempty
    (HomotopyCategory.mk ((ihomObj₀Equiv _ _).symm
        (piObj.lift (M.fiberProjections g.1 j) ≫ MultilinearOperators.functor g j)) ≅
      HomotopyCategory.mk ((ihomObj₀Equiv _ _).symm (M.functor.map β ≫ M.proj l' j)))

namespace IsMultilinear

variable [IsColimitClass K P] [∀ l i, Quasicategory (M.factor l i)]

omit [IsColimitClass K P] [∀ l i, Quasicategory (M.factor l i)] in
/-- Edges between elements over the same map are given by edges between their components. -/
private lemma nonempty_edge_values {n : L} {Y : MultilinearOperators K P}
    {α : M.index.obj n ⟶ Y.idx} {f g : ∀ l, (component K M P n Y α l : SSet) _⦋0⦌}
    (h : ∀ l, Nonempty (Edge (f l) (g l))) :
    Nonempty (Edge (X := values K M P n Y) ⟨α, f⟩ ⟨α, g⟩) := by
  let e l := (h l).some
  exact ⟨.mk ⟨α, fun l ↦ (e l).edge⟩ (values_ext rfl fun l ↦ congrArg Subtype.val (e l).src_eq)
    (values_ext rfl fun l ↦ congrArg Subtype.val (e l).tgt_eq)⟩

variable (hM : M.IsMultilinear K)
include hM

private lemma corepMap_projections_app (hP : ∀ l i, P (M.factor l i)) {m n : L}
    (g : sequence K M hP m ⟶ sequence K M hP n) :
    (CopresheafDiagram.Cograph.corepMap (hM.diagram P) (l := .up m)
      (projections K M hP m) _).app _ (homEquiv' _ _ g) =
        (⟨g.1, fun l ↦ (toMultilinearOver K _ (M.fiberProjections g.1 l)).app _ (g.2 l)⟩ :
          (values K M P m (sequence K M hP n)) _⦋0⦌) := by
  rw [corepMap_projections, MultilinearOperators.homEquiv'_apply]
  rfl

private lemma restrict_projections (hP : ∀ l i, P (M.factor l i)) {m n : L} (β : m ⟶ n) :
    ∃ w : ∀ l, (component K M P m (sequence K M hP n) (M.index.map β) l : SSet) _⦋0⦌,
      (((hM.diagram P).map (l := .up m) (l' := .up n) β).app _).app _ (projections K M hP n) =
        (⟨M.index.map β, w⟩ : (values K M P m (sequence K M hP n)) _⦋0⦌) ∧
      ∀ l, (w l).val = (ihomObj₀Equiv _ _).symm (M.functor.map β ≫ M.proj n l) :=
  ⟨fun l ↦ ((hM.restrict β _).app _ (projections K M hP n)).2 l, rfl,
    fun _ ↦ pre_app_app_ihomObj₀Equiv_symm _ _⟩

private lemma nonempty_edge_of_represents {hP : ∀ l i, P (M.factor l i)} {m n : L}
    {β : m ⟶ n} {g : sequence K M hP m ⟶ sequence K M hP n}
    (hg : Represents hP β g) : Nonempty (Edge
      ((CopresheafDiagram.Cograph.corepMap (hM.diagram P) (l := .up m)
        (projections K M hP m) _).app _ (homEquiv' _ _ g))
      ((((hM.diagram P).map (l := .up m) (l' := .up n) β).app _).app _
        (projections K M hP n))) := by
  obtain ⟨g₁, g₂⟩ := g
  obtain ⟨rfl, h⟩ := hg
  obtain ⟨w, hw, hw'⟩ := hM.restrict_projections (m := m) (n := n) hP β
  refine (congrArg₂ (fun x y ↦ Nonempty (Edge x y))
    (hM.corepMap_projections_app hP (m := m) (n := n) ⟨M.index.map β, g₂⟩) hw).mpr ?_
  refine nonempty_edge_values (Y := sequence K M hP n) fun l ↦ ?_
  have (k : Fin (M.index.obj n).len) :
    ((ihom (M.functor.obj m)).obj (M.factor n k)).Quasicategory := inferInstance
  have : ((ihom (M.functor.obj m)).obj
    ((sequence K M hP n).fam l)).Quasicategory := this l
  obtain ⟨e, he⟩ := nonempty_iso_mk_iff.1 (h l)
  exact nonempty_edge_inf_core (e.ofEq
    ((Equiv.symm_apply_eq _).2 (ihomObj₀Equiv_pre_app _ _).symm) (hw' l).symm)
    ((Edge.isEquivalence_ofEq_iff _ _).2 he)

omit [IsColimitClass K P] [∀ l i, Quasicategory (M.factor l i)] in
/-- Every map of the diagram is represented by a morphism of sequences. -/
lemma exists_represents (hP : ∀ l i, P (M.factor l i)) {l l' : L} (β : l ⟶ l') :
    ∃ g : sequence K M hP l ⟶ sequence K M hP l', Represents hP β g := by
  choose G hG hG' using hM β
  refine ⟨⟨M.index.map β, fun j ↦ ⟨(ihomObj₀Equiv _ _).symm (G j),
    (mem_multilinear_obj_zero_iff _).2
      ((congrArg (ColimitSketch.IsContinuous _) (Equiv.apply_symm_apply _ _)).mpr (hG j))⟩⟩,
        rfl, fun j ↦ ?_⟩
  refine ⟨eqToIso (congrArg (fun F ↦ HomotopyCategory.mk ((ihomObj₀Equiv _ _).symm F)) ?_) ≪≫
    (hG' j).some.symm⟩
  exact congrArg (piObj.lift _ ≫ ·) (Equiv.apply_symm_apply _ _)

/-- A functor `s` from the nerve of `I` to the simplicial nerve of the category of multilinear
functors is *associated* with the restriction of `M` along `E` if `s i` corepresents the functors
out of `M (E i)` which are multilinear over the projections, coherently in `i`. -/
@[expose]
def IsAssociated (hP : ∀ l i, P (M.factor l i)) {I : Type (u + 1)} [SmallCategory I]
    (E : I ⥤ ULift.{u + 1} L) (s : nerve I ⟶ SimplicialNerve (MultilinearOperators K P)) : Prop :=
  CopresheafDiagram.Cograph.Corepresents (hM.diagram P) (fun n ↦ projections K M hP n.down) E s

/-- The spaces of multilinear functors out of a member of the diagram are Kan complexes. -/
lemma kanComplex_diagram (n : ULift.{u + 1} L) (Y : MultilinearOperators K P) :
    KanComplex (((hM.diagram P).obj n).obj Y) := by
  have (l : Fin Y.idx.len) : (Y.fam l).Quasicategory := IsColimitClass.quasicategory K (Y.prop l)
  have (α : M.index.obj n.down ⟶ Y.idx) (l) :
    KanComplex (component K M P n.down Y α l) := inferInstance
  exact sigmaObj.kanComplex

variable {hM} in
/-- The value of an associated functor on a morphism is given, up to equivalences of its values with
the sequences of factors, by each multilinear operation that represents this morphism. -/
theorem IsAssociated.exists_edges [∀ l, Quasicategory (M.functor.obj l)]
    {hP : ∀ l i, P (M.factor l i)} (h₀ : ∀ l i, ∃ a, (M.factor l i).IsInitialVertex a)
    (hS : ∀ l, QCat.IsCategoricalEquivalence (X := ⟨M.functor.obj l, inferInstance⟩)
      (Y := ⟨piObj (M.factor l), inferInstance⟩)
        (ObjectProperty.homMk (piObj.lift (M.proj l))))
    {I : Type (u + 1)} [SmallCategory I] {E : I ⥤ ULift.{u + 1} L}
    {s : nerve I ⟶ SimplicialNerve (MultilinearOperators K P)} (hs : hM.IsAssociated hP E s) :
    ∃ e : ∀ i, Edge ((vertexEquiv _).symm (sequence K M hP (E.obj i).down))
        (s.app _ (nerveEquiv.symm i)),
      (∀ i, (e i).IsEquivalence) ∧
      ∀ ⦃i j : I⦄ (f : i ⟶ j) (g : sequence K M hP (E.obj i).down ⟶
          sequence K M hP (E.obj j).down),
        Represents hP (l := (E.obj i).down) (l' := (E.obj j).down) (E.map f) g →
        homMk (e i) ≫ homMk ((nerve.edgeMk f).map s) = homMk (edgeMk g) ≫ homMk (e j) := by
  obtain ⟨e, he, h⟩ := CopresheafDiagram.Cograph.Corepresents.exists_edges
    (hM.kanComplex_diagram (P := P)) (fun n Y ↦ hM.isWeakHomotopyEquivalence_corepMap hP n.down
      (fun i ↦ (h₀ n.down i).choose_spec) (hS n.down) Y) hs
  exact ⟨e, he, fun i j f g hg ↦ h f g (hM.nonempty_edge_of_represents hg)⟩

/-- **Diagrams of multilinear functors.** Suppose that the values of `M` are the products
of their factors, and that the factors have initial objects. Let `E` be a functor from a category
`I` to `L`. There is a functor `s` from the nerve of `I` to the simplicial nerve of the category of
multilinear functors which is associated with the restriction of `M` to `I`. It lies strictly over
the index functor, its value at `i` is equivalent to the sequence of the factors of `M (E i)` over
the identity, and its value on a morphism is given by each morphism that represents the map of the
diagram. -/
theorem exists_isAssociated [∀ l, Quasicategory (M.functor.obj l)] (hP : ∀ l i, P (M.factor l i))
    (h₀ : ∀ l i, ∃ a, (M.factor l i).IsInitialVertex a)
    (hS : ∀ l, QCat.IsCategoricalEquivalence (X := ⟨M.functor.obj l, inferInstance⟩)
      (Y := ⟨piObj (M.factor l), inferInstance⟩)
        (ObjectProperty.homMk (piObj.lift (M.proj l))))
    {I : Type (u + 1)} [SmallCategory I] (E : I ⥤ ULift.{u + 1} L) :
    ∃ (s : nerve I ⟶ SimplicialNerve (MultilinearOperators K P))
      (e : ∀ i, Edge ((vertexEquiv _).symm (sequence K M hP (E.obj i).down))
        (s.app _ (nerveEquiv.symm i))),
      s ≫ projection (toFinPointed K P) = nerveMap (E ⋙ M.liftIndex) ∧
      (∀ i, (e i).IsEquivalence) ∧
      (∀ i, ((e i).map (projection (toFinPointed K P))).edge =
        (nerve.edgeMk (𝟙 (M.liftIndex.obj (E.obj i)))).edge) ∧
      (∀ ⦃i j : I⦄ (f : i ⟶ j) (g : sequence K M hP (E.obj i).down ⟶
          sequence K M hP (E.obj j).down),
        Represents hP (l := (E.obj i).down) (l' := (E.obj j).down) (E.map f) g →
        homMk (e i) ≫ homMk ((nerve.edgeMk f).map s) = homMk (edgeMk g) ≫ homMk (e j)) ∧
      hM.IsAssociated hP E s := by
  have key := CopresheafDiagram.Cograph.exists_diagram_of_isWeakHomotopyEquivalence
    (Θ := hM.diagram P) (πL := M.liftIndex) (πD := toFinPointed K P)
    (deg := fun n Y x ↦ degree x) (a := fun n ↦ sequence K M hP n.down)
    (r := fun n ↦ projections K M hP n.down) ?_
    (fun n Y ↦ hM.isWeakHomotopyEquivalence_corepMap hP n.down (fun i ↦ (h₀ n.down i).choose_spec)
      (hS n.down) Y) ?_ ?_ ?_ ?_ E
  · obtain ⟨s, e, hs, he, hu, h, hc⟩ := key
    refine ⟨s, e, hs, he, fun i ↦ ?_,
      fun i j f g hg ↦ h f g (hM.nonempty_edge_of_represents hg), hc⟩
    obtain ⟨u, hu, hu'⟩ := hu i
    obtain rfl : u = 𝟙 (M.liftIndex.obj (E.obj i)) := (Category.id_comp u).symm.trans hu
    exact hu'
  · exact hM.kanComplex_diagram
  · intro m n f d x
    rfl
  · intro n d d' x g
    rfl
  · intro n d x
    rfl
  · intro n
    exact inferInstanceAs (IsIso (𝟙 (FinPointed.mk.{u + 1} (M.index.obj n.down).len)))

end IsMultilinear

end MultilinearDiagram

end SSet

end
