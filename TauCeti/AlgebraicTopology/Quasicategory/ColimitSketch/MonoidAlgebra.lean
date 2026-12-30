/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.MonoidDiagram
public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.CoCartesian
public import TauCeti.AlgebraicTopology.Quasicategory.InfinityOperad.Algebras
import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.Unary
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Cancellation
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Composition
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Equivalence

/-!
# Homotopy commutative monoids with multilinear operations are commutative algebras

Let `M` be a functor from finite pointed sets to quasicategories such that `M⟨n⟩ ⟶ M⟨1⟩ ^ n` is an
equivalence for all `n` and such that its operations of several variables preserve certain colimits
in each variable. We show that `M⟨1⟩` underlies a commutative algebra object in the symmetric
monoidal `∞`-category of multilinear functors.

## Main definitions

* `SSet.IsMultilinearMonoid.IsAssociatedAlgebra`: the commutative algebra object associated with `M`,
  characterized by a universal property.

## Main results

* `SSet.IsMultilinearMonoid.exists_section`: the section of the simplicial nerve of the category of
  multilinear functors over the nerve of finite pointed sets, with its operations.
* `SSet.IsMultilinearMonoid.exists_commAlgebra`: the commutative algebra object.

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

namespace IsMultilinearMonoid

variable {ι : Type w'} {K : ι → SSet.{u}} {M : FinPointed.{u} ⥤ SSet.{u}}
  [∀ n, Quasicategory (M.obj n)] {P : SSet.{u} → Prop} [IsColimitClass K P]

/-- Lowering the universe of a finite pointed set. -/
@[expose]
def lowerFinPointed : FinPointed.{u + 1} ⥤ ULift.{u + 1} FinPointed.{u} where
  obj n := .up (.mk n.len)
  map {m n} f := show FinPointed.mk m.len ⟶ FinPointed.mk n.len from .mk f.toFun f.map_zero

/-- A morphism `g : (A, …, A) ⟶ (A, …, A)` represents the operations of `M` over `β` if its
components are equivalent to those of `M β`. -/
@[expose]
def Represents (hA : P (M.obj (.mk 1))) {m n : FinPointed.{u}} (β : m ⟶ n)
    (g : constantSequence K M hA m ⟶ constantSequence K M hA n) : Prop :=
  g.1 = β ∧ ∀ l, Nonempty
    (mk ((ihomObj₀Equiv _ _).symm (piObj.lift (fiberProjections M g.1 l) ≫ functor g l)) ≅
      mk ((ihomObj₀Equiv _ _).symm (M.map β ≫ M.map (FinPointed.ρ l))))

variable (hM : IsMultilinearMonoid K M)
include hM

omit [∀ n, Quasicategory (M.obj n)] hM [IsColimitClass K P] in
/-- Edges between elements over the same map are given by edges between their components. -/
private lemma nonempty_edge_values {n : FinPointed.{u}} {Y : MultilinearOperators K P}
    {α : n ⟶ Y.idx} {f g : ∀ l, (component K M P n Y α l : SSet) _⦋0⦌}
    (h : ∀ l, Nonempty (Edge (f l) (g l))) :
    Nonempty (Edge (X := values K M P n Y) ⟨α, f⟩ ⟨α, g⟩) := by
  let e l := (h l).some
  exact ⟨.mk ⟨α, fun l ↦ (e l).edge⟩ (values_ext fun l ↦ congrArg Subtype.val (e l).src_eq)
    (values_ext fun l ↦ congrArg Subtype.val (e l).tgt_eq)⟩

private lemma corepMap_projections_app (hA : P (M.obj (.mk 1))) {m n : FinPointed.{u}}
    (g : constantSequence K M hA m ⟶ constantSequence K M hA n) :
    (CopresheafDiagram.Cograph.corepMap (hM.diagram P) (l := .up m)
      (projections K M hA m) _).app _ (homEquiv' _ _ g) =
        (⟨g.1, fun l ↦ (toMultilinearOver K _ (fiberProjections M g.1 l)).app _ (g.2 l)⟩ :
          (values K M P m (constantSequence K M hA n)) _⦋0⦌) := by
  rw [corepMap_projections, MultilinearOperators.homEquiv'_apply]
  rfl

private lemma restrict_projections (hA : P (M.obj (.mk 1))) {m n : FinPointed.{u}} (β : m ⟶ n) :
    ∃ w : ∀ l, (component K M P m (constantSequence K M hA n) β l : SSet) _⦋0⦌,
      (((hM.diagram P).map (l := .up m) (l' := .up n) β).app _).app _ (projections K M hA n) =
        (⟨β, w⟩ : (values K M P m (constantSequence K M hA n)) _⦋0⦌) ∧
      ∀ l, (w l).val = (ihomObj₀Equiv _ _).symm (M.map β ≫ M.map (FinPointed.ρ l)) :=
  ⟨fun l ↦ ((hM.restrict β _).app _ (projections K M hA n)).2 l, rfl,
    fun _ ↦ pre_app_app_ihomObj₀Equiv_symm _ _⟩

private lemma nonempty_edge_of_represents {hA : P (M.obj (.mk 1))} {m n : FinPointed.{u}}
    {β : m ⟶ n} {g : constantSequence K M hA m ⟶ constantSequence K M hA n}
    (hg : Represents hA β g) : Nonempty (Edge
      ((CopresheafDiagram.Cograph.corepMap (hM.diagram P) (l := .up m)
        (projections K M hA m) _).app _ (homEquiv' _ _ g))
      ((((hM.diagram P).map (l := .up m) (l' := .up n) β).app _).app _
        (projections K M hA n))) := by
  obtain ⟨rfl, h⟩ := hg
  obtain ⟨w, hw, hw'⟩ := hM.restrict_projections (m := m) (n := n) hA g.1
  rw [corepMap_projections_app, hw]
  refine nonempty_edge_values (Y := constantSequence K M hA n) fun l ↦ ?_
  have : ((ihom (M.obj m)).obj (M.obj (.mk 1))).Quasicategory := inferInstance
  have : ((ihom (M.obj (constantSequence K M hA m).idx)).obj
    ((constantSequence K M hA n).fam l)).Quasicategory := this
  obtain ⟨e, he⟩ := nonempty_iso_mk_iff.1 (h l)
  exact nonempty_edge_inf_core (e.ofEq
    ((Equiv.symm_apply_eq _).2 (ihomObj₀Equiv_pre_app _ _).symm) (hw' l).symm)
    ((Edge.isEquivalence_ofEq_iff _ _).2 he)

/-- **Homotopy commutative monoids as sections.** -/
theorem exists_section (hA : P (M.obj (.mk 1)))
    {a : (M.obj (.mk 1)) _⦋0⦌} (ha : (M.obj (.mk 1)).IsInitialVertex a)
    (hS : ∀ n : FinPointed.{u}, QCat.IsCategoricalEquivalence (X := ⟨M.obj n, inferInstance⟩)
      (Y := ⟨piObj fun _ : Fin n.len ↦ M.obj (.mk 1), inferInstance⟩)
        (ObjectProperty.homMk (piObj.lift fun i ↦ M.map (FinPointed.ρ i))))
    [CoCartesianFibration (projection (toFinPointed K P))] :
    ∃ (s : nerve FinPointed.{u + 1} ⟶ SimplicialNerve (MultilinearOperators K P))
      (e : ∀ n : FinPointed.{u + 1}, Edge
        ((vertexEquiv _).symm (constantSequence K M hA (.mk n.len))) (s.app _ (nerveEquiv.symm n))),
      s ≫ projection (toFinPointed K P) = 𝟙 _ ∧ (∀ n, (e n).IsEquivalence) ∧
      (∀ n, ((e n).map (projection (toFinPointed K P))).edge =
        (nerve.edgeMk (𝟙 (FinPointed.mk.{u + 1} n.len))).edge) ∧
      (∀ ⦃m n : FinPointed.{u + 1}⦄ (β : m ⟶ n)
        (g : constantSequence K M hA (.mk m.len) ⟶ constantSequence K M hA (.mk n.len)),
        Represents hA (.mk β.toFun β.map_zero) g →
        homMk (e m) ≫ homMk ((nerve.edgeMk β).map s) = homMk (edgeMk g) ≫ homMk (e n)) ∧
      CopresheafDiagram.Cograph.Corepresents (hM.diagram P) (fun n ↦ projections K M hA n.down)
        lowerFinPointed s := by
  have key := CopresheafDiagram.Cograph.exists_diagram_of_isWeakHomotopyEquivalence
    (Θ := hM.diagram P) (πL := liftFinPointed) (πD := toFinPointed K P)
    (deg := fun n Y x ↦ degree x) (a := fun n ↦ constantSequence K M hA n.down)
    (r := fun n ↦ projections K M hA n.down) ?_
    (fun n Y ↦ hM.isWeakHomotopyEquivalence_corepMap hA ha n.down (hS n.down) Y)
    ?_ ?_ ?_ ?_ lowerFinPointed
  · obtain ⟨s, e, hs, he, hu, h, hc⟩ := key
    refine ⟨s, e, hs, he, fun n ↦ ?_,
      fun m n β g hg ↦ h β g (hM.nonempty_edge_of_represents hg), hc⟩
    obtain ⟨u, hu, hu'⟩ := hu n
    obtain rfl : u = 𝟙 (FinPointed.mk.{u + 1} n.len) := (Category.id_comp u).symm.trans hu
    exact hu'
  · intro n Y
    have (l : Fin Y.idx.len) : (Y.fam l).Quasicategory := IsColimitClass.quasicategory K (Y.prop l)
    have (α : n.down ⟶ Y.idx) (l) : KanComplex (component K M P n.down Y α l) := inferInstance
    exact sigmaObj.kanComplex
  · intro m n f d x
    rfl
  · intro n d d' x g
    rfl
  · intro n d x
    rfl
  · intro n
    exact inferInstanceAs (IsIso (𝟙 (FinPointed.mk.{u + 1} n.down.len)))

omit hM

/-- The fibres of an inert map have at most one element. -/
private lemma subsingleton_over {m n : FinPointed.{u}} {β : m ⟶ n} (hβ : β.IsInert)
    (l : Fin n.len) : Subsingleton (FinPointed.Hom.Over β l) :=
  ⟨fun i j ↦ Subtype.ext (hβ.eq_of_toFun_succ_eq i.property j.property)⟩

/-- An inert map followed by an inert projection is an inert projection. -/
private lemma comp_ρ_eq {m n : FinPointed.{u}} {β : m ⟶ n} (hβ : β.IsInert) {l : Fin n.len}
    (i : FinPointed.Hom.Over β l) : β ≫ FinPointed.ρ l = FinPointed.ρ i.val := by
  obtain ⟨j, hj⟩ := ((FinPointed.inert_iff _).1 (FinPointed.inert.comp_mem _ _
    ((FinPointed.inert_iff _).2 hβ)
      ((FinPointed.inert_iff _).2 (FinPointed.isInert_ρ l)))).exists_eq_ρ
  have h : (β ≫ FinPointed.ρ l).toFun i.val.succ = 1 := by simp [i.property]
  rw [hj, FinPointed.ρ_toFun] at h
  have h' : i.val = j := by
    by_contra h'
    simp [h'] at h
  rw [hj, h']

omit [∀ n, Quasicategory (M.obj n)] [IsColimitClass K P] in
/-- An inert map is represented by a universal multilinear functor. -/
lemma exists_represents_of_isInert (hA : P (M.obj (.mk 1))) {m n : FinPointed.{u}} {β : m ⟶ n}
    (hβ : β.IsInert) : ∃ g : constantSequence K M hA m ⟶ constantSequence K M hA n,
      Represents hA β g ∧ IsUniversal g := by
  have hi (l : Fin n.len) : Nonempty (FinPointed.Hom.Over β l) := by
    obtain ⟨i, hi, -⟩ := hβ.existsUnique (Fin.succ_ne_zero l)
    obtain ⟨j, rfl⟩ := FinPointed.exists_eq_succ_of_toFun_ne_zero (g := β)
      (hi ▸ Fin.succ_ne_zero l)
    exact ⟨⟨j, hi⟩⟩
  let i l := (hi l).some
  have := subsingleton_over hβ
  refine ⟨⟨β, fun l ↦ ⟨projSimplex (fun _ ↦ M.obj (.mk 1)) (i l) _, 
    @projSimplex_mem _ _ (FinPointed.Hom.Over β l) (this l) _ _ _⟩⟩,
    ⟨rfl, fun l ↦ ⟨eqToIso (congrArg (fun F ↦ mk ((ihomObj₀Equiv _ _).symm F)) ?_)⟩⟩, fun l ↦ ?_⟩
  · refine (congrArg (piObj.lift _ ≫ ·) (ihomObj₀Equiv_projSimplex _ _)).trans ?_
    refine (piObj.lift_proj _ _).trans ?_
    exact (congrArg M.map (comp_ρ_eq hβ (i l)).symm).trans (M.map_comp _ _)
  · have := this l
    exact (congrArg (fun F ↦ ColimitSketch.IsLocalEquivalence F)
      (ihomObj₀Equiv_projSimplex _ _)).mpr
      (isLocalEquivalence_proj (fun _ ↦ M.obj (.mk 1)) (i l) K)

include hM

omit [∀ n, Quasicategory (M.obj n)] [IsColimitClass K P] in
/-- Every operation is represented by a multilinear functor. -/
lemma exists_represents (hA : P (M.obj (.mk 1))) {m n : FinPointed.{u}} (β : m ⟶ n) :
    ∃ g : constantSequence K M hA m ⟶ constantSequence K M hA n, Represents hA β g := by
  choose G hG hG' using hM β
  refine ⟨⟨β, fun l ↦ ⟨(ihomObj₀Equiv _ _).symm (G l), (mem_multilinear_obj_zero_iff _).2
    ((congrArg (ColimitSketch.IsContinuous _) (Equiv.apply_symm_apply _ _)).mpr (hG l))⟩⟩,
      rfl, fun l ↦ ?_⟩
  refine ⟨eqToIso (congrArg (fun F ↦ mk ((ihomObj₀Equiv _ _).symm F)) ?_) ≪≫ (hG' l).some.symm⟩
  exact congrArg (piObj.lift _ ≫ ·) (Equiv.apply_symm_apply _ _)

/-- A commutative algebra object `R` in the symmetric monoidal `∞`-category of multilinear functors
is *associated* with `M` if `R⟨n⟩` corepresents the functors out of `M⟨n⟩` which are multilinear over
the inert projections, coherently in `n`. -/
@[expose]
def IsAssociatedAlgebra (hA : P (M.obj (.mk 1)))
    (R : (InfinityOperad.commAlgebras (projection (toFinPointed K P)) : SSet) _⦋0⦌) : Prop :=
  CopresheafDiagram.Cograph.Corepresents (hM.diagram P) (fun n ↦ projections K M hA n.down)
    lowerFinPointed (ihomOver.obj₀Equiv R.val).val

/-- **Homotopy commutative monoids are commutative algebras.** Let `A = M⟨1⟩`. There is a
commutative algebra object `R` in the symmetric monoidal `∞`-category of multilinear functors with
equivalences `e n` from the sequence `(A, …, A)` to `R⟨n⟩` over the identity of `⟨n⟩`; for `n = 1`
this identifies the underlying object of `R` with `A`. Under these equivalences, the operation of
`R` given by a map `β` of finite pointed sets is each morphism whose components are the components
of `M β`. Moreover `R` is associated with `M` in the sense of `IsAssociatedAlgebra`. -/
theorem exists_commAlgebra (hA : P (M.obj (.mk 1)))
    {a : (M.obj (.mk 1)) _⦋0⦌} (ha : (M.obj (.mk 1)).IsInitialVertex a)
    (hS : ∀ n : FinPointed.{u}, QCat.IsCategoricalEquivalence (X := ⟨M.obj n, inferInstance⟩)
      (Y := ⟨piObj fun _ : Fin n.len ↦ M.obj (.mk 1), inferInstance⟩)
        (ObjectProperty.homMk (piObj.lift fun i ↦ M.map (FinPointed.ρ i))))
    [CoCartesianFibration (projection (toFinPointed K P))] :
    ∃ (R : (InfinityOperad.commAlgebras (projection (toFinPointed K P)) : SSet) _⦋0⦌)
      (e : ∀ n : FinPointed.{u + 1}, Edge
        ((vertexEquiv _).symm (constantSequence K M hA (.mk n.len)))
        ((ihomOver.obj₀Equiv R.val).val.app _ (nerveEquiv.symm n))),
      (∀ n, (e n).IsEquivalence) ∧
      (∀ n, ((e n).map (projection (toFinPointed K P))).edge =
        (nerve.edgeMk (𝟙 (FinPointed.mk.{u + 1} n.len))).edge) ∧
      (∀ ⦃m n : FinPointed.{u + 1}⦄ (β : m ⟶ n)
        (g : constantSequence K M hA (.mk m.len) ⟶ constantSequence K M hA (.mk n.len)),
        Represents hA (.mk β.toFun β.map_zero) g →
        homMk (e m) ≫ homMk ((nerve.edgeMk β).map (ihomOver.obj₀Equiv R.val).val) =
          homMk (edgeMk g) ≫ homMk (e n)) ∧
      hM.IsAssociatedAlgebra hA R := by
  obtain ⟨s, e, hs, he, hu, h, hR'⟩ := hM.exists_section hA ha hS
  obtain ⟨R, hR⟩ := (ihomOver.obj₀Equiv (p := projection (toFinPointed K P))
    (f := 𝟙 _)).surjective ⟨s, hs⟩
  obtain rfl : (ihomOver.obj₀Equiv R).val = s := congrArg Subtype.val hR
  refine ⟨⟨R, (InfinityOperad.mem_commAlgebras_obj₀_iff _).2 fun x y ε hε ↦ ?_⟩, e, he, hu, h, hR'⟩
  obtain ⟨m, rfl⟩ := nerveEquiv.symm.surjective x
  obtain ⟨n, rfl⟩ := nerveEquiv.symm.surjective y
  obtain ⟨β, rfl⟩ := nerve.edgeMk_surjective ε
  obtain ⟨g, hg, hg'⟩ := exists_represents_of_isInert (K := K) hA
    (β := .mk (m := .mk m.len) (n := .mk n.len) β.toFun β.map_zero)
    ((FinPointed.Hom.isInert_iff _).2
      ((FinPointed.Hom.isInert_iff β).1 ((FinPointed.inert_iff β).1 hε)))
  have hβ := h β g hg
  have := quasicategory_of_innerFibration (projection (toFinPointed K P))
  obtain ⟨c, hc⟩ := homMk_surjective (homMk (edgeMk g) ≫ homMk (e n))
  have hc' : c.IsCoCartesian (projection (toFinPointed K P)) :=
    (isCoCartesian_edgeMk g hg').of_compStruct ((he n).isCoCartesian _)
      ((homMk_comp_homMk_eq_iff _ _ _).1 hc.symm).some
  exact ((he m).isCoCartesian _).right_of_compStruct hc'
    ((homMk_comp_homMk_eq_iff _ _ _).1 (hβ.trans hc.symm)).some

end IsMultilinearMonoid

end SSet

end
