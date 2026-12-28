/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.MonoidDiagram
public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.CoCartesian
public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.InertLift
public import TauCeti.AlgebraicTopology.Quasicategory.InfinityOperad.Algebras
import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.Unary
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Composition
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Equivalence

/-!
# Homotopy commutative monoids with multilinear operations are commutative algebras

Let `M` be a functor from finite pointed sets to quasicategories and let `q : M⟨1⟩ ⟶ A` be a functor
to a quasicategory `A`. Suppose that the operations of `M` are induced by functors of several
variables on `A` that preserve certain colimits in each variable, and that restriction along
`M⟨n⟩ ⟶ A ^ n` is an equivalence on multilinear functors. We show that `A` underlies a commutative
algebra object in the `∞`-operad of multilinear functors.

This `∞`-operad consists of the quasicategories in a given class. We do not assume that the class
has tensor products, so the `∞`-operad need not be a symmetric monoidal `∞`-category.

If `M⟨n⟩ ⟶ M⟨1⟩ ^ n` is an equivalence for all `n` and the operations of `M` preserve the colimits
in each variable, then the assumptions hold for the identity of `M⟨1⟩`, provided that `M⟨1⟩` has an
initial object.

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

variable {ι : Type w'} {K : ι → SSet.{u}} {M : FinPointed.{u} ⥤ SSet.{u}} {A : SSet.{u}}
  {q : M.obj (.mk 1) ⟶ A} {P : SSet.{u} → Prop} [IsColimitClass K P]

/-- Lowering the universe of a finite pointed set. -/
@[expose]
def lowerFinPointed : FinPointed.{u + 1} ⥤ ULift.{u + 1} FinPointed.{u} where
  obj n := .up (.mk n.len)
  map {m n} f := show FinPointed.mk m.len ⟶ FinPointed.mk n.len from .mk f.toFun f.map_zero

variable (q) in
/-- A morphism `g : (A, …, A) ⟶ (A, …, A)` represents the operations of `M` over `β` if its
components, restricted along `q`, are equivalent to those of `M β` followed by `q`. -/
@[expose]
def Represents (hA : P A) {m n : FinPointed.{u}} (β : m ⟶ n)
    (g : constantSequence K hA m ⟶ constantSequence K hA n) : Prop :=
  g.1 = β ∧ ∀ l, Nonempty
    (mk ((ihomObj₀Equiv _ _).symm (piObj.lift (fiberProjections q g.1 l) ≫ functor g l)) ≅
      mk ((ihomObj₀Equiv _ _).symm (M.map β ≫ M.map (FinPointed.ρ l) ≫ q)))

variable [A.Quasicategory] (hM : IsMultilinearMonoid K q)
include hM

omit [A.Quasicategory] hM [IsColimitClass K P] in
/-- Edges between elements over the same map are given by edges between their components. -/
private lemma nonempty_edge_values {n : FinPointed.{u}} {Y : MultilinearOperators K P}
    {α : n ⟶ Y.idx} {f g : ∀ l, (component K q P n Y α l : SSet) _⦋0⦌}
    (h : ∀ l, Nonempty (Edge (f l) (g l))) :
    Nonempty (Edge (X := values K q P n Y) ⟨α, f⟩ ⟨α, g⟩) := by
  let e l := (h l).some
  exact ⟨.mk ⟨α, fun l ↦ (e l).edge⟩ (values_ext fun l ↦ congrArg Subtype.val (e l).src_eq)
    (values_ext fun l ↦ congrArg Subtype.val (e l).tgt_eq)⟩

private lemma corepMap_projections_app (hA : P A) {m n : FinPointed.{u}}
    (g : constantSequence K hA m ⟶ constantSequence K hA n) :
    (CopresheafDiagram.Cograph.corepMap (hM.diagram P) (l := .up m)
      (projections K q hA m) _).app _ (homEquiv' _ _ g) =
        (⟨g.1, fun l ↦ (toMultilinearOver K _ (fiberProjections q g.1 l)).app _ (g.2 l)⟩ :
          (values K q P m (constantSequence K hA n)) _⦋0⦌) := by
  rw [corepMap_projections, MultilinearOperators.homEquiv'_apply]
  rfl

private lemma restrict_projections (hA : P A) {m n : FinPointed.{u}} (β : m ⟶ n) :
    ∃ w : ∀ l, (component K q P m (constantSequence K hA n) β l : SSet) _⦋0⦌,
      (((hM.diagram P).map (l := .up m) (l' := .up n) β).app _).app _ (projections K q hA n) =
        (⟨β, w⟩ : (values K q P m (constantSequence K hA n)) _⦋0⦌) ∧
      ∀ l, (w l).val = (ihomObj₀Equiv _ _).symm (M.map β ≫ M.map (FinPointed.ρ l) ≫ q) :=
  ⟨fun l ↦ ((hM.restrict β _).app _ (projections K q hA n)).2 l, rfl,
    fun _ ↦ pre_app_app_ihomObj₀Equiv_symm _ _⟩

private lemma nonempty_edge_of_represents {hA : P A} {m n : FinPointed.{u}}
    {β : m ⟶ n} {g : constantSequence K hA m ⟶ constantSequence K hA n}
    (hg : Represents q hA β g) : Nonempty (Edge
      ((CopresheafDiagram.Cograph.corepMap (hM.diagram P) (l := .up m)
        (projections K q hA m) _).app _ (homEquiv' _ _ g))
      ((((hM.diagram P).map (l := .up m) (l' := .up n) β).app _).app _
        (projections K q hA n))) := by
  obtain ⟨rfl, h⟩ := hg
  obtain ⟨w, hw, hw'⟩ := hM.restrict_projections (m := m) (n := n) hA g.1
  rw [corepMap_projections_app, hw]
  refine nonempty_edge_values (Y := constantSequence K hA n) fun l ↦ ?_
  have : ((ihom (M.obj m)).obj A).Quasicategory := inferInstance
  have : ((ihom (M.obj (constantSequence K hA m).idx)).obj
    ((constantSequence K hA n).fam l)).Quasicategory := this
  obtain ⟨e, he⟩ := nonempty_iso_mk_iff.1 (h l)
  exact nonempty_edge_inf_core (e.ofEq
    ((Equiv.symm_apply_eq _).2 (ihomObj₀Equiv_pre_app _ _).symm) (hw' l).symm)
    ((Edge.isEquivalence_ofEq_iff _ _).2 he)

/-- **Homotopy commutative monoids as sections.** -/
theorem exists_section (hA : P A)
    (hq : ∀ ⦃m n : FinPointed.{u}⦄ (α : n ⟶ m) (l : Fin m.len) ⦃D : SSet.{u}⦄, P D →
      IsWeakHomotopyEquivalence (toMultilinearOver K D (fiberProjections q α l))) :
    ∃ (s : nerve FinPointed.{u + 1} ⟶ SimplicialNerve (MultilinearOperators K P))
      (e : ∀ n : FinPointed.{u + 1}, Edge
        ((vertexEquiv _).symm (constantSequence K hA (.mk n.len))) (s.app _ (nerveEquiv.symm n))),
      s ≫ projection (toFinPointed K P) = 𝟙 _ ∧ (∀ n, (e n).IsEquivalence) ∧
      (∀ n, ((e n).map (projection (toFinPointed K P))).edge =
        (nerve.edgeMk (𝟙 (FinPointed.mk.{u + 1} n.len))).edge) ∧
      ∀ ⦃m n : FinPointed.{u + 1}⦄ (β : m ⟶ n)
        (g : constantSequence K hA (.mk m.len) ⟶ constantSequence K hA (.mk n.len)),
        Represents q hA (.mk β.toFun β.map_zero) g →
        homMk (e m) ≫ homMk ((nerve.edgeMk β).map s) = homMk (edgeMk g) ≫ homMk (e n) := by
  have key := CopresheafDiagram.Cograph.exists_diagram_of_isWeakHomotopyEquivalence
    (Θ := hM.diagram P) (πL := liftFinPointed) (πD := toFinPointed K P)
    (deg := fun n Y x ↦ degree x) (a := fun n ↦ constantSequence K hA n.down)
    (r := fun n ↦ projections K q hA n.down) ?_
    (fun n Y ↦ hM.isWeakHomotopyEquivalence_corepMap hA n.down (fun _ α ↦ hq α) Y)
    ?_ ?_ ?_ ?_ lowerFinPointed
  · obtain ⟨s, e, hs, he, hu, h⟩ := key
    refine ⟨s, e, hs, he, fun n ↦ ?_, fun m n β g hg ↦ h β g (hM.nonempty_edge_of_represents hg)⟩
    obtain ⟨u, hu, hu'⟩ := hu n
    obtain rfl : u = 𝟙 (FinPointed.mk.{u + 1} n.len) := (Category.id_comp u).symm.trans hu
    exact hu'
  · intro n Y
    have (l : Fin Y.idx.len) : (Y.fam l).Quasicategory := IsColimitClass.quasicategory K (Y.prop l)
    have (α : n.down ⟶ Y.idx) (l) : KanComplex (component K q P n.down Y α l) := inferInstance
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

omit [A.Quasicategory] [IsColimitClass K P] in
/-- An inert map is represented by a universal multilinear functor. -/
lemma exists_represents_of_isInert (hA : P A) {m n : FinPointed.{u}} {β : m ⟶ n}
    (hβ : β.IsInert) : ∃ g : constantSequence K hA m ⟶ constantSequence K hA n,
      Represents q hA β g ∧ IsUniversal g := by
  let i l := (hβ.nonempty_over l).some
  have := hβ.subsingleton_over
  refine ⟨⟨β, fun l ↦ ⟨projSimplex (fun _ ↦ A) (i l) _,
    @projSimplex_mem _ _ (FinPointed.Hom.Over β l) (this l) _ _ _⟩⟩,
    ⟨rfl, fun l ↦ ⟨eqToIso (congrArg (fun F ↦ mk ((ihomObj₀Equiv _ _).symm F)) ?_)⟩⟩, fun l ↦ ?_⟩
  · refine (congrArg (piObj.lift _ ≫ ·) (ihomObj₀Equiv_projSimplex _ _)).trans ?_
    refine (piObj.lift_proj _ _).trans ?_
    exact (congrArg (M.map · ≫ q) (comp_ρ_eq hβ (i l)).symm).trans
      ((congrArg (· ≫ q) (M.map_comp _ _)).trans (Category.assoc _ _ _))
  · have := this l
    exact (congrArg (fun F ↦ ColimitSketch.IsLocalEquivalence F)
      (ihomObj₀Equiv_projSimplex _ _)).mpr
      (isLocalEquivalence_proj (fun _ ↦ A) (i l) K)

omit [A.Quasicategory] in
/-- An edge which is given by a universal multilinear functor, under equivalences of its endpoints
with sequences, is coCartesian. -/
lemma isCoCartesian_of_homMk_comp_eq {X Y : MultilinearOperators K P}
    {x y : (SimplicialNerve (MultilinearOperators K P)) _⦋0⦌} {a : Edge ((vertexEquiv _).symm X) x}
    (ha : a.IsEquivalence) {b : Edge ((vertexEquiv _).symm Y) y} (hb : b.IsEquivalence)
    {g : X ⟶ Y} (hg : IsUniversal g) {ε : Edge x y}
    (h : homMk a ≫ homMk ε = homMk (edgeMk g) ≫ homMk b) :
    ε.IsCoCartesian (projection (toFinPointed K P)) := by
  have := quasicategory_of_innerFibration (projection (toFinPointed K P))
  obtain ⟨c, hc⟩ := homMk_surjective (homMk (edgeMk g) ≫ homMk b)
  have hc' : c.IsCoCartesian (projection (toFinPointed K P)) :=
    (isCoCartesian_edgeMk g hg).of_compStruct (hb.isCoCartesian _)
      ((homMk_comp_homMk_eq_iff _ _ _).1 hc.symm).some
  -- The edge `ε` is the composite of `c` with an inverse of `a`.
  have hm := (Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk _).1 ha
  obtain ⟨i, hi⟩ := homMk_surjective (inv (homMk a))
  have hi' : i.IsEquivalence := by
    rw [Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk, hi]
    infer_instance
  refine (hi'.isCoCartesian _).of_compStruct hc' ((homMk_comp_homMk_eq_iff _ _ _).1 ?_).some
  rw [hi, hc, ← h, IsIso.inv_hom_id_assoc]

include hM

omit [A.Quasicategory] [IsColimitClass K P] in
/-- Every operation is represented by a multilinear functor. -/
lemma exists_represents (hA : P A) {m n : FinPointed.{u}} (β : m ⟶ n) :
    ∃ g : constantSequence K hA m ⟶ constantSequence K hA n, Represents q hA β g := by
  choose G hG hG' using hM β
  refine ⟨⟨β, fun l ↦ ⟨(ihomObj₀Equiv _ _).symm (G l), (mem_multilinear_obj_zero_iff _).2
    ((congrArg (ColimitSketch.IsContinuous _) (Equiv.apply_symm_apply _ _)).mpr (hG l))⟩⟩,
      rfl, fun l ↦ ?_⟩
  refine ⟨eqToIso (congrArg (fun F ↦ mk ((ihomObj₀Equiv _ _).symm F)) ?_) ≪≫ (hG' l).some.symm⟩
  exact congrArg (piObj.lift _ ≫ ·) (Equiv.apply_symm_apply _ _)

/-- **Homotopy commutative monoids are commutative algebras.** Let `q : M⟨1⟩ ⟶ A` be a functor along
which the operations of `M` induce multilinear functors on `A`. There is a
commutative algebra object `R` in the `∞`-operad of multilinear functors with
equivalences `e n` from the sequence `(A, …, A)` to `R⟨n⟩` over the identity of `⟨n⟩`; for `n = 1`
this identifies the underlying object of `R` with `A`. Under these equivalences, the operation of
`R` given by a map `β` of finite pointed sets is each morphism whose components restrict along `q`
to the components of `M β` followed by `q`. -/
theorem exists_commAlgebra (hA : P A)
    (hq : ∀ ⦃m n : FinPointed.{u}⦄ (α : n ⟶ m) (l : Fin m.len) ⦃D : SSet.{u}⦄, P D →
      IsWeakHomotopyEquivalence (toMultilinearOver K D (fiberProjections q α l))) :
    ∃ (R : (InfinityOperad.commAlgebras (projection (toFinPointed K P)) : SSet) _⦋0⦌)
      (e : ∀ n : FinPointed.{u + 1}, Edge
        ((vertexEquiv _).symm (constantSequence K hA (.mk n.len)))
        ((ihomOver.obj₀Equiv R.val).val.app _ (nerveEquiv.symm n))),
      (∀ n, (e n).IsEquivalence) ∧
      (∀ n, ((e n).map (projection (toFinPointed K P))).edge =
        (nerve.edgeMk (𝟙 (FinPointed.mk.{u + 1} n.len))).edge) ∧
      ∀ ⦃m n : FinPointed.{u + 1}⦄ (β : m ⟶ n)
        (g : constantSequence K hA (.mk m.len) ⟶ constantSequence K hA (.mk n.len)),
        Represents q hA (.mk β.toFun β.map_zero) g →
        homMk (e m) ≫ homMk ((nerve.edgeMk β).map (ihomOver.obj₀Equiv R.val).val) =
          homMk (edgeMk g) ≫ homMk (e n) := by
  obtain ⟨s, e, hs, he, hu, h⟩ := hM.exists_section hA hq
  obtain ⟨R, hR⟩ := (ihomOver.obj₀Equiv (p := projection (toFinPointed K P))
    (f := 𝟙 _)).surjective ⟨s, hs⟩
  obtain rfl : (ihomOver.obj₀Equiv R).val = s := congrArg Subtype.val hR
  refine ⟨⟨R, (InfinityOperad.mem_commAlgebras_obj₀_iff _).2 fun x y ε hε ↦ ?_⟩, e, he, hu, h⟩
  obtain ⟨m, rfl⟩ := nerveEquiv.symm.surjective x
  obtain ⟨n, rfl⟩ := nerveEquiv.symm.surjective y
  obtain ⟨β, rfl⟩ := nerve.edgeMk_surjective ε
  obtain ⟨g, hg, hg'⟩ := exists_represents_of_isInert (K := K) hA
    (β := .mk (m := .mk m.len) (n := .mk n.len) β.toFun β.map_zero)
    ((FinPointed.Hom.isInert_iff _).2
      ((FinPointed.Hom.isInert_iff β).1 ((FinPointed.inert_iff β).1 hε)))
  exact isCoCartesian_of_homMk_comp_eq (he m) (he n) hg' (h β g hg)

end IsMultilinearMonoid

end SSet

end
