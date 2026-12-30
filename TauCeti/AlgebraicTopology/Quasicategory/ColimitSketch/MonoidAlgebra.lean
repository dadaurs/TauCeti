/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.MonoidDiagram
public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.MultilinearSection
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

* `SSet.IsMultilinearMonoid.IsAssociatedAlgebra`: the commutative algebra object associated
  with `M`, characterized by a universal property.

## Main results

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
abbrev Represents (hA : P (M.obj (.mk 1))) {m n : FinPointed.{u}} (β : m ⟶ n)
    (g : constantSequence K M hA m ⟶ constantSequence K M hA n) : Prop :=
  MultilinearDiagram.Represents (M := monoidDiagram M) (fun _ _ ↦ hA) β g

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

omit [∀ n, Quasicategory (M.obj n)] in
/-- Let `s` be a functor from the nerve of the category of finite pointed sets to the category of
multilinear functors whose values are equivalent to the sequences `(A, …, A)` and whose values on
morphisms are represented by the operations of `M`. Then `s` sends inert maps to coCartesian
edges. -/
lemma isCoCartesian_map_of_isInert (hA : P (M.obj (.mk 1)))
    [CoCartesianFibration (projection (toFinPointed K P))]
    {s : nerve FinPointed.{u + 1} ⟶ SimplicialNerve (MultilinearOperators K P)}
    {e : ∀ n : FinPointed.{u + 1}, Edge
      ((vertexEquiv _).symm (constantSequence K M hA (.mk n.len))) (s.app _ (nerveEquiv.symm n))}
    (he : ∀ n, (e n).IsEquivalence)
    (h : ∀ ⦃m n : FinPointed.{u + 1}⦄ (β : m ⟶ n)
      (g : constantSequence K M hA (.mk m.len) ⟶ constantSequence K M hA (.mk n.len)),
      Represents hA (.mk β.toFun β.map_zero) g →
      homMk (e m) ≫ homMk ((nerve.edgeMk β).map s) = homMk (edgeMk g) ≫ homMk (e n))
    {x y : (nerve FinPointed.{u + 1}) _⦋0⦌} (ε : Edge x y) (hε : FinPointed.inert ε.edge.hom) :
    (ε.map s).IsCoCartesian (projection (toFinPointed K P)) := by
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
/-- A commutative algebra object `R` in the symmetric monoidal `∞`-category of multilinear functors
is *associated* with `M` if `R⟨n⟩` corepresents the functors out of `M⟨n⟩` which are multilinear
over the inert projections, coherently in `n`. -/
@[expose]
def IsAssociatedAlgebra (hM : IsMultilinearMonoid K M) (hA : P (M.obj (.mk 1)))
    (R : (InfinityOperad.commAlgebras (projection (toFinPointed K P)) : SSet) _⦋0⦌) : Prop :=
  MultilinearDiagram.IsMultilinear.IsAssociated (M := monoidDiagram M) hM (fun _ _ ↦ hA)
    lowerFinPointed (ihomOver.obj₀Equiv R.val).val

/-- **Homotopy commutative monoids are commutative algebras.** Let `A = M⟨1⟩`. There is a
commutative algebra object `R` in the symmetric monoidal `∞`-category of multilinear functors with
equivalences `e n` from the sequence `(A, …, A)` to `R⟨n⟩` over the identity of `⟨n⟩`; for `n = 1`
this identifies the underlying object of `R` with `A`. Under these equivalences, the operation of
`R` given by a map `β` of finite pointed sets is each morphism whose components are the components
of `M β`. Moreover `R` is associated with `M` in the sense of `IsAssociatedAlgebra`. -/
theorem exists_commAlgebra (hM : IsMultilinearMonoid K M) (hA : P (M.obj (.mk 1)))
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
  obtain ⟨s, e, hs, he, hu, h, hR'⟩ := MultilinearDiagram.IsMultilinear.exists_isAssociated
    (M := monoidDiagram M) (P := P) hM (fun _ _ ↦ hA) (fun _ _ ↦ ⟨a, ha⟩) hS lowerFinPointed
  obtain ⟨R, hR⟩ := (ihomOver.obj₀Equiv (p := projection (toFinPointed K P))
    (f := 𝟙 _)).surjective ⟨s, hs⟩
  obtain rfl : (ihomOver.obj₀Equiv R).val = s := congrArg Subtype.val hR
  exact ⟨⟨R, (InfinityOperad.mem_commAlgebras_obj₀_iff _).2 fun _ _ ε hε ↦
    isCoCartesian_map_of_isInert hA he h ε hε⟩, e, he, hu, h, hR'⟩

end IsMultilinearMonoid

end SSet

end
