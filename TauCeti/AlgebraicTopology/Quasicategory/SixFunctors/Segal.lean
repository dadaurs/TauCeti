/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.SixFunctors.Basic
public import TauCeti.AlgebraicTopology.Quasicategory.Tuple.CommAlgebra
import TauCeti.AlgebraicTopology.Quasicategory.CategoricalEquivalence.Product
import TauCeti.AlgebraicTopology.Quasicategory.Tuple.Cartesian

/-!
# Functors to the value of a three-functor formalism on a tuple

Let `D` be a three-functor formalism on `(C, E)` and `a = (x_1, …, x_n)` a tuple of objects of `C`.
The Segal condition says that the pullbacks along the inclusions `x_i ⟶ a` of the entries identify
`D(a)` with the product of the `D(x_i)`. We record the two consequences for functors with values in
`D(a)`: a functor is determined by its components
(`SSet.ThreeFunctorFormalism.nonempty_iso_of_entries`), and the components can be prescribed
(`SSet.ThreeFunctorFormalism.exists_of_entries`).

## References

* J. Lurie, *Higher Algebra*, Definition 2.1.1.10 and Proposition 2.1.2.12.
-/

@[expose] public section

universe u

open CategoryTheory Limits Opposite Simplicial TauCeti

namespace SSet

variable {C : SSet.{u}} [Quasicategory C] {E : Set (C _⦋1⦌)}

namespace tuple

/-- The inclusions `x_i ⟶ a` of the entries of a tuple `a` indexed by `⟨n⟩`: maps over the inert
projections `ρ i` all of whose components are equivalences. -/
structure Entries (n : FinPointed.{u}) (a : (tuple C) _⦋0⦌) where
  /-- The tuple is indexed by `⟨n⟩`. -/
  proj_app : (proj C).app _ a = nerveEquiv.symm (op n)
  /-- The entries, as tuples of length one. -/
  entry : Fin n.len → (tuple C) _⦋0⦌
  /-- The inclusions of the entries. -/
  edge (i : Fin n.len) : (tuple C).Edge (entry i) a
  proj_app_edge (i : Fin n.len) :
    (proj C).app _ (edge i).edge = (nerve.edgeMk (FinPointed.ρ i).op).edge
  isEquivalence_component (i : Fin n.len) (b : ℕ) (h) :
    (Edge.mk' (component (edge i).edge b h)).IsEquivalence

/-- The entries of a tuple of length two. -/
def Entries.pair {a b₁ b₂ : (tuple C) _⦋0⦌} (j₁ : (tuple C).Edge b₁ a) (j₂ : (tuple C).Edge b₂ a)
    (ha : (proj C).app _ a = nerveEquiv.symm (op (.mk 2)))
    (h₁ : (proj C).app _ j₁.edge = (nerve.edgeMk (FinPointed.ρ (n := .mk 2) 0).op).edge)
    (h₂ : (proj C).app _ j₂.edge = (nerve.edgeMk (FinPointed.ρ (n := .mk 2) 1).op).edge)
    (hc₁ : ∀ b h, (Edge.mk' (component j₁.edge b h)).IsEquivalence)
    (hc₂ : ∀ b h, (Edge.mk' (component j₂.edge b h)).IsEquivalence) : Entries (.mk 2) a where
  proj_app := ha
  entry (i : Fin 2) := match i with
    | 0 => b₁
    | 1 => b₂
  edge (i : Fin 2) := match i with
    | 0 => j₁
    | 1 => j₂
  proj_app_edge (i : Fin 2) := match i with
    | 0 => h₁
    | 1 => h₂
  isEquivalence_component (i : Fin 2) := match i with
    | 0 => hc₁
    | 1 => hc₂

/-- The entries of the constant tuple `(x, …, x)`. -/
def constantEntries (x : C _⦋0⦌) (n : FinPointed.{u}) :
    Entries n ((diagonalAt C (ComposableArrows.mk₀ (op n))).app _ x) where
  proj_app := (congrArg ((proj C).app _) (diagonalAt_app_zero _ x)).trans
    (proj_app_diagonal_app (n := op ⦋0⦌) _)
  entry _ := (single C).app _ x
  edge i := constantEdge x (FinPointed.ρ i)
  proj_app_edge _ := proj_app_diagonal_app _
  isEquivalence_component _ b h :=
    (Edge.isEquivalence_iff_of_edge_eq (e := Edge.id x) (e' := Edge.mk' _)
      (component_diagonal_app _ b h).symm).1 (Edge.isEquivalence_id x)

end tuple

namespace corrOperad

variable (hE : IsGeometricSetup C E)

open finPointedOp in
/-- The image of a reversed map of tuples in the nerve of the finite pointed sets. -/
lemma proj_app_backward {a b : (tuple C) _⦋0⦌} (f : (tuple C).Edge a b) {m n : FinPointed.{u}}
    (α : n ⟶ m) (hf : (tuple.proj C).app _ f.edge = (nerve.edgeMk α.op).edge) :
    (proj C E).app _ (corr.spanEdge (tuple.isGeometricSetup_edges hE)
      (.backward (tuple.isGeometricSetup_edges hE) f)).edge = (nerve.edgeMk α).edge := by
  have h : corr.contravariant (tuple.isGeometricSetup_edges hE) ≫ proj C E =
      opFunctor.map (tuple.proj C) ≫ (corr.opNerveIso _).hom :=
    corr.contravariant_toNerve _ _ _
  rw [corr.spanEdge_backward_edge, ← ConcreteCategory.comp_apply, ← NatTrans.comp_app, h,
    ← corr.opNerveIso_hom_app_edge, ← hf]
  rfl

/-- The inclusions of the entries of a tuple give coCartesian lifts of the inert projections to
correspondences. -/
noncomputable def _root_.SSet.tuple.Entries.inertProjectionLifts {n : FinPointed.{u}}
    {a : (tuple C) _⦋0⦌} (e : tuple.Entries n a) :
    InertProjectionLifts (proj C E) n (corr.vertex (tuple.isGeometricSetup_edges hE) a) where
  app_eq := by
    have h₁ := corr.toNerve_app_zero (tuple.proj C) (F := tuple.edges E) (fun _ he ↦ he.1)
      (corr.vertex (tuple.isGeometricSetup_edges hE) a)
    rw [corr.obj_vertex, e.proj_app] at h₁
    refine nerveEquiv.injective (Opposite.op_injective ?_)
    exact (congrArg nerveEquiv h₁).symm
  color i := corr.vertex (tuple.isGeometricSetup_edges hE) (e.entry i)
  edge i := corr.spanEdge (tuple.isGeometricSetup_edges hE) 
    (.backward (tuple.isGeometricSetup_edges hE) (e.edge i))
  isCoCartesian i := by
    refine corr.isCoCartesian_toNerve (tuple.proj C) (tuple.isGeometricSetup_edges hE)
      (fun _ he ↦ he.1) _ ?_ ?_
    · rw [corr.fstLeg_spanEdge]
      refine (tuple.isCartesian_proj_of_existsUnique (e.edge i) (fun b hb hb₀ ↦ ?_)
        (e.isEquivalence_component i)).of_edge_eq rfl
      have hx : (tuple.proj C).app _ (e.entry i) = nerveEquiv.symm (op (FinPointed.mk 1)) := by
        rw [← ((e.edge i).map (tuple.proj C)).src_eq, Edge.map_edge, e.proj_app_edge]
        exact (nerve.edgeMk _).src_eq
      rw [hx] at hb
      rw [e.proj_app, e.proj_app_edge]
      replace hb : b < (FinPointed.mk 1).len + 1 := finPointedOp.isValid_mk₀_iff.1 hb
      obtain ⟨c, hc, hc'⟩ := (FinPointed.isInert_ρ i).existsUnique_act hb hb₀
      exact ⟨c, ⟨finPointedOp.isValid_mk₀_iff.2 hc.1, hc.2⟩,
        fun d hd ↦ hc' d ⟨finPointedOp.isValid_mk₀_iff.1 hd.1, hd.2⟩⟩
    · rw [corr.sndLeg_spanEdge]
      exact (Edge.isEquivalence_mk'_edge_iff _).2 (Edge.isEquivalence_id _)
  map_edge i := by
    exact proj_app_backward hE (e.edge i) _ (e.proj_app_edge i)

end corrOperad

namespace ThreeFunctorFormalism

variable {hE : IsGeometricSetup C E} (D : ThreeFunctorFormalism hE) {n : FinPointed.{u}}
  {a : (tuple C) _⦋0⦌} (e : tuple.Entries n a)

include e in
/-- **Functors with values in the sheaves on a tuple are determined by their components.** -/
theorem nonempty_iso_of_entries {Z : QCat.{u}} {F G : Z ⟶ D.tupleObj a}
    (h : ∀ i, Nonempty (F ≫ D.tuplePullback (e.edge i) ≅ G ≫ D.tuplePullback (e.edge i))) :
    Nonempty (F ≅ G) := by
  have := corrOperad.infinityOperad hE
  let T (i : Fin n.len) := corr.transport (tuple.isGeometricSetup_edges hE) D.proj
    (.backward (tuple.isGeometricSetup_edges hE) (e.edge i))
  have hT := (D.operadicCoCartesianFibration.isSegalAlong
    (e.inertProjectionLifts hE)).isCategoricalEquivalence_piFunctor T
  let S : D.tupleObj a ⟶ (⟨∏ᶜ fun i ↦ (D.tupleObj (e.entry i)).obj, inferInstance⟩ : QCat.{u}) :=
    ObjectProperty.homMk (CoCartesianTransport.piFunctor T)
  obtain ⟨q, hq⟩ := (QCat.isCategoricalEquivalence_iff_exists_equivalence S).1 hT
  let η : 𝟙 _ ≅ S ≫ q.inv := q.unit ≪≫ eqToIso (by rw [hq])
  have hS : Nonempty (F ≫ S ≅ G ≫ S) := by
    obtain ⟨_, hα⟩ := exists_isEquivalence_of_forall_comp_π (f := (F ≫ S).hom) (g := (G ≫ S).hom)
      fun i ↦ by
        have hK (K : Z ⟶ D.tupleObj a) : (K ≫ S).hom ≫ Pi.π _ i =
            (K ≫ D.tuplePullback (e.edge i)).hom :=
          (Category.assoc _ _ _).trans
            (congrArg (K.hom ≫ ·) (CoCartesianTransport.piFunctor_π T i))
        rw [hK F, hK G]
        exact QCat.exists_isEquivalence_of_iso (h i).some
    exact QCat.nonempty_iso_of_isEquivalence hα
  obtain ⟨θ⟩ := hS
  exact ⟨(Bicategory.rightUnitor F).symm ≪≫ Bicategory.whiskerLeftIso F η ≪≫
    (Bicategory.associator _ _ _).symm ≪≫ Bicategory.whiskerRightIso θ q.inv ≪≫
    Bicategory.associator _ _ _ ≪≫ Bicategory.whiskerLeftIso G η.symm ≪≫ Bicategory.rightUnitor G⟩

/-- **Functors with values in the sheaves on a tuple can be given by their components.** -/
theorem exists_of_entries {Z : QCat.{u}} (F : ∀ i, Z ⟶ D.tupleObj (e.entry i)) :
    ∃ G : Z ⟶ D.tupleObj a, ∀ i, Nonempty (G ≫ D.tuplePullback (e.edge i) ≅ F i) := by
  have := corrOperad.infinityOperad hE
  let T (i : Fin n.len) := corr.transport (tuple.isGeometricSetup_edges hE) D.proj
    (.backward (tuple.isGeometricSetup_edges hE) (e.edge i))
  have hT := (D.operadicCoCartesianFibration.isSegalAlong
    (e.inertProjectionLifts hE)).isCategoricalEquivalence_piFunctor T
  let S : D.tupleObj a ⟶ (⟨∏ᶜ fun i ↦ (D.tupleObj (e.entry i)).obj, inferInstance⟩ : QCat.{u}) :=
    ObjectProperty.homMk (CoCartesianTransport.piFunctor T)
  obtain ⟨q, hq⟩ := (QCat.isCategoricalEquivalence_iff_exists_equivalence S).1 hT
  let ε : q.inv ≫ S ≅ 𝟙 _ := eqToIso (by rw [hq]) ≪≫ q.counit
  let π (i) : (⟨∏ᶜ fun i ↦ (D.tupleObj (e.entry i)).obj, inferInstance⟩ : QCat.{u}) ⟶
      D.tupleObj (e.entry i) := ObjectProperty.homMk (Pi.π _ i)
  have hS (i) : S ≫ π i = D.tuplePullback (e.edge i) :=
    ObjectProperty.hom_ext _ (CoCartesianTransport.piFunctor_π T i)
  let F' : Z ⟶ (⟨∏ᶜ fun i ↦ (D.tupleObj (e.entry i)).obj, inferInstance⟩ : QCat.{u}) :=
    ObjectProperty.homMk (Pi.lift fun i ↦ (F i).hom)
  have hF (i) : F' ≫ π i = F i := ObjectProperty.hom_ext _ (limit.lift_π _ _)
  refine ⟨F' ≫ q.inv, fun i ↦ ⟨?_⟩⟩
  exact Bicategory.whiskerLeftIso (F' ≫ q.inv) (eqToIso (hS i).symm) ≪≫
    Bicategory.associator _ _ _ ≪≫
    Bicategory.whiskerLeftIso F' ((Bicategory.associator _ _ _).symm ≪≫
      Bicategory.whiskerRightIso ε (π i) ≪≫ Bicategory.leftUnitor _) ≪≫ eqToIso (hF i)

end ThreeFunctorFormalism

end SSet
