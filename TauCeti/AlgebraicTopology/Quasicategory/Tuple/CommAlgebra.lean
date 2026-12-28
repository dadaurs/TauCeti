/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Tuple.Diagonal
public import TauCeti.AlgebraicTopology.Quasicategory.Tuple.Correspondence
public import TauCeti.AlgebraicTopology.Quasicategory.InfinityOperad.Basic
public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.Functors
public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Op
import TauCeti.AlgebraicTopology.Quasicategory.Tuple.Inert
import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.CoCartesian
import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.CoCartesianLift

/-!
# The commutative algebras in correspondences given by the objects of `C`

Let `(C, E)` be a geometric setup. Every object `x` of `C` is a commutative algebra in the
`∞`-operad `Corr(C, E)^⊗`: the multiplication `(x, x) ⟶ x` is the correspondence
`(x, x) ⟵ x ⟶ x` whose first leg has the identity of `x` as components. If `C` has products, this
first leg is the diagonal of `x`. The algebra is the map of `∞`-operads
`SSet.corrOperad.commAlgebra` from `N(Fin_*)` to `Corr(C, E)^⊗` which sends `⟨n⟩` to the constant
tuple `(x, …, x)`.

## References

* J. Lurie, *Higher Algebra*, Theorem 2.4.3.18.
* C. Heyer, L. Mann, *6-Functor Formalisms and Smooth Representations*, Definition 3.1.4.
-/

@[expose] public section

universe u

open CategoryTheory Opposite Simplicial TauCeti

namespace SSet

namespace corr

variable {B : Type u} [SmallCategory B]

variable (B) in
/-- The nerve of `B` is the opposite of the nerve of the opposite category. -/
noncomputable def opNerveIso : (nerve Bᵒᵖ).op ≅ nerve B :=
  opFunctor.mapIso (nerve.opIso B) ≪≫ opFunctorCompOpFunctorIso.app (nerve B)

lemma opNerveIso_hom_app_edge {a b : B} (α : a ⟶ b) :
    (opNerveIso B).hom.app _ ((nerve Bᵒᵖ).opObjEquiv.symm (nerve.edgeMk α.op).edge) =
      (nerve.edgeMk α).edge :=
  nerve.opIso_hom_app_edgeMk_edge B α

lemma opNerveIso_inv_app_edge {a b : B} (α : a ⟶ b) :
    (opNerveIso B).inv.app _ (nerve.edgeMk α).edge =
      (nerve Bᵒᵖ).opObjEquiv.symm (nerve.edgeMk α.op).edge := by
  rw [← opNerveIso_hom_app_edge, ← ConcreteCategory.comp_apply, ← NatTrans.comp_app,
    Iso.hom_inv_id]
  rfl

variable {D : SSet.{u}} [Quasicategory D] (q : D ⟶ nerve Bᵒᵖ) {F : Set (D _⦋1⦌)}

/-- The projection of the backward maps in a simplicial set of correspondences. -/
@[reassoc]
lemma contravariant_toNerve (hF' : IsGeometricSetup D F)
    (hF : ∀ e ∈ F, (Edge.mk' (q.app _ e)).IsEquivalence) :
    contravariant hF' ≫ toNerve q hF = opFunctor.map q ≫ (opNerveIso B).hom := by
  refine IsStrictSegal.hom_ext fun e ↦ ?_
  let e' : D _⦋1⦌ := opObjEquiv e
  obtain ⟨a, b, α, hα⟩ : ∃ (a b : B) (α : a ⟶ b),
      q.app _ e' = (nerve.edgeMk α.op).edge := by
    obtain ⟨X, Y, f, hf⟩ := ComposableArrows.mk₁_surjective (q.app _ e')
    exact ⟨_, _, f.unop, hf⟩
  refine (toNerve_app_eq_mk₁ q hF ((contravariant hF').app _ e) α ?_ ?_).trans ?_
  · exact (congrArg (q.app _) (fstLeg_contravariant hF' e)).trans hα
  · refine (congrArg (q.app _) (sndLeg_contravariant hF' e)).trans ?_
    refine (σ_naturality_apply q 0 (D.δ 1 e')).trans ?_
    refine (congrArg ((nerve Bᵒᵖ).σ 0) (δ_naturality_apply q 1 e')).trans ?_
    refine (congrArg (fun z ↦ (nerve Bᵒᵖ).σ 0 ((nerve Bᵒᵖ).δ 1 z)) hα).trans ?_
    refine (congrArg ((nerve Bᵒᵖ).σ 0) (nerve.edgeMk α.op).src_eq).trans ?_
    exact congrArg Edge.edge (nerve.edgeMk_id (op b)).symm
  · refine (opNerveIso_hom_app_edge α).symm.trans ?_
    exact congrArg ((opNerveIso B).hom.app _) (congrArg (nerve Bᵒᵖ).opObjEquiv.symm hα.symm)

end corr

namespace corrOperad

variable {C : SSet.{u}} [Quasicategory C] {E : Set (C _⦋1⦌)}

/-- **An object `x` of `C` as a commutative algebra in `Corr(C, E)^⊗`.** -/
noncomputable def commAlgebra (hE : IsGeometricSetup C E) (x : C _⦋0⦌) :
    InfinityOperad.Hom (𝟙 (nerve FinPointed.{u})) (proj C E) where
  hom := (corr.opNerveIso _).inv ≫ opFunctor.map (tuple.constant C x) ≫
    corr.contravariant (tuple.isGeometricSetup_edges hE)
  hom_comp := by
    have h : corr.contravariant (tuple.isGeometricSetup_edges hE) ≫ proj C E =
        opFunctor.map (tuple.proj C) ≫ (corr.opNerveIso _).hom :=
      corr.contravariant_toNerve _ _ _
    rw [Category.assoc, Category.assoc, h, ← Functor.map_comp_assoc, tuple.constant_proj,
      CategoryTheory.Functor.map_id, Category.id_comp, Iso.inv_hom_id]
  isCoCartesian_map {k l} f _ hf := by
    have hf' : FinPointed.inert f.edge.hom := hf
    let e₀ : finPointedOp.{u} _⦋1⦌ := (nerve.edgeMk f.edge.hom.op).edge
    have he : (corr.opNerveIso FinPointed.{u}).inv.app _ f.edge =
        (nerve FinPointed.{u}ᵒᵖ).opObjEquiv.symm e₀ :=
      (congrArg _ (ComposableArrows.mk₁_hom f.edge).symm).trans
        (corr.opNerveIso_inv_app_edge f.edge.hom)
    let z : (tuple C).op _⦋1⦌ :=
      (tuple C).opObjEquiv.symm ((tuple.constant C x).app _ e₀)
    have he' : (f.map ((corr.opNerveIso _).inv ≫ opFunctor.map (tuple.constant C x) ≫
        corr.contravariant (tuple.isGeometricSetup_edges hE))).edge =
        (corr.contravariant (tuple.isGeometricSetup_edges hE)).app _ z :=
      congrArg (fun z ↦ (corr.contravariant (tuple.isGeometricSetup_edges hE)).app _
        ((opFunctor.map (tuple.constant C x)).app _ z)) he
    refine corr.isCoCartesian_toNerve (tuple.proj C) (tuple.isGeometricSetup_edges hE)
      (fun _ he ↦ he.1) _ ?_ ?_
    · refine (tuple.isCartesian_constant x (.mk' e₀) fun b hb hb₀ ↦ ?_).of_edge_eq ?_
      · rw [Edge.mk'_edge]
        replace hb : b < f.edge.right.len + 1 := finPointedOp.isValid_mk₀_iff.1 hb
        obtain ⟨a, ha, ha'⟩ := ((FinPointed.inert_iff _).1 hf').existsUnique_act hb hb₀
        exact ⟨a, ⟨finPointedOp.isValid_mk₀_iff.2 ha.1, ha.2⟩,
          fun c hc ↦ ha' c ⟨finPointedOp.isValid_mk₀_iff.1 hc.1, hc.2⟩⟩
      · rw [he']
        exact (corr.fstLeg_contravariant (tuple.isGeometricSetup_edges hE) z).symm
    · rw [he']
      refine (Edge.isEquivalence_iff_of_edge_eq (e := Edge.id
        ((tuple C).δ 1 ((tuple.constant C x).app _ e₀))) ?_).1 (Edge.isEquivalence_id _)
      exact (corr.sndLeg_contravariant (tuple.isGeometricSetup_edges hE) z).symm

end corrOperad

end SSet
