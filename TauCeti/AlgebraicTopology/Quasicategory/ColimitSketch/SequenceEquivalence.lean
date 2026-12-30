/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.Fiber
public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.InertComponents
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Composition
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Equivalence
import TauCeti.AlgebraicTopology.Quasicategory.CatInfty.Equivalence
import TauCeti.AlgebraicTopology.Quasicategory.CatInfty.MappingSpace
import TauCeti.AlgebraicTopology.Quasicategory.FunctorsOfProperty
import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.Invariance
import TauCeti.AlgebraicTopology.SimplicialNerve.Homotopy

/-!
# Equivalences of sequences of quasicategories

We consider finite sequences of quasicategories with colimits of given shapes, and the functors of
several variables between them. A sequence of categorical equivalences defines an equivalence of
sequences over the identity of a finite pointed set. We deduce that a morphism over an inert map of
finite pointed sets is coCartesian if and only if its components, which are functors of one
variable, are categorical equivalences.

## Main results

* `SSet.MultilinearOperators.exists_edge_isEquivalence`
* `SSet.MultilinearOperators.isCoCartesian_of_isCategoricalEquivalence_unaryPart`: the converse of
  `SSet.MultilinearOperators.isCategoricalEquivalence_unaryPart_of_isCoCartesian`.

## References

* J. Lurie, *Higher Algebra*, §4.8.1.
-/

public section

universe w' u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite Simplicial
  TauCeti SimplicialCategory SimplicialNerve

namespace SSet

namespace MultilinearOperators

variable {ι : Type w'} {K : ι → SSet.{u}} {P : SSet.{u} → Prop}
  {PQ : ObjectProperty QCat.{u}} {W : QCat.FunctorProperty.{u}} [W.IsMultiplicative]
  [hL : IsLinearPart K P PQ W]

/-- **Equivalences of sequences.** A sequence of categorical equivalences defines an equivalence in
the simplicial nerve, over the identity of a finite pointed set. -/
theorem exists_edge_isEquivalence [IsColimitClass K P] {m : FinPointed.{u}}
    {A B : Fin m.len → QCat.{u}} (hA : ∀ i, PQ (A i)) (hB : ∀ i, PQ (B i)) (f : ∀ i, A i ⟶ B i)
    (hf : ∀ i, QCat.IsCategoricalEquivalence (f i)) :
    ∃ g : (⟨m, fun i ↦ (A i).obj, fun i ↦ hL.of_prop (hA i)⟩ : MultilinearOperators K P) ⟶
        ⟨m, fun i ↦ (B i).obj, fun i ↦ hL.of_prop (hB i)⟩,
      (edgeMk g).IsEquivalence ∧ ∃ hg : g.1 = 𝟙 m, ∀ j, functor g j =
        piObj.proj (fun i : FinPointed.Hom.Over g.1 j ↦ (A i.val).obj)
          ⟨j, congrArg (fun α : m ⟶ m ↦ α.toFun j.succ) hg⟩ ≫ (f j).hom := by
  have hW (i) : W (f i) := (hL.functor_iff (hA i) (hB i) _).2 ((hf i).preservesColimitsOfShapes K)
  have hW' (i) (g : B i ⟶ A i) (hg : QCat.IsCategoricalEquivalence g) : W g :=
    (hL.functor_iff (hB i) (hA i) _).2 (hg.preservesColimitsOfShapes K)
  let A' : Power (Fin m.len) (Linear PQ W) := ⟨fun i ↦ CatInftyΔ.objMk PQ W (A i) (hA i)⟩
  let B' : Power (Fin m.len) (Linear PQ W) := ⟨fun i ↦ CatInftyΔ.objMk PQ W (B i) (hB i)⟩
  let e (i) := (CatInftyΔ.edgeEquiv PQ W (hA i) (hB i)).symm ⟨f i, hW i⟩
  have he (i) : (e i).IsEquivalence :=
    CatInftyΔ.isEquivalence_edgeEquiv_symm PQ W (hA i) (hB i) (hf i) (hW i) (hW' i)
  let φ (i) : A'.obj i ⟶ B'.obj i := CatInftyΔ.homMk PQ W (hA i) (hB i) (f i) (hW i)
  have hφ (i) : edgeMk (φ i) = e i := ((Equiv.symm_apply_eq _).2
    (CatInftyΔ.edgeEquiv_edgeMk PQ W (hA i) (hB i) (φ i)).symm).symm
  let ψ : A' ⟶ B' := (homEquiv' A' B').symm fun i ↦ homEquiv' _ _ (φ i)
  have hψ (i) : (simplicialNerveMap (Power.eval (C := Linear PQ W) i)).app _ (edgeMk ψ).edge =
      (e i).edge := by
    refine (congrArg Edge.edge (edgeMk_map_simplicialNerveMap (Power.eval i) ψ)).trans ?_
    refine (Edge.ofEq_edge _ _ _).trans (.trans ?_ (congrArg Edge.edge (hφ i)))
    exact congrArg (fun q ↦ (edgeMk (C := Linear PQ W) q).edge) (by
      refine (Equiv.symm_apply_eq _).2 (SSet.unitHomEquiv _ |>.injective ?_)
      exact congrArg (fun x : (sHom A' B') _⦋0⦌ ↦ (Power.eval i).map A' B' |>.app _ x)
        ((homEquiv' A' B').apply_symm_apply _))
  have hψ' : (edgeMk ψ).IsEquivalence := by
    let I := Power.nerveIso (Fin m.len) (Linear PQ W)
    have hc : (Edge.mk' (I.hom.app _ (edgeMk ψ).edge)).IsEquivalence :=
      piObj.isEquivalence_of_forall _ fun i ↦
        (Edge.isEquivalence_iff_of_edge_eq (hψ i).symm).1 (he i)
    refine (Edge.isEquivalence_iff_of_edge_eq ?_).1 (hc.map I.inv)
    exact congrArg (fun q ↦ q.app _ (edgeMk ψ).edge) I.hom_inv_id
  let g := (eHomEquiv SSet).symm (eHomEquiv SSet ψ ≫
    (embedding (K := K) (P := P) (PQ := PQ) (W := W) m).map A' B')
  refine ⟨g, (Edge.isEquivalence_iff_of_edge_eq ?_).1
    (hψ'.map (simplicialNerveMap (embedding (K := K) (P := P) m))), rfl, fun j ↦ ?_⟩
  · exact (congrArg Edge.edge (edgeMk_map_simplicialNerveMap (embedding m) ψ)).trans
      (Edge.ofEq_edge _ _ _)
  · have h₁ : (g.2 j).val = (unary (fun i : FinPointed.Hom.Over (𝟙 m) j ↦ (A i.val).obj)
        ⟨j, rfl⟩ (B j).obj).app _ (homEquiv' _ _ (φ j)).val.val :=
      congrArg (fun x : (sHom A' B') _⦋0⦌ ↦ (unary (fun i : FinPointed.Hom.Over (𝟙 m) j ↦
        (A i.val).obj) ⟨j, rfl⟩ (B j).obj).app _ (x j).val.val)
          ((homEquiv' A' B').apply_symm_apply _)
    refine (congrArg (ihomObj₀Equiv _ _) h₁).trans ?_
    rw [unary_eq]
    refine (ihomObj₀Equiv_pre_app _ _).trans ?_
    refine congrArg (piObj.proj (fun i : FinPointed.Hom.Over (𝟙 m) j ↦ (A i.val).obj)
      ⟨j, rfl⟩ ≫ ·) ?_
    refine (congrArg (ihomObj₀Equiv _ _) ((congrArg (SSet.unitHomEquiv _)
      (CatInftyΔ.eHomEquiv_homMk_toSSet_map PQ W (hA j) (hB j) (f j) (hW j))).trans
        (QCat.homEquiv'_eq _))).trans (Equiv.apply_symm_apply _ _)

variable (PQ W) in
include PQ W hL in
/-- **CoCartesian edges over inert maps.** A morphism over an inert map is coCartesian if its
components, which have one variable, are categorical equivalences. -/
theorem isCoCartesian_of_isCategoricalEquivalence_unaryPart [IsColimitClass K P]
    {X Y : MultilinearOperators K P} {g : X ⟶ Y} (hi : g.1.IsInert)
    (h : ∀ (j : Fin Y.idx.len) (i : FinPointed.Hom.Over g.1 j)
      (_ : Subsingleton (FinPointed.Hom.Over g.1 j)), QCat.IsCategoricalEquivalence
        (X := ⟨X.fam i.val, IsColimitClass.quasicategory K (X.prop i.val)⟩)
        (Y := ⟨Y.fam j, IsColimitClass.quasicategory K (Y.prop j)⟩)
          (ObjectProperty.homMk (unaryPart g j i))) :
    (edgeMk g).IsCoCartesian (projection (toFinPointed K P)) := by
  have hs := subsingleton_over_of_isInert hi
  let v j := (nonempty_over_of_isInert hi j).some
  let Y' : MultilinearOperators K P := ⟨Y.idx, fun j ↦ X.fam (v j).val, fun j ↦ X.prop _⟩
  let g' : X ⟶ Y' := ⟨g.1, fun j ↦ ⟨projSimplex (fun i : FinPointed.Hom.Over g.1 j ↦ X.fam i.val)
    (v j) _, projSimplex_mem _ _ _⟩⟩
  have hg'' (j) : functor g' j = piObj.proj (fun i : FinPointed.Hom.Over g.1 j ↦ X.fam i.val)
    (v j) := ihomObj₀Equiv_projSimplex _ _
  have hg' : IsUniversal g' := fun j ↦ by
    rw [hg'']
    exact isLocalEquivalence_proj (fun i : FinPointed.Hom.Over g.1 j ↦ X.fam i.val) (v j) K
  obtain ⟨φ, hφ, hφ₁, hφ₂⟩ := exists_edge_isEquivalence (K := K) (P := P) (PQ := PQ) (W := W)
    (m := Y.idx) (A := fun j ↦ ⟨X.fam (v j).val, IsColimitClass.quasicategory K (X.prop _)⟩)
    (B := fun j ↦ ⟨Y.fam j, IsColimitClass.quasicategory K (Y.prop j)⟩)
    (fun j ↦ (hL.exists_prop (X.prop _)).choose_spec)
    (fun j ↦ (hL.exists_prop (Y.prop _)).choose_spec)
    _ (fun j ↦ h j (v j) (hs j))
  have key : g' ≫ φ = g := by
    obtain ⟨α, φ⟩ := φ
    obtain rfl : α = 𝟙 _ := hφ₁
    refine mapping_ext (X := X) (Y := Y) (α := g.1) fun l ↦ (ihomObj₀Equiv _ _).injective ?_
    refine (functor_comp (Z := Y) g' (⟨𝟙 Y.idx, φ⟩ : Y' ⟶ Y) l).trans ?_
    refine (congrArg (_ ≫ ·) (hφ₂ l)).trans ?_
    refine (Category.assoc _ _ _).symm.trans ?_
    refine Eq.trans ?_ (proj_unaryPart g l (v l))
    refine congrArg (· ≫ unaryPart g l (v l)) ?_
    exact (congrArg (_ ≫ ·) (hg'' l))
  have := quasicategory_of_innerFibration (projection (toFinPointed K P))
  rw [← key]
  exact (isCoCartesian_edgeMk g' hg').of_compStruct (hφ.isCoCartesian _)
    ((HomotopyCategory.homMk_comp_homMk_eq_iff _ _ _).1
      (SimplicialNerve.homMk_edgeMk_comp g' φ)).some

end MultilinearOperators

end SSet
