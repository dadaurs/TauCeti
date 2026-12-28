/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.Endpoints
public import TauCeti.AlgebraicTopology.SimplicialSet.Op

/-!
# Reversal of two-sided mapping spaces

Passing from arrows in the opposite simplicial set to arrows in the
original one reverses the endpoints and the parameter simultaneously.
The resulting comparison is an isomorphism of simplicial sets.
-/

@[expose] public section

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace SSet.mappingSpace

variable {C K L : SSet.{u}}

/-- Reverse an arrow family, including its parameter. -/
noncomputable def reverseFamily :
    (Δ[1] ⊗ K ⟶ C.op) ≃ (Δ[1] ⊗ K.op ⟶ C) :=
  (opEquivalence.toAdjunction.homEquiv (Δ[1] ⊗ K) C).symm.trans
    (Iso.homCongr (whiskerRightIso (stdSimplex.opIso ⦋1⦌) K.op) (Iso.refl C))

lemma reverseFamily_app (p : Δ[1] ⊗ K ⟶ C.op) {n : SimplexCategoryᵒᵖ}
    (f : (Δ[1] : SSet.{u}).obj n) (k : K.op.obj n) :
    (reverseFamily p).app n (f, k) =
      opObjEquiv (p.app n (opObjEquiv ((stdSimplex.opIso ⦋1⦌).inv.app n f), opObjEquiv k)) := rfl

lemma reverseFamily_comp (p : Δ[1] ⊗ K ⟶ C.op) (g : L ⟶ K) :
    reverseFamily (Δ[1] ◁ g ≫ p) = Δ[1] ◁ opFunctor.map g ≫ reverseFamily p := rfl

private lemma reverseFamily_end (p : Δ[1] ⊗ K ⟶ C.op) (i : Fin 2) :
    lift (const (stdSimplex.obj₀Equiv.symm i)) (𝟙 K.op) ≫ reverseFamily p =
      (opEquivalence.toAdjunction.homEquiv K C).symm
        (lift (const (stdSimplex.obj₀Equiv.symm i.rev)) (𝟙 K) ≫ p) := by
  ext n k
  change opObjEquiv (p.app n
    (opObjEquiv ((stdSimplex.opIso ⦋1⦌).inv.app n
      ((const (stdSimplex.obj₀Equiv.symm i)).app n k)), opObjEquiv k)) =
    opObjEquiv (p.app n ((const (stdSimplex.obj₀Equiv.symm i.rev)).app n (opObjEquiv k),
      opObjEquiv k))
  congr 3

private lemma reverse_const (x : C.op _⦋0⦌) :
    (opEquivalence.toAdjunction.homEquiv K C).symm (const x) = const (opObjEquiv x) := by
  ext n k
  rfl

variable (x y : C.op _⦋0⦌)

lemma hasEndpoints_reverseFamily_iff (p : Δ[1] ⊗ K ⟶ C.op) :
    HasEndpoints (opObjEquiv y) (opObjEquiv x) (reverseFamily p) ↔ HasEndpoints x y p := by
  have he (v : C.op _⦋0⦌) (i : Fin 2) :
      lift (const (stdSimplex.obj₀Equiv.symm i)) (𝟙 K.op) ≫ reverseFamily p =
        const (opObjEquiv v) ↔
      lift (const (stdSimplex.obj₀Equiv.symm i.rev)) (𝟙 K) ≫ p = const v := by
    let r : (K ⟶ C.op) ≃ (K.op ⟶ C) := (opEquivalence.toAdjunction.homEquiv K C).symm
    exact (iff_of_eq (congrArg₂ Eq (reverseFamily_end p i)
      (reverse_const (K := K) v).symm)).trans r.apply_eq_iff_eq
  exact (and_congr (he y 0) (he x 1)).trans and_comm

/-- The opposite mapping-space comparison on arbitrary test objects. -/
noncomputable def reverseEquiv :
    (K ⟶ C.op.mappingSpace x y) ≃ (K.op ⟶ C.mappingSpace (opObjEquiv y) (opObjEquiv x)) :=
  (familyEquiv _ _).trans
    ((reverseFamily.subtypeEquiv fun p ↦ (hasEndpoints_reverseFamily_iff x y p).symm).trans
      (familyEquiv _ _).symm)

lemma familyEquiv_reverseEquiv (g : K ⟶ C.op.mappingSpace x y) :
    (familyEquiv _ _ (reverseEquiv x y g)).val =
      reverseFamily (familyEquiv _ _ g).val := by
  simp only [reverseEquiv, Equiv.trans_apply, Equiv.apply_symm_apply]
  rfl

lemma reverseEquiv_comp (g : L ⟶ K) (p : K ⟶ C.op.mappingSpace x y) :
    reverseEquiv x y (g ≫ p) = opFunctor.map g ≫ reverseEquiv x y p := by
  apply (familyEquiv _ _).injective
  apply Subtype.ext
  rw [familyEquiv_reverseEquiv, familyEquiv_comp, reverseFamily_comp, familyEquiv_comp,
    familyEquiv_reverseEquiv]

/-- Reversing the arrows induces an isomorphism after taking the opposite
of the parameter simplicial set. -/
noncomputable def reversalIso :
    (C.op.mappingSpace x y : SSet).op ≅ (C.mappingSpace (opObjEquiv y) (opObjEquiv x) : SSet) := by
  let M : SSet := C.op.mappingSpace x y
  let N : SSet := C.mappingSpace (opObjEquiv y) (opObjEquiv x)
  let p : M.op ⟶ N := reverseEquiv x y (𝟙 M)
  have hp (T : SSet.{u}) : Function.Bijective (fun f : T.op ⟶ M.op ↦ f ≫ p) := by
    have h : Function.Bijective (opFunctor.map : (T ⟶ M) → (T.op ⟶ M.op)) :=
      ⟨opFunctor.map_injective, opFunctor.map_surjective⟩
    apply (Function.Bijective.of_comp_iff _ h).mp
    have e : (fun f : T ⟶ M ↦ opFunctor.map f ≫ p) = reverseEquiv x y := by
      funext f
      rw [show p = reverseEquiv x y (𝟙 M) from rfl, ← reverseEquiv_comp, Category.comp_id]
    change Function.Bijective (fun f : T ⟶ M ↦ opFunctor.map f ≫ p)
    rw [e]
    exact (reverseEquiv x y).bijective
  have : IsIso p := by
    apply isIso_of_yoneda_map_bijective
    intro T
    let e : T.op.op ≅ T := opFunctorCompOpFunctorIso.app T
    apply (Function.Bijective.of_comp_iff _ (Iso.homCongr e (Iso.refl M.op)).bijective).mp
    have hh := (Iso.homCongr e (Iso.refl N)).bijective.comp (hp T.op)
    convert hh using 1
    funext f
    simp
  exact asIso p

lemma reversalIso_hom :
    (reversalIso x y).hom = reverseEquiv x y (𝟙 _) := rfl

end SSet.mappingSpace
