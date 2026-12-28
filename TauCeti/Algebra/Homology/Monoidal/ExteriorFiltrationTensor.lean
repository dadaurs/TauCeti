/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Monoidal.TruncLE
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
import TauCeti.Algebra.Homology.ComplexShape.Signs

/-!
# Tensor products and extension of nonnegative chain complexes

On cochain complexes vanishing in positive degrees the tensorator of good truncation is
invertible. On the summand of bidegree `(p,q)` it identifies the two factors in degrees
`-p` and `-q`. Summands with either index positive are zero. Consequently extension by zero
along `n ↦ -n` preserves tensor products. The comparison is used to compute the tensor
products in the exterior filtration of DerivedModuleAlgebra §0.17.
-/

public noncomputable section

open CategoryTheory Limits MonoidalCategory HomologicalComplex ComplexShape

universe u

namespace CochainComplex

variable {R : Type u} [CommRing R] (K L : CochainComplex (ModuleCat.{u} R) ℤ)
  [K.IsStrictlyLE 0] [L.IsStrictlyLE 0]

/-- On a nonpositive complex, the good truncation in degree zero is just restriction. -/
lemma isIso_truncLE'ToX_of_isStrictlyLE (n : ℕ) : IsIso (K.truncLE'ToX n) := by
  rw [truncLE'ToX_def]
  by_cases h : embeddingDownNat.BoundaryLE n
  · obtain rfl := (boundaryLE_embeddingDownNat_iff n).mp h
    have := K.isIso_iCycles (-((0 : ℕ) : ℤ)) 1 (by simp)
      ((K.isZero_of_isStrictlyLE 0 1).eq_of_tgt _ _)
    rw [K.truncLE'ToRestriction_f_eq_iso_hom_iCycles_iso_inv _ (embeddingDownNat_f 0) h]
    infer_instance
  · rw [K.truncLE'ToRestriction_f_eq_iso_hom_iso_inv _ (embeddingDownNat_f n) h]
    infer_instance

attribute [local instance] isIso_truncLE'ToX_of_isStrictlyLE

private lemma isZero_tensor_of_pos {p q : ℤ} (h : 0 < p ∨ 0 < q) :
    IsZero (K.X p ⊗ L.X q) := by
  rcases h with hp | hq
  · exact (tensorRight (L.X q)).map_isZero (K.isZero_of_isStrictlyLE 0 _ hp)
  · exact (tensorLeft (K.X p)).map_isZero (L.isZero_of_isStrictlyLE 0 _ hq)

private lemma tensor_nonpositive : (K ⊗ L).IsStrictlyLE 0 := by
  refine (isStrictlyLE_iff _ _).mpr fun n hn ↦ (IsZero.iff_id_eq_zero _).mpr ?_
  refine mapBifunctor.hom_ext (fun p q h ↦ ?_)
  rw [π_eq_add] at h
  exact (isZero_tensor_of_pos K L (p := p) (q := q) (by omega)).eq_of_src _ _

private def tensorTruncInverseTerm (n : ℕ) (p q : ℤ) (h : p + q = -n) :
    K.X p ⊗ L.X q ⟶ (K.truncLE' embeddingDownNat ⊗ L.truncLE' embeddingDownNat).X n :=
  if hp : p ≤ 0 ∧ q ≤ 0 then
    ((K.XIsoOfEq (show p = -(p.natAbs : ℤ) by omega)).hom ⊗ₘ
      (L.XIsoOfEq (show q = -(q.natAbs : ℤ) by omega)).hom) ≫
      inv (K.truncLE'ToX p.natAbs ⊗ₘ L.truncLE'ToX q.natAbs) ≫
        ιTensorObj (K.truncLE' embeddingDownNat) (L.truncLE' embeddingDownNat)
          p.natAbs q.natAbs n (by omega)
  else 0

private def tensorTruncInverse (n : ℕ) :
    (K ⊗ L).X (-n) ⟶ (K.truncLE' embeddingDownNat ⊗ L.truncLE' embeddingDownNat).X n :=
  mapBifunctorDesc (fun p q h ↦ tensorTruncInverseTerm K L n p q h)

private lemma invTerm_eq (p q n : ℕ) (h : p + q = n) (a b : ℕ) (ha : a = p)
    (hb : b = q) :
      ((K.XIsoOfEq (show -(p : ℤ) = -(a : ℤ) by omega)).hom ⊗ₘ
        (L.XIsoOfEq (show -(q : ℤ) = -(b : ℤ) by omega)).hom) ≫
        inv (K.truncLE'ToX a ⊗ₘ L.truncLE'ToX b) ≫
          ιTensorObj (K.truncLE' embeddingDownNat) (L.truncLE' embeddingDownNat) a b n (by omega) =
      inv (K.truncLE'ToX p ⊗ₘ L.truncLE'ToX q) ≫
        ιTensorObj (K.truncLE' embeddingDownNat) (L.truncLE' embeddingDownNat) p q n h := by
    subst a b
    simp

@[reassoc]
private lemma ι_tensorTruncInverse (p q n : ℕ) (h : p + q = n) :
    ιTensorObj K L (-p) (-q) (-n) (by omega) ≫ tensorTruncInverse K L n =
      inv (K.truncLE'ToX p ⊗ₘ L.truncLE'ToX q) ≫
        ιTensorObj (K.truncLE' embeddingDownNat) (L.truncLE' embeddingDownNat) p q n h := by
  refine (ι_mapBifunctorDesc _ _ _ _).trans ?_
  rw [tensorTruncInverseTerm, dite_eq_left (by omega)]
  exact invTerm_eq K L p q n h (-(p : ℤ)).natAbs (-(q : ℤ)).natAbs (by omega) (by omega)

/-- The tensorator of good truncation is invertible on complexes supported in degrees `≤ 0`. -/
lemma isIso_truncLE'TensorHom_of_isStrictlyLE : IsIso (truncLE'TensorHom K L) := by
  have := tensor_nonpositive K L
  have (n : ℕ) : IsIso ((truncLE'TensorHom K L).f n) := by
    rw [← isIso_comp_right_iff _ ((K ⊗ L).truncLE'ToX n)]
    refine ⟨tensorTruncInverse K L n, ?_, ?_⟩
    · refine mapBifunctor.hom_ext (fun p q h ↦ ?_)
      rw [π_eq_add] at h
      rw [← Category.assoc, ι_truncLE'TensorHom_f_truncLE'ToX p q n h,
        Category.assoc, ι_tensorTruncInverse K L p q n h, IsIso.hom_inv_id_assoc]
      exact (Category.comp_id _).symm
    · refine mapBifunctor.hom_ext (fun p q h ↦ ?_)
      rw [π_eq_add] at h
      by_cases hpq : 0 < p ∨ 0 < q
      · exact (isZero_tensor_of_pos K L hpq).eq_of_src _ _
      obtain ⟨p', rfl⟩ : ∃ a : ℕ, p = -(a : ℤ) := ⟨p.natAbs, by omega⟩
      obtain ⟨q', rfl⟩ : ∃ b : ℕ, q = -(b : ℤ) := ⟨q.natAbs, by omega⟩
      have h' : p' + q' = n := by omega
      rw [ι_tensorTruncInverse_assoc K L p' q' n h', ι_truncLE'TensorHom_f_truncLE'ToX p' q' n h',
        IsIso.inv_hom_id_assoc]
      exact (Category.comp_id _).symm
  exact HomologicalComplex.Hom.isIso_of_components _

end CochainComplex

namespace ChainComplex

variable {R : Type u} [CommRing R] (A B : ChainComplex (ModuleCat.{u} R) ℕ)

private def truncExtendIso (K : CochainComplex (ModuleCat.{u} R) ℤ) [K.IsStrictlyLE 0] :
    (K.truncLE' embeddingDownNat).extend embeddingDownNat ≅ K :=
  (K.truncLEIso embeddingDownNat).symm ≪≫
    asIso (HomologicalComplex.ιTruncLE K embeddingDownNat)

private def truncChainIso :
    (A.extend embeddingDownNat).truncLE' embeddingDownNat ≅ A :=
  (embeddingDownNat.extendFunctor _).preimageIso (truncExtendIso (A.extend embeddingDownNat))

/-- Extension from nonnegative chains to nonpositive cochains preserves tensor products.
The summands in chain degrees `p,q` go to cochain degrees `-p,-q`, without a sign change. -/
def extendTensorIso :
    (A ⊗ B).extend embeddingDownNat ≅ A.extend embeddingDownNat ⊗ B.extend embeddingDownNat := by
  let K := A.extend embeddingDownNat
  let L := B.extend embeddingDownNat
  have := CochainComplex.tensor_nonpositive K L
  have := CochainComplex.isIso_truncLE'TensorHom_of_isStrictlyLE K L
  exact (embeddingDownNat.extendFunctor _).mapIso
    (((truncChainIso A).symm ⊗ᵢ (truncChainIso B).symm) ≪≫
      asIso (CochainComplex.truncLE'TensorHom K L)) ≪≫ truncExtendIso (K ⊗ L)

end ChainComplex
