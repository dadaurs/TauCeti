/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.Decalage.Basic
public import Mathlib.Algebra.Homology.Embedding.CochainComplex

/-!
# Principal décalage of a complex extended by zero

In nonnegative degrees the terms of décalage embed directly in the original
complex. Their images consist of elements with divisible differential.
-/

public noncomputable section

namespace CochainComplex

open CategoryTheory ComplexShape HomologicalComplex

universe u v

variable {R : Type u} [CommRing R] {K : CochainComplex (ModuleCat.{v} R) ℕ} {a : R}
  (h : ∀ i, IsSMulRegular ((K.extend embeddingUpNat).X i) a)

local notation "L" => K.extend embeddingUpNat
local notation "E" => principalDecalage (L) a h

/-- Inclusion into the original complex in nonnegative degrees. -/
def decalageCoord (n : ℕ) : (E).X (n : ℤ) ⟶ K.X n :=
  principalDecalageι (L) a h n ≫ (K.extendXIso embeddingUpNat (i := n) rfl).hom

theorem decalageCoord_injective (n : ℕ) : Function.Injective (decalageCoord h n) :=
  (ModuleCat.mono_iff_injective _).mp (by unfold decalageCoord; infer_instance)

theorem smul_decalageCoord_d (n : ℕ) (x : (E).X (n : ℤ)) :
    a • decalageCoord h (n + 1) ((E).d n ((n + 1 : ℕ) : ℤ) x) =
      K.d n (n + 1) (decalageCoord h n x) := by
  unfold decalageCoord
  rw [ModuleCat.comp_apply, ← map_smul]
  have eq := ConcreteCategory.congr_hom
    (smul_principalDecalage_d_comp_principalDecalageι h n ((n + 1 : ℕ) : ℤ)) x
  change a • principalDecalageι (L) a h _ ((E).d n ((n + 1 : ℕ) : ℤ) x) = _ at eq
  rw [ModuleCat.comp_apply,
    K.extend_d_eq embeddingUpNat (i := n) (j := n + 1) (i' := n) (j' := ↑(n + 1)) rfl rfl] at eq
  rw [eq, ModuleCat.comp_apply, ModuleCat.comp_apply, Iso.inv_hom_id_apply,
    ModuleCat.comp_apply]

theorem mem_range_decalageCoord_iff (n : ℕ) (x : K.X n) :
    x ∈ LinearMap.range (decalageCoord h n).hom ↔ ∃ y, a • y = K.d n (n + 1) x := by
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨_, smul_decalageCoord_d h n z⟩
  · rintro ⟨y, hy⟩
    let e := K.extendXIso embeddingUpNat (i := n) rfl
    have hm : e.inv x ∈ decalageSubmodule (L) a n := by
      rw [mem_decalageSubmodule_iff, K.extend_d_eq embeddingUpNat (i := n) (i' := n)
        (j' := (n : ℤ) + 1)
        (j := n + 1) rfl (by simp)]
      refine ⟨(K.extendXIso embeddingUpNat (i := n + 1) (i' := (n : ℤ) + 1) (by simp)).inv y, ?_⟩
      unfold e
      rw [ModuleCat.comp_apply, ModuleCat.comp_apply, Iso.inv_hom_id_apply, ← hy, map_smul]
    refine ⟨⟨e.inv x, hm⟩, ?_⟩
    change decalageCoord h n (⟨e.inv x, hm⟩ : decalageSubmodule (L) a n) = x
    rw [decalageCoord, ModuleCat.comp_apply, principalDecalageι_apply]
    exact e.inv_hom_id_apply x

theorem decalageCoord_cast {m n : ℕ} (e : m = n) (x : (E).X (m : ℤ)) :
    decalageCoord h n (((E).XIsoOfEq (congrArg Nat.cast e)).hom x) =
      (K.XIsoOfEq e).hom (decalageCoord h m x) := by
  subst n
  rfl

theorem decalageCoord_apply (n : ℕ) (x : decalageSubmodule (L) a n) :
    decalageCoord h n x = (K.extendXIso embeddingUpNat (i := n) rfl).hom x.val := by
  rw [decalageCoord, ModuleCat.comp_apply, principalDecalageι_apply]

end CochainComplex
