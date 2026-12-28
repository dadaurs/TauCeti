/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.PushoutProduct
import TauCeti.CategoryTheory.Subfunctor.Pushout

/-!
# Inner anodyne extensions with a varying union of subcomplexes

Suppose adjoining any subfamily of a finite family of subcomplexes to a fixed
subcomplex gives an inner anodyne inclusion. The same holds after taking a product
with a parameter space, even when the members of the family are adjoined only over
specified subcomplexes of the parameter space. This allows cofaces of a cosimplicial
simplicial set to be paired with cofaces in a second simplicial direction.
-/

open CategoryTheory MonoidalCategory

universe u

namespace SSet

variable {X Y : SSet.{u}} {I : Type*}

private lemma preimage_prod_whiskerLeft (D : X.Subcomplex) (E L : Y.Subcomplex) :
    (D.prod E).preimage (X ◁ L.ι) = D.prod (E.preimage L.ι) := by
  ext n z
  rfl

private lemma adjoin_product {U : (X ⊗ Y).Subcomplex} (L : Y.Subcomplex)
    (h : innerAnodyneExtensions (U.preimage (X ◁ L.ι)).ι)
    (h' : innerAnodyneExtensions ((⊤ : X.Subcomplex).prod L ⊔ U).ι) :
    innerAnodyneExtensions U.ι := by
  let u := X ◁ L.ι
  have sq := Subfunctor.isPushout_preimage U u (fun c =>
    fun x _ y _ h => by
      change (x.1, x.2.val) = (y.1, y.2.val) at h
      exact Prod.ext (Prod.mk.inj h).1 (Subtype.ext (Prod.mk.inj h).2))
  have e : Subfunctor.range u = (⊤ : X.Subcomplex).prod L := by
    ext n ⟨x, y⟩
    exact ⟨fun ⟨⟨_, z⟩, h⟩ => ⟨trivial, (congrArg Prod.snd h : z.val = y) ▸ z.property⟩,
      fun h => ⟨⟨x, ⟨y, h.2⟩⟩, rfl⟩⟩
  rw [← e] at h'
  exact innerAnodyneExtensions.comp_mem _ _ (innerAnodyneExtensions.of_isPushout sq.flip h) h'

private lemma innerAnodyneExtensions_parameterUnion_finset
    (D : I → X.Subcomplex) (s : Finset I) (A : X.Subcomplex)
    (h : ∀ t : Finset I, innerAnodyneExtensions (A ⊔ ⨆ i ∈ t, D i).ι)
    (E : I → Y.Subcomplex) (Z : Y.Subcomplex) :
    innerAnodyneExtensions (A.unionProd Z ⊔ ⨆ i ∈ s, (D i).prod (E i)).ι := by
  classical
  induction s using Finset.induction_on generalizing Y A with
  | empty =>
    have h₀ := h ∅
    have emp {K : SSet.{u}} (B : I → K.Subcomplex) : (⨆ i ∈ (∅ : Finset I), B i) = ⊥ :=
      le_bot_iff.mp (iSup₂_le fun i hi => (Finset.notMem_empty i hi).elim)
    rw [emp D, sup_bot_eq] at h₀
    rw [emp (fun i => (D i).prod (E i)), sup_bot_eq]
    exact innerAnodyneExtensions_unionProd_ι' A Z h₀
  | @insert i s _ ih =>
    rw [Finset.iSup_insert]
    apply adjoin_product (E i)
    · have h' (t : Finset I) : innerAnodyneExtensions (A ⊔ D i ⊔ ⨆ j ∈ t, D j).ι := by
        have ht := h (insert i t)
        rw [Finset.iSup_insert, ← sup_assoc] at ht
        exact ht
      rw [Subcomplex.preimage_max, Subcomplex.preimage_max, preimage_prod_whiskerLeft,
        Subcomplex.preimage_ι, ← sup_assoc, Subcomplex.preimage_iSup]
      have e : (A.unionProd Z).preimage (X ◁ (E i).ι) ⊔ (D i).prod ⊤ =
          (A ⊔ D i).unionProd (Z.preimage (E i).ι) := by
        ext n ⟨x, y⟩
        change ((True ∧ _ ∨ _ ∧ True) ∨ _ ∧ True) ↔ (True ∧ _ ∨ (_ ∨ _) ∧ True)
        simp only [true_and, and_true, or_assoc]
        rfl
      rw [e]
      have e' : (⨆ j, (⨆ _ : j ∈ s, (D j).prod (E j)).preimage (X ◁ (E i).ι)) =
          ⨆ j ∈ s, (D j).prod ((E j).preimage (E i).ι) := by
        apply iSup_congr
        intro j
        by_cases hj : j ∈ s
        · rw [iSup_pos hj, iSup_pos hj, preimage_prod_whiskerLeft]
        · rw [iSup_neg hj, iSup_neg hj]
          rfl
      rw [e']
      exact ih _ h' (fun j => (E j).preimage (E i).ι) _
    · have e : (⊤ : X.Subcomplex).prod (E i) ⊔ A.unionProd Z =
          A.unionProd (E i ⊔ Z) := by
        ext n ⟨x, y⟩
        change (True ∧ _ ∨ True ∧ _ ∨ _ ∧ True) ↔ (True ∧ (_ ∨ _) ∨ _ ∧ True)
        simp only [true_and, and_true, or_assoc]
      rw [← sup_assoc, ← sup_assoc, sup_right_comm _ (A.unionProd Z), sup_eq_left.mpr
        (Subcomplex.prod_le_top_prod _ _), e]
      exact ih _ h E _

/-- For each `i`, adjoin `D i` just over the parameter subcomplex `E i`, keeping the
whole product over `Z`. If the unparameterized inclusions are inner anodyne for all
subfamilies, the resulting inclusion is inner anodyne. -/
public theorem innerAnodyneExtensions_parameterUnion [Finite I]
    (A : X.Subcomplex) (D : I → X.Subcomplex)
    (h : ∀ s : Finset I, innerAnodyneExtensions (A ⊔ ⨆ i ∈ s, D i).ι)
    (E : I → Y.Subcomplex) (Z : Y.Subcomplex) :
    innerAnodyneExtensions (A.unionProd Z ⊔ ⨆ i, (D i).prod (E i)).ι := by
  let := Fintype.ofFinite I
  have h' := innerAnodyneExtensions_parameterUnion_finset D Finset.univ A h E Z
  have e : (⨆ i ∈ Finset.univ, (D i).prod (E i)) = ⨆ i, (D i).prod (E i) :=
    iSup_congr fun i => iSup_pos (Finset.mem_univ i)
  rw [e] at h'
  exact h'

end SSet
