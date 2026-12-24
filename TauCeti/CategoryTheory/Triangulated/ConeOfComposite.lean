/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Triangulated.ThickPower

/-!
# The cone of a composite in a thick subcategory, without the octahedral axiom

Let `P` be a class of objects of a pretriangulated category, and let `P.trW` be the class of
morphisms with cone in `P`. If `P` is a triangulated subcategory, then the octahedral axiom shows
that `P.trW` is closed under composition. This file proves that the octahedral axiom is not
necessary if `P` is also closed under retracts, that is, if `P` is a thick subcategory.

Let `X ⟶ Y ⟶ Z ⟶ X⟦1⟧` be a distinguished triangle whose first morphism is a composite of two
morphisms with cone in `P`. By two cancellation properties for morphisms that factor through an
object of `P`, both `Y ⟶ Z` and `Z ⟶ X⟦1⟧` have such a factorization. The one of `Z ⟶ X⟦1⟧` gives a
distinguished triangle `K ⟶ Z ⟶ A ⟶ K⟦1⟧` with `A` in `P`. The one of `Y ⟶ Z` then shows that `K` is
in `P`. So `Z` is in `P`.

## Main results

* `CategoryTheory.ObjectProperty.FactorsThrough.of_trW_comp`: if `f` has cone in `P` and `f ≫ g`
  factors through an object of `P`, then so does `g`. This is the dual of
  `CategoryTheory.ObjectProperty.FactorsThrough.of_comp_of_trW`.
* `CategoryTheory.ObjectProperty.isMultiplicative_trW_of_isStableUnderRetracts`: for a thick
  subcategory `P`, the morphisms with cone in `P` are closed under composition.
-/

public section

namespace CategoryTheory.ObjectProperty

open Limits Pretriangulated

variable {C : Type*} [Category* C] [HasZeroObject C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] {P : ObjectProperty C}

/-- Let `P` be closed under extensions, and let `f : X ⟶ Y` be a morphism with cone in `P`. If
`f ≫ g` factors through an object of `P`, then so does `g`. The octahedral axiom is not
necessary. -/
theorem FactorsThrough.of_trW_comp [P.IsTriangulatedClosed₂] {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z}
    (h : P.FactorsThrough (f ≫ g)) (hf : P.trW f) : P.FactorsThrough g := by
  obtain ⟨A, hA, i, s, his⟩ := (P.factorsThrough_iff _).1 h
  obtain ⟨K, a, d, hT, hK⟩ := hf
  -- The pushout `B` of the triangle of `f` along `i : X ⟶ A` is an extension of `K` by `A`.
  obtain ⟨B, hPB, j, c, hB⟩ := P.distinguished_cocone_triangle₂ (d ≫ i⟦(1 : ℤ)⟧') hA hK
  obtain ⟨b, hb₁, hb₂⟩ := complete_distinguished_triangle_morphism₂ _ _ hT hB i (𝟙 K)
    (Category.id_comp _).symm
  dsimp only [Triangle.mk] at b hb₁ hb₂
  -- The morphism `s : A ⟶ Z` extends to `B`.
  obtain ⟨t, ht, -⟩ := complete_distinguished_triangle_morphism₂ _ _ hB
    (contractible_distinguished Z) s 0 (by
      have h₀ : d ≫ f⟦(1 : ℤ)⟧' = 0 := comp_distTriang_mor_zero₃₁ _ hT
      dsimp
      rw [Category.assoc, ← Functor.map_comp, ← his, Functor.map_comp, reassoc_of% h₀, zero_comp,
        zero_comp])
  dsimp only [Triangle.mk, contractibleTriangle] at t ht
  rw [Category.comp_id] at ht
  -- The difference `g - b ≫ t` is zero on `X`, so it factors through `a = b ≫ c`.
  obtain ⟨r, hr⟩ := Triangle.yoneda_exact₂ _ hT (g - b ≫ t) (by
    dsimp only [Triangle.mk]
    rw [Preadditive.comp_sub, reassoc_of% hb₁, ht, his, sub_self])
  dsimp only [Triangle.mk] at r hr
  rw [Category.comp_id] at hb₂
  refine (P.factorsThrough_iff g).2 ⟨B, hPB, b, t + c ≫ r, ?_⟩
  rw [Preadditive.comp_add, ← reassoc_of% hb₂, ← hr, add_sub_cancel]

/-- For a thick subcategory `P`, the morphisms with cone in `P` are closed under composition. For
this, the octahedral axiom is not necessary. -/
instance isMultiplicative_trW_of_isStableUnderRetracts [P.IsTriangulated]
    [P.IsStableUnderRetracts] : P.trW.IsMultiplicative where
  comp_mem f g hf hg := by
    obtain ⟨Z, v, w, hT⟩ := distinguished_cocone_triangle (f ≫ g)
    have h₁ : f ≫ g ≫ v = 0 := by
      rw [← Category.assoc]
      exact comp_distTriang_mor_zero₁₂ _ hT
    have h₃ : (w ≫ f⟦(1 : ℤ)⟧') ≫ g⟦(1 : ℤ)⟧' = 0 := by
      rw [Category.assoc, ← Functor.map_comp]
      exact comp_distTriang_mor_zero₃₁ _ hT
    have hv : P.FactorsThrough v :=
      .of_trW_comp (.of_trW_comp (h₁ ▸ .zero P _ _) hf) hg
    have hw : P.FactorsThrough w :=
      .of_comp_of_trW (.of_comp_of_trW (h₃ ▸ .zero P _ _) (hg.shift 1)) (hf.shift 1)
    obtain ⟨A, hA, a, b, hab⟩ := (P.factorsThrough_iff w).1 hw
    -- The fibre `k : K ⟶ Z` of `a` factors through `v`, and so through an object of `P`.
    obtain ⟨K, k, c, hK⟩ := distinguished_cocone_triangle₁ a
    have hka : k ≫ a = 0 := comp_distTriang_mor_zero₁₂ _ hK
    obtain ⟨u, hu⟩ := Triangle.coyoneda_exact₃ _ hT k (by
      dsimp only [Triangle.mk]
      rw [hab, reassoc_of% hka, zero_comp])
    have hk : P.FactorsThrough k := hu ▸ hv.comp_left u
    have hKP : P K := (P.factorsThrough_iff_of_trW (.mk _ hK hA)).1 hk
    exact .mk _ hT (P.ext_of_isTriangulatedClosed₂ _ hK hKP hA)

end CategoryTheory.ObjectProperty
