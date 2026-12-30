/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Sifted
public import TauCeti.AlgebraicTopology.SimplicialSet.CardinalFiltered
import TauCeti.AlgebraicTopology.Quasicategory.CardinalFiltered.LeftFibration
import TauCeti.AlgebraicTopology.Quasicategory.Slice
import TauCeti.AlgebraicTopology.SimplicialSet.CardinalFiltered.WeaklyContractible

/-!
# Filtered quasicategories are sifted

The diagonal of a filtered quasicategory `K` is final, since the comma quasicategory of the diagonal
under a vertex `(a, b)` of `K ⊗ K` is the fibre product `K_{a/} ×_K K_{b/}`, which is filtered. So
`K` is sifted (`SSet.IsCardinalFiltered.isSifted`).

## References

* J. Lurie, *Higher Topos Theory*, Example 5.5.8.3.
-/

public section

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial

namespace SSet

/-- The comma quasicategories of the diagonal of a filtered quasicategory are filtered. -/
private lemma isCardinalFiltered_comma_diagonal {κ : Cardinal.{w}} (hκ : κ.IsRegular) (K : SSet.{u})
    [K.Quasicategory] [K.IsCardinalFiltered κ] (y : (K ⊗ K) _⦋0⦌) :
    (comma (lift (𝟙 K) (𝟙 K)) y).IsCardinalFiltered κ := by
  have : Fact κ.IsRegular := ⟨hκ⟩
  let a := (fst K K).app _ y
  let b := (snd K K).app _ y
  let d := lift (𝟙 K) (𝟙 K)
  have := LeftFibration.isCardinalFiltered_coslice_const (κ := κ) (𝟙 K) a
  have := LeftFibration.isCardinalFiltered_coslice_const (κ := κ) (𝟙 K) b
  have h₁ : 𝟙 _ ≫ const y ≫ fst K K = (const a : Δ[0] ⟶ K) := by
    rw [Category.id_comp, const_comp]
  have h₂ : 𝟙 _ ≫ const y ≫ snd K K = (const b : Δ[0] ⟶ K) := by
    rw [Category.id_comp, const_comp]
  have hw : comma.toCoslice d y ≫ coslice.π _ = comma.π d y ≫ d := (comma.isPullback d y).w.symm
  refine IsCardinalFiltered.of_leftFibration_family (v := coslice.π (const a : Δ[0] ⟶ K))
    le_rfl (I := PUnit) (hasCardinalLT_of_finite _ _ hκ.aleph0_le)
    (A := fun _ ↦ coslice (const b : Δ[0] ⟶ K)) (B := fun _ ↦ K) (fun _ ↦ 𝟙 K)
    (fun _ ↦ coslice.π _) (fun _ ↦ Category.comp_id _) (fun _ ↦ coslice.π _)
    (comma.toCoslice d y ≫ coslice.map _ _ h₁) (fun _ ↦ comma.toCoslice d y ≫ coslice.map _ _ h₂)
    (fun _ ↦ ?_) (fun {X f g} hf hg ↦ ?_) fun {X} x z hz ↦ ?_
  · rw [Category.assoc, Category.assoc, coslice.map_π, coslice.map_π, reassoc_of% hw,
      reassoc_of% hw, lift_fst, lift_snd]
  · have hf' : f ≫ comma.toCoslice d y = g ≫ comma.toCoslice d y := by
      refine coslice.hom_ext (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
      · have := congrArg (fun k ↦ (coslice.homEquiv k).val) hf
        simpa only [← Category.assoc, coslice.homEquiv_comp_map_id_coe] using this
      · have := congrArg (fun k ↦ (coslice.homEquiv k).val) (hg ⟨⟩)
        simpa only [← Category.assoc, coslice.homEquiv_comp_map_id_coe] using this
    refine (comma.isPullback d y).hom_ext ?_ hf'
    have := hf' =≫ (coslice.π _ ≫ fst K K)
    simpa only [Category.assoc, reassoc_of% hw, d, lift_fst, Category.comp_id] using this
  · have hz := hz ⟨⟩
    let c : X ⟶ coslice (const y : Δ[0] ⟶ K ⊗ K) := coslice.homEquiv.symm
      ⟨lift (coslice.homEquiv x).val (coslice.homEquiv (z ⟨⟩)).val, by
        rw [comp_lift, (coslice.homEquiv x).property, (coslice.homEquiv (z ⟨⟩)).property]
        ext1
        · rw [lift_fst, const_comp]
        · rw [lift_snd, const_comp]⟩
    have hc : (x ≫ coslice.π _) ≫ d = c ≫ coslice.π _ := by
      rw [coslice.comp_π c, Equiv.apply_symm_apply, comp_lift, comp_lift, ← coslice.comp_π,
        ← coslice.comp_π, hz]
      simp only [Category.comp_id]
    refine ⟨(comma.isPullback d y).lift _ c hc, ?_, fun _ ↦ ?_⟩
    · rw [(comma.isPullback d y).lift_snd_assoc]
      refine coslice.hom_ext ?_
      rw [coslice.homEquiv_comp_map_id_coe, Equiv.apply_symm_apply, lift_fst]
    · rw [(comma.isPullback d y).lift_snd_assoc]
      refine coslice.hom_ext ?_
      rw [coslice.homEquiv_comp_map_id_coe, Equiv.apply_symm_apply, lift_snd]

/-- **Filtered quasicategories are sifted.** -/
theorem IsCardinalFiltered.isSifted {κ : Cardinal.{w}} (hκ : κ.IsRegular) (K : SSet.{u})
    [K.Quasicategory] [K.IsCardinalFiltered κ] : IsSifted K := by
  refine (isSifted_iff K).2 ⟨IsCardinalFiltered.nonempty (K := K) (κ := κ) hκ.ne_zero, ?_⟩
  refine (isFinal_iff _).2 fun y ↦ ?_
  have := isCardinalFiltered_comma_diagonal hκ K y
  exact IsCardinalFiltered.isWeaklyContractible hκ.aleph0_le

end SSet
