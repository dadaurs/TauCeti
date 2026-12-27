/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Limit.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.LeftComma
import TauCeti.AlgebraicTopology.Quasicategory.Limit.Comma
import TauCeti.AlgebraicTopology.Quasicategory.Limit.Slice
import TauCeti.AlgebraicTopology.Quasicategory.Slice

/-!
# Colimits in comma quasicategories over a vertex

Let `i : A ⟶ B` be a functor and `b` a vertex of `B`. A cocone in the comma simplicial set
`A ×_B B_{/b}` is a colimit cocone as soon as its images in `A` and in `B` are colimit cocones
(`SSet.leftComma.isColimit_of_isColimit_map`). Every colimit cocone in `A` under the image of a
diagram of the comma simplicial set which is preserved by `i` lifts to a colimit cocone
(`SSet.leftComma.exists_isColimit`). When `B` is a quasicategory, a colimit cocone in `A` preserved
by `i` also lifts to a colimit cocone with any prescribed apex over its apex
(`SSet.leftComma.exists_isColimit_of_π_app_eq`).

These are the duals of the statements on limits in
`TauCeti.AlgebraicTopology.Quasicategory.Limit.Comma`.

## References

* J. Lurie, *Higher Topos Theory*, Proposition 1.2.13.8 and Lemma 5.4.5.5.
-/

public section

universe u

open CategoryTheory Simplicial

namespace SSet.leftComma

open coslice

variable {A B K : SSet.{u}} {i : A ⟶ B} {b : B _⦋0⦌}

/-- A cocone in the comma simplicial set `A ×_B B_{/b}` whose images in `A` and `B` are colimit
cocones is a colimit cocone. -/
theorem isColimit_of_isColimit_map {p : K ⟶ leftComma i b} (c : (coslice p) _⦋0⦌)
    (hA : IsColimit (p ≫ π i b) ((coslice.map (𝟙 K) (π i b) (Category.id_comp _)).app _ c))
    (hB : IsColimit (p ≫ π i b ≫ i)
      ((coslice.map (𝟙 K) (π i b ≫ i) (Category.id_comp _)).app _ c)) : IsColimit p c := by
  rw [isColimit_map_iff_isLimit_op (𝟙 K) _ _ (opFunctor.map_id K) rfl] at hA hB
  rw [isColimit_iff_isLimit_op, ← slice.isLimit_map_iff_of_isIso
    (q := opFunctor.map p ≫ (opIso i b).hom) (𝟙 _) (opIso i b).hom (Category.id_comp _)]
  refine comma.isLimit_of_isLimit_map _ ?_ ?_
  · refine hA.of_val_eq ?_
    rw [slice.objEquiv_map_app_coe, slice.objEquiv_map_app_coe, slice.objEquiv_map_app_coe,
      Category.assoc, Category.assoc, opIso_hom_π, join.map_id, Category.id_comp,
      Category.id_comp]
  · refine hB.of_val_eq ?_
    rw [slice.objEquiv_map_app_coe, slice.objEquiv_map_app_coe, slice.objEquiv_map_app_coe,
      Category.assoc, Category.assoc, opIso_hom_π_assoc, join.map_id, Category.id_comp,
      Category.id_comp, Category.id_comp, Functor.map_comp]

/-- A colimit cocone in `A` under the image of a diagram of `A ×_B B_{/b}` that is preserved by `i`
lifts to a colimit cocone. -/
theorem exists_isColimit (p : K ⟶ leftComma i b) (c : (coslice (p ≫ π i b)) _⦋0⦌)
    (hA : IsColimit (p ≫ π i b) c)
    (hB : IsColimit (p ≫ π i b ≫ i)
      ((coslice.map (𝟙 K) i (by rw [Category.id_comp, Category.assoc])).app _ c)) :
    ∃ c' : (coslice p) _⦋0⦌, IsColimit p c' ∧
      (coslice.map (𝟙 K) (π i b) (Category.id_comp _)).app _ c' = c := by
  have hw : p ≫ π i b ≫ i = (p ≫ toSlice i b) ≫ slice.π _ := by
    rw [(isPullback i b).w, Category.assoc]
  let c₀ : (coslice ((p ≫ toSlice i b) ≫ slice.π _)) _⦋0⦌ :=
    objEquiv.symm ⟨(objEquiv c).val ≫ i, by rw [reassoc_of% (objEquiv c).property, hw]⟩
  have hB' : IsColimit _ c₀ := hB.of_val_eq (by
    rw [objEquiv_map_app_coe, Equiv.apply_symm_apply, join.map_id, Category.id_comp])
  obtain ⟨d, -, hd⟩ := slice.exists_isColimit _ c₀ hB'
  have hd' : (objEquiv d).val ≫ slice.π _ = (objEquiv c).val ≫ i := by
    have := congr((objEquiv $hd).val)
    rwa [objEquiv_map_app_coe, join.map_id, Category.id_comp, Equiv.apply_symm_apply] at this
  let v : join K Δ[0] ⟶ leftComma i b := (isPullback i b).lift (objEquiv c).val (objEquiv d).val
    hd'.symm
  have hv : v ≫ π i b = (objEquiv c).val := (isPullback i b).lift_fst _ _ _
  have hv' : v ≫ toSlice i b = (objEquiv d).val := (isPullback i b).lift_snd _ _ _
  let c' : (coslice p) _⦋0⦌ := objEquiv.symm ⟨v, (isPullback i b).hom_ext
    (by rw [Category.assoc, hv, (objEquiv c).property])
    (by rw [Category.assoc, hv', (objEquiv d).property])⟩
  have hc' : (coslice.map (𝟙 K) (π i b) (Category.id_comp _)).app _ c' = c := by
    apply objEquiv.injective
    apply Subtype.ext
    rw [objEquiv_map_app_coe, Equiv.apply_symm_apply, join.map_id, Category.id_comp, hv]
  refine ⟨c', isColimit_of_isColimit_map c' (hc'.symm ▸ hA) (hB.of_val_eq ?_), hc'⟩
  rw [objEquiv_map_app_coe, objEquiv_map_app_coe, Equiv.apply_symm_apply, join.map_id,
    Category.id_comp, Category.id_comp, reassoc_of% hv]

/-- A colimit cocone in `A` that is preserved by `i` lifts to a colimit cocone in `A ×_B B_{/b}`
with any prescribed apex over its apex. -/
theorem exists_isColimit_of_π_app_eq [B.Quasicategory] {q : K ⟶ A} {r : K ⟶ B}
    (h : 𝟙 K ≫ q ≫ i = r) {c : (coslice q) _⦋0⦌} (hA : IsColimit q c)
    (hB : IsColimit r ((coslice.map (𝟙 K) i h).app _ c)) (x : (leftComma i b) _⦋0⦌)
    (hx : (π i b).app _ x = (coslice.π q).app _ c) :
    ∃ (p : K ⟶ leftComma i b) (c' : (coslice p) _⦋0⦌), p ≫ π i b = q ∧ IsColimit p c' ∧
      (coslice.π p).app _ c' = x := by
  have : RightFibration (π i b) := .of_isPullback (isPullback i b).flip
  have := (join.rightAnodyneExtensions_inr K).hasLiftingProperty (π i b)
  have sq : CommSq (const x) (join.inr K Δ[0]) (π i b) (objEquiv c).val := ⟨by
    apply yonedaEquiv.injective
    rw [const_comp, hx, yonedaEquiv_const, coslice.π_app]⟩
  let c' : (coslice (join.inl _ _ ≫ sq.lift)) _⦋0⦌ := objEquiv.symm ⟨sq.lift, rfl⟩
  refine ⟨_, c', by rw [Category.assoc, sq.fac_right, (objEquiv c).property],
    isColimit_of_isColimit_map c' ?_ ?_, ?_⟩
  · refine (isColimit_iff_of_val_eq ?_).1 hA
    rw [objEquiv_map_app_coe, Equiv.apply_symm_apply, join.map_id, Category.id_comp, sq.fac_right]
  · refine (isColimit_iff_of_val_eq ?_).1 hB
    rw [objEquiv_map_app_coe, objEquiv_map_app_coe, Equiv.apply_symm_apply, join.map_id,
      Category.id_comp, Category.id_comp, sq.fac_right_assoc]
  · rw [coslice.π_app, Equiv.apply_symm_apply, sq.fac_left, yonedaEquiv_const]

end SSet.leftComma
