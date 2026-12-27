/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.FunctorEquivalence
import TauCeti.AlgebraicTopology.Quasicategory.FullSubcategory.Limit
import TauCeti.AlgebraicTopology.Quasicategory.Limit.Interchange
import TauCeti.AlgebraicTopology.Quasicategory.Limit.Objectwise

/-!
# Functors that preserve `κ`-small colimits

Let `D` be a quasicategory. The functors `S ⟶ D` that preserve `κ`-small colimits form a full
subcategory `SSet.rexFunctors κ S D` of `Fun(S, D)`. We prove that it is closed under all colimits
that exist objectwise: since colimits commute with colimits, an objectwise colimit of functors that
preserve `κ`-small colimits preserves them too. Hence `rexFunctors κ S D` has the `κ'`-small
colimits and the colimits of size `w` that `D` has, and they are computed objectwise.

## Main results

* `SSet.rexFunctors.exists_isColimit`: existence of colimits which are computed objectwise.
* `SSet.rexFunctors.preservesCardinalSmallColimits_iff`: a functor `F : C ⟶ rexFunctors κ S D`
  preserves `κ'`-small colimits exactly when all functors `x ↦ F x s` do.
* `SSet.rexFunctors.preservesCardinalSmallColimits_map`: restriction along `S' ⟶ S` preserves
  `κ'`-small colimits.

## References

* J. Lurie, *Higher Topos Theory*, Lemma 5.5.2.3 and Proposition 5.5.3.8.
-/

public section

universe w w' u

open CategoryTheory MonoidalCategory MonoidalClosed Opposite Simplicial

namespace SSet

variable {κ : Cardinal.{w}} {κ' : Cardinal.{w'}}

section Ihom

variable {C D S : SSet.{u}} [D.Quasicategory]

/-- Functor quasicategories have the `κ`-small colimits of the target. -/
instance hasCardinalSmallColimits_ihom [D.HasCardinalSmallColimits κ] :
    ((ihom S).obj D).HasCardinalSmallColimits κ where
  exists_isColimit _ hK _ := coslice.exists_isColimit_of_forall_evalAt fun _ ↦
    HasCardinalSmallColimits.exists_isColimit κ hK _

/-- If `D` has `κ`-small colimits, then evaluation at a vertex preserves them. -/
instance preservesCardinalSmallColimits_evalAt [D.HasCardinalSmallColimits κ] (s : S _⦋0⦌) :
    PreservesCardinalSmallColimits (evalAt s D) κ where
  isColimit_map _ hK p q h c hc := by
    obtain rfl : p ≫ evalAt s D = q := by simpa using h
    exact (coslice.isColimit_iff_forall_evalAt
      (fun _ ↦ HasCardinalSmallColimits.exists_isColimit κ hK _) c).1 hc s

/-- A functor to a functor quasicategory `Fun(S, D)`, where `D` has `κ`-small colimits, preserves
`κ`-small colimits exactly when its composites with the evaluations do. -/
theorem preservesCardinalSmallColimits_iff_forall_evalAt [D.HasCardinalSmallColimits κ]
    (F : C ⟶ (ihom S).obj D) : PreservesCardinalSmallColimits F κ ↔
      ∀ s : S _⦋0⦌, PreservesCardinalSmallColimits (F ≫ evalAt s D) κ := by
  refine ⟨fun _ _ ↦ inferInstance, fun h ↦ ⟨fun K hK p q hq c hc ↦ ?_⟩⟩
  refine coslice.isColimit_of_forall_evalAt _ fun s ↦ ?_
  refine ((h s).isColimit_map hK (Category.id_comp _) hc).of_val_eq ?_
  rw [coslice.objEquiv_map_app_coe, coslice.objEquiv_map_app_coe, coslice.objEquiv_map_app_coe]
  simp only [join.map_id, Category.id_comp, Category.assoc]

end Ihom

variable (κ) in
/-- The full subcategory of `Fun(S, D)` on the functors that preserve `κ`-small colimits. -/
abbrev rexFunctors (S D : SSet.{u}) : ((ihom S).obj D).Subcomplex :=
  ((ihom S).obj D).fullEnhancedSubcategory fun x ↦
    PreservesCardinalSmallColimits (ihomObj₀Equiv S D x) κ

variable (κ) in
/-- For quasicategories, `rexFunctors` is the mapping object of the class of functors that preserve
`κ`-small colimits. -/
lemma QCat.functorsOfProperty_preservesCardinalSmallColimits_eq (A B : QCat.{u}) :
    functorsOfProperty (preservesCardinalSmallColimits κ) A B = rexFunctors κ A.obj B.obj := by
  rw [functorsOfProperty_eq]
  congr 1
  ext x
  rw [← homEquiv'_symm_hom]
  rfl

namespace rexFunctors

variable {C D S S' K : SSet.{u}}

lemma preserves (x : (rexFunctors κ S D : SSet) _⦋0⦌) :
    PreservesCardinalSmallColimits (ihomObj₀Equiv S D x.val) κ :=
  (mem_fullEnhancedSubcategory_obj_zero_iff _ _).1 x.property

variable [D.Quasicategory]

/-- **Objectwise colimits of functors that preserve `κ`-small colimits.** Let `p` be a diagram in
`rexFunctors κ S D` which has a colimit at every vertex of `S`. Then a cocone under `p` is a colimit
cocone exactly when it is one at every vertex of `S`. -/
theorem isColimit_iff_forall_evalAt (p : K ⟶ (rexFunctors κ S D : SSet))
    (h : ∀ s : S _⦋0⦌, ∃ c, coslice.IsColimit ((p ≫ (rexFunctors κ S D).ι) ≫ evalAt s D) c)
    (c : (coslice p) _⦋0⦌) : coslice.IsColimit p c ↔ ∀ s : S _⦋0⦌,
      coslice.IsColimit ((p ≫ (rexFunctors κ S D).ι) ≫ evalAt s D)
        ((coslice.map (𝟙 K) ((rexFunctors κ S D).ι ≫ evalAt s D) (by simp)).app _ c) := by
  obtain ⟨t, ht⟩ := coslice.exists_forall_isColimit_evalAt h
  have ht' : PreservesCardinalSmallColimits (ihomObj₀Equiv S D
      ((coslice.π (p ≫ (rexFunctors κ S D).ι)).app _ t)) κ := ⟨fun L hL q r hq e he ↦
    coslice.isColimit_map_of_forall_isColimit t ht e
      (fun k ↦ (preserves (p.app _ k)).isColimit_map hL _ he) hq⟩
  rw [← coslice.isColimit_map_fullEnhancedSubcategory_ι_iff _ p t
    (coslice.isColimit_of_forall_evalAt t ht) ht' c, coslice.isColimit_iff_forall_evalAt h]
  refine forall_congr' fun s ↦ coslice.isColimit_iff_of_val_eq ?_
  rw [coslice.objEquiv_map_app_coe, coslice.objEquiv_map_app_coe, coslice.objEquiv_map_app_coe]
  simp only [join.map_id, Category.id_comp, Category.assoc]

/-- A diagram of functors that preserve `κ`-small colimits has a colimit among them, if it has a
colimit at every vertex. -/
theorem exists_isColimit (p : K ⟶ (rexFunctors κ S D : SSet))
    (h : ∀ s : S _⦋0⦌, ∃ c, coslice.IsColimit ((p ≫ (rexFunctors κ S D).ι) ≫ evalAt s D) c) :
    ∃ c, coslice.IsColimit p c := by
  obtain ⟨t, ht⟩ := coslice.exists_forall_isColimit_evalAt h
  obtain ⟨d, hd, -⟩ := coslice.exists_isColimit_map_fullEnhancedSubcategory_ι_eq _ p t
    (coslice.isColimit_of_forall_evalAt t ht) ⟨fun L hL q r hq e he ↦
      coslice.isColimit_map_of_forall_isColimit t ht e
        (fun k ↦ (preserves (p.app _ k)).isColimit_map hL _ he) hq⟩
  exact ⟨d, hd⟩

/-- `rexFunctors κ S D` has the `κ'`-small colimits of `D`. -/
instance hasCardinalSmallColimits [D.HasCardinalSmallColimits κ'] :
    (rexFunctors κ S D : SSet).HasCardinalSmallColimits κ' where
  exists_isColimit _ hK p := exists_isColimit p fun _ ↦
    HasCardinalSmallColimits.exists_isColimit κ' hK _

/-- `rexFunctors κ S D` has the colimits of size `w'` of `D`. -/
instance hasColimitsOfSize {S D : SSet.{max w' u}} [D.Quasicategory]
    [HasColimitsOfSize.{w', u} D] : HasColimitsOfSize.{w', u} (rexFunctors κ S D : SSet) where
  exists_isColimit _ p := exists_isColimit p fun _ ↦ HasColimitsOfSize.exists_isColimit _

/-- **Detection of colimits.** Suppose that `D` has `κ'`-small colimits. A functor
`F : C ⟶ rexFunctors κ S D` preserves `κ'`-small colimits exactly when its composites with the
evaluations at the vertices of `S` do. -/
theorem preservesCardinalSmallColimits_iff [D.HasCardinalSmallColimits κ']
    (F : C ⟶ (rexFunctors κ S D : SSet)) : PreservesCardinalSmallColimits F κ' ↔
      ∀ s : S _⦋0⦌,
        PreservesCardinalSmallColimits (F ≫ (rexFunctors κ S D).ι ≫ evalAt s D) κ' := by
  have hp {L : SSet.{u}} (hL : HasCardinalLT L.N κ') (p : L ⟶ (rexFunctors κ S D : SSet)) :=
    isColimit_iff_forall_evalAt p fun _ ↦ HasCardinalSmallColimits.exists_isColimit κ' hL _
  have hF {L : SSet.{u}} {p : L ⟶ C} {q : L ⟶ (rexFunctors κ S D : SSet)}
      (hq : 𝟙 L ≫ p ≫ F = q) (c : (coslice p) _⦋0⦌) (s : S _⦋0⦌) {r : L ⟶ D}
      (hr : 𝟙 L ≫ p ≫ F ≫ (rexFunctors κ S D).ι ≫ evalAt s D = r) :
      (coslice.objEquiv ((coslice.map (𝟙 L) ((rexFunctors κ S D).ι ≫ evalAt s D)
        (q := (q ≫ (rexFunctors κ S D).ι) ≫ evalAt s D) (by simp)).app _
          ((coslice.map (𝟙 L) F hq).app _ c))).val =
        (coslice.objEquiv ((coslice.map (𝟙 L) _ hr).app _ c)).val := by
    rw [coslice.objEquiv_map_app_coe, coslice.objEquiv_map_app_coe, coslice.objEquiv_map_app_coe]
    simp only [join.map_id, Category.id_comp, Category.assoc]
  refine ⟨fun h s ↦ ⟨fun L hL p r hr c hc ↦ ?_⟩, fun h ↦ ⟨fun L hL p q hq c hc ↦ ?_⟩⟩
  · exact ((hp hL _ _).1 (h.isColimit_map hL rfl hc) s).of_val_eq (hF rfl c s hr)
  · exact (hp hL _ _).2 fun s ↦
      ((h s).isColimit_map hL rfl hc).of_val_eq (hF hq c s rfl).symm

/-- The inclusion of `rexFunctors κ S D` in the functor quasicategory preserves the `κ'`-small
colimits of `D`. -/
instance preservesCardinalSmallColimits_ι [D.HasCardinalSmallColimits κ'] :
    PreservesCardinalSmallColimits (rexFunctors κ S D).ι κ' :=
  (preservesCardinalSmallColimits_iff_forall_evalAt _).2 fun s ↦ by
    have := (preservesCardinalSmallColimits_iff (κ' := κ')
      (𝟙 (rexFunctors κ S D : SSet))).1 inferInstance s
    rwa [Category.id_comp] at this

variable (D) in
/-- Restriction of functors that preserve `κ`-small colimits along a map with this property. -/
noncomputable def restrict (f : S' ⟶ S) [PreservesCardinalSmallColimits f κ] :
    (rexFunctors κ S D : SSet) ⟶ rexFunctors κ S' D :=
  fullEnhancedSubcategory.map ((pre f).app D) fun x _ ↦ by
    obtain ⟨g, rfl⟩ := (ihomObj₀Equiv S D).symm.surjective x
    rw [Equiv.apply_symm_apply] at *
    rw [pre_app_app_ihomObj₀Equiv_symm, Equiv.apply_symm_apply]
    infer_instance

omit [D.Quasicategory] in
@[reassoc (attr := simp)]
lemma restrict_ι (f : S' ⟶ S) [PreservesCardinalSmallColimits f κ] :
    restrict D f ≫ (rexFunctors κ S' D).ι = (rexFunctors κ S D).ι ≫ (pre f).app D :=
  fullEnhancedSubcategory.map_ι _ _

/-- Restriction along a map that preserves `κ`-small colimits preserves the `κ'`-small colimits
of `D`. -/
instance preservesCardinalSmallColimits_restrict [D.HasCardinalSmallColimits κ'] (f : S' ⟶ S)
    [PreservesCardinalSmallColimits f κ] :
    PreservesCardinalSmallColimits (restrict (κ := κ) D f) κ' :=
  (preservesCardinalSmallColimits_iff _).2 fun s ↦ by
    rw [restrict_ι_assoc, pre_app_comp_evalAt]
    infer_instance

end rexFunctors

end SSet
