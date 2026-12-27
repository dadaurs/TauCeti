/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.HasLimits
public import TauCeti.AlgebraicTopology.Quasicategory.Limit.RelativeColimit
public import TauCeti.AlgebraicTopology.Quasicategory.Presentable
import TauCeti.AlgebraicTopology.Quasicategory.Arrow.Equivalences
import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.SliceFactorization
import TauCeti.AlgebraicTopology.Quasicategory.Limit.Interchange
import TauCeti.AlgebraicTopology.Quasicategory.Limit.Objectwise
import TauCeti.AlgebraicTopology.Quasicategory.Limit.Slice
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.AccessibleFullSubcategory
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.CocomparisonCompact
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.FunctorCategoryPointwise
import TauCeti.AlgebraicTopology.Quasicategory.SmallColimit
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.InfiniteSpine
import TauCeti.AlgebraicTopology.SimplicialSet.SmallFamily

/-!
# Functors sending marked cocones to colimit cocones

Let `κ` be an uncountable regular cardinal, `S` a quasicategory with fewer than `κ` simplices and
`φ r : K r ⋆ Δ[0] ⟶ S` fewer than `κ` cocones of `κ`-small shapes. For a `κ`-accessible
quasicategory `D` with small colimits, the functors `S ⟶ D` which send all `φ r` to colimit cocones
form a `κ`-accessible quasicategory with small colimits, and its `κ`-compact objects are the functors
with `κ`-compact values (`SSet.markedFunctors.isCardinalAccessible`,
`SSet.markedFunctors.isCardinalCompact_iff`).

A map from a `κ`-compact functor `F` to a functor `G` which sends `φ r` to a colimit cocone induces
a map from the comparison map of the image of `φ r` under `F` to an equivalence, which factors
through a `κ`-compact equivalence. By `SSet.slice.exists_isCardinalCompact_forall`, the map `F ⟶ G`
factors through a `κ`-compact functor which sends all `φ r` to colimit cocones.
-/

public section

universe w

open CategoryTheory MonoidalClosed Limits Simplicial

namespace SSet

variable {ι : Type (w + 1)} {K : ι → SSet.{w + 1}} {S : SSet.{w + 1}}

/-- The full subcategory of `Fun(S, D)` on the functors which send the cocones `φ r` to colimit
cocones. -/
def markedFunctors (φ : ∀ r, join (K r) Δ[0] ⟶ S) (D : SSet.{w + 1}) :
    ((ihom S).obj D).Subcomplex :=
  ((ihom S).obj D).fullEnhancedSubcategory fun F ↦
    ∀ r, IsColimitCocone (φ r ≫ ihomObj₀Equiv S D F)

variable (φ : ∀ r, join (K r) Δ[0] ⟶ S) (D : SSet.{w + 1})

lemma markedFunctors_eq : markedFunctors φ D = ((ihom S).obj D).fullEnhancedSubcategory fun F ↦
    ∀ r, IsColimitCocone (φ r ≫ ihomObj₀Equiv S D F) :=
  (rfl)

/-- A functor belongs to `SSet.markedFunctors` exactly when it sends the marked cocones to colimit
cocones. -/
@[simp]
lemma mem_markedFunctors_obj_zero_iff (F : ((ihom S).obj D) _⦋0⦌) :
    F ∈ (markedFunctors φ D).obj (Opposite.op ⦋0⦌) ↔
      ∀ r, IsColimitCocone (φ r ≫ ihomObj₀Equiv S D F) :=
  mem_fullEnhancedSubcategory_obj_zero_iff _ _

namespace markedFunctors

instance [Quasicategory D] : Quasicategory (markedFunctors φ D : SSet) := by
  rw [markedFunctors_eq]
  infer_instance

variable [Quasicategory D] [HasColimitsOfSize.{w, w + 1} D]

/-- The functors sending the marked cocones to colimit cocones are closed under small colimits. -/
private lemma isColimitCocone_of_isColimit {L : SSet.{w + 1}} [Small.{w} (Σ n : ℕ, L _⦋n⦌)]
    (p : L ⟶ (ihom S).obj D) (c : (coslice p) _⦋0⦌) (hc : coslice.IsColimit p c)
    (hp : ∀ k r, IsColimitCocone (φ r ≫ ihomObj₀Equiv S D (p.app _ k))) (r : ι) :
    IsColimitCocone (φ r ≫ ihomObj₀Equiv S D ((coslice.π p).app _ c)) := by
  have hc' := (coslice.isColimit_iff_forall_evalAt
    (fun s ↦ HasColimitsOfSize.exists_isColimit_of_small.{w, w + 1} (p ≫ evalAt s D)) c).1 hc
  let e : (coslice (join.inl _ _ ≫ φ r)) _⦋0⦌ := coslice.objEquiv.symm ⟨φ r, rfl⟩
  have key (F : S ⟶ D) : (coslice.objEquiv ((coslice.map (𝟙 _) F
      (Category.id_comp _)).app _ e)).val = φ r ≫ F := by
    rw [coslice.objEquiv_map_app_coe, Equiv.apply_symm_apply, join.map_id, Category.id_comp]
  rw [← key, isColimitCocone_iff]
  refine coslice.isColimit_map_of_forall_isColimit c hc' e (fun k ↦ ?_) _
  rw [← isColimitCocone_iff, key]
  exact hp k r

instance hasColimitsOfSize : HasColimitsOfSize.{w, w + 1} (markedFunctors φ D : SSet) := by
  rw [markedFunctors_eq]
  exact hasColimitsOfSize_fullEnhancedSubcategory fun _ _ p c hc hp ↦
    isColimitCocone_of_isColimit φ D p c hc hp

instance preservesColimitsOfSize_ι :
    PreservesColimitsOfSize.{w, w + 1} (markedFunctors φ D).ι := by
  rw [markedFunctors_eq]
  exact preservesColimitsOfSize_fullEnhancedSubcategory_ι fun _ _ p c hc hp ↦
    isColimitCocone_of_isColimit φ D p c hc hp

variable {κ : Cardinal.{w}} [IsCardinalAccessible D κ] [Quasicategory S]

private lemma isCardinalAccessible_aux (hκ : κ.IsRegular) (hκ' : Cardinal.aleph0 < κ)
    (hS : HasCardinalLT S.N κ) (hι : HasCardinalLT ι κ) (hK : ∀ r, HasCardinalLT (K r).N κ) :
    IsCardinalAccessible (((ihom S).obj D).fullEnhancedSubcategory fun F ↦
      ∀ r, IsColimitCocone (φ r ≫ ihomObj₀Equiv S D F) : SSet) κ ∧
      ∀ F : (((ihom S).obj D).fullEnhancedSubcategory fun F ↦
        ∀ r, IsColimitCocone (φ r ≫ ihomObj₀Equiv S D F) : SSet) _⦋0⦌,
        IsCardinalCompact F κ ↔ IsCardinalCompact F.val κ := by
  have := isCardinalAccessible_ihom (D := D) hκ hκ' hS
  have := HasCardinalSmallColimits.of_hasColimitsOfSize.{w, w + 1} ((ihom S).obj D) κ
  have hΔ : HasCardinalLT (Δ[1] : SSet.{w + 1}).N κ := hasCardinalLT_of_finite _ κ hκ.aleph0_le
  refine isCardinalAccessible_fullEnhancedSubcategory (fun _ _ p c hc hp ↦
    isColimitCocone_of_isColimit φ D p c hc hp) hκ hκ' fun F hF u hu ↦ ?_
  choose Θ hΘ hΘ₁ hΘ₂ hΘ₃ using fun r ↦
    exists_cocomparison_preserves (D := D) hκ hκ' hS (hK r) (φ r)
  refine (slice.exists_isCardinalCompact_forall hκ hκ' hι Θ hΘ₃ F _ (fun _ ↦ rfl)
    (fun r q ↦ (slice.π _).app _ q ∈ (isom D).obj (Opposite.op ⦋0⦌)) ?_ ?_ u hu).imp
    fun u' ⟨hu', he, h⟩ ↦ ⟨hu', he, fun r ↦ (hΘ r _).1 ?_⟩
  · intro r q hq
    obtain ⟨q', hq', ⟨a⟩⟩ := slice.exists_edge_constMaps ((hΘ r F).2 (hF r))
      ((slice.map (𝟙 _) (Θ r) (by rw [const_comp, Category.id_comp])).app _ q)
    refine ⟨q', ⟨a⟩, ?_, ?_⟩
    · rw [hq']
      exact isom.range_constMaps_le _ ⟨_, rfl⟩
    · rw [hq', isCardinalCompact_ihom_iff hκ hκ' hΔ]
      intro i
      rw [← NatTrans.comp_app_apply, constMaps_evalAt]
      refine (isCardinalCompact_ihom_iff hκ hκ' hΔ _).1 ?_ _
      rw [← NatTrans.comp_app_apply, slice.map_π, NatTrans.comp_app_apply]
      exact hΘ₃ r _ hq
  · intro r s hs a ha
    have := small_of_hasCardinalLT.{w, w + 1} (infiniteSpine.hasCardinalLT_N hκ')
    have h := mem_isom_of_forall_isColimit
      ((coslice.map (𝟙 _) (slice.π _) (Category.id_comp _)).app _ a) ?_ hs
    · rwa [← NatTrans.comp_app_apply, coslice.map_π, NatTrans.comp_app_apply] at h
    · refine (coslice.isColimit_iff_forall_evalAt (fun i ↦
        HasColimitsOfSize.exists_isColimit_of_small.{w, w + 1} _) _).1 ?_
      have := slice.preservesColimitsOfSize_π.{w, w + 1}
        (const ((Θ r).app _ F) : Δ[0] ⟶ (ihom Δ[1]).obj D)
      exact PreservesColimitsOfSize.isColimit_map_of_small.{w, w + 1} (slice.π _)
        (Category.id_comp _) ha
  · have := h r
    rwa [← NatTrans.comp_app_apply, slice.map_π, NatTrans.comp_app_apply] at this

variable {D}

/-- **Accessibility of functors sending marked cocones to colimit cocones.** Let `κ` be an
uncountable regular cardinal, `S` a quasicategory with fewer than `κ` simplices, `φ` a family of
fewer than `κ` cocones in `S` of `κ`-small shapes, and `D` a `κ`-accessible quasicategory with small
colimits. Then the quasicategory of functors `S ⟶ D` which send the cocones `φ r` to colimit cocones
is `κ`-accessible. -/
theorem isCardinalAccessible (hκ : κ.IsRegular) (hκ' : Cardinal.aleph0 < κ)
    (hS : HasCardinalLT S.N κ) (hι : HasCardinalLT ι κ) (hK : ∀ r, HasCardinalLT (K r).N κ) :
    IsCardinalAccessible (markedFunctors φ D : SSet) κ :=
  (isCardinalAccessible_aux φ D hκ hκ' hS hι hK).1

/-- In the situation of `SSet.markedFunctors.isCardinalAccessible`, the `κ`-compact objects are the
functors with `κ`-compact values. -/
theorem isCardinalCompact_iff (hκ : κ.IsRegular) (hκ' : Cardinal.aleph0 < κ)
    (hS : HasCardinalLT S.N κ) (hι : HasCardinalLT ι κ) (hK : ∀ r, HasCardinalLT (K r).N κ)
    (F : (markedFunctors φ D : SSet) _⦋0⦌) :
    IsCardinalCompact F κ ↔ ∀ s : S _⦋0⦌, IsCardinalCompact ((evalAt s D).app _ F.val) κ :=
  ((isCardinalAccessible_aux φ D hκ hκ' hS hι hK).2 F).trans
    (isCardinalCompact_ihom_iff hκ hκ' hS _)

end markedFunctors

end SSet

end
