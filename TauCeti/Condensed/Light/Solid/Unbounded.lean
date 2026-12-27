/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import TauCeti.Condensed.Light.Solid.Bounded

import TauCeti.Algebra.Homology.DerivedCategory.SingleTriangle.Precomp
import TauCeti.Algebra.Homology.DerivedCategory.Telescoping
import TauCeti.Condensed.Light.Basic
import TauCeti.Condensed.Light.NullSequence.Halving
import TauCeti.Condensed.Light.Submodule
import TauCeti.Topology.Category.LightProfinite.Cartesian

/-!
# The countable product modulo its bounded part

Let `R` be a quotient of `ℤ`, let `P = ∏_ℕ R` be the countable product of discrete copies of `R`, in
light condensed modules, and let `B ⊆ P` be the bounded part (`TauCeti.boundedPi R`). We show that
every morphism from the quotient `P/B`, placed in any degree, to a derived solid complex vanishes
(`TauCeti.singleFunctor_cokernel_boundedPiι_hom_eq_zero`).

For `R = ℤ` the quotient `P/B` is a module over the reals, so this is a form of the vanishing of the
solidification of `ℝ`. The proof does not construct this module structure, but uses only what
is needed: an element `x` of `P/B` lies in the null sequence with terms
`x / 2 ^ ⌊log₂ (k + 1)⌋`, where the quotients are rounded in `P`, and the rounding errors are
bounded. The halving criterion of `TauCeti.Algebra.Homology.DerivedCategory.Telescoping` applies.

Together with the comparison of `B` with the null-sequence module, this shows that restriction along
the null sequence of unit vectors is a bijection from the morphisms `P[n] ⟶ Y` to the morphisms
`(nullSeq R)[n] ⟶ Y` for every derived solid `Y`
(`TauCeti.singleFunctor_map_nullSeqToPi_comp_bijective`): the derived solidification of the
null-sequence module is `P`.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory LightCondensed Opposite
  LightProfinite LightCondMod DerivedCategory MonoidalClosed

namespace TauCeti

variable {R : Type u} [CommRing R] {S T : LightProfinite.{u}}

local notation "P" => piObj (β := ℕ) fun _ ↦
  Functor.obj (LightCondMod.LocallyConstant.functor R) (ModuleCat.of R R)

/-- The inclusion of the bounded part of the countable product is a monomorphism. -/
instance : Mono (boundedPiι R) where
  right_cancellation f g h := by
    ext S z
    exact boundedPiι_injective (S := S.unop) (congrArg (fun φ : _ ⟶ P ↦ φ.hom.app S z) h)

/-- A bounded family of null sequences in the product vanishes modulo the bounded part. -/
private lemma ihom_map_cokernelπ_eq_zero (z : ((ihom (nullSeq R)).obj P).obj.obj (op S))
    (F : Finset R) (hF : ∀ m k s, lightPiCoord m (nullFamily z) (prodMk (sequencePoint k) s) ∈ F) :
    ((ihom (nullSeq R)).map (cokernel.π (boundedPiι R))).hom.app (op S) z = 0 := by
  obtain ⟨y, rfl⟩ := exists_ihom_map_boundedPiι_eq z F hF
  have h : (ihom (nullSeq R)).map (boundedPiι R) ≫
      (ihom (nullSeq R)).map (cokernel.π (boundedPiι R)) = 0 := by
    rw [← CategoryTheory.Functor.map_comp, cokernel.condition, CategoryTheory.Functor.map_zero]
  exact congrArg (fun f : (ihom (nullSeq R)).obj (boundedPi R) ⟶ _ ↦ f.hom.app (op S) y) h

/-- The null sequence of the multiples `tₖ(x)` of a section `x` of the product. -/
private lemma exists_multiple {t : ℕ → R → R} (ht : ∀ r, ∃ K, ∀ k, K ≤ k → t k r = 0)
    (x : (P).obj.obj (op S)) : ∃ z : ((ihom (nullSeq R)).obj P).obj.obj (op S), ∀ m k s,
      lightPiCoord m (nullFamily z) (prodMk (sequencePoint k) s) = t k (lightPiCoord m x s) := by
  refine exists_nullFamily_lightPiCoord_eq (fun m k ↦ (lightPiCoord m x).map (t k)) fun m ↦ ?_
  choose K hK using ht
  obtain ⟨B, hB⟩ := ((lightPiCoord m x).range_finite.image K).bddAbove
  refine ⟨B, fun k hk ↦ LocallyConstant.ext fun s ↦ hK _ k (le_trans ?_ hk)⟩
  exact hB ⟨_, ⟨s, rfl⟩, rfl⟩

/-- The multiples of the sections of the product by a sequence of functions `tₖ : R → R` which are
additive up to bounded errors, as null sequences modulo the bounded part. -/
private lemma exists_multiples (hR : Function.Surjective (Int.cast : ℤ → R)) {t : ℕ → R → R}
    {F : Finset R} (ht : ∀ r, ∃ K, ∀ k, K ≤ k → t k r = 0)
    (hadd : ∀ k a b, t k (a + b) - t k a - t k b ∈ F) :
    ∃ α : P ⟶ (ihom (nullSeq R)).obj (cokernel (boundedPiι R)), ∀ (S : LightProfinite.{u})
      (x : (P).obj.obj (op S)) (z : ((ihom (nullSeq R)).obj P).obj.obj (op S)) (G : Finset R),
      (∀ m k s, lightPiCoord m (nullFamily z) (prodMk (sequencePoint k) s) -
        t k (lightPiCoord m x s) ∈ G) →
      α.hom.app (op S) x =
        ((ihom (nullSeq R)).map (cokernel.π (boundedPiι R))).hom.app (op S) z := by
  classical
  let q := (ihom (nullSeq R)).map (cokernel.π (boundedPiι R))
  have hq {S : LightProfinite.{u}} {z z' : ((ihom (nullSeq R)).obj P).obj.obj (op S)}
      (G : Finset R) (h : ∀ m k s, lightPiCoord m (nullFamily z) (prodMk (sequencePoint k) s) -
        lightPiCoord m (nullFamily z') (prodMk (sequencePoint k) s) ∈ G) :
      q.hom.app (op S) z = q.hom.app (op S) z' := by
    rw [← sub_eq_zero, ← map_sub]
    exact ihom_map_cokernelπ_eq_zero _ G fun m k s ↦ by
      rw [map_sub, map_sub, sub_apply]
      exact h m k s
  suffices h : ∃ α : P ⟶ (ihom (nullSeq R)).obj (cokernel (boundedPiι R)),
      ∀ (S : LightProfinite.{u}) (x : (P).obj.obj (op S)) z, (∀ m k s,
        lightPiCoord m (nullFamily z) (prodMk (sequencePoint k) s) = t k (lightPiCoord m x s)) →
          α.hom.app (op S) x = q.hom.app (op S) z by
    obtain ⟨α, hα⟩ := h
    refine ⟨α, fun S x z G hG ↦ ?_⟩
    obtain ⟨z', hz'⟩ := exists_multiple ht x
    exact (hα S x z' hz').trans (hq G fun m k s ↦ hz' m k s ▸ hG m k s).symm
  refine exists_hom_of_forall_existsUnique hR (fun S x w ↦ ∀ z, (∀ m k s,
    lightPiCoord m (nullFamily z) (prodMk (sequencePoint k) s) = t k (lightPiCoord m x s)) →
      w = q.hom.app (op S) z) (fun S x ↦ ?_) (fun {S x w w'} h h' ↦ ?_)
        (fun {S x x' w w'} h h' ↦ ?_) (fun {S T} f x w h ↦ ?_)
  · obtain ⟨z, hz⟩ := exists_multiple ht x
    exact ⟨q.hom.app (op S) z, fun z' hz' ↦ hq {0} fun m k s ↦ by rw [hz, hz']; simp⟩
  · obtain ⟨z, hz⟩ := exists_multiple ht x
    exact (h z hz).trans (h' z hz).symm
  · intro z₁ hz₁
    obtain ⟨z, hz⟩ := exists_multiple ht x
    obtain ⟨z', hz'⟩ := exists_multiple ht x'
    rw [h z hz, h' z' hz', ← map_add]
    refine (hq F fun m k s ↦ ?_).symm
    rw [hz₁, lightPiCoord_add_apply, map_add, lightPiCoord_add_apply, hz, hz', ← sub_sub]
    exact hadd _ _ _
  · intro z₁ hz₁
    obtain ⟨z, hz⟩ := exists_multiple ht x
    rw [h z hz]
    refine (NatTrans.naturality_apply q.hom f.op z).symm.trans (hq {0} fun m k s ↦ ?_)
    rw [hz₁, nullFamily_map, lightPiCoord_map, lightPiCoord_map, whiskerLeft_prodMk, hz]
    simp

/-- **The countable product modulo its bounded part has no maps to derived solid complexes.** Let
`R` be a quotient of `ℤ`, and let `Y` be a complex of light condensed modules on which the derived
null-sequence difference is invertible. Then every morphism to `Y` from the quotient of the countable
product by its bounded part, placed in any degree, vanishes. -/
theorem singleFunctor_cokernel_boundedPiι_hom_eq_zero
    [HasDerivedCategory (LightCondMod R)] (hR : Function.Surjective (Int.cast : ℤ → R))
    {Y : DerivedCategory (LightCondMod R)}
    (hY : IsIso ((NatTrans.mapDerivedCategory (lightSolidDifferenceNatTrans R)).app Y)) (n : ℤ)
    (y : (singleFunctor (LightCondMod R) n).obj (cokernel (boundedPiι R)) ⟶ Y) : y = 0 := by
  classical
  obtain ⟨t, F, ht₀, ht, hadd, hhalf⟩ := exists_halving hR
  obtain ⟨α, hα⟩ := exists_multiples hR ht hadd
  let q := (ihom (nullSeq R)).map (cokernel.π (boundedPiι R))
  let σ : ihom (nullSeq R) ⟶ ihom (nullSeq R) := pre (nullShift R)
  have hδ : lightSolidDifferenceNatTrans R = 𝟙 _ - σ := by
    ext1
    ext1 M
    rw [lightSolidDifferenceNatTrans_app, lightSolidDifference_def]
    rfl
  -- The multiples of a bounded sequence are bounded.
  have hι : boundedPiι R ≫ α = 0 := by
    ext S b
    obtain ⟨G, hG⟩ := exists_boundedPiι_eq_iff.1 ⟨b, rfl⟩
    choose K hK using ht
    refine (hα S.unop _ 0 (insert 0 ((G ×ˢ Finset.range (G.sup K)).image fun p ↦ - t p.2 p.1))
      fun m k s ↦ ?_).trans (map_zero _)
    rw [map_zero, map_zero]
    let r := lightPiCoord m ((boundedPiι R).hom.app (op S.unop) b) s
    have hr : r ∈ G := hG m s
    change 0 - t k r ∈ _
    rw [zero_sub]
    by_cases hk : k < G.sup K
    · exact Finset.mem_insert_of_mem (Finset.mem_image.2
        ⟨(_, k), Finset.mk_mem_product hr (Finset.mem_range.2 hk), rfl⟩)
    · rw [hK _ k ((Finset.le_sup hr).trans (not_lt.1 hk)), neg_zero]
      exact Finset.mem_insert_self _ _
  have hz (S : LightProfinite.{u}) (x : (P).obj.obj (op S)) :
      ∃ z : ((ihom (nullSeq R)).obj P).obj.obj (op S), α.hom.app (op S) x = q.hom.app (op S) z ∧
        ∀ m k s, lightPiCoord m (nullFamily z) (prodMk (sequencePoint k) s) =
          t k (lightPiCoord m x s) := by
    obtain ⟨z, hz⟩ := exists_multiple ht x
    exact ⟨z, hα S x z {0} fun m k s ↦ by rw [hz, sub_self]; exact Finset.mem_singleton_self _, hz⟩
  refine singleFunctor_hom_eq_zero_of_halving (ε := ihomCounit (nullSeq R))
    (D := nullDouble R) (W := nullDouble R + nullDouble R ≫ σ) ?_ ?_ (nullDouble_comp_ihomCounit R)
    (cokernel.desc _ α hι) ?_ ?_ hY n y
  · have hσ : nullDouble R ≫ σ ≫ σ = σ ≫ nullDouble R :=
      nullDouble_comp_pre_nullShift_comp_pre_nullShift R
    simp only [hδ, Preadditive.comp_sub, Preadditive.sub_comp, Preadditive.add_comp,
      Category.assoc, hσ, Category.comp_id, Category.id_comp]
    abel
  · rw [Preadditive.add_comp, Category.assoc, nullDouble_comp_ihomCounit,
      nullDouble_comp_pre_nullShift_comp_ihomCounit]
  · rw [← cancel_epi (cokernel.π _), cokernel.π_desc_assoc, Category.comp_id]
    ext S x
    obtain ⟨z, hz₁, hz₂⟩ := hz S.unop x
    have h := (ihomCounit (nullSeq R)).naturality (cokernel.π (boundedPiι R))
    refine (congrArg _ hz₁).trans ((congrArg (fun f : (ihom (nullSeq R)).obj P ⟶ _ ↦
      f.hom.app S z) h).trans (congrArg ((cokernel.π (boundedPiι R)).hom.app S)
        (lightPiCoord_ext fun m s ↦ ?_)))
    refine (congrArg (lightPiCoord m · s) (ihomCounit_nullSeq_app (S := S.unop) z)).trans ?_
    rw [lightPiCoord_map, sequenceHead_apply, hz₂, ht₀]
  · rw [← cancel_epi (cokernel.π _)]
    simp only [Preadditive.comp_add, cokernel.π_desc_assoc, cokernel.π_desc]
    ext S x
    obtain ⟨z, hz₁, hz₂⟩ := hz S.unop x
    have hτ (τ : ihom (nullSeq R) ⟶ ihom (nullSeq R)) :
        (τ.app _).hom.app S (α.hom.app S x) = q.hom.app S ((τ.app _).hom.app S z) :=
      (congrArg _ hz₁).trans (congrArg (fun f : (ihom (nullSeq R)).obj P ⟶ _ ↦ f.hom.app S z)
        (τ.naturality (cokernel.π (boundedPiι R))))
    let z₁ := ((lightSolidDifferenceNatTrans R).app _).hom.app S z
    let z₂ := ((nullDouble R).app _).hom.app S z
    have h : q.hom.app S (z₁ + z₁ + z₂ - (z + z)) = 0 := by
      refine ihom_map_cokernelπ_eq_zero _ F fun m k s ↦ ?_
      have h₁ : lightPiCoord m (nullFamily z₁) (prodMk (sequencePoint k) s) =
          t k (lightPiCoord m x s) - t (k + 1) (lightPiCoord m x s) := by
        simp only [z₁]
        rw [lightSolidDifferenceNatTrans_app]
        refine (congrArg (fun w ↦ lightPiCoord m (nullFamily w) (prodMk (sequencePoint k) s))
          (lightSolidDifference_app_apply _ S.unop z)).trans ?_
        rw [map_sub, map_sub, sub_apply, nullShift_def, nullFamily_pre_nullSeqMap,
          lightPiCoord_map, whiskerRight_prodMk, natShift_apply_sequencePoint, hz₂, hz₂]
      have h₂ : lightPiCoord m (nullFamily z₂) (prodMk (sequencePoint k) s) =
          t (k / 2) (lightPiCoord m x s) := by
        refine (congrArg (fun w ↦ lightPiCoord m w (prodMk (sequencePoint k) s))
          (nullFamily_nullDouble (S := S.unop) z)).trans ?_
        rw [lightPiCoord_map, whiskerRight_prodMk, natHalf_apply_sequencePoint, hz₂]
      have h₃ : lightPiCoord m (nullFamily (z₁ + z₁ + z₂ - (z + z)))
          (prodMk (sequencePoint k) s) = t (k / 2) (lightPiCoord m x s) -
            (t (k + 1) (lightPiCoord m x s) + t (k + 1) (lightPiCoord m x s)) := by
        rw [map_sub, map_sub, sub_apply, map_add, lightPiCoord_add_apply, map_add,
          lightPiCoord_add_apply, map_add, lightPiCoord_add_apply, h₁, h₂, hz₂]
        ring
      exact h₃ ▸ hhalf k _
    rw [map_sub, sub_eq_zero, map_add, map_add, map_add] at h
    refine Eq.trans ?_ (h.trans (congrArg₂ (· + ·) hz₁ hz₁).symm)
    exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (hτ _) (hτ _)) (hτ _)

/-- **The derived solidification of the null-sequence module is the countable product.** Let `R` be
a quotient of `ℤ` and let `Y` be a derived light solid complex. Restriction along the null sequence
of unit vectors is a bijection from the morphisms `(∏_ℕ R)[n] ⟶ Y` to the morphisms
`(nullSeq R)[n] ⟶ Y`. -/
theorem singleFunctor_map_nullSeqToPi_comp_bijective
    [HasDerivedCategory (LightCondMod R)] (hR : Function.Surjective (Int.cast : ℤ → R))
    {Y : DerivedCategory (LightCondMod R)} (hY : IsDerivedLightSolid Y) (n : ℤ) :
    Function.Bijective fun f : (singleFunctor (LightCondMod R) n).obj P ⟶ Y ↦
      (singleFunctor (LightCondMod R) n).map (nullSeqToPi R) ≫ f := by
  have hY' := (isDerivedLightSolid_iff Y).1 hY
  have hS : (ShortComplex.mk (boundedPiι R) (cokernel.π _) (cokernel.condition _)).ShortExact :=
    { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _) }
  have h := (singleFunctor_map_nullSeqToBoundedPi_comp_bijective hR hY' n).comp
    (hS.singleFunctor_map_f_comp_bijective
      (singleFunctor_cokernel_boundedPiι_hom_eq_zero hR hY') n)
  convert h using 2 with f
  rw [← nullSeqToBoundedPi_comp_boundedPiι, CategoryTheory.Functor.map_comp, Category.assoc]
  rfl

end TauCeti
