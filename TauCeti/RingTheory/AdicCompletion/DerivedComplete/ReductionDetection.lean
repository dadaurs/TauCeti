/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdicCompletion.DerivedComplete.ExtendScalars
public import TauCeti.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import Mathlib.Algebra.Module.Torsion.Basic

/-!
# Detecting bounded above complete complexes by derived reduction

For a finitely generated ideal, reduction to the quotient detects zero objects
and isomorphisms among bounded above derived complete complexes. The proof
uses the derived adjunction to test the quotient of the highest cohomology
module and then descends by derived Nakayama. In particular one may test
completed base change maps in Bhatt–Scholze, Proposition 12.8 (3) on the
derived special fibre, retaining all Tor groups.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated DerivedCategory
open DerivedCategory.TStructure Ideal

universe w w' u

namespace TauCeti

variable {A : Type u} [CommRing A] [HasDerivedCategory.{w} (ModuleCat.{u} A)]
  {I : Ideal A} [HasDerivedCategory.{w'} (ModuleCat.{u} (A ⧸ I))]
  (hI : I.FG) {X Y : DerivedCategory (ModuleCat.{u} A)}

local notation "π" => Ideal.Quotient.mk I

omit [HasDerivedCategory (ModuleCat (A ⧸ I))] in
/-- Removing the highest cohomological degree. -/
theorem isLE_pred_of_zero_top (q : ℤ) (hq : X.IsLE q)
    (h : IsZero ((homologyFunctor _ q).obj X)) : X.IsLE (q - 1) := by
  refine (isLE_iff _ _).mpr fun i hi ↦ ?_
  by_cases he : i = q
  · exact he.symm ▸ h
  · exact X.isZero_of_isLE q i (by lia)

omit [HasDerivedCategory (ModuleCat (A ⧸ I))] in
/-- Descend from an upper bound when each potential highest cohomology vanishes. -/
theorem isZero_of_zero_top_homology (q : ℤ) (hq : X.IsLE q)
    (h : ∀ i : ℤ, X.IsLE i → IsZero ((homologyFunctor _ i).obj X)) : IsZero X := by
  have bound (n : ℕ) : X.IsLE (q - n) := by
    induction n with
    | zero => simpa using hq
    | succ n ih =>
      refine (isLE_iff X _).mpr fun i hi ↦ ?_
      by_cases he : i = q - n
      · subst i
        exact h _ ih
      · exact X.isZero_of_isLE (q - n) i (by lia)
  refine (isZero_iff_forall_isZero_homologyFunctor_obj X).mpr fun i ↦ ?_
  have := bound (q - i + 1).toNat
  exact X.isZero_of_isLE (q - (q - i + 1).toNat) i (by lia)

omit [HasDerivedCategory (ModuleCat (A ⧸ I))] in
/-- Testing top cohomology by the derived scalar extension adjunction. -/
theorem hom_top_eq_zero_of_derivedExtendScalars {B : Type u} [CommRing B]
    [HasDerivedCategory.{w'} (ModuleCat.{u} B)] (f : A →+* B) (q : ℤ) [X.IsLE q]
    (h : ((derivedExtendScalars f).obj X).IsLE (q - 1)) (N : ModuleCat.{u} B)
    (k : (homologyFunctor _ q).obj X ⟶ (ModuleCat.restrictScalars f).obj N) : k = 0 := by
  let R := ModuleCat.restrictScalars f
  let e := (derivedExtendScalarsAdj f).homEquiv X ((singleFunctor _ q).obj N)
  let i := (R.mapDerivedCategorySingleFunctor q).app N
  apply (homAddEquivOfIsLE (Y := X) (q := q) (R.obj N)).symm.injective
  apply (cancel_mono i.inv).mp
  apply e.symm.injective
  exact (t.zero _ (q - 1) q (by lia)).trans (t.zero _ (q - 1) q (by lia)).symm

include hI in
/-- If derived reduction lowers the upper bound, top cohomology vanishes already. -/
theorem isZero_top_of_reduction (hX : derivedComplete I X) (q : ℤ) [X.IsLE q]
    (h : ((derivedExtendScalars π).obj X).IsLE (q - 1)) :
    IsZero ((homologyFunctor _ q).obj X) := by
  let M := (homologyFunctor (ModuleCat A) q).obj X
  let P := I • (⊤ : Submodule A M)
  let N := ModuleCat.of (A ⧸ I) (M ⧸ I • (⊤ : Submodule A M))
  let R := ModuleCat.restrictScalars π
  let k : M ⟶ R.obj N := ModuleCat.ofHom (X := M) (Y := R.obj N)
    { toFun := P.mkQ
      map_add' := map_add P.mkQ
      map_smul' := fun r m ↦ by rfl }
  have hk := hom_top_eq_zero_of_derivedExtendScalars π q h N k
  apply ModuleCat.isZero_iff_subsingleton.mpr
  apply (derivedComplete_iff_isDerivedComplete_homology.mp hX q).subsingleton_of_smul_top_eq_top hI
  exact top_unique fun m _ ↦ (Submodule.Quotient.mk_eq_zero P).mp
    (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom hk) m)

include hI in
/-- Derived Nakayama for bounded above derived complete complexes. -/
theorem derivedComplete.isZero_of_reduction (hX : derivedComplete I X)
    (q : ℤ) (hq : X.IsLE q) (h : IsZero ((derivedExtendScalars π).obj X)) :
    IsZero X := by
  exact isZero_of_zero_top_homology q hq fun i _ ↦
    isZero_top_of_reduction hI hX i (t.isLE_of_isZero h _)

include hI in
/-- A map between bounded above complete complexes is invertible as soon as
its derived reduction is invertible. No regularity of the ideal is needed. -/
theorem isIso_of_derivedReduction (f : X ⟶ Y) (hX : derivedComplete I X)
    (hY : derivedComplete I Y) (q : ℤ) (hx : X.IsLE q) (hy : Y.IsLE q)
    (hf : IsIso ((derivedExtendScalars π).map f)) : IsIso f := by
  obtain ⟨Z, g, k, ht⟩ := distinguished_cocone_triangle f
  have hZ := ObjectProperty.ext_of_isTriangulatedClosed₃ (derivedComplete I) _ ht hX hY
  have hz : Z.IsLE q := by
    refine (isLE_iff _ _).mpr fun i hi ↦
      (HomologySequence.exact₃ _ ht i (i + 1)).isZero_of_both_zeros
        ((Y.isZero_of_isLE q i hi).eq_of_src _ _)
        ((X.isZero_of_isLE q (i + 1) (by lia)).eq_of_tgt _ _)
  exact (Triangle.isZero₃_iff_isIso₁ _ ht).mp (hZ.isZero_of_reduction hI q hz
    (Triangle.isZero₃_of_isIso₁ _ ((derivedExtendScalars π).map_distinguished _ ht) hf))

/-- For a map out of the completion, reduction may be computed before completion.
This criterion tests the uncompleted map and keeps the entire derived special fibre. -/
theorem isIso_from_completion_iff (f : (derivedCompletion I hI).obj X ⟶ Y)
    (hY : derivedComplete I Y) (q : ℤ) (hx : ((derivedCompletion I hI).obj X).IsLE q)
    (hy : Y.IsLE q) :
    IsIso f ↔ IsIso ((derivedExtendScalars π).map ((derivedCompletionUnit I hI).app X ≫ f)) := by
  have hu := isIso_derivedExtendScalars_map_derivedCompletionUnit_app π hI
    (k := 1) (by rw [pow_one, Ideal.mk_ker]) X
  rw [Functor.map_comp, isIso_comp_left_iff]
  exact ⟨fun _ ↦ inferInstance, isIso_of_derivedReduction hI f
    (derivedComplete_derivedCompletion_obj _ _ _) hY q hx hy⟩

omit [HasDerivedCategory (ModuleCat (A ⧸ I))] in
/-- Invertibility after completion implies comparison over every finite quotient,
including any quotient killing a power of the ideal. -/
theorem isIso_map_from_completion {B : Type u} [CommRing B]
    [HasDerivedCategory.{w'} (ModuleCat.{u} B)] (g : A →+* B) {n : ℕ}
    (hg : I ^ n ≤ RingHom.ker g) (f : (derivedCompletion I hI).obj X ⟶ Y) [IsIso f] :
    IsIso ((derivedExtendScalars g).map ((derivedCompletionUnit I hI).app X ≫ f)) := by
  rw [Functor.map_comp]
  have := isIso_derivedExtendScalars_map_derivedCompletionUnit_app g hI hg X
  infer_instance

end TauCeti
