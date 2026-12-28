/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DoldKan.DoldPuppe.Decalage
public import TauCeti.AlgebraicTopology.DoldKan.Degenerate
public import Mathlib.Algebra.Category.ModuleCat.ExteriorPower
public import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.Algebra.Category.ModuleCat.Products
public import TauCeti.LinearAlgebra.ExteriorPower.Basis

/-!
# Exterior powers of a shifted module

For a module `M`, let `X = Γ₀(M[1])`. In simplicial degree `k > n`, wedges of
`n` coordinate vectors in `Xₖ ≅ Mᵏ` miss some coordinate, so are degenerate.
Consequently the normalized complex of `⋀ⁿX` vanishes above degree `n`.
If `M` is cyclic, the terms below degree `n` already vanish before normalization.
We obtain a homotopy equivalence with a single complex in degree `n`.

This computes the Dold–Puppe construction on a shifted free line integrally
(DerivedModuleAlgebra §§0.14, 0.17). For a cyclic module which is not flat the
strict model need not compute the derived exterior power.
-/

public noncomputable section

universe u

open CategoryTheory Limits Opposite SimplicialObject HomologicalComplex
open scoped Simplicial DoldKan

namespace AlgebraicTopology.DoldKan.SingleOne

variable {R : Type u} [CommRing R] (M : ModuleCat.{u} R) {k n : ℕ}

/-- Coordinates in degree `k` of the denormalization of `M[1]`. -/
def coordIso (k : ℕ) : (model M) _⦋k⦌ ≅ ModuleCat.of R (Fin k → M) :=
  (isColimit M k).coconePointUniqueUpToIso
    (ModuleCat.coproductCoconeIsColimit (fun _ : Fin k ↦ M)) ≪≫
    (DirectSum.linearEquivFunOnFintype R (Fin k) (fun _ ↦ M)).toModuleIso

lemma coordIso_hom_ι (i : Fin k) (x : M) :
    (coordIso M k).hom (ι M i x) = Pi.single i x := by
  let c := ModuleCat.coproductCoconeIsColimit (fun _ : Fin k ↦ M)
  have h := (isColimit M k).comp_coconePointUniqueUpToIso_hom c ⟨i⟩
  have hx := ConcreteCategory.congr_hom h x
  change ((isColimit M k).coconePointUniqueUpToIso c).hom (ι M i x) =
    DirectSum.lof R (Fin k) (fun _ ↦ M) i x at hx
  exact (congrArg (DirectSum.linearEquivFunOnFintype R (Fin k) (fun _ ↦ M)) hx).trans
    (DirectSum.linearEquivFunOnFintype_lof (M := fun _ : Fin k ↦ M) R i x)

lemma span_ι (k : ℕ) :
    Submodule.span R {x : (model M) _⦋k⦌ | ∃ (i : Fin k) (y : M), ι M i y = x} = ⊤ := by
  apply top_unique
  intro x _
  have h : ∑ i : Fin k, ι M i ((coordIso M k).hom x i) = x := by
    apply (coordIso M k).toLinearEquiv.injective
    rw [map_sum]
    change ∑ i : Fin k, (coordIso M k).hom (ι M i ((coordIso M k).hom x i)) = (coordIso M k).hom x
    exact (Finset.sum_congr rfl (fun i _ ↦ coordIso_hom_ι M i ((coordIso M k).hom x i))).trans
      (Finset.univ_sum_single ((coordIso M k).hom x : Fin k → M))
  rw [← h]
  exact Submodule.sum_mem _ (fun i _ ↦ Submodule.subset_span ⟨i, _, rfl⟩)

/-- The levelwise exterior power of the denormalization of `M[1]`. -/
abbrev exterior (n : ℕ) : SimplicialObject (ModuleCat.{u} R) :=
  ((whiskering (ModuleCat R) (ModuleCat R)).obj
    (ModuleCat.exteriorPower.functor R n)).obj (model M)

private lemma common_degeneracy (h : n < k + 1) (a : Fin n → (model M) _⦋k + 1⦌)
    (ha : ∀ t, ∃ (i : Fin (k + 1)) (y : M), ι M i y = a t) :
    ∃ (j : Fin (k + 1)) (b : Fin n → (model M) _⦋k⦌), (model M).σ j ∘ b = a := by
  choose i y hi using ha
  have hn : ¬ Function.Surjective i := by
    intro hs
    exact h.not_ge (by simpa using Fintype.card_le_of_surjective i hs)
  obtain ⟨j, hj⟩ := not_forall.mp hn
  choose f hf using fun t ↦ ι_factor M (show i t ≠ j from fun e ↦ hj ⟨t, e⟩)
  refine ⟨j, fun t ↦ f t (y t), funext fun t ↦ ?_⟩
  exact (ConcreteCategory.congr_hom (hf t) (y t)).trans (hi t)

/-- Above degree `n` every chain is degenerate, without flatness assumptions. -/
theorem degenerateChains_exterior_eq_top (h : n < k) :
    (exterior M n).degenerateChains k = ⊤ := by
  obtain _ | k := k
  · exact (Nat.not_lt_zero _ h).elim
  apply top_unique
  change (⊤ : Submodule R (⋀[R]^n ((model M) _⦋k + 1⦌))) ≤ _
  rw [← exteriorPower.ιMulti_span_of_span R n _ (span_ι M (k + 1))]
  apply Submodule.span_le.mpr
  rintro x ⟨a, ha, rfl⟩
  obtain ⟨j, b, rfl⟩ := common_degeneracy M h a fun t ↦ ha ⟨t, rfl⟩
  have hσ := (exterior M n).σ_mem_degenerateChains j (ModuleCat.exteriorPower.mk b)
  change ModuleCat.exteriorPower.map ((model M).σ j) n (ModuleCat.exteriorPower.mk b) ∈
    (exterior M n).degenerateChains (k + 1) at hσ
  rw [ModuleCat.exteriorPower.map_mk] at hσ
  exact hσ

/-- The normalized exterior power of `Γ₀(M[1])` is supported in degrees `0,…,n`. -/
theorem isZero_normalized_exterior_of_lt (h : n < k) :
    IsZero ((exterior M n).normalizedQuotientComplex.X k) :=
  ((exterior M n).isZero_normalizedQuotientComplex_X_iff).mpr
    (degenerateChains_exterior_eq_top M h)

/-- The homology above degree `n` of the strict exterior-power model vanishes. -/
theorem isZero_homology_exterior_of_lt (h : n < k) :
    IsZero (K[exterior M n].homology k) :=
  ((exterior M n).homotopyEquivNormalizedQuotientComplex.toHomologyIso k).isZero_iff.mpr
    (ExactAt.of_isZero (isZero_normalized_exterior_of_lt M h)).isZero_homology

variable {M} (e : M) (he : Function.Surjective (fun r : R ↦ r • e))

include he in
/-- For cyclic `M` there are no exterior chains below degree `n`. -/
theorem isZero_exterior_of_cyclic (h : k < n) :
    IsZero ((exterior M n) _⦋k⦌) := by
  have hs : Submodule.span R (Set.range (fun i : Fin k ↦ ι M i e)) = ⊤ := by
    apply top_unique
    rw [← span_ι M k]
    apply Submodule.span_le.mpr
    rintro x ⟨i, y, rfl⟩
    obtain ⟨r, rfl⟩ := he y
    change (ι M i).hom (r • e) ∈ _
    rw [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  exact ModuleCat.isZero_iff_subsingleton.mpr
    (exteriorPower.subsingleton_of_span_eq_top_of_card_lt _ hs n (by simpa))

include he in
/-- For a cyclic module normalization does not change the term of degree `n`. -/
theorem isIso_exterior_π_of_cyclic (n : ℕ) :
    IsIso ((exterior M n).normalizedQuotientComplexπ.f n) :=
  (exterior M n).isIso_normalizedQuotientComplexπ_f_iff.mpr <|
    (exterior M n).degenerateChains_eq_bot_of_isZero fun m hm ↦
      isZero_exterior_of_cyclic e he (by omega)

include he in
/-- For cyclic `M` the normalized complex vanishes off degree `n`. -/
theorem isZero_normalized_exterior_of_cyclic (h : k ≠ n) :
    IsZero ((exterior M n).normalizedQuotientComplex.X k) := by
  rcases lt_or_gt_of_ne h with h | h
  · exact IsZero.of_epi ((exterior M n).normalizedQuotientComplexπ.f k)
      (isZero_exterior_of_cyclic e he h)
  · exact isZero_normalized_exterior_of_lt M h

/-- For a cyclic module the normalized exterior power of its shift is the top exterior
power of `Mⁿ` over the ground ring, placed in degree `n`. -/
def normalizedExteriorIsoOfCyclic (n : ℕ) :
    (exterior M n).normalizedQuotientComplex ≅
      (single (ModuleCat R) (ComplexShape.down ℕ) n).obj
        ((ModuleCat.of R (Fin n → M)).exteriorPower n) := by
  haveI := isIso_exterior_π_of_cyclic e he n
  refine HomologicalComplex.Hom.isoOfComponents (fun k ↦ ?_) ?_
  · by_cases h : k = n
    · subst k
      exact (asIso ((exterior M n).normalizedQuotientComplexπ.f n)).symm ≪≫
        (ModuleCat.exteriorPower.functor R n).mapIso (coordIso M n) ≪≫
          (singleObjXSelf (ComplexShape.down ℕ) n _).symm
    · exact (isZero_normalized_exterior_of_cyclic e he h).iso
        (isZero_single_obj_X _ _ _ _ h)
  · intro i j hij
    by_cases h : i = n
    · exact (isZero_single_obj_X _ n _ j
        (by change j + 1 = i at hij; omega)).eq_of_tgt _ _
    · exact (isZero_normalized_exterior_of_cyclic e he h).eq_of_src _ _

variable (R)

/-- The normalized exterior power of the shifted line is precisely `R[n]`. The
identification uses the determinant with the cuts ordered from left to right. -/
def normalizedExteriorLineIso (n : ℕ) :
    (exterior (ModuleCat.of R R) n).normalizedQuotientComplex ≅
      (single (ModuleCat R) (ComplexShape.down ℕ) n).obj (ModuleCat.of R R) :=
  normalizedExteriorIsoOfCyclic (M := ModuleCat.of R R) (1 : R)
    (fun x ↦ ⟨x, mul_one (x : R)⟩) n ≪≫
    (single (ModuleCat R) (ComplexShape.down ℕ) n).mapIso
      (Pi.basisFun R (Fin n)).exteriorPowerTopEquiv.toModuleIso

/-- The alternating face complex of the exterior power of `Γ₀(R[1])` is chain homotopy
equivalent to `R[n]` over any commutative ring, including in characteristic two. -/
def exteriorLineHomotopyEquiv (n : ℕ) :
    HomotopyEquiv K[exterior (ModuleCat.of R R) n]
      ((single (ModuleCat R) (ComplexShape.down ℕ) n).obj (ModuleCat.of R R)) :=
  (exterior (ModuleCat.of R R) n).homotopyEquivNormalizedQuotientComplex.trans
    (HomotopyEquiv.ofIso (normalizedExteriorLineIso R n))

end AlgebraicTopology.DoldKan.SingleOne
