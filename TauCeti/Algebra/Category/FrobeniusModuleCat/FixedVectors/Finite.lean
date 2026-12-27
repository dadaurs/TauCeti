/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FrobeniusModuleCat.FixedVectors.LocalRing
public import TauCeti.Algebra.Category.FrobeniusModuleCat.Abelian
import TauCeti.Algebra.Category.FrobeniusModuleCat.FreeCover
import TauCeti.RingTheory.AdicCompletion.Noetherian

/-!
# Integral Frobenius descent for finite modules

Over a complete local ring with algebraically closed residue field, the comparison
from scalar extension of the fixed vectors is an isomorphism even in the presence of
torsion, provided extension along Frobenius preserves kernels. A finite free cover
gives surjectivity. Applying surjectivity to the kernel of the cover gives injectivity.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Function IsLocalRing

universe v u

namespace TauCeti.FrobeniusModuleCat

variable {O : Type u} [CommRing O] [IsLocalRing O] [IsAdicComplete (maximalIdeal O) O]
  {p f : ℕ} [CharP (ResidueField O) p] [IsAlgClosed (ResidueField O)] {φ : O →+* O}
  (h𝔪 : (maximalIdeal O).FG) (hf : f ≠ 0) (hφ : ∀ x, residue O (φ x) = residue O x ^ p ^ f)
  (M : FrobeniusModuleCat φ) [Module.Finite O M.carrier]
  {A : Type v} [CommRing A] {c : A →+* O} (hc : ∀ a, φ (c a) = c a) (hinj : Injective c)
  (hfix : ∀ s, φ s = s → s ∈ c.range)

include h𝔪 hf hφ hinj hfix

/-- Fixed vectors of a finite module form a finite module over the constants. -/
theorem finite_fixedVectors_of_finite : Module.Finite A ((fixedVectors c hc).obj M) := by
  obtain ⟨P, q, hP, hfin, hq⟩ := M.exists_finite_free_cover
  have := P.finite_fixedVectors h𝔪 hf hφ hc hinj hfix
  exact Module.Finite.of_surjective ((fixedVectors c hc).map q).hom
    (fixedVectors_map_surjective h𝔪 hf hφ hc hq)

/-- Fixed vectors generate the original finite module. -/
theorem surjective_fixedVectorsComparison : Surjective (M.fixedVectorsComparison c hc) := by
  obtain ⟨P, q, hP, hfin, hq⟩ := M.exists_finite_free_cover
  have := P.isIso_fixedVectorsComparison_of_residue_eq_pow h𝔪 hf hφ hc hinj hfix
  intro x
  obtain ⟨y, rfl⟩ := hq x
  obtain ⟨z, rfl⟩ := (ConcreteCategory.bijective_of_isIso (P.fixedVectorsComparison c hc)).2 y
  exact ⟨_, ConcreteCategory.congr_hom (fixedVectorsComparison_naturality c hc q) z⟩

/-- For finite modules, scalar extension of fixed vectors is inverse to taking
invariants when extension along Frobenius preserves finite limits. -/
theorem isIso_fixedVectorsComparison_of_finite
    [PreservesFiniteLimits (ModuleCat.extendScalars.{u, u, u} φ)] :
    IsIso (M.fixedVectorsComparison c hc) := by
  rw [ConcreteCategory.isIso_iff_bijective]
  refine ⟨?_, M.surjective_fixedVectorsComparison h𝔪 hf hφ hc hinj hfix⟩
  obtain ⟨P, q, hP, hfin, hq⟩ := M.exists_finite_free_cover
  have : IsNoetherianRing (O ⧸ maximalIdeal O) :=
    inferInstanceAs (IsNoetherianRing (ResidueField O))
  have : IsNoetherianRing O := Ideal.isNoetherianRing_of_isAdicComplete _ h𝔪
  let i := kernel.ι q
  have hi := injective_hom_f_of_mono i
  have : Module.Finite O (kernel q).carrier := Module.Finite.of_injective i.hom.f.hom hi
  have hex : Exact i.hom.f q.hom.f :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
      ((ShortComplex.exact_kernel q).map (forget φ))
  let F := fixedVectors c hc
  let G := ModuleCat.extendScalars.{v,u,u} c
  have hz : F.map i ≫ F.map q = 0 := by
    ext x
    exact (exact_fixedVectors_map c hc hi hex _).mpr ⟨x, rfl⟩
  have hz' : G.map (F.map i) ≫ G.map (F.map q) = 0 := by
    rw [← G.map_comp, hz, G.map_zero]
  have : Epi (F.map q) :=
    (ModuleCat.epi_iff_surjective _).mpr (fixedVectors_map_surjective h𝔪 hf hφ hc hq)
  have hsurj := (ModuleCat.epi_iff_surjective _).mp (G.map_epi (F.map q))
  have := P.isIso_fixedVectorsComparison_of_residue_eq_pow h𝔪 hf hφ hc hinj hfix
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨y, rfl⟩ := hsurj x
  have hy : q.hom.f (P.fixedVectorsComparison c hc y) = 0 :=
    (ConcreteCategory.congr_hom (fixedVectorsComparison_naturality c hc q) y).symm.trans hx
  obtain ⟨z, hz⟩ := (hex _).mp hy
  obtain ⟨t, rfl⟩ := (kernel q).surjective_fixedVectorsComparison h𝔪 hf hφ hc hinj hfix z
  have ht : G.map (F.map i) t = y :=
    (ConcreteCategory.bijective_of_isIso (P.fixedVectorsComparison c hc)).1
      ((ConcreteCategory.congr_hom (fixedVectorsComparison_naturality c hc i) t).trans hz)
  rw [← ht]
  exact ConcreteCategory.congr_hom hz' t

/-- Maps out of a finite Frobenius module are uniquely determined by their action on
fixed vectors, and every linear map on the fixed vectors extends. -/
theorem fixedVectors_map_bijective_of_finite
    [PreservesFiniteLimits (ModuleCat.extendScalars.{u, u, u} φ)] (N : FrobeniusModuleCat φ) :
    Bijective fun g : M ⟶ N ↦ (fixedVectors c hc).map g := by
  have := M.isIso_fixedVectorsComparison_of_finite h𝔪 hf hφ hc hinj hfix
  constructor
  · intro a b hab
    change (fixedVectors c hc).map a = (fixedVectors c hc).map b at hab
    apply hom_ext
    rw [← cancel_epi (M.fixedVectorsComparison c hc),
      ← fixedVectorsComparison_naturality, ← fixedVectorsComparison_naturality, hab]
  intro g
  let l := inv (M.fixedVectorsComparison c hc) ≫
    (ModuleCat.extendScalars c).map g ≫ N.fixedVectorsComparison c hc
  have hl (m : (fixedVectors c hc).obj M) :
      l (M.fixedVectorsι c hc m) = N.fixedVectorsι c hc (g m) := by
    have h : M.fixedVectorsComparison c hc ≫ l =
        (ModuleCat.extendScalars c).map g ≫ N.fixedVectorsComparison c hc := by simp [l]
    rw [← M.fixedVectorsComparison_oneTmul c hc m,
      ← N.fixedVectorsComparison_oneTmul c hc (g m), ← ModuleCat.ExtendScalars.map_oneTmul]
    exact ConcreteCategory.congr_hom h _
  have hF : l.hom ∘ₛₗ M.frobenius = N.frobenius ∘ₛₗ l.hom := by
    have h : (l.hom ∘ₛₗ M.frobenius) ∘ₛₗ (M.fixedVectorsComparison c hc).hom =
        (N.frobenius ∘ₛₗ l.hom) ∘ₛₗ (M.fixedVectorsComparison c hc).hom := by
      refine LinearMap.ext_on_range (ModuleCat.ExtendScalars.span_range_oneTmul c _) fun m ↦ ?_
      simp only [LinearMap.comp_apply, fixedVectorsComparison_oneTmul, frobenius_fixedVectorsι]
      rw [hl, frobenius_fixedVectorsι]
    exact LinearMap.ext fun x ↦ by
      obtain ⟨t, rfl⟩ := (ConcreteCategory.bijective_of_isIso (M.fixedVectorsComparison c hc)).2 x
      exact LinearMap.congr_fun h t
  refine ⟨homMkOfFrobenius l (LinearMap.congr_fun hF), ?_⟩
  ext m
  apply N.fixedVectorsι_injective c hc
  rw [fixedVectorsι_map, homMkOfFrobenius_hom_f]
  exact hl m

end TauCeti.FrobeniusModuleCat
