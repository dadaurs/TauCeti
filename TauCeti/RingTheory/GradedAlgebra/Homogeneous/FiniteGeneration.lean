/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
public import Mathlib.RingTheory.Jacobson.Radical
import Mathlib.RingTheory.Nakayama

/-!
# A graded form of Nakayama's lemma for ideals

Let `S` be a graded algebra over a commutative ring `R` and `m` an ideal of `R` contained in the
Jacobson radical. A homogeneous ideal `I` of `S` is finitely generated as soon as its image in
`S ⧸ m S` is, provided that its graded pieces are finitely generated `R`-modules and are pure in
those of `S` with respect to `m`. The algebra `S` need not be Noetherian or finitely generated.
Homogeneous elements of `I` that generate its image in `S ⧸ m S` generate `I`: this is Nakayama's
lemma in each degree.

## Main results

* `Ideal.IsHomogeneous.fg_of_fg_map_quotient`: the statement above.
-/

public section

namespace Ideal

/-- Let `I' ≤ I` be ideals of a graded `R`-algebra `S`, with `I'` homogeneous, and `m` an ideal
of `R` such that `I ≤ I' + m S`. If the graded piece `I ∩ 𝒜 d` is pure in `𝒜 d` with respect to
`m`, meaning that `I ∩ m • 𝒜 d ≤ m • (I ∩ 𝒜 d)`, then it lies in `I' ∩ 𝒜 d + m • (I ∩ 𝒜 d)`. -/
private lemma restrictScalars_inf_le_sup_smul_of_le_sup_map {ι R S : Type*} [DecidableEq ι]
    [AddMonoid ι] [CommRing R] [CommRing S] [Algebra R S] (𝒜 : ι → Submodule R S)
    [GradedAlgebra 𝒜] {m : Ideal R} {I I' : Ideal S} (hI'I : I' ≤ I) (hI' : I'.IsHomogeneous 𝒜)
    (hle : I ≤ I' ⊔ m.map (algebraMap R S)) {d : ι}
    (hpure : I.restrictScalars R ⊓ 𝒜 d ⊓ m • 𝒜 d ≤ m • (I.restrictScalars R ⊓ 𝒜 d)) :
    I.restrictScalars R ⊓ 𝒜 d ≤
      I'.restrictScalars R ⊓ 𝒜 d ⊔ m • (I.restrictScalars R ⊓ 𝒜 d) := by
  rintro x ⟨hxI, hxd⟩
  obtain ⟨a, ha, e, he, rfl⟩ := Submodule.mem_sup.1 (hle hxI)
  have hsum : a + e = GradedAlgebra.proj 𝒜 d a + GradedAlgebra.proj 𝒜 d e := by
    rw [← map_add, GradedAlgebra.proj_apply, DirectSum.decompose_of_mem_same 𝒜 hxd]
  have had : GradedAlgebra.proj 𝒜 d a ∈ I'.restrictScalars R ⊓ 𝒜 d :=
    ⟨by simpa using hI' d ha, by simp⟩
  have hed : GradedAlgebra.proj 𝒜 d e ∈ m • 𝒜 d := by
    have he' : e ∈ m • (⊤ : Submodule R S) := by rwa [Ideal.smul_top_eq_map]
    have := Submodule.mem_map_of_mem (f := GradedAlgebra.proj 𝒜 d) he'
    rw [Submodule.map_smul''] at this
    refine Submodule.smul_mono le_rfl ?_ this
    rintro _ ⟨y, -, rfl⟩
    simp
  have hedI : GradedAlgebra.proj 𝒜 d e ∈ I.restrictScalars R ⊓ 𝒜 d :=
    ⟨(Submodule.add_mem_iff_right I (hI'I had.1)).1 (hsum ▸ hxI), by simp⟩
  rw [hsum]
  exact Submodule.add_mem_sup had (hpure ⟨hedI, hed⟩)

/-- A graded form of Nakayama's lemma. Let `S` be a graded algebra over a commutative ring `R`,
`m` an ideal of `R` contained in the Jacobson radical, and `I` a homogeneous ideal of `S`.
Suppose that every graded piece `I ∩ 𝒜 d` is a finitely generated `R`-module and is pure in
`𝒜 d` with respect to `m`, meaning that `I ∩ m • 𝒜 d ≤ m • (I ∩ 𝒜 d)`. If the image of `I` in
`S ⧸ m S` is finitely generated, then so is `I`. -/
theorem IsHomogeneous.fg_of_fg_map_quotient {ι R S : Type*} [DecidableEq ι] [AddMonoid ι]
    [CommRing R] [CommRing S] [Algebra R S] (𝒜 : ι → Submodule R S) [GradedAlgebra 𝒜]
    {m : Ideal R} (hm : m ≤ Ring.jacobson R) {I : Ideal S} (hI : I.IsHomogeneous 𝒜)
    (hfg : ∀ d, (I.restrictScalars R ⊓ 𝒜 d).FG)
    (hpure : ∀ d, I.restrictScalars R ⊓ 𝒜 d ⊓ m • 𝒜 d ≤ m • (I.restrictScalars R ⊓ 𝒜 d))
    (hbar : (I.map (Ideal.Quotient.mk (m.map (algebraMap R S)))).FG) : I.FG := by
  classical
  set mS : Ideal S := m.map (algebraMap R S)
  -- `I` is spanned by the set `T` of its homogeneous elements.
  let T : Set S := {x | SetLike.IsHomogeneousElem 𝒜 x ∧ x ∈ I}
  have hT : Ideal.span T = I := by
    refine le_antisymm (Ideal.span_le.2 fun x hx ↦ hx.2) fun x hx ↦ ?_
    rw [← DirectSum.sum_support_decompose 𝒜 x]
    exact Ideal.sum_mem _ fun d _ ↦ Ideal.subset_span ⟨⟨d, SetLike.coe_mem _⟩, hI d hx⟩
  -- Finitely many of them, forming `G`, span `I` modulo `m S`.
  rw [← hT, Ideal.map_span] at hbar
  obtain ⟨s, hsT, hs⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).1 hbar
  obtain ⟨G, hGT, rfl⟩ := Finset.subset_set_image_iff.1 hsT
  have hs' : I.map (Ideal.Quotient.mk mS) =
      (Ideal.span (G : Set S)).map (Ideal.Quotient.mk mS) := by
    rw [← hT, Ideal.map_span, Ideal.map_span, ← Finset.coe_image]
    exact hs
  have hle : I ≤ Ideal.span (G : Set S) ⊔ mS :=
    calc I ≤ (I.map (Ideal.Quotient.mk mS)).comap (Ideal.Quotient.mk mS) := Ideal.le_comap_map
      _ = Ideal.span (G : Set S) ⊔ mS := by
        rw [hs', Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker,
          Ideal.mk_ker]
  set I' : Ideal S := Ideal.span (G : Set S)
  have hI'I : I' ≤ I := Ideal.span_le.2 fun x hx ↦ (hGT hx).2
  have hI'hom : I'.IsHomogeneous 𝒜 := Ideal.homogeneous_span 𝒜 _ fun x hx ↦ (hGT hx).1
  refine ⟨G, le_antisymm hI'I ?_⟩
  intro x hx
  rw [← DirectSum.sum_support_decompose 𝒜 x]
  -- Nakayama's lemma in each degree.
  exact Ideal.sum_mem _ fun d _ ↦ (Submodule.le_of_le_smul_of_le_jacobson (hfg d) hm
    (restrictScalars_inf_le_sup_smul_of_le_sup_map 𝒜 hI'I hI'hom hle (hpure d))
    ⟨hI d hx, SetLike.coe_mem _⟩).1

end Ideal
