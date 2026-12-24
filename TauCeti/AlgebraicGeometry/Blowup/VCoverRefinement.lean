/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import TauCeti.AlgebraicGeometry.Blowup.IdealSheaf
public import TauCeti.RingTheory.RingHom.VCover
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import TauCeti.AlgebraicGeometry.Blowup.FractionAlgebra
import TauCeti.RingTheory.RingHom.VCover.FaithfullyFlatModel

/-!
# Refinement of a finite type v-cover after one blowup

Let `A` be a domain and `A → B` a v-cover of finite type. This file shows that
`Spec B ⟶ Spec A` is refined by an fppf cover after one blowup: there are a nonzero finitely
generated ideal `I` of `A` and a finite jointly surjective family of flat morphisms
`W k ⟶ Bl_I (Spec A)` locally of finite presentation, from affine schemes, with morphisms
`W k ⟶ Spec B` over `Spec A`
(`AlgebraicGeometry.exists_blowup_flat_refinement_of_isVCover`). The family covers the whole
blowup, exceptional divisor included. Together with effective descent along fppf covers and along
the pair `Bl_I (Spec A)`, `Spec (A ⧸ I)`, this reduces descent along a finite type v-cover of a
Noetherian ring to descent over the proper closed subscheme `Spec (A ⧸ I)`, which is the
inductive step of a Noetherian dévissage.

No Noetherian hypothesis is needed here: finite presentation of the local models comes from the
theorem that a torsion-free algebra of finite type over a valuation ring is finitely presented,
and the blowup of a finitely generated ideal is quasi-compact.

## Proof

Let `K` be the fraction field of `A`. There are finitely many local fppf models of the v-cover: a
finitely generated `A`-subalgebra `D j` of `K` and a faithfully flat `D j`-algebra `C j` of finite
presentation with a homomorphism `B → C j` over `A`, such that every valuation subring of `K`
containing `A` contains some `D j`
(`RingHom.IsVCover.exists_fin_subalgebra_fg_faithfullyFlat_finitePresentation`). One blowup
`Y = Bl_I (Spec A)` then has an open cover by subschemes `U j` with morphisms
`U j ⟶ Spec (D j)` over `Spec A`
(`AlgebraicGeometry.exists_ideal_iSup_opens_blowup_eq_top_and_hom_Spec_away`). The base changes
of `Spec (C j) ⟶ Spec (D j)` to the affine open subschemes of the `U j` are affine and fppf over
their images (`AlgebraicGeometry.Scheme.exists_isAffine_flat_comp_eq_of_isAffineHom`). These
images are open, and finitely many of them cover `Y` because `Y` is proper over `Spec A`.

## Main results

* `AlgebraicGeometry.Scheme.exists_isAffine_flat_comp_eq_of_isAffineHom`: the base
  change of an affine fppf cover is refined, near every point, by an fppf morphism from an affine
  scheme.
* `AlgebraicGeometry.exists_blowup_flat_refinement_of_isVCover`: the refinement of a
  finite type v-cover of a domain by an fppf cover of a blowup.

## References

* B. Bhatt, P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math. 209
  (2017), Section 2.
* D. Rydh, *Submersions and effective descent of étale morphisms*, Bull. Soc. Math. France 138
  (2010), Section 3 (Proposition 3.6 and Theorem 3.10).
-/

public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- **Local affine refinement of the base change of an affine fppf cover.** Let `c : T ⟶ S` be an
affine, flat, surjective morphism locally of finite presentation, and `g : X ⟶ S` a morphism.
Every point of `X` is in the image of a flat morphism `w : W ⟶ X` locally of finite presentation
from an affine scheme `W`, such that `w ≫ g` factors through `c`. The image of `w` is open, and
one may take for `W` the base change of `c` to an affine open neighbourhood of the point. -/
theorem Scheme.exists_isAffine_flat_comp_eq_of_isAffineHom {X S T : Scheme.{u}}
    (g : X ⟶ S) (c : T ⟶ S) [IsAffineHom c] [Flat c] [LocallyOfFinitePresentation c]
    [Surjective c] (x : X) :
    ∃ (W : Scheme.{u}) (w : W ⟶ X) (q : W ⟶ T), IsAffine W ∧ Flat w ∧
      LocallyOfFinitePresentation w ∧ w ≫ g = q ≫ c ∧ x ∈ Set.range w := by
  obtain ⟨V, hV, hxV, -⟩ := exists_isAffineOpen_mem_and_subset (x := x) (U := ⊤) trivial
  have : IsAffine V.toScheme := hV
  obtain ⟨z, hz⟩ := (pullback.fst (V.ι ≫ g) c).surjective ⟨x, hxV⟩
  refine ⟨pullback (V.ι ≫ g) c, pullback.fst _ _ ≫ V.ι, pullback.snd _ _,
    isAffine_of_isAffineHom (pullback.fst (V.ι ≫ g) c), inferInstance, inferInstance, ?_,
    z, by rw [Scheme.Hom.comp_apply, hz]; rfl⟩
  rw [Category.assoc, pullback.condition]

/-- Let `C` be a faithfully flat algebra of finite presentation over an `A`-algebra `D`, which
receives the `A`-algebra `B`, and let `U` be an open subset of a scheme `Y` over `Spec A`, with a
morphism `U ⟶ Spec D` over `Spec A`. Every point of `U` is in the image of a flat morphism
`w : W ⟶ Y` locally of finite presentation from an affine scheme `W`, such that `W` maps to
`Spec B` over `Spec A`. -/
private lemma exists_isAffine_flat_comp_SpecMap_eq {A B C D : Type u} [CommRing A] [CommRing B]
    [CommRing C] [CommRing D] [Algebra A B] [Algebra A D] [Algebra D C]
    [Module.FaithfullyFlat D C] [Algebra.FinitePresentation D C] (f : B →+* C)
    (hf : f.comp (algebraMap A B) = (algebraMap D C).comp (algebraMap A D)) {Y : Scheme.{u}}
    (π : Y ⟶ Spec (.of A)) {U : Y.Opens} (g : U.toScheme ⟶ Spec (.of D))
    (hg : g ≫ Spec.map (CommRingCat.ofHom (algebraMap A D)) = U.ι ≫ π) {y : Y} (hy : y ∈ U) :
    ∃ (W : Scheme.{u}) (w : W ⟶ Y) (q : W ⟶ Spec (.of B)), IsAffine W ∧ Flat w ∧
      LocallyOfFinitePresentation w ∧
      q ≫ Spec.map (CommRingCat.ofHom (algebraMap A B)) = w ≫ π ∧ y ∈ Set.range w := by
  obtain ⟨_, _⟩ := (flat_and_surjective_SpecMap_iff (CommRingCat.ofHom (algebraMap D C))).2
    (RingHom.faithfullyFlat_algebraMap_iff.2 inferInstance)
  have : LocallyOfFinitePresentation (Spec.map (CommRingCat.ofHom (algebraMap D C))) :=
    (LocallyOfFinitePresentation.SpecMap_iff _).2
      (RingHom.finitePresentation_algebraMap.2 inferInstance)
  obtain ⟨W, w, q, hW, _, _, hc, z, hz⟩ := Scheme.exists_isAffine_flat_comp_eq_of_isAffineHom g
    (Spec.map (CommRingCat.ofHom (algebraMap D C))) ⟨y, hy⟩
  refine ⟨W, w ≫ U.ι, q ≫ Spec.map (CommRingCat.ofHom f), hW, inferInstance, inferInstance,
    ?_, z, by rw [Scheme.Hom.comp_apply, hz]; rfl⟩
  rw [Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hf, CommRingCat.ofHom_comp,
    Spec.map_comp, ← Category.assoc, ← hc, Category.assoc, hg, Category.assoc]

open Scheme IdealSheafData in
/-- **Refinement of a finite type v-cover after one blowup.** Let `A` be a domain and `A → B` a
v-cover of finite type. Then there are a nonzero finitely generated ideal `I` of `A` and a
finite jointly surjective family of flat morphisms `w k : W k ⟶ Bl_I (Spec A)` locally of finite
presentation, from affine schemes `W k`, with morphisms `W k ⟶ Spec B` over `Spec A`. So the
v-cover `Spec B ⟶ Spec A` is refined by an fppf cover after the blowup along `I`. -/
theorem exists_blowup_flat_refinement_of_isVCover {A B : Type u} [CommRing A]
    [IsDomain A] [CommRing B] [Algebra A B] [Algebra.FiniteType A B]
    (hAB : (algebraMap A B).IsVCover) :
    ∃ I : Ideal A, I ≠ ⊥ ∧ I.FG ∧
      ∃ (n : ℕ) (W : Fin n → Scheme.{u})
        (w : ∀ k, W k ⟶ (ofIdealTop (I.map (Scheme.ΓSpecIso (.of A)).inv.hom)).blowup)
        (q : ∀ k, W k ⟶ Spec (.of B)),
        (∀ k, IsAffine (W k)) ∧ (∀ k, Flat (w k)) ∧
        (∀ k, LocallyOfFinitePresentation (w k)) ∧ (∀ y, ∃ k, y ∈ Set.range (w k)) ∧
        ∀ k, q k ≫ Spec.map (CommRingCat.ofHom (algebraMap A B)) =
          w k ≫ (ofIdealTop (I.map (Scheme.ΓSpecIso (.of A)).inv.hom)).blowupToBase := by
  obtain ⟨m, D, C, _, _, hD, hff, hfp, hfB, hV⟩ :=
    hAB.exists_fin_subalgebra_fg_faithfullyFlat_finitePresentation (FractionRing A)
  obtain ⟨I, hI, hIfg, U, hU, hg⟩ :=
    exists_ideal_iSup_opens_blowup_eq_top_and_hom_Spec_away D hD (fun _ ↦ 1) fun V hAV ↦ by
      obtain ⟨j, hj⟩ := hV V hAV
      exact ⟨j, hj, by simp⟩
  choose g hg using hg
  -- the blowup is proper over `Spec A`, hence quasi-compact
  have : IsProper (ofIdealTop (I.map (Scheme.ΓSpecIso (.of A)).inv.hom)).blowupToBase :=
    isProper_blowupToBase _ fun U ↦ by
      rw [ofIdealTop_ideal]
      exact (hIfg.map _).map _
  have : CompactSpace (ofIdealTop (I.map (Scheme.ΓSpecIso (.of A)).inv.hom)).blowup :=
    QuasiCompact.compactSpace_of_compactSpace
      (ofIdealTop (I.map (Scheme.ΓSpecIso (.of A)).inv.hom)).blowupToBase
  refine ⟨I, hI, hIfg, ?_⟩
  generalize ofIdealTop (I.map (Scheme.ΓSpecIso (.of A)).inv.hom) = 𝓘 at *
  -- every point of the blowup is in the image of a base change of some `Spec (C j) ⟶ Spec (D j)`
  have key (y : 𝓘.blowup) : ∃ (W : Scheme.{u}) (w : W ⟶ 𝓘.blowup) (q : W ⟶ Spec (.of B)),
      IsAffine W ∧ Flat w ∧ LocallyOfFinitePresentation w ∧
      q ≫ Spec.map (CommRingCat.ofHom (algebraMap A B)) = w ≫ 𝓘.blowupToBase ∧
      y ∈ Set.range w := by
    obtain ⟨j, hj⟩ := Opens.mem_iSup.1 (hU ▸ Opens.mem_top y)
    obtain ⟨f, hf⟩ := hfB j
    refine exists_isAffine_flat_comp_SpecMap_eq f hf _
      (g j ≫ Spec.map (CommRingCat.ofHom (algebraMap (D j) (Localization.Away (1 : D j))))) ?_ hj
    rw [Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq,
      hg j]
  choose W w q hW hwf hwp hq hyw using key
  -- these images are open, and finitely many of them cover the blowup
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun y ↦ Set.range (w y))
    (fun y ↦ (w y).isOpenMap.isOpen_range) fun y _ ↦ Set.mem_iUnion.2 ⟨y, hyw y⟩
  refine ⟨t.card, fun k ↦ W (t.equivFin.symm k), fun k ↦ w _, fun k ↦ q _, fun k ↦ hW _,
    fun k ↦ hwf _, fun k ↦ hwp _, fun y ↦ ?_, fun k ↦ hq _⟩
  obtain ⟨x, hx, hyx⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ y))
  obtain ⟨k, hk⟩ : ∃ k, t.equivFin.symm k = ⟨x, hx⟩ := ⟨t.equivFin ⟨x, hx⟩, by simp⟩
  refine ⟨k, ?_⟩
  beta_reduce
  rw [hk]
  exact hyx

end AlgebraicGeometry
