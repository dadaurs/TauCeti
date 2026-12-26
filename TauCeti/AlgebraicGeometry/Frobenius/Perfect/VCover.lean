/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.Ring.PerfAlg
public import TauCeti.AlgebraicGeometry.Morphisms.VSurjective

import TauCeti.AlgebraicGeometry.Morphisms.Immersion
import TauCeti.AlgebraicGeometry.Morphisms.VSurjective.Pi
import TauCeti.RingTheory.RingHom.VCover.PerfectRefinement

/-!
# Points of v-surjective families over perfect rings

Let `g i : X i ⟶ Y` be a finite v-surjective family of quasi-compact morphisms of schemes, for
instance a proper surjection, and let `x : Spec A ⟶ Y` be a point over a perfect ring `A` in which
`p = 0`. In general `x` does not lift to a point of some `X i` over `A`. This file shows that it
lifts locally for the v-topology: there is a finite family of maps `A ⟶ B k` of perfect rings, which
is jointly a v-cover, such that over each `B k` the point `x` lifts to some `X i`
(`AlgebraicGeometry.IsVSurjective.exists_isVCover_comp_eq`). So the map from the disjoint union of
the functors of points of the `X i` on perfect rings to that of `Y` is surjective for the
v-topology.

## Main results

* `AlgebraicGeometry.ext_of_forall_mem_range`: morphisms from a reduced scheme are determined on a
  jointly surjective family.
* `AlgebraicGeometry.IsVSurjective.exists_isVCover_comp_eq`: lifting of points over perfect rings
  along a v-surjective family, locally for the v-topology.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Section 2.
-/

public section

universe u

open CategoryTheory Limits TauCeti

namespace AlgebraicGeometry

/-- Two morphisms from a reduced scheme which agree on the members of a jointly surjective family,
for instance a v-surjective one, are equal. The target need not be separated. -/
theorem ext_of_forall_mem_range {ι : Type*} {Y Z : Scheme.{u}} [IsReduced Y] {X : ι → Scheme.{u}}
    {g : ∀ i, X i ⟶ Y} (hg : ∀ y, ∃ i, y ∈ Set.range (g i)) {a b : Y ⟶ Z}
    (h : ∀ i, g i ≫ a = g i ≫ b) : a = b := by
  refine ext_of_forall_fromSpecResidueField_eq fun y ↦ ?_
  obtain ⟨i, x, rfl⟩ := hg y
  -- The point `x` of `X i` lies over `y`, and `Spec κ(x) ⟶ Spec κ(y)` is an epimorphism.
  let q : Spec ((X i).residueField x) ⟶ Spec (Y.residueField (g i x)) :=
    Spec.map ((g i).residueFieldMap x)
  have : Epi q := Flat.epi_of_flat_of_surjective q
  rw [← cancel_epi q]
  simp [q, h]

namespace IsVSurjective

variable {ι : Type*} [Finite ι] {Y : Scheme.{u}} {X : ι → Scheme.{u}} {g : ∀ i, X i ⟶ Y}
  [∀ i, QuasiCompact (g i)]

/-- **Lifting of points along a v-surjective family, over rings.** A morphism `Spec A ⟶ Y` lifts to
the members of a finite v-surjective family of quasi-compact morphisms after a finite family of
ring maps `A ⟶ B k` which is jointly a v-cover. -/
private theorem exists_commRingCat_isVCover_comp_eq (hg : IsVSurjective g) {A : CommRingCat.{u}}
    (x : Spec A ⟶ Y) :
    ∃ (κ : Type) (_ : Finite κ) (B : κ → CommRingCat.{u}) (f : ∀ k, A ⟶ B k),
      (RingHom.pi fun k ↦ (f k).hom).IsVCover ∧
        ∀ k, ∃ (i : ι) (y : Spec (B k) ⟶ X i), y ≫ g i = Spec.map (f k) ≫ x := by
  -- Cover the quasi-compact base changes of the `X i` to `Spec A` by finitely many affine opens.
  have (i : ι) : CompactSpace ↥(pullback (g i) x) :=
    QuasiCompact.compactSpace_of_compactSpace (pullback.snd (g i) x)
  let 𝒰 (i : ι) := (pullback (g i) x).affineCover.finiteSubcover
  let q (j : Σ i, (𝒰 i).I₀) := (𝒰 j.1).f j.2 ≫ pullback.snd (g j.1) x
  have hq : IsVSurjective q := (hg.pullback_snd x).comp fun i ↦
    .of_flat fun z ↦ (𝒰 i).exists_eq z
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (Σ i, (𝒰 i).I₀)
  refine ⟨Fin n, inferInstance, fun k ↦ Γ((𝒰 (e.symm k).1).X (e.symm k).2, ⊤), fun k ↦
    Spec.preimage (((𝒰 (e.symm k).1).X (e.symm k).2).isoSpec.inv ≫ q (e.symm k)), ?_, fun k ↦ ?_⟩
  · refine (isVSurjective_specMap_iff_isVCover_pi _).mp
      (((isVSurjective_reindex_iff e.symm.surjective).2 hq).of_refinement fun k ↦
        ⟨k, (Scheme.isoSpec _).hom, ?_⟩)
    rw [Spec.map_preimage, Iso.hom_inv_id_assoc]
  · refine ⟨(e.symm k).1, ((𝒰 (e.symm k).1).X (e.symm k).2).isoSpec.inv ≫
      (𝒰 (e.symm k).1).f (e.symm k).2 ≫ pullback.fst _ _, ?_⟩
    simp only [Spec.map_preimage, Category.assoc, pullback.condition, q]

/-- **Lifting of points over perfect rings along a v-surjective family.** Let `g i : X i ⟶ Y` be a
finite v-surjective family of quasi-compact morphisms and `x : Spec A ⟶ Y` a point over a perfect
ring in which `p = 0`. There is a finite family of maps `f k : A ⟶ B k` of perfect rings, which is
jointly a v-cover, such that over each `B k` the point `x` lifts to some `X i`. -/
theorem exists_isVCover_comp_eq {p : ℕ} [Fact p.Prime] (hg : IsVSurjective g) {A : PerfAlg.{u} p}
    (x : Spec A.obj ⟶ Y) :
    ∃ (κ : Type) (_ : Finite κ) (B : κ → PerfAlg.{u} p) (f : ∀ k, A ⟶ B k),
      (RingHom.pi fun k ↦ (f k).hom.hom).IsVCover ∧
        ∀ k, ∃ (i : ι) (y : Spec (B k).obj ⟶ X i), y ≫ g i = Spec.map (f k).hom ≫ x := by
  obtain ⟨κ, _, B, f, hf, hB⟩ := hg.exists_commRingCat_isVCover_comp_eq x
  have hB₀ (k : κ) : (p : B k) = 0 := by
    rw [← map_natCast (f k).hom, A.natCast_eq_zero, map_zero]
  obtain ⟨C, _, _, j, -, hC⟩ := hf.exists_perfectRing_isPRadical p hB₀
  refine ⟨κ, ‹_›, fun k ↦ ⟨.of (C k), isPerfectFpAlgebra_iff.mpr ⟨‹∀ k, PerfectRing (C k) p› k, by
    rw [← map_natCast (j k), hB₀, map_zero]⟩⟩,
    fun k ↦ ObjectProperty.homMk (f k ≫ CommRingCat.ofHom (j k)), hC, fun k ↦ ?_⟩
  obtain ⟨i, y, hy⟩ := hB k
  refine ⟨i, Spec.map (CommRingCat.ofHom (j k)) ≫ y, ?_⟩
  rw [Category.assoc, hy, ObjectProperty.homMk_hom, Spec.map_comp, Category.assoc]

end IsVSurjective

end AlgebraicGeometry
