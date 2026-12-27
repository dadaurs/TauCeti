/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CompactObject
public import TauCeti.AlgebraicTopology.Quasicategory.SmallSpaces.Colimit
public import TauCeti.AlgebraicTopology.Quasicategory.SmallSpaces.Yoneda

import TauCeti.AlgebraicTopology.Quasicategory.LeftFibration.CoconeInvariance
import TauCeti.AlgebraicTopology.Quasicategory.Limit.Objectwise
import TauCeti.AlgebraicTopology.Quasicategory.SmallSpaces.Equivalence

/-!
# Representable presheaves are completely compact

A cocone `K ⋆ Δ[0] ⟶ smallSpaces` under a small diagram classifies a left fibration, and it is a
colimit cocone if and only if the inclusion of the part of the total space over `K` is a weak
homotopy equivalence (`SSet.smallSpaces.isColimit_iff_isWeakHomotopyEquivalence`). One direction is
`SSet.smallSpaces.isColimit_of_isWeakHomotopyEquivalence`. For the other, one colimit cocone with
this property exists, and the property does not depend on the choice of the colimit cocone.

Let `A` be a small quasicategory. Evaluation of presheaves at a vertex `a` preserves small colimits
and is corepresented by the presheaf represented by `a`. Hence mapping out of a representable
presheaf preserves all small colimits (`SSet.yonedaEmbedding.isWeakHomotopyEquivalence_comma_map`),
and in particular representable presheaves are `κ`-compact for every `κ`.

## Main results

* `SSet.smallSpaces.isColimit_iff_isWeakHomotopyEquivalence`: the characterization of colimits of
  spaces.
* `SSet.yonedaEmbedding.isWeakHomotopyEquivalence_comma_map`: mapping out of a representable
  presheaf preserves small colimits.
* `SSet.yonedaEmbedding.isCardinalCompact`: representable presheaves are `κ`-compact.

## References

* J. Lurie, *Higher Topos Theory*, Corollary 3.3.4.6 and Proposition 5.1.6.8.
-/

public section

universe w

open CategoryTheory Opposite Simplicial Limits

namespace SSet

namespace smallSpaces

variable {K L : SSet.{w + 1}}

/-- For `G : C ⟶ smallSpaces` and `f : K ⟶ L` over `C`, the comparison of the base changes of the
left fibration classified by `G` is the one for the left fibration over `L` classified by the
composite `L ⟶ C ⟶ smallSpaces`. -/
lemma isWeakHomotopyEquivalence_pullback_map_iff {C : SSet.{w + 1}} (G : C ⟶ smallSpaces.{w})
    (f : K ⟶ L) (q : L ⟶ C) {p : K ⟶ C} (hp : f ≫ q = p) {φ : L ⟶ smallSpaces.{w}}
    (hφ : q ≫ G = φ) :
    IsWeakHomotopyEquivalence (pullback.map p (fibration G).proj q (fibration G).proj f (𝟙 _) (𝟙 C)
      (by simp [hp]) (by simp)) ↔ IsWeakHomotopyEquivalence ((fibration φ).pullbackMap f) := by
  have hq := (IsPullback.of_hasPullback q (fibration G).proj).flip
  have hq' := isPullback_totalMap q G hφ
  let e := hq.isoIsPullback _ _ hq'
  have he : e.hom ≫ (fibration φ).proj = pullback.fst _ _ := hq.isoIsPullback_hom_snd _ _ hq'
  have he' : e.hom ≫ totalMap q G hφ = pullback.snd _ _ := hq.isoIsPullback_hom_fst _ _ hq'
  let m := pullback.map p (fibration G).proj q (fibration G).proj f (𝟙 _) (𝟙 C) (by simp [hp])
    (by simp)
  have sq : IsPullback (m ≫ e.hom) (pullback.fst p (fibration G).proj) (fibration φ).proj f := by
    refine .of_right ?_ (by rw [Category.assoc, he]; simp [m]) hq'
    rw [Category.assoc, he', hp]
    simpa [m] using (IsPullback.of_hasPullback p (fibration G).proj).flip
  rw [(fibration φ).isWeakHomotopyEquivalence_pullbackMap_iff_of_isPullback f sq]
  exact ⟨fun _ ↦ inferInstance, fun _ ↦ .of_postcomp _ e.hom⟩

/-- **Colimits of spaces.** A cocone under a small diagram in the quasicategory of spaces is a
colimit cocone if and only if the inclusion of the part over `K` in the total space of the left
fibration which it classifies is a weak homotopy equivalence. -/
theorem isColimit_iff_isWeakHomotopyEquivalence [Small.{w} (Σ n : ℕ, K _⦋n⦌)]
    {p : K ⟶ smallSpaces.{w}} (c : (coslice p) _⦋0⦌) :
    coslice.IsColimit p c ↔ IsWeakHomotopyEquivalence
      ((fibration (coslice.objEquiv c).val).pullbackMap (join.inl K Δ[0])) := by
  refine ⟨fun hc ↦ ?_, isColimit_of_isWeakHomotopyEquivalence c⟩
  obtain ⟨c', hc', h⟩ := exists_isColimit p
  rw [← isWeakHomotopyEquivalence_pullback_map_iff (𝟙 _) _ _ (coslice.objEquiv _).property
    (Category.comp_id _)] at h ⊢
  exact hc'.isWeakHomotopyEquivalence_pullback_map _ hc h

end smallSpaces

namespace yonedaEmbedding

open smallSpaces

variable {A : SSet.{w + 1}} [Quasicategory A] [Small.{w} (Σ n : ℕ, A _⦋n⦌)]

/-- **Representable presheaves are completely compact**: mapping out of the presheaf represented by
a vertex of `A` preserves the colimits of all small diagrams. -/
theorem isWeakHomotopyEquivalence_comma_map (a : A _⦋0⦌) {K : SSet.{w + 1}}
    [Small.{w} (Σ n : ℕ, K _⦋n⦌)] {p : K ⟶ presheaves A} {c : (coslice p) _⦋0⦌}
    (hc : coslice.IsColimit p c) :
    IsWeakHomotopyEquivalence (comma.map (b := (yonedaEmbedding A).app _ a) (join.inl K Δ[0])
      (coslice.objEquiv c).property) := by
  obtain ⟨v, hv, hv'⟩ := exists_isInitialVertex a
  rw [← hv, comma.isWeakHomotopyEquivalence_map_iff_of_leftFibration _ hv',
    isWeakHomotopyEquivalence_pullback_map_iff _ _ _ (coslice.objEquiv c).property rfl]
  have := (isColimit_iff_isWeakHomotopyEquivalence _).1 ((coslice.isColimit_iff_forall_evalAt
    (fun _ ↦ (exists_isColimit _).imp fun _ h ↦ h.1) c).1 hc (opObjEquiv.symm a))
  rwa [coslice.objEquiv_map_app_coe, join.map_id, Category.id_comp] at this

/-- Representable presheaves are `κ`-compact for every `κ`. -/
instance isCardinalCompact (a : A _⦋0⦌) (κ : Cardinal.{w}) :
    IsCardinalCompact ((yonedaEmbedding A).app _ a : (presheaves A) _⦋0⦌) κ where
  hasCardinalFilteredColimits := ⟨fun _ _ _ _ ↦ coslice.exists_isColimit_of_forall_evalAt
    fun _ ↦ (exists_isColimit _).imp fun _ h ↦ h.1⟩
  isWeakHomotopyEquivalence_map _ _ _ _ _ hc := isWeakHomotopyEquivalence_comma_map a hc

end yonedaEmbedding

end SSet
