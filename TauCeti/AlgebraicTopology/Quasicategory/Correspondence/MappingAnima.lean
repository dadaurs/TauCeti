/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.Ordinal
public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.SpanReassembly
import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.WeaklyContractible

/-!
# The mapping anima of correspondences

The space of admissible spans from x to y is weakly equivalent to the
two-sided mapping space of correspondences. We first identify strict maps
from an arbitrary test object into that mapping space with maps from its
right twisted arrows to the span anima. The projection from the right
twisted arrow object is a weak equivalence by contractibility of the
interval posets. All comparisons here are intrinsic to simplicial sets.
-/

@[expose] public section

universe u

open CategoryTheory Limits Simplicial MonoidalCategory CartesianMonoidalCategory

namespace SSet.corr

/-- The first copy of the ordinal inside its double. -/
def firstHalf : 𝟭 _ ⟶ double where
  app n := SimplexCategory.Hom.mk ⟨Double.lo n, Double.lo_mono n⟩
  naturality _ _ f := by
    ext i : 3
    exact (Double.map_lo f i).symm

/-- Subintervals admit a least element, the entire ordinal. -/
theorem twistedArrow_stdSimplex_isWeaklyContractible (n : ℕ) :
    IsWeaklyContractible (twistedArrow.{u}.obj Δ[n]) := by
  let z : Index.{u} ⦋n⦌ := interval 0 (Fin.last n) (Fin.zero_le _)
  have hz : IsInitial z := IsInitial.ofUniqueHom
    (fun _ ↦ homOfLE ⟨Fin.zero_le _, Fin.le_last _⟩) (fun _ _ ↦ Subsingleton.elim _ _)
  have h : IsWeaklyContractible (shape.obj ⦋n⦌) := hz.isWeaklyContractible_nerve
  exact (isWeaklyContractible_iff_of_isWeakHomotopyEquivalence
    (twistedArrowIso.hom.app ⦋n⦌)).2 h

/-- The projection forgetting the reversed half of a twisted simplex. -/
def twistedArrowProjection : twistedArrow.{u} ⟶ 𝟭 _ :=
  ordinalSubdivision.projection firstHalf

instance (K : SSet.{u}) : IsWeakHomotopyEquivalence (twistedArrowProjection.app K) :=
  ordinalSubdivision.isWeakHomotopyEquivalence firstHalf
    twistedArrow_stdSimplex_isWeaklyContractible K

namespace spanAnima

variable {C K L : SSet.{u}} [Quasicategory C] {E : Set (C _⦋1⦌)}
  (hE : IsGeometricSetup C E) (x y : (corr C E) _⦋0⦌)

lemma family_of_endpoints {p : Δ[1] ⊗ K ⟶ corr C E} (h : mappingSpace.HasEndpoints x y p) :
    IsFamily E (obj x) (obj y) (family p) :=
  of_admissible (by rw [raw_family]; exact isAdmissible_toTwistedArrow _)
    ((at_tip_iff _ _ _).1 h.1) ((at_tip_iff _ _ _).1 h.2)

/-- Families of correspondences with fixed endpoints are precisely invertible
families of admissible spans over the twisted parameter. -/
noncomputable def families (hE : IsGeometricSetup C E) :
    {p : Δ[1] ⊗ K ⟶ corr C E // mappingSpace.HasEndpoints x y p} ≃
      {s : shape.obj ⦋1⦌ ⊗ twistedArrow.obj K ⟶ C // IsFamily E (obj x) (obj y) s} := by
  refine Equiv.ofBijective (fun p ↦ ⟨family p.val, family_of_endpoints x y p.property⟩)
    ⟨?_, ?_⟩
  · intro p q hp
    have w : family p.val = family q.val := congrArg Subtype.val hp
    have hw := congrArg raw w
    rw [raw_family, raw_family] at hw
    exact Subtype.ext ((corr.homEquiv _ _ E).injective (Subtype.ext hw))
  · rintro ⟨s, h⟩
    let p := ofTwistedArrow (raw s) (admissible_raw hE h)
    have w : family p = s := by
      apply raw_injective
      rw [raw_family, toTwistedArrow_ofTwistedArrow]
    obtain ⟨ha, hb⟩ := (descOne_whiskerRight_iff _ _ _ _ _).1 h.fixed
    exact ⟨⟨p, (at_tip_iff p x 0).2 (by rw [w]; exact ha),
      (at_tip_iff p y 1).2 (by rw [w]; exact hb)⟩, Subtype.ext w⟩

/-- The exact natural representing equivalence before passing to weak equivalences. -/
noncomputable def homEquiv (hE : IsGeometricSetup C E) (K : SSet.{u}) :
    (K ⟶ (corr C E).mappingSpace x y) ≃ (twistedArrow.obj K ⟶ spanAnima E (obj x) (obj y)) :=
  (mappingSpace.familyEquiv x y).trans ((families x y hE).trans
    (diagramAnima.homEquiv _ _ _).symm)

include hE in
lemma homEquiv_naturality (g : L ⟶ K) (p : K ⟶ (corr C E).mappingSpace x y) :
    homEquiv x y hE L (g ≫ p) = twistedArrow.map g ≫ homEquiv x y hE K p := by
  apply (diagramAnima.homEquiv _ _ _).injective
  apply Subtype.ext
  rw [diagramAnima.homEquiv_comp]
  simp only [homEquiv, Equiv.trans_apply, Equiv.apply_symm_apply]
  change family (mappingSpace.familyEquiv x y (g ≫ p)).val =
    _ ≫ family (mappingSpace.familyEquiv x y p).val
  rw [mappingSpace.familyEquiv_comp, family_precomp]

/-- The canonical map from the anima of admissible spans to the mapping space. -/
noncomputable def comparison (hE : IsGeometricSetup C E) :
    spanAnima E (obj x) (obj y) ⟶ (corr C E).mappingSpace x y :=
  (homEquiv x y hE _).symm (twistedArrowProjection.app _)

include hE in
/-- The mapping anima of correspondences is the groupoid of admissible spans. -/
theorem isWeakHomotopyEquivalence_comparison :
    IsWeakHomotopyEquivalence (comparison x y hE) :=
  ordinalSubdivision.isWeakHomotopyEquivalence_comparison firstHalf
    twistedArrow_stdSimplex_isWeaklyContractible (homEquiv x y hE)
    (fun i f ↦ homEquiv_naturality hE x y i f)

end spanAnima

end SSet.corr
