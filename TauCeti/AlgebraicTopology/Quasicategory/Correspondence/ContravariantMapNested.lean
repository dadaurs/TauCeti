/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.HorizontalEdges
public import TauCeti.AlgebraicTopology.SimplicialSet.Subcomplex

/-!
# Restricting the admissible legs of correspondences

For geometric setups F ⊆ E on C, the inclusion of correspondence
quasicategories identifies Corr(C,F) with the wide simplicial subset of
Corr(C,E) on edges whose right leg lies in F. The test on the right legs
of the one-dimensional faces suffices because each remaining horizontal
edge is a pullback of one of these legs.
-/

@[expose] public section

universe u

open CategoryTheory Simplicial Opposite

namespace SSet.corr

variable {C D : SSet.{u}} {E F : Set (C _⦋1⦌)} {G : Set (D _⦋1⦌)}

instance mono_map {f : C ⟶ D} [Mono f] (hf : IsGeometricSetupHom E G f) : Mono (map hf) where
  right_cancellation {X} a b e := by
    refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
    apply Subtype.ext
    apply (cancel_mono f).mp
    exact congrArg Subtype.val (ConcreteCategory.congr_hom (NatTrans.congr_app e n) x)

/-- Membership in the smaller setup is tested on the right legs of
all the one-dimensional faces of the larger correspondence. -/
lemma isSimplex_iff_sndLeg (hF : IsGeometricSetup C F) {n : SimplexCategoryᵒᵖ}
    (s : (corr C E).obj n) :
    IsSimplex F s.val ↔
      ∀ a : ⦋1⦌ ⟶ n.unop, sndLeg ((corr C E).map a.op s) ∈ F := by
  constructor
  · intro h a
    exact sndLeg_mem ((corr C F).map a.op ⟨_, h⟩)
  · intro h
    refine ⟨?_, s.property.cartesian⟩
    intro a j ha
    let b : ⦋1⦌ ⟶ n.unop := SimplexCategory.mkOfLe _ _ ha
    have hab : a.toOrderHom 1 ≤ b.toOrderHom 0 := le_rfl
    have h₁ : (square.edgeFst (rect a b hab ≫ s.val) 1).edge ∈ F := by
      rw [edgeFst_rect]
      exact h a
    have h₀ := hF.mem_of_isPullbackSquare (s.property.cartesian a b hab) h₁
    rw [edgeFst_rect] at h₀
    exact h₀

/-- The wide subcategory of correspondences with right leg in F. -/
def rightLegSubcategory (C : SSet.{u}) (E F : Set (C _⦋1⦌)) : (corr C E).Subcomplex :=
  wideSubcategory (corr C E) (sndLeg ⁻¹' F)

lemma mem_rightLegSubcategory_iff (hF : IsGeometricSetup C F) {n : SimplexCategoryᵒᵖ}
    (s : (corr C E).obj n) :
    s ∈ (rightLegSubcategory C E F).obj n ↔ IsSimplex F s.val :=
  (isSimplex_iff_sndLeg hF s).symm

lemma range_map_of_subset (hF : IsGeometricSetup C F) (h : F ⊆ E) :
    Subcomplex.range (map (.of_subset h)) = rightLegSubcategory C E F := by
  ext n s
  rw [mem_rightLegSubcategory_iff hF]
  constructor
  · rintro ⟨t, rfl⟩
    exact t.property
  · intro hs
    exact ⟨⟨_, hs⟩, rfl⟩

/-- The smaller correspondence simplicial set is isomorphic to the wide
subcategory cut out by the right-leg condition. -/
noncomputable def rightLegIso (hF : IsGeometricSetup C F) (h : F ⊆ E) :
    corr C F ≅ (rightLegSubcategory C E F : SSet) :=
  Subcomplex.isoOfRangeEq (map (.of_subset h))
    (rightLegSubcategory C E F).ι (by
      exact (range_map_of_subset hF h).trans (Subfunctor.range_ι _).symm)

@[reassoc (attr := simp)]
lemma rightLegIso_hom_comp (hF : IsGeometricSetup C F) (h : F ⊆ E) :
    (rightLegIso hF h).hom ≫ (rightLegSubcategory C E F).ι = map (.of_subset h) :=
  by rw [rightLegIso, Subcomplex.isoOfRangeEq_hom_comp]

/-- The lifting test for maps with an arbitrary simplicial domain. -/
lemma exists_map_of_subset_iff (hF : IsGeometricSetup C F) (h : F ⊆ E)
    (p : D ⟶ corr C E) :
    (∃ q : D ⟶ corr C F, q ≫ map (.of_subset h) = p) ↔
      ∀ d : D _⦋1⦌, sndLeg (p.app _ d) ∈ F := by
  rw [Subcomplex.exists_comp_eq_iff_range_le, range_map_of_subset hF h, rightLegSubcategory,
    range_le_wideSubcategory_iff]
  rfl

end SSet.corr
