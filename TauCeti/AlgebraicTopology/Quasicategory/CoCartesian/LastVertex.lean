/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Localization.MarkedEquivalence
public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.Homotopy.Basic
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Families
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Local
import TauCeti.AlgebraicTopology.Quasicategory.Localization.Uniqueness
import TauCeti.AlgebraicTopology.Quasicategory.PointwiseEquivalence
import TauCeti.AlgebraicTopology.SimplicialSet.Homotopy.Component

/-!
# Localizing a coCartesian fibration over a base with a terminal vertex

Let `p : X ⟶ S` be a coCartesian fibration, let `i : K ⟶ S` be a map, and let `A` be the part of `X`
over `K`. If `K` contracts to a vertex `t`, by a homotopy from the identity to the constant map at
`t` which fixes `t`, then the inclusion of the fibre of `p` over `t` in `A` is a marked equivalence:
the localization of `A` at the coCartesian edges is the fibre over `t`
(`SSet.CoCartesianFibration.isMarkedEquivalence_fiber`). The inverse sends a vertex of `A` to the
target of a coCartesian edge over the path of the contraction.

## Main definitions

* `SSet.coCartesianEdges p A`: the `p`-coCartesian edges in a subcomplex `A` of `X`.

## References

* J. Lurie, *Higher Topos Theory*, Proposition 3.3.4.2 and Corollary 3.3.4.3.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial

namespace SSet

variable {X S : SSet.{u}}

/-- The `p`-coCartesian edges of `X` contained in a subcomplex `A`. -/
@[expose]
def coCartesianEdges (p : X ⟶ S) (A : X.Subcomplex) : Set ((A : SSet) _⦋1⦌) :=
  {e | (Edge.mk' e.val).IsCoCartesian p}

lemma mem_coCartesianEdges_iff (p : X ⟶ S) (A : X.Subcomplex) (e : (A : SSet) _⦋1⦌) :
    e ∈ coCartesianEdges p A ↔ (Edge.mk' e.val).IsCoCartesian p :=
  Iff.rfl

namespace CoCartesianFibration

variable {p : X ⟶ S}

/-- Moving an edge along a homotopy with coCartesian components: if the edge is coCartesian, then so
is its image under the end of the homotopy. -/
private lemma isCoCartesian_of_homotopy [CoCartesianFibration p] {A : SSet.{u}} {f g : A ⟶ X}
    (H : Homotopy f g) (hH : ∀ x, (H.component x).IsCoCartesian p) {x y : A _⦋0⦌} (e : Edge x y)
    (he : (e.map f).IsCoCartesian p) : (e.map g).IsCoCartesian p := by
  simp only [Homotopy.component_def] at hH
  exact isCoCartesian_right_of_compStruct (hH x) (isCoCartesian_of_compStruct he (hH y)
    (Edge.CompStruct.ofSimplicialObjectHomotopy H.toSimplicialObjectHomotopy e))
    (Edge.CompStruct.ofSimplicialObjectHomotopy' H.toSimplicialObjectHomotopy e)

/-- **The localization of a coCartesian fibration over a contractible base.** Let `p : X ⟶ S` be a
coCartesian fibration and `A` the part of `X` over `K`. If `c` contracts `K` to the vertex `t`, then
the inclusion of the fibre over `t` in `A` is a marked equivalence for the coCartesian edges. -/
theorem isMarkedEquivalence_fiber [CoCartesianFibration p] {K : SSet.{u}} (i : K ⟶ S) [Mono i]
    {A : X.Subcomplex} {a : (A : SSet) ⟶ K} (sq : IsPullback A.ι a p i) (t : K _⦋0⦌)
    (c : K ⊗ Δ[1] ⟶ K) (hc₀ : ι₀ ≫ c = 𝟙 K) (hc₁ : ι₁ ≫ c = const t)
    (hct : lift (const t) (𝟙 Δ[1]) ≫ c = const t) (hA : fiber p (i.app _ t) ≤ A) :
    IsMarkedEquivalence (Subcomplex.homOfLE hA) (coCartesianEdges p _) (coCartesianEdges p A) := by
  let F := fiber p (i.app _ t)
  let j : (F : SSet) ⟶ A := Subcomplex.homOfLE hA
  have hj : j ≫ A.ι = F.ι := rfl
  have hja : j ≫ a = const t := by
    rw [← cancel_mono i, Category.assoc, ← sq.w, reassoc_of% hj, fiber.ι_comp, const_comp]
  have hct' : j ▷ Δ[1] ≫ a ▷ Δ[1] ≫ c = const t := by
    have h : (j ≫ a) ▷ Δ[1] = snd _ _ ≫ lift (const t) (𝟙 Δ[1]) := by
      rw [hja]
      exact CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
    rw [← comp_whiskerRight_assoc, h, Category.assoc, hct, comp_const]
  -- Push `A` forward along the contraction, keeping the fibre fixed.
  obtain ⟨H, hH₁, hH₂, hH₃, hH₄⟩ := exists_lift_homotopy_extension p j A.ι (a ▷ Δ[1] ≫ c ≫ i)
    (by rw [reassoc_of% ι₀_comp a, reassoc_of% hc₀, sq.w]) (fst _ _ ≫ F.ι)
    (by rw [ι₀_fst_assoc, hj]) (by
      rw [Category.assoc, fiber.ι_comp, comp_const, reassoc_of% hct', const_comp])
    (fun x ↦ (Edge.isCoCartesian_id x.val).of_edge_eq (by
      rw [Edge.id_edge, Edge.mk'_edge, lift_fst_assoc, const_comp, σ_zero_eq_yonedaEquiv_const]
      rfl))
  let r : (A : SSet) ⟶ F := fiber.lift (ι₁ ≫ H) p _ (by
    rw [Category.assoc, hH₃, reassoc_of% ι₁_comp a, reassoc_of% hc₁, const_comp, comp_const])
  have hr : r ≫ F.ι = ι₁ ≫ H := fiber.lift_ι _ _ _ _
  have hjr : j ≫ r = 𝟙 _ := by
    rw [← cancel_mono F.ι, Category.assoc, hr, ← reassoc_of% ι₁_comp j, hH₁, ι₁_fst_assoc,
      Category.id_comp]
  let H' : (A : SSet) ⊗ Δ[1] ⟶ A := sq.lift H (a ▷ Δ[1] ≫ c) (by rw [hH₃]; simp)
  have hH' : H' ≫ A.ι = H := sq.lift_fst _ _ _
  let G : Homotopy (𝟙 (A : SSet)) (r ≫ j) := .mk' H'
    (by rw [← cancel_mono A.ι, Category.assoc, hH', hH₂, Category.id_comp])
    (by rw [← cancel_mono A.ι, Category.assoc, hH', Category.assoc, hj, hr])
  have hG (x) : (((G.component x)).map A.ι).IsCoCartesian p := (hH₄ x).of_edge_eq (by
    rw [Edge.mk'_edge, Edge.map_edge, Homotopy.component_edge, ← yonedaEquiv_comp, Homotopy.mk'_h,
      Category.assoc, hH'])
  -- The retraction sends coCartesian edges to equivalences of the fibre.
  have hrV (v) (hv : v ∈ coCartesianEdges p A) : ((Edge.mk' v).map r).IsEquivalence := by
    refine Edge.IsCoCartesian.isEquivalence_of_map_fiber_ι (p := p) ?_
    have h := isCoCartesian_of_homotopy (p := p) (G.postcomp A.ι)
      (fun x ↦ (hG x).of_edge_eq (by rw [Homotopy.component_postcomp])) (Edge.mk' v)
      (hv.of_edge_eq rfl)
    exact h.of_edge_eq rfl
  have hF : Quasicategory (F : SSet) := fiber.quasicategory p _
  have hl := localization.isLocalization_ι (coCartesianEdges p A)
  obtain ⟨h, hh⟩ := (hl.exists_extension_iff r).2 hrV
  let g := j ≫ localization.ι (coCartesianEdges p A)
  have hgh : g ≫ h = 𝟙 _ := by rw [Category.assoc, hh, hjr]
  -- The homotopy becomes an equivalence in the localization.
  let G' := G.postcomp (localization.ι (coCartesianEdges p A))
  have hG' : ((ihomEdgeEquiv _ _).symm G').IsEquivalence := by
    refine (Edge.isEquivalence_iff_forall_isEquivalence_map_evalAt _).2 fun x ↦ ?_
    refine (Edge.isEquivalence_iff_of_edge_eq ?_).1
      (hl.isEquivalence_map (G.component x).edge ((hG x).of_edge_eq rfl))
    rw [Edge.map_edge, Edge.mk'_edge, ihomEdgeEquiv_symm_map_evalAt_edge, Homotopy.postcomp_h,
      Homotopy.component_edge, ← yonedaEquiv_comp, Category.assoc]
  have hhg : Nonempty (HomotopyCategory.mk ((ihomObj₀Equiv _ _).symm (h ≫ g)) ≅
      HomotopyCategory.mk ((ihomObj₀Equiv _ _).symm (𝟙 _))) := by
    refine (hl.nonempty_iso_comp_iff _ _).1 ?_
    have e : localization.ι (coCartesianEdges p A) ≫ h ≫ g =
        (r ≫ j) ≫ localization.ι (coCartesianEdges p A) := by
      rw [reassoc_of% hh, Category.assoc]
    have e' : localization.ι (coCartesianEdges p A) ≫ 𝟙 _ =
        𝟙 _ ≫ localization.ι (coCartesianEdges p A) := by simp
    rw [e, e']
    exact ⟨(HomotopyCategory.nonempty_iso_mk_iff.2 ⟨_, hG'⟩).some.symm⟩
  have hg : QCat.IsCategoricalEquivalence (X := ⟨F, hF⟩)
      (Y := ⟨A.toSSet.localization (coCartesianEdges p A), inferInstance⟩)
      (ObjectProperty.homMk g) := by
    obtain ⟨β, hβ⟩ := HomotopyCategory.nonempty_iso_mk_iff.1 hhg
    refine QCat.isCategoricalEquivalence_of_isEquivalence_comp (ObjectProperty.homMk h)
      (α := (Edge.id _).ofEq rfl (congrArg _ hgh)) ?_ hβ
    exact (Edge.isEquivalence_ofEq_iff _ _).2 (Edge.isEquivalence_id _)
  refine ⟨fun w hw ↦ hw, ?_⟩
  rw [← Category.id_comp (Subcomplex.homOfLE hA ≫ _)]
  refine (IsLocalization.comp_iff hg).2 (isLocalization_id _ fun w hw ↦ ?_)
  exact (Edge.IsCoCartesian.isEquivalence_of_map_fiber_ι (p := p) (g := Edge.mk' w)
    (hw.of_edge_eq rfl)).isIso_homotopyCategoryHomMk

end CoCartesianFibration

end SSet
