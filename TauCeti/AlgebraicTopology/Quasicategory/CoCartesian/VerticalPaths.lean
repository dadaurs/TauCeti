/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.WeaklyContractible
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Families
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Local
import TauCeti.AlgebraicTopology.Quasicategory.FullSubcategory
import TauCeti.AlgebraicTopology.SimplicialSet.InternalHom.Boundary

/-!
# Vertical paths of a coCartesian fibration

Let `p : W ⟶ S` be a coCartesian fibration. A homotopy `H : Z ⊗ Δ[1] ⟶ W` is *vertical* if it lies
over a constant homotopy of `S` and its edges `{z} ⊗ Δ[1]` are `p`-coCartesian, that is equivalences
of the fibres of `p`. The vertical homotopies are the families of vertices of a subcomplex
`SSet.verticalPaths p` of `Fun(Δ[1], W)`.

## Main definitions

* `SSet.IsVerticalHomotopy p H`: the homotopy `H` is vertical.
* `SSet.verticalPaths p`: the simplicial set of vertical paths, with its maps `verticalPaths.source`
  and `verticalPaths.target` to `W`, and `verticalPaths.lift` and `verticalPaths.homotopy`, which
  translate between maps to it and vertical homotopies.

## Main results

* `SSet.Edge.isCoCartesian_map_ι₁`: a homotopy with coCartesian components preserves coCartesian
  edges.
* `SSet.IsVerticalHomotopy.isCoCartesian_map`: a vertical homotopy preserves coCartesian edges.
* `SSet.verticalPaths.rlp_source`: the source map is a trivial fibration.

## References

* J. Lurie, *Higher Topos Theory*, §3.1.3.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  MorphismProperty Simplicial

namespace SSet

variable {W S Z Z' : SSet.{u}} (p : W ⟶ S)

/-- **Homotopies with coCartesian components preserve coCartesian edges.** Let `H` be a homotopy of
maps to the total space of a coCartesian fibration whose edges `{z} ⊗ Δ[1]` are coCartesian. If the
image of an edge at the start of `H` is coCartesian, then so is its image at the end. -/
theorem Edge.isCoCartesian_map_ι₁ {p : W ⟶ S} [CoCartesianFibration p] {H : Z ⊗ Δ[1] ⟶ W}
    {x y : Z _⦋0⦌} (e : Edge x y)
    (hH : ∀ z, (Edge.mk' (yonedaEquiv (lift (const z) (𝟙 Δ[1]) ≫ H))).IsCoCartesian p)
    (he : (e.map (ι₀ ≫ H)).IsCoCartesian p) : (e.map (ι₁ ≫ H)).IsCoCartesian p := by
  let f : Edge (X := Δ[1]) _ _ := Edge.mk' (yonedaEquiv (𝟙 Δ[1]))
  have hv (z : Z _⦋0⦌) : (((Edge.id z).tensor f).map H).IsCoCartesian p :=
    (hH z).of_edge_eq (by
      rw [Edge.mk'_edge, yonedaEquiv_comp]
      exact congrArg (H.app _) (Prod.ext (const_app_one (W := Δ[1]) z (yonedaEquiv (𝟙 Δ[1]))) rfl))
  have h₀ : ((e.tensor (Edge.id ((Δ[1] : SSet.{u}).δ 1 (yonedaEquiv (𝟙 Δ[1]))))).map
      H).IsCoCartesian p := he.of_edge_eq (by
    refine congrArg (H.app _) (Prod.ext rfl (stdSimplex.ext _ _ fun j ↦ ?_))
    fin_cases j <;> rfl)
  have h₁ := CoCartesianFibration.isCoCartesian_of_compStruct h₀ (hv y)
    (((Edge.CompStruct.compId e).tensor (.idComp f)).map H)
  refine (CoCartesianFibration.isCoCartesian_right_of_compStruct (hv x) h₁
    (((Edge.CompStruct.idComp e).tensor (.compId f)).map H)).of_edge_eq ?_
  refine congrArg (H.app _) (Prod.ext rfl (stdSimplex.ext _ _ fun j ↦ ?_))
  fin_cases j <;> rfl

/-- A homotopy `H : Z ⊗ Δ[1] ⟶ W` is vertical for `p : W ⟶ S` if it lies over a constant homotopy
and its edges `{z} ⊗ Δ[1]` are `p`-coCartesian. -/
structure IsVerticalHomotopy (H : Z ⊗ Δ[1] ⟶ W) : Prop where
  comp : H ≫ p = fst _ _ ≫ ι₀ ≫ H ≫ p
  isCoCartesian : ∀ z, (Edge.mk' (yonedaEquiv (lift (const z) (𝟙 Δ[1]) ≫ H))).IsCoCartesian p

namespace IsVerticalHomotopy

variable {p} {H : Z ⊗ Δ[1] ⟶ W}

/-- Both ends of a vertical homotopy lie over the same map. -/
lemma ι₁_comp (hH : IsVerticalHomotopy p H) : ι₁ ≫ H ≫ p = ι₀ ≫ H ≫ p := by
  rw [hH.comp, ι₁_fst_assoc, ι₀_fst_assoc]

/-- Vertical homotopies are stable under precomposition. -/
lemma precomp (hH : IsVerticalHomotopy p H) (f : Z' ⟶ Z) : IsVerticalHomotopy p (f ▷ _ ≫ H) where
  comp := by
    rw [Category.assoc, hH.comp, whiskerRight_fst_assoc, reassoc_of% ι₀_fst]
  isCoCartesian z := (hH.isCoCartesian (f.app _ z)).of_edge_eq (by
    rw [Edge.mk'_edge, Edge.mk'_edge, lift_whiskerRight_assoc, const_comp])

/-- The constant homotopy at a map to `W` is vertical. -/
lemma const [CoCartesianFibration p] (f : Z ⟶ W) : IsVerticalHomotopy p (fst _ _ ≫ f) where
  comp := by rw [Category.assoc, reassoc_of% ι₀_fst]
  isCoCartesian z := (Edge.isCoCartesian_id (p := p) (f.app _ z)).of_edge_eq (by
    rw [Edge.mk'_edge, lift_fst_assoc, const_comp]
    refine (const_app_one (W := Δ[1]) _ (yonedaEquiv (𝟙 Δ[1]))).symm.trans ?_
    rw [← yonedaEquiv_comp, Category.id_comp])

/-- **Vertical homotopies preserve coCartesian edges.** If the image of an edge at the start of a
vertical homotopy is coCartesian, then so is its image at the end. -/
theorem isCoCartesian_map [CoCartesianFibration p] (hH : IsVerticalHomotopy p H) {x y : Z _⦋0⦌}
    (e : Edge x y) (he : (e.map (ι₀ ≫ H)).IsCoCartesian p) : (e.map (ι₁ ≫ H)).IsCoCartesian p :=
  e.isCoCartesian_map_ι₁ hH.isCoCartesian he

end IsVerticalHomotopy

/-- The vertical paths of `p : W ⟶ S`: the subcomplex of `Fun(Δ[1], W)` of the families of edges
which lie over constant edges and are `p`-coCartesian. -/
noncomputable def verticalPaths : ((ihom Δ[1]).obj W).Subcomplex :=
  (Subcomplex.range (constMaps Δ[1] S)).preimage ((ihom Δ[1]).map p) ⊓
    ((ihom Δ[1]).obj W).fullEnhancedSubcategory fun v ↦
      (Edge.mk' (yonedaEquiv (ihomObj₀Equiv _ _ v))).IsCoCartesian p

namespace verticalPaths

variable {p}

@[reassoc]
private lemma ι₀_braiding : (ι₀ : Z ⟶ _) ≫ (β_ Z Δ[1]).hom =
    CartesianMonoidalCategory.lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Z) := by
  rw [← Category.id_comp (ι₀ : Z ⟶ _), ← lift_const_zero_eq_comp_ι₀, lift_braiding_hom]

@[reassoc]
private lemma ι₁_braiding : (ι₁ : Z ⟶ _) ≫ (β_ Z Δ[1]).hom =
    CartesianMonoidalCategory.lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 Z) := by
  rw [← Category.id_comp (ι₁ : Z ⟶ _), ← lift_const_one_eq_comp_ι₁, lift_braiding_hom]

private lemma range_le_range_constMaps_iff (ψ : Z ⟶ (ihom Δ[1]).obj S) :
    Subcomplex.range ψ ≤ Subcomplex.range (constMaps Δ[1] S) ↔
      ψ = ψ ≫ evalAt (stdSimplex.obj₀Equiv.symm 0) S ≫ constMaps Δ[1] S := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_)
    obtain ⟨w, hw⟩ := h _ ⟨z, rfl⟩
    have h' := congr(($(constMaps_evalAt Δ[1] (stdSimplex.obj₀Equiv.symm 0) S)).app n w)
    simp only [NatTrans.comp_app_apply, NatTrans.id_app, ConcreteCategory.id_apply] at h' ⊢
    rw [← hw, h']
  · rw [h]
    rintro n _ ⟨z, rfl⟩
    exact ⟨_, rfl⟩

/-- A map to `Fun(Δ[1], W)` has values in the vertical paths if and only if the corresponding
homotopy is vertical. -/
lemma range_le_iff (φ : Z ⟶ (ihom Δ[1]).obj W) :
    Subcomplex.range φ ≤ verticalPaths p ↔ IsVerticalHomotopy p ((β_ _ _).hom ≫ uncurry φ) := by
  have h₁ : Subcomplex.range φ ≤
      (Subcomplex.range (constMaps Δ[1] S)).preimage ((ihom Δ[1]).map p) ↔
        ((β_ _ _).hom ≫ uncurry φ) ≫ p = fst _ _ ≫ ι₀ ≫ ((β_ _ _).hom ≫ uncurry φ) ≫ p := by
    rw [← Subcomplex.image_le_iff, ← Subcomplex.range_comp, range_le_range_constMaps_iff]
    have h₂ : (φ ≫ (ihom Δ[1]).map p) ≫ evalAt (stdSimplex.obj₀Equiv.symm 0) S ≫
        constMaps Δ[1] S = curry (snd _ _ ≫ ι₀ ≫ ((β_ _ _).hom ≫ uncurry φ) ≫ p) := by
      rw [evalAt_constMaps, ← curry_natural_left, whiskerLeft_snd_assoc, Category.assoc,
        ihom_map_evalAt, Category.assoc, ι₀_braiding_assoc, ← curry_evalAt_assoc, curry_uncurry]
    rw [h₂, ← curry_uncurry (φ ≫ (ihom Δ[1]).map p), curry_injective.eq_iff, uncurry_natural_right,
      ← cancel_epi (β_ Z Δ[1]).hom, braiding_hom_snd_assoc, Category.assoc]
  have h₃ (z : Z _⦋0⦌) : yonedaEquiv (ihomObj₀Equiv _ _ (φ.app _ z)) =
      yonedaEquiv (CartesianMonoidalCategory.lift (SSet.const z) (𝟙 Δ[1]) ≫
        (β_ _ _).hom ≫ uncurry φ) := by
    rw [ihomObj₀Equiv_app, ← Category.assoc (lift _ _), lift_braiding_hom]
  refine ⟨fun h ↦ ⟨h₁.1 (h.trans inf_le_left), fun z ↦ ?_⟩, fun h ↦ le_inf (h₁.2 h.comp) ?_⟩
  · exact ((range_le_fullEnhancedSubcategory_iff _ _).1 (h.trans inf_le_right) z).of_edge_eq
      (by rw [Edge.mk'_edge, Edge.mk'_edge, h₃])
  · refine (range_le_fullEnhancedSubcategory_iff _ _).2 fun z ↦ ?_
    exact (h.isCoCartesian z).of_edge_eq (by rw [Edge.mk'_edge, Edge.mk'_edge, h₃])

variable (p) in
/-- The start of a vertical path. -/
noncomputable def source : (verticalPaths p : SSet) ⟶ W :=
  (verticalPaths p).ι ≫ evalAt (stdSimplex.obj₀Equiv.symm 0) W

variable (p) in
/-- The end of a vertical path. -/
noncomputable def target : (verticalPaths p : SSet) ⟶ W :=
  (verticalPaths p).ι ≫ evalAt (stdSimplex.obj₀Equiv.symm 1) W

/-- The homotopy given by a family of vertical paths. -/
noncomputable def homotopy (φ : Z ⟶ (verticalPaths p : SSet)) : Z ⊗ Δ[1] ⟶ W :=
  (β_ _ _).hom ≫ uncurry (φ ≫ (verticalPaths p).ι)

lemma isVerticalHomotopy_homotopy (φ : Z ⟶ (verticalPaths p : SSet)) :
    IsVerticalHomotopy p (homotopy φ) :=
  (range_le_iff _).1 (by
    rintro n _ ⟨z, rfl⟩
    exact (φ.app n z).property)

@[reassoc (attr := simp)]
lemma ι₀_homotopy (φ : Z ⟶ (verticalPaths p : SSet)) : ι₀ ≫ homotopy φ = φ ≫ source p := by
  rw [homotopy, ι₀_braiding_assoc, ← curry_evalAt, curry_uncurry, source, Category.assoc]

@[reassoc (attr := simp)]
lemma ι₁_homotopy (φ : Z ⟶ (verticalPaths p : SSet)) : ι₁ ≫ homotopy φ = φ ≫ target p := by
  rw [homotopy, ι₁_braiding_assoc, ← curry_evalAt, curry_uncurry, target, Category.assoc]

lemma homotopy_precomp (f : Z' ⟶ Z) (φ : Z ⟶ (verticalPaths p : SSet)) :
    homotopy (f ≫ φ) = f ▷ _ ≫ homotopy φ := by
  rw [homotopy, homotopy, Category.assoc, uncurry_natural_left,
    BraidedCategory.braiding_naturality_left_assoc]

lemma homotopy_injective :
    Function.Injective (homotopy : (Z ⟶ (verticalPaths p : SSet)) → (Z ⊗ Δ[1] ⟶ W)) := by
  intro φ ψ h
  rw [← cancel_mono (verticalPaths p).ι]
  exact uncurry_injective ((cancel_epi _).1 h)

/-- The family of vertical paths given by a vertical homotopy. -/
noncomputable def lift (H : Z ⊗ Δ[1] ⟶ W) (hH : IsVerticalHomotopy p H) :
    Z ⟶ (verticalPaths p : SSet) :=
  Subcomplex.lift (curry ((β_ _ _).hom ≫ H)) ((range_le_iff _).2 (by
    rwa [uncurry_curry, SymmetricCategory.symmetry_assoc]))

@[simp]
lemma homotopy_lift (H : Z ⊗ Δ[1] ⟶ W) (hH : IsVerticalHomotopy p H) :
    homotopy (lift H hH) = H := by
  rw [homotopy, lift, Subcomplex.lift_ι, uncurry_curry, SymmetricCategory.symmetry_assoc]

/-- Both ends of a vertical path lie in the same fibre. -/
@[reassoc]
lemma target_comp : target p ≫ p = source p ≫ p := by
  have h := (isVerticalHomotopy_homotopy (𝟙 (verticalPaths p : SSet))).ι₁_comp
  simpa only [ι₁_homotopy_assoc, ι₀_homotopy_assoc, Category.id_comp] using h

variable (p) in
/-- **The start of vertical paths is a trivial fibration.** -/
theorem rlp_source [CoCartesianFibration p] : (monomorphisms SSet.{u}).rlp (source p) := by
  intro A B i (_ : Mono i)
  refine ⟨fun {φ b} sq ↦ ?_⟩
  have hφ := isVerticalHomotopy_homotopy φ
  have h₀ : homotopy φ ≫ p = i ▷ _ ≫ fst _ _ ≫ b ≫ p := by
    rw [hφ.comp, ι₀_homotopy_assoc, reassoc_of% sq.w, whiskerRight_fst_assoc]
  obtain ⟨H, hH, hH₀, hHp, hHc⟩ := CoCartesianFibration.exists_lift_homotopy_extension p i b
    (fst _ _ ≫ b ≫ p) (by rw [reassoc_of% ι₀_fst]) (homotopy φ)
    (by rw [ι₀_homotopy, sq.w]) h₀ hφ.isCoCartesian
  have hHv : IsVerticalHomotopy p H := ⟨by rw [hHp, reassoc_of% ι₀_fst], hHc⟩
  refine ⟨⟨lift H hHv, homotopy_injective ?_, ?_⟩⟩
  · rw [homotopy_precomp, homotopy_lift, hH]
  · rw [← ι₀_homotopy, homotopy_lift, hH₀]

end verticalPaths

end SSet
