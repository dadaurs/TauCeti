/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Basic
public import TauCeti.AlgebraicTopology.Quasicategory.RightMappingSpace
public import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Comparison
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.OverSimplex
import TauCeti.AlgebraicTopology.Quasicategory.FullSubcategory
import TauCeti.AlgebraicTopology.Quasicategory.FullyFaithful
import TauCeti.AlgebraicTopology.Quasicategory.MappingSpace.Bifunctor
import TauCeti.AlgebraicTopology.Quasicategory.RelativeInitialVertex

/-!
# Trivial fibrations between coCartesian fibrations are detected on fibres

Let `p : V ⟶ S` and `p' : W ⟶ S` be coCartesian fibrations over a quasicategory, and `t : V ⟶ W` an
inner fibration over `S` which preserves coCartesian edges. If `t` is surjective on vertices and is
fully faithful on the fibres over `S`, then `t` is a trivial fibration.

For the proof, a lifting problem of a boundary against `t` is pulled back to a simplex `Δ[k]`. Over
a simplex, a mapping space from `x` to `y` is the mapping space in a fibre from the target of a
coCartesian edge out of `x`.

## Main results

* `SSet.isIso_rightMappingSpace_map_fiber_ι`: fibres over the vertices of a simplex have the same
  mapping spaces.
* `SSet.rlp_monomorphisms_of_isWeakHomotopyEquivalence_fiber_map`: the criterion.

## References

* J. Lurie, *Higher Topos Theory*, Proposition 2.4.4.2 and Corollary 2.4.4.4 (dually).
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
  MorphismProperty

namespace SSet

open rightMappingSpace HomotopyCategory

variable {V W S : SSet.{u}}

/-- The fibre over a vertex of a simplex is a full subcategory. -/
private lemma fiber_eq_fullEnhancedSubcategory {k : ℕ} (r : V ⟶ Δ[k]) (j : Δ[k] _⦋0⦌) :
    fiber r j = V.fullEnhancedSubcategory fun v ↦ r.app _ v = j := by
  ext ⟨⟨m⟩⟩ x
  have hc (v : ⦋0⦌ ⟶ ⦋m⦌) : (Δ[k] : SSet.{u}).map v.op ((Δ[k] : SSet.{u}).map
      (SimplexCategory.const ⦋m⦌ ⦋0⦌ 0).op j) = j := by
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp]
    exact (congrArg (fun a : ⦋0⦌ ⟶ ⦋0⦌ ↦ (Δ[k] : SSet.{u}).map a.op j)
      (Subsingleton.elim _ (𝟙 _))).trans (by simp)
  rw [mem_fiber_iff, mem_fullEnhancedSubcategory_obj_iff]
  constructor
  · intro h v
    rw [NatTrans.naturality_apply, h]
    exact hc v
  · intro h
    refine yonedaEquiv.symm.injective (stdSimplex.hom_ext fun w ↦ ?_)
    obtain ⟨w, rfl⟩ := stdSimplex.objEquiv.symm.surjective w
    refine (SSet.yonedaEquiv_symm_app_objEquiv_symm _ _).trans (Eq.trans ?_
      (SSet.yonedaEquiv_symm_app_objEquiv_symm _ _).symm)
    exact ((NatTrans.naturality_apply r w.op x).symm.trans (h w)).trans (hc w).symm

private lemma isIso_map_ι_of_eq {A : V.Subcomplex} {P : V _⦋0⦌ → Prop}
    (h : A = V.fullEnhancedSubcategory P) (x y : (A : SSet) _⦋0⦌) :
    IsIso (rightMappingSpace.map x y A.ι) := by
  subst h
  exact isIso_map_fullEnhancedSubcategory_ι P x y

/-- The inclusion of the fibre over a vertex of a simplex induces isomorphisms on mapping spaces. -/
theorem isIso_rightMappingSpace_map_fiber_ι {k : ℕ} (r : V ⟶ Δ[k]) (j : Δ[k] _⦋0⦌)
    (x y : (fiber r j : SSet) _⦋0⦌) : IsIso (rightMappingSpace.map x y (fiber r j).ι) :=
  isIso_map_ι_of_eq (fiber_eq_fullEnhancedSubcategory r j) x y

/-- On two objects of the same fibre over a vertex of a simplex. -/
private lemma isWeakHomotopyEquivalence_map_of_eq {k : ℕ} {r : V ⟶ Δ[k]} {r' : W ⟶ Δ[k]}
    (t : V ⟶ W) (ht : t ≫ r' = r)
    (h : ∀ j, ∀ x y : (fiber r j : SSet) _⦋0⦌,
      IsWeakHomotopyEquivalence (rightMappingSpace.map x y (fiber.map t ht j)))
    {x y : V _⦋0⦌} (hxy : r.app _ x = r.app _ y) :
    IsWeakHomotopyEquivalence (rightMappingSpace.map x y t) := by
  have hx : r.app _ x = r.app _ y := hxy
  obtain ⟨x₀, rfl⟩ : ∃ x₀ : (fiber r (r.app _ y) : SSet) _⦋0⦌, (fiber r _).ι.app _ x₀ = x :=
    ⟨fiber.basePoint r hx, fiber.ι_app_basePoint r hx⟩
  obtain ⟨y₀, hy₀⟩ : ∃ y₀ : (fiber r (r.app _ y) : SSet) _⦋0⦌, (fiber r _).ι.app _ y₀ = y :=
    ⟨fiber.basePoint r rfl, fiber.ι_app_basePoint r rfl⟩
  have h₁ := h _ x₀ y₀
  have h₂ := isIso_rightMappingSpace_map_fiber_ι r (r.app _ y) x₀ y₀
  have h₃ := isIso_rightMappingSpace_map_fiber_ι r' (r.app _ y)
    ((fiber.map t ht _).app _ x₀) ((fiber.map t ht _).app _ y₀)
  have h₄ : IsWeakHomotopyEquivalence (rightMappingSpace.map x₀ y₀
      (fiber.map t ht (r.app _ y) ≫ (fiber r' (r.app _ y)).ι)) := by
    rw [rightMappingSpace.map_comp]
    infer_instance
  have h₅ : IsWeakHomotopyEquivalence (rightMappingSpace.map x₀ y₀
      ((fiber r (r.app _ y)).ι ≫ t)) := by
    revert h₄
    rw [fiber.map_ι]
    exact id
  rw [rightMappingSpace.map_comp] at h₅
  have h₆ := IsWeakHomotopyEquivalence.of_precomp (rightMappingSpace.map x₀ y₀ (fiber r _).ι)
    (rightMappingSpace.map ((fiber r _).ι.app _ x₀) ((fiber r _).ι.app _ y₀) t)
  rwa [hy₀] at h₆

private theorem isWeakHomotopyEquivalence_map_overSimplex [V.Quasicategory] [W.Quasicategory]
    {k : ℕ} {r : V ⟶ Δ[k]} {r' : W ⟶ Δ[k]} [CoCartesianFibration r] (t : V ⟶ W)
    (ht : t ≫ r' = r)
    (hc : ∀ ⦃x y : V _⦋0⦌⦄ (e : Edge x y), e.IsCoCartesian r → (e.map t).IsCoCartesian r')
    (h : ∀ j, ∀ x y : (fiber r j : SSet) _⦋0⦌,
      IsWeakHomotopyEquivalence (rightMappingSpace.map x y (fiber.map t ht j)))
    (x y : V _⦋0⦌) : IsWeakHomotopyEquivalence (rightMappingSpace.map x y t) := by
  by_cases hle : stdSimplex.obj₀Equiv (r.app _ x) ≤ stdSimplex.obj₀Equiv (r.app _ y)
  · let u : Edge (r.app _ x) (r.app _ y) := Edge.mk (stdSimplex.edge k _ _ hle)
      (Eq.trans (by ext a; fin_cases a; rfl) (stdSimplex.obj₀Equiv.symm_apply_apply _))
      (Eq.trans (by ext a; fin_cases a; rfl) (stdSimplex.obj₀Equiv.symm_apply_apply _))
    obtain ⟨x', e, he, heu⟩ := CoCartesianFibration.exists_isCoCartesian_lift (p := r) u
    have hx' : r.app _ x' = r.app _ y := by
      rw [← e.tgt_eq, ← u.tgt_eq, δ_naturality_apply]
      exact congrArg _ heu
    have h₁ := isWeakHomotopyEquivalence_map_of_eq t ht h hx'
    have h₂ := he.isWeakHomotopyEquivalence_precomp y (by rw [hx'])
    have h₃ := (hc e he).isWeakHomotopyEquivalence_precomp (t.app _ y) (by
      rw [← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, ht, hx'])
    have h₄ := mapClass_precompClass y t (homMk e)
    rw [← isIso_precompClass_iff] at h₂ h₃
    have h₅ : IsIso (mapClass x' y t) := by
      rw [mapClass_def, SpacesΔ.isIso_homotopyClass_iff]
      exact h₁
    have h₆ : IsIso (precompClass y (homMk e) ≫ mapClass x y t) := by
      rw [← h₄]
      exact @IsIso.comp_isIso _ _ _ _ _ _ _ h₅ h₃
    have h₇ := @IsIso.of_isIso_comp_left _ _ _ _ _ _ _ h₂ h₆
    rwa [mapClass_def, SpacesΔ.isIso_homotopyClass_iff] at h₇
  · -- There are no edges from `x` to `y`, and none from `t x` to `t y`.
    have hW (e : Edge (t.app _ x) (t.app _ y)) : False := by
      have h' := stdSimplex.monotone_apply (r'.app _ e.edge) (Fin.zero_le 1)
      have h₀ : (r'.app _ e.edge) 0 = stdSimplex.obj₀Equiv (r.app _ x) := by
        rw [← ht, NatTrans.comp_app_apply]
        exact congrArg stdSimplex.obj₀Equiv ((δ_naturality_apply r' 1 e.edge).symm.trans
          (congrArg (r'.app _) e.src_eq))
      have h₁ : (r'.app _ e.edge) 1 = stdSimplex.obj₀Equiv (r.app _ y) := by
        rw [← ht, NatTrans.comp_app_apply]
        exact congrArg stdSimplex.obj₀Equiv ((δ_naturality_apply r' 0 e.edge).symm.trans
          (congrArg (r'.app _) e.tgt_eq))
      exact hle (h₀.symm.trans_le (h'.trans_eq h₁))
    have hW' (n) (s : (W.rightMappingSpace (t.app _ x) (t.app _ y) : SSet).obj n) : False :=
      hW (obj₀Equiv ((W.rightMappingSpace (t.app _ x) (t.app _ y) : SSet).map
        (SimplexCategory.const ⦋0⦌ n.unop 0).op s))
    have : IsIso (rightMappingSpace.map x y t) := by
      rw [NatTrans.isIso_iff_isIso_app]
      intro n
      rw [isIso_iff_bijective]
      exact ⟨fun a _ _ ↦ (hW' n ((rightMappingSpace.map x y t).app n a)).elim,
        fun b ↦ (hW' n b).elim⟩
    infer_instance

/-- **Trivial fibrations between coCartesian fibrations are detected on fibres.** An inner fibration
between coCartesian fibrations over a quasicategory which preserves coCartesian edges, is surjective
on objects and is fully faithful on the fibres, is a trivial fibration. -/
theorem rlp_monomorphisms_of_isWeakHomotopyEquivalence_fiber_map [S.Quasicategory] {p : V ⟶ S}
    {p' : W ⟶ S} [CoCartesianFibration p] [CoCartesianFibration p'] (t : V ⟶ W)
    [InnerFibration t] (ht : t ≫ p' = p)
    (hc : ∀ ⦃x y : V _⦋0⦌⦄ (e : Edge x y), e.IsCoCartesian p → (e.map t).IsCoCartesian p')
    (h : ∀ s, ∀ x y : (fiber p s : SSet) _⦋0⦌,
      IsWeakHomotopyEquivalence (rightMappingSpace.map x y (fiber.map t ht s)))
    (hs : Function.Surjective (t.app (op ⦋0⦌))) : (monomorphisms SSet.{u}).rlp t := by
  have := quasicategory_of_innerFibration p
  have := quasicategory_of_innerFibration p'
  refine rlp_monomorphisms_of_isInitialVertexOver
    (fun x ↦ (isInitialVertexOver_iff _ _).2 fun n a b sq _ ↦ ?_) hs
  -- Pull the lifting problem back to the simplex.
  let τ := b ≫ p'
  let t' : pullback p τ ⟶ pullback p' τ :=
    pullback.lift (pullback.fst p τ ≫ t) (pullback.snd p τ) (by
      rw [Category.assoc, ht, pullback.condition])
  have ht' : t' ≫ pullback.snd p' τ = pullback.snd p τ := pullback.lift_snd _ _ _
  have htf : t' ≫ pullback.fst p' τ = pullback.fst p τ ≫ t := pullback.lift_fst _ _ _
  have hV := IsPullback.of_hasPullback p τ
  have hW := IsPullback.of_hasPullback p' τ
  have : CoCartesianFibration (pullback.snd p τ) := .of_isPullback hV
  have : CoCartesianFibration (pullback.snd p' τ) := .of_isPullback hW
  have := quasicategory_of_innerFibration (pullback.snd p τ)
  have := quasicategory_of_innerFibration (pullback.snd p' τ)
  have hsq : IsPullback (pullback.fst p τ) t' t (pullback.fst p' τ) :=
    .of_bot (by rwa [ht, ht']) htf.symm hW
  have : InnerFibration t' := .of_isPullback hsq
  have hsq' : CommSq (pullback.lift a ∂Δ[n + 1].ι (by rw [← ht, sq.w_assoc])) ∂Δ[n + 1].ι t'
      (pullback.lift b (𝟙 _) (by rw [Category.id_comp])) := ⟨by
    ext1
    · rw [Category.assoc, htf, pullback.lift_fst_assoc, sq.w, Category.assoc, pullback.lift_fst]
    · rw [Category.assoc, ht', pullback.lift_snd, Category.assoc, pullback.lift_snd,
        Category.comp_id]⟩
  have := hasLiftingProperty_boundary_succ t' (isWeakHomotopyEquivalence_map_overSimplex
    (r := pullback.snd p τ) t' ht' (fun x y e he ↦ ?_) (fun j x y ↦ ?_)) n
  · obtain ⟨⟨l, hl, hl'⟩⟩ := (this.sq_hasLift hsq').exists_lift
    exact ⟨⟨l ≫ pullback.fst p τ, by rw [← Category.assoc, hl, pullback.lift_fst], by
      rw [Category.assoc, ← htf, ← Category.assoc, hl', pullback.lift_fst]⟩⟩
  · refine .of_isPullback hW ?_
    refine (hc _ ((Edge.isCoCartesian_iff_map_of_isPullback hV e).1 he)).of_edge_eq ?_
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app htf _) _).symm
  · have h₁ := h _ ((fiber.isoOfIsPullback hV j).hom.app _ x)
      ((fiber.isoOfIsPullback hV j).hom.app _ y)
    have hcomp : (fiber.isoOfIsPullback hV j).hom ≫ fiber.map t ht (τ.app _ j) =
        fiber.map t' ht' j ≫ (fiber.isoOfIsPullback hW j).hom := by
      rw [← cancel_mono (fiber p' _).ι]
      simp [htf]
    have h₂ : IsWeakHomotopyEquivalence (rightMappingSpace.map x y
        ((fiber.isoOfIsPullback hV j).hom ≫ fiber.map t ht (τ.app _ j))) := by
      rw [rightMappingSpace.map_comp]
      infer_instance
    have h₃ : IsWeakHomotopyEquivalence (rightMappingSpace.map x y
        (fiber.map t' ht' j ≫ (fiber.isoOfIsPullback hW j).hom)) := by
      revert h₂
      rw [hcomp]
      exact id
    rw [rightMappingSpace.map_comp] at h₃
    exact .of_postcomp _ (rightMappingSpace.map _ _ (fiber.isoOfIsPullback hW j).hom)

end SSet
