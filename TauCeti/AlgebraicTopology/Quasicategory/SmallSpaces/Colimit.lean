/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.HasLimits
public import TauCeti.AlgebraicTopology.Quasicategory.SmallSpaces.Extension

import TauCeti.AlgebraicTopology.Quasicategory.LeftFibration.ConeExtension
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.Sieve
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.WeakHomotopyEquivalence
import TauCeti.AlgebraicTopology.SimplicialSet.Join.Small
import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.Union
import TauCeti.CategoryTheory.Subfunctor.Pullback

/-!
# Small colimits in the quasicategory of spaces

A cocone `v : K ⋆ Δ[0] ⟶ smallSpaces` classifies a left fibration over `K ⋆ Δ[0]`. If the inclusion
of the part of its total space over `K` is a weak homotopy equivalence, then `v` is a colimit
cocone under its restriction to `K` (`SSet.smallSpaces.isColimit_of_isWeakHomotopyEquivalence`). In
other words, the total space of a left fibration over `K` is the colimit of the diagram of its
fibres. Such cocones exist under every small diagram, so that `smallSpaces` has small colimits.

## Main results

* `SSet.smallSpaces.isColimit_of_isWeakHomotopyEquivalence`: the criterion above.
* `SSet.smallSpaces.exists_isColimit`: every small diagram has a colimit cocone satisfying the
  criterion.
* `SSet.smallSpaces.hasColimitsOfSize`: the quasicategory of spaces has small colimits.

## References

* D.-C. Cisinski, *Higher Categories and Homotopical Algebra*, Section 6.4.
* J. Lurie, *Higher Topos Theory*, Corollary 3.3.4.6.
-/

public section

universe w

open CategoryTheory Opposite Simplicial Limits

namespace SSet

/-- The part over `K` of the cone `K ⋆ Δ[0]` is a sieve. -/
lemma rightFibration_range_inl_ι (K : SSet.{w}) :
    RightFibration (Subcomplex.range (join.inl K Δ[0])).ι := by
  have hU : Subcomplex.range (join.inl K Δ[0]) =
      (stdSimplex.initialFace 0).preimage (join.π K Δ[0]) := by
    ext ⟨⟨d⟩⟩ x
    rw [join.range_inl, mem_joinFiber_iff]
    change _ ↔ (join.π K Δ[0]).app _ x ∈ (stdSimplex.initialFace 0).obj _
    rw [stdSimplex.mem_initialFace_iff]
    exact ⟨fun h ↦ (h _).le, fun h j ↦
      le_antisymm ((stdSimplex.monotone_apply _ (Fin.le_last j)).trans h) (Fin.zero_le _)⟩
  rw [hU]
  exact .of_isPullback (Subcomplex.isPullback_preimage _ _).flip

namespace SmallLeftFibration

variable {K K' L : SSet.{w + 1}}

/-- Whether the inclusion of the total space of a restriction of `E` along `f : K ⟶ L` is a weak
homotopy equivalence does not change when `f` is composed with an isomorphism. -/
lemma isWeakHomotopyEquivalence_pullbackMap_comp_iff (E : SmallLeftFibration.{w} L) (e : K' ⟶ K)
    [IsIso e] (f : K ⟶ L) {g : K' ⟶ L} (hg : e ≫ f = g) :
    IsWeakHomotopyEquivalence (E.pullbackMap g) ↔ IsWeakHomotopyEquivalence (E.pullbackMap f) := by
  subst hg
  let t := (E.isPullback_pullbackMap f).lift (E.pullbackMap (e ≫ f)) ((E.pullback (e ≫ f)).proj ≫ e)
    (by rw [Category.assoc, (E.isPullback_pullbackMap (e ≫ f)).w])
  have ht : t ≫ E.pullbackMap f = E.pullbackMap (e ≫ f) := IsPullback.lift_fst _ _ _ _
  have sq : IsPullback t (E.pullback (e ≫ f)).proj (E.pullback f).proj e :=
    .of_right (by rw [ht]; exact E.isPullback_pullbackMap (e ≫ f)) (IsPullback.lift_snd _ _ _ _)
      (E.isPullback_pullbackMap f)
  have : IsIso t := sq.isIso_fst_of_isIso
  rw [← ht]
  exact ⟨fun _ ↦ .of_precomp t _, fun _ ↦ inferInstance⟩

/-- For monomorphisms `f : K ⟶ L` and `g : L ⟶ M`, the total space of the restriction of `E` along
`f ≫ g` is weakly equivalent to that of the restriction along `g` exactly when this holds for the
corresponding subcomplexes of the total space of `E`. -/
lemma isWeakHomotopyEquivalence_pullbackMap_iff {M : SSet.{w + 1}} (E : SmallLeftFibration.{w} M)
    (f : K ⟶ L) (g : L ⟶ M) [Mono f] [Mono g]
    (h : (Subcomplex.range (f ≫ g)).preimage E.proj ≤ (Subcomplex.range g).preimage E.proj) :
    IsWeakHomotopyEquivalence ((E.pullback g).pullbackMap f) ↔
      IsWeakHomotopyEquivalence (Subcomplex.homOfLE h) := by
  have sq := E.isPullback_pullbackMap g
  have sq' := ((E.pullback g).isPullback_pullbackMap f).paste_horiz sq
  have := sq.mono_fst_of_mono
  have := ((E.pullback g).isPullback_pullbackMap f).mono_fst_of_mono
  have h₁ := Subcomplex.range_eq_preimage_of_isPullback sq
  have h₂ := Subcomplex.range_eq_preimage_of_isPullback sq'
  have h' : Subcomplex.range ((E.pullback g).pullbackMap f ≫ E.pullbackMap g) ≤
      Subcomplex.range (E.pullbackMap g) := by
    rwa [h₁, h₂]
  rw [← Subcomplex.isWeakHomotopyEquivalence_homOfLE_range_iff _ _ h']
  exact ⟨Subcomplex.isWeakHomotopyEquivalence_homOfLE_congr h₂ h₁ _ _,
    Subcomplex.isWeakHomotopyEquivalence_homOfLE_congr h₂.symm h₁.symm _ _⟩

end SmallLeftFibration

namespace smallSpaces

variable {K : SSet.{w + 1}}

/-- **Recognition of colimits of spaces.** A cocone in the quasicategory of spaces is a colimit
cocone if the inclusion of the part over `K` in the total space of the left fibration which it
classifies is a weak homotopy equivalence. -/
theorem isColimit_of_isWeakHomotopyEquivalence [Small.{w} (Σ n : ℕ, K _⦋n⦌)]
    {p : K ⟶ smallSpaces.{w}} (c : (coslice p) _⦋0⦌)
    (hc : IsWeakHomotopyEquivalence
      ((fibration (coslice.objEquiv c).val).pullbackMap (join.inl K Δ[0]))) :
    coslice.IsColimit p c := by
  rw [coslice.isColimit_iff, isInitialVertex_iff]
  intro n σ₀ hσ₀
  let ψ := coslice.homEquiv σ₀
  -- The subcomplex `B = K ⋆ ∂Δ[n + 1]` of `K ⋆ Δ[n + 1]`.
  let B := (Λ[n + 2, 0] : Subcomplex _).preimage (join.leftCollapse K (n + 1))
  have hB : B = Subcomplex.range (join.map (𝟙 K) ∂Δ[n + 1].ι) := join.preimage_leftCollapse_horn K
  let a : join K ∂Δ[n + 1] ⟶ B := Subcomplex.lift (join.map (𝟙 K) ∂Δ[n + 1].ι) hB.ge
  have ha : a ≫ B.ι = join.map (𝟙 K) ∂Δ[n + 1].ι := Subcomplex.lift_ι _ _
  have : IsIso a := by
    have : IsIso (Subcomplex.homOfLE hB.ge) := ⟨Subcomplex.homOfLE hB.le, rfl, rfl⟩
    have : IsIso (Subcomplex.toRange (join.map (𝟙 K) ∂Δ[n + 1].ι) ≫ Subcomplex.homOfLE hB.ge) :=
      inferInstance
    exact this
  let φ : (B : SSet) ⟶ smallSpaces.{w} := inv a ≫ ψ.val
  -- The inclusion of `K ⋆ {0}`.
  let b : join K Δ[0] ⟶ B := join.map (𝟙 K) (const (boundary.vertex n 0)) ≫ a
  have hb : b ≫ φ = (coslice.objEquiv c).val := by
    rw [← hσ₀, coslice.objEquiv_app_coe, yonedaEquiv_symm_zero]
    simp [b, φ, ψ]
  have hb' : b ≫ B.ι = join.map (𝟙 K) (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0)) := by
    rw [Category.assoc, ha, ← join.map_comp, Category.comp_id, const_comp]
    refine congrArg (join.map (𝟙 K)) (yonedaEquiv.injective (stdSimplex.ext _ _ fun i ↦ ?_))
    rw [yonedaEquiv_const, yonedaEquiv_map]
    exact congrArg (fun z : Δ[n + 1] _⦋0⦌ ↦ z i) (boundary.vertex_val n 0)
  have := small_sigma_stdSimplex.{w, w + 1} (n + 1)
  suffices h : _ by
    obtain ⟨χ, hχ, -⟩ := exists_extension φ h
    have hχ' : join.map (𝟙 K) ∂Δ[n + 1].ι ≫ χ = ψ.val := by
      rw [← ha, Category.assoc, hχ, IsIso.hom_inv_id_assoc]
    refine ⟨coslice.homEquiv.symm ⟨χ, ?_⟩, coslice.hom_ext ?_⟩
    · rw [← ψ.property, ← hχ', join.inl_map_assoc, Category.id_comp]
    · rw [coslice.homEquiv_comp_coe, Equiv.apply_symm_apply, hχ']
  intro F i r hir hi hr s hs
  refine LeftFibration.isWeakHomotopyEquivalence_fiber_map_of_cone (fibration φ).proj ?_ hi r hir s
  -- Translate the hypothesis on `c` to subcomplexes of the total space over `B`.
  have : Mono b := by
    have : Mono (const (boundary.vertex n 0) : Δ[0] ⟶ (∂Δ[n + 1] : SSet)) :=
      ⟨fun _ _ _ ↦ stdSimplex.isTerminalObj₀.hom_ext _ _⟩
    infer_instance
  rw [← hb, fibration_comp] at hc
  have key {X : SSet.{w + 1}} (f : X ⟶ B) :
      Subcomplex.range f = (Subcomplex.range (f ≫ B.ι)).preimage B.ι := by
    ext d x
    exact ⟨fun ⟨y, hy⟩ ↦ ⟨y, congrArg Subtype.val hy⟩, fun ⟨y, hy⟩ ↦ ⟨y, Subtype.ext hy⟩⟩
  have h₁ : Subcomplex.range b =
      ((stdSimplex.face {0, 1}).preimage (join.leftCollapse K (n + 1))).preimage B.ι := by
    have : Mono (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0) :=
      SimplexCategory.mono_iff_injective.2 fun i j _ ↦ Subsingleton.elim (α := Fin 1) i j
    rw [key, hb', join.preimage_leftCollapse_face K
      (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0) {0, 1} (by simp) fun i ↦ ?_]
    rw [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (h | h)
      · exact absurd h (Fin.succ_ne_zero i)
      · exact ⟨0, (Fin.succ_injective _ h).symm⟩
    · rintro ⟨_, rfl⟩
      exact .inr rfl
  have h₂ : Subcomplex.range (join.inl K Δ[0] ≫ b) =
      ((stdSimplex.face {0}).preimage (join.leftCollapse K (n + 1))).preimage B.ι := by
    rw [key, Category.assoc, hb', join.inl_map, Category.id_comp,
      join.preimage_leftCollapse_face_zero]
  intro h
  have hle : (Subcomplex.range (join.inl K Δ[0] ≫ b)).preimage (fibration φ).proj ≤
      (Subcomplex.range b).preimage (fibration φ).proj := by
    rwa [h₁, h₂]
  exact Subcomplex.isWeakHomotopyEquivalence_homOfLE_congr
    (congrArg (Subcomplex.preimage · _) h₂) (congrArg (Subcomplex.preimage · _) h₁) hle _
    (((fibration φ).isWeakHomotopyEquivalence_pullbackMap_iff _ b hle).1 hc)

/-- **Colimits of spaces.** Every small diagram in the quasicategory of spaces has a colimit
cocone. The part over `K` of the total space of the left fibration which it classifies is weakly
equivalent to the whole. -/
theorem exists_isColimit [Small.{w} (Σ n : ℕ, K _⦋n⦌)] (p : K ⟶ smallSpaces.{w}) :
    ∃ c, coslice.IsColimit p c ∧ IsWeakHomotopyEquivalence
      ((fibration (coslice.objEquiv c).val).pullbackMap (join.inl K Δ[0])) := by
  let e := Subcomplex.toRange (join.inl K Δ[0])
  have he : e ≫ Subcomplex.ι _ = join.inl K Δ[0] := Subcomplex.toRange_ι _
  have := small_sigma_stdSimplex.{w, w + 1} 0
  suffices h : _ by
    obtain ⟨ψ, hψ, hψ'⟩ := exists_extension (inv e ≫ p) h
    have := (leftAnodyneExtensions_le_anodyneExtensions _ hψ').isWeakHomotopyEquivalence
    have hψ₀ : join.inl K Δ[0] ≫ ψ = p := by
      rw [← he, Category.assoc, hψ, IsIso.hom_inv_id_assoc]
    let c : (coslice p) _⦋0⦌ := coslice.objEquiv.symm ⟨ψ, hψ₀⟩
    have hc : (coslice.objEquiv c).val = ψ := by rw [Equiv.apply_symm_apply]
    have h' : IsWeakHomotopyEquivalence
        ((fibration (coslice.objEquiv c).val).pullbackMap (join.inl K Δ[0])) := by
      rw [hc]
      exact ((fibration ψ).isWeakHomotopyEquivalence_pullbackMap_comp_iff e _ he).2 this
    exact ⟨c, isColimit_of_isWeakHomotopyEquivalence c h', h'⟩
  intro F i r hir hi hr s hs
  have := rightFibration_range_inl_ι K
  exact LeftFibration.isWeakHomotopyEquivalence_fiber_map_of_sieve _ hi r hir _ le_rfl s hs

/-- The quasicategory of spaces has small colimits. -/
instance hasColimitsOfSize : HasColimitsOfSize.{w, w + 1} smallSpaces.{w} where
  exists_isColimit K p := by
    have := small_sigma_uliftFunctor.{w, w, w + 1} K
    exact (exists_isColimit p).imp fun _ h ↦ h.1

end smallSpaces

end SSet
