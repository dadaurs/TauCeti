/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Comma
public import TauCeti.AlgebraicTopology.Quasicategory.TerminalVertex
import TauCeti.AlgebraicTopology.Quasicategory.InitialVertex
import TauCeti.AlgebraicTopology.Quasicategory.RightFibration.WeaklyContractiblePullback
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.BaseChange
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.Join
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.WeakHomotopyEquivalence
import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.Slice

/-!
# Comma simplicial sets and representable right fibrations

Let `p : D ⟶ C` be a right fibration, for example the projection of a slice. For a vertex `d` of
`D` the map `D_{d/} ⟶ D ×_C C_{p d/}` is a Kan fibration (`SSet.comma.fibration_ofCoslice`).

Suppose that `C` is a quasicategory and that `D` has a terminal vertex `t`, so that `p` classifies
the presheaf represented by `p t`. Let `q : K ⋆ Δ[0] ⟶ D` be a cocone with cone point `t`, and let
`x` be a vertex of `C`. We show that the map

  `K ×_C C_{x/} ⟶ (K ⋆ Δ[0]) ×_C C_{x/}`

is a weak homotopy equivalence if and only if `K ×_D D_{d/}` is weakly contractible for all vertices
`d` of `D` over `x` (`SSet.comma.isWeakHomotopyEquivalence_map_inl_iff`). The left-hand side
compares the colimit of the spaces `Map_C(x, p (q k))` with `Map_C(x, p t)`; the simplicial sets on
the right-hand side are the homotopy fibres of this comparison.

## References

* J. Lurie, *Higher Topos Theory*, §§2.1.2, 4.4.4 and Lemma 5.3.4.8.
-/

public section

open CategoryTheory Limits HomotopicalAlgebra Simplicial MorphismProperty

universe u

namespace SSet

open modelCategoryQuillen

variable {C D K : SSet.{u}}

namespace comma

/-- The map `D_{d/} ⟶ D ×_C C_{p d/}` induced by a map `p : D ⟶ C`. -/
noncomputable def ofCoslice (p : D ⟶ C) (d : D _⦋0⦌) :
    coslice (const d : Δ[0] ⟶ D) ⟶ comma p (p.app _ d) :=
  (isPullback p (p.app _ d)).lift (coslice.π _)
    (coslice.map (𝟙 _) p (by rw [Category.id_comp, const_comp])) (coslice.map_π _ _ _).symm

@[reassoc (attr := simp)]
lemma ofCoslice_π (p : D ⟶ C) (d : D _⦋0⦌) : ofCoslice p d ≫ π p _ = coslice.π _ :=
  (isPullback p (p.app _ d)).lift_fst _ _ _

@[reassoc (attr := simp)]
lemma ofCoslice_toCoslice (p : D ⟶ C) (d : D _⦋0⦌) : ofCoslice p d ≫ toCoslice p _ =
    coslice.map (𝟙 _) p (by rw [Category.id_comp, const_comp]) :=
  (isPullback p (p.app _ d)).lift_snd _ _ _

/-- For a right fibration `p : X ⟶ Y`, the map `X_{a/} ⟶ X ×_Y Y_{(a ≫ p)/}` is a Kan
fibration. -/
private lemma fibration_lift (p : D ⟶ C) [RightFibration p] (a : Δ[0] ⟶ D) {c : Δ[0] ⟶ C}
    (h : 𝟙 _ ≫ a ≫ p = c) : Fibration
      (pullback.lift (coslice.π a) (coslice.map (𝟙 _) p h) (coslice.map_π _ _ _).symm :
        coslice a ⟶ pullback p (coslice.π c)) := by
  obtain rfl : a ≫ p = c := by simpa using h
  let j := (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι
  -- The target is that of the relative coslice map of `p` along the empty subcomplex of `Δ[0]`.
  let m := coslice.map (p := j ≫ a) (q := j ≫ a ≫ p) (𝟙 _) p (Category.id_comp _)
  let r := coslice.map (p := a ≫ p) (q := j ≫ a ≫ p) j (𝟙 C) (by simp)
  have := coslice.isIso_π (p := j ≫ a) Subcomplex.not_nonempty_bot
  have := coslice.isIso_π (p := j ≫ a ≫ p) Subcomplex.not_nonempty_bot
  have hs : IsPullback (pullback.fst m r ≫ coslice.π (j ≫ a)) (pullback.snd m r) p
      (coslice.π (a ≫ p)) := by
    rw [← Category.comp_id (coslice.π (a ≫ p)),
      ← coslice.map_π j (𝟙 C) (q := j ≫ a ≫ p) (by simp)]
    exact (IsPullback.of_hasPullback m r).paste_horiz (.of_horiz_isIso ⟨(coslice.map_π _ _ _).symm⟩)
  have heq : coslice.restrictionMap j p a ≫ hs.isoPullback.hom =
      pullback.lift (coslice.π a) (coslice.map (𝟙 _) p h) (coslice.map_π _ _ _).symm := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst, Category.assoc, hs.isoPullback_hom_fst,
        coslice.restrictionMap_fst_assoc, coslice.map_π, Category.comp_id]
    · rw [Category.assoc, hs.isoPullback_hom_snd, pullback.lift_snd]
      exact coslice.restrictionMap_snd j p a
  rw [← heq]
  infer_instance

/-- For a right fibration `p : D ⟶ C`, the map `D_{d/} ⟶ D ×_C C_{p d/}` is a Kan fibration. -/
instance fibration_ofCoslice (p : D ⟶ C) [RightFibration p] (d : D _⦋0⦌) :
    Fibration (ofCoslice p d) := by
  have := fibration_lift p (const d) (c := const (p.app _ d)) (by rw [Category.id_comp, const_comp])
  have h := isPullback p (p.app _ d)
  have heq : ofCoslice p d = pullback.lift (coslice.π (const d)) (coslice.map (𝟙 _) p
      (by rw [Category.id_comp, const_comp])) (coslice.map_π _ _ _).symm ≫ h.isoPullback.inv := by
    apply h.hom_ext <;> simp
  rw [heq]
  infer_instance

/-- The base change of `D_{d/} ⟶ D ×_C C_{p d/}` along `K ×_C C_{p d/} ⟶ D ×_C C_{p d/}` is
`K ×_D D_{d/}`. -/
private lemma isPullback_map_ofCoslice (p : D ⟶ C) (d : D _⦋0⦌) (q : K ⟶ D)
    {i : K ⟶ C} (h : q ≫ p = i) : ∃ s : comma q d ⟶ comma i (p.app _ d),
      IsPullback (toCoslice q d) s (ofCoslice p d) (map q h) := by
  have h' : IsPullback (toCoslice q d) (π q d) (ofCoslice p d ≫ π p _) q := by
    rw [ofCoslice_π]
    exact (isPullback q d).flip
  exact ⟨_, h'.of_bot' (isPullback_map q h).flip⟩

variable [Quasicategory C] {p : D ⟶ C} [RightFibration p]

/-- Let `p : D ⟶ C` be a right fibration over a quasicategory and let `q : K ⋆ Δ[0] ⟶ D` be a
cocone whose cone point is a terminal vertex of `D`. For a vertex `x` of `C`, the map
`K ×_C C_{x/} ⟶ (K ⋆ Δ[0]) ×_C C_{x/}` is a weak homotopy equivalence if and only if
`K ×_D D_{d/}` is weakly contractible for all vertices `d` of `D` over `x`. -/
theorem isWeakHomotopyEquivalence_map_inl_iff {t : D _⦋0⦌} (ht : D.IsTerminalVertex t)
    (q : join K Δ[0] ⟶ D) (hq : join.inr _ _ ≫ q = const t) {i : K ⟶ C} {i' : join K Δ[0] ⟶ C}
    (hi : join.inl _ _ ≫ i' = i) (hi' : q ≫ p = i') (x : C _⦋0⦌) :
    IsWeakHomotopyEquivalence (map (b := x) (join.inl K Δ[0]) hi) ↔
      ∀ d : D _⦋0⦌, p.app _ d = x → IsWeaklyContractible (comma (join.inl _ _ ≫ q) d) := by
  subst hi' hi
  -- The map induced by `q` is a weak homotopy equivalence since both cone points are right anodyne.
  have hq' : IsWeakHomotopyEquivalence (map (b := x) q rfl : comma (q ≫ p) x ⟶ comma p x) := by
    have h₁ := anodyneExtensions.isWeakHomotopyEquivalence
      (rightAnodyneExtensions_le_anodyneExtensions _
      (rightAnodyneExtensions_map x (join.rightAnodyneExtensions_inr K) (i := q ≫ p) rfl))
    have h₂ := anodyneExtensions.isWeakHomotopyEquivalence
      (rightAnodyneExtensions_le_anodyneExtensions _
      (rightAnodyneExtensions_map x (hq ▸ ht.rightAnodyneExtensions_const) (i := p)
        (a := join.inr K Δ[0] ≫ q)
      (Category.assoc _ _ _)))
    rw [← map_comp q rfl (join.inr K Δ[0]) rfl] at h₂
    exact .of_precomp (map (b := x) (join.inr K Δ[0]) rfl) _
  let w : comma (join.inl K Δ[0] ≫ q ≫ p) x ⟶ comma p x :=
    map (join.inl K Δ[0] ≫ q) (Category.assoc _ _ _)
  have hw : map (b := x) (join.inl K Δ[0]) (i := q ≫ p) rfl ≫ map q rfl = w := map_comp _ _ _ _
  trans IsWeakHomotopyEquivalence w
  · rw [← hw]
    exact ⟨fun _ ↦ inferInstance, fun _ ↦ .of_postcomp _ (map (b := x) q rfl)⟩
  constructor
  · rintro _ d rfl
    obtain ⟨s, hs⟩ := isPullback_map_ofCoslice p d (join.inl K Δ[0] ≫ q) (Category.assoc _ _ _)
    have := LeftFibration.isWeaklyContractible_pullback (π p (p.app _ d)) ht (ofCoslice p d) w
    exact .of_iso hs.isoPullback.symm
  · intro h
    refine LeftFibration.isWeakHomotopyEquivalence_of_forall_exists (π p x) ht w fun y hy ↦ ?_
    -- Let `τ` be the edge of `C` from `x` to `p t` given by `y`. We lift it to an edge to `t`.
    let y' : Δ[0] ⟶ comma p x := yonedaEquiv.symm y
    have hy' : y' ≫ π p x = const t := by
      rw [← hy, ← const_comp, ← yonedaEquiv_symm_zero]
    let τ := coslice.homEquiv (y' ≫ toCoslice p x)
    have hτ : const t ≫ p = join.inr Δ[0] Δ[0] ≫ τ.val := by
      rw [← coslice.comp_π, Category.assoc, ← (isPullback p x).w, reassoc_of% hy']
    suffices H : ∀ (d : D _⦋0⦌), p.app _ d = x → ∀ e : join Δ[0] Δ[0] ⟶ D,
        join.inl _ _ ≫ e = const d → join.inr _ _ ≫ e = const t → e ≫ p = τ.val →
        ∃ (E : SSet.{u}) (φ : E ⟶ comma p x) (e : E _⦋0⦌), Fibration φ ∧
          IsWeaklyContractible E ∧ φ.app _ e = y ∧ IsWeaklyContractible (pullback φ w) by
      have := (join.rightAnodyneExtensions_inr Δ[0]).hasLiftingProperty p
      have sq : CommSq (const t) (join.inr Δ[0] Δ[0]) p τ.val := ⟨hτ⟩
      refine H (yonedaEquiv (join.inl _ _ ≫ sq.lift)) ?_ sq.lift ?_ sq.fac_left sq.fac_right
      · rw [← yonedaEquiv_comp, Category.assoc, sq.fac_right, τ.property, yonedaEquiv_const]
      · exact ((yonedaEquiv_symm_zero _).symm.trans (Equiv.symm_apply_apply _ _)).symm
    rintro d rfl e he₀ he₁ hep
    let z : Δ[0] ⟶ coslice (const d : Δ[0] ⟶ D) := coslice.homEquiv.symm ⟨e, he₀⟩
    have hz : z ≫ ofCoslice p d = y' := by
      apply (isPullback p _).hom_ext
      · rw [Category.assoc, ofCoslice_π, coslice.comp_π, Equiv.apply_symm_apply, he₁, hy']
      · rw [Category.assoc, ofCoslice_toCoslice]
        apply coslice.hom_ext
        rw [coslice.homEquiv_comp_map_coe, Equiv.apply_symm_apply, join.map_id, Category.id_comp,
          hep]
    obtain ⟨s, hs⟩ := isPullback_map_ofCoslice p d (join.inl K Δ[0] ≫ q) (Category.assoc _ _ _)
    have := h d rfl
    refine ⟨_, ofCoslice p d, yonedaEquiv z, inferInstance, inferInstance, ?_,
      .of_iso hs.isoPullback⟩
    rw [← yonedaEquiv_comp, hz, Equiv.apply_symm_apply]

end comma

end SSet
