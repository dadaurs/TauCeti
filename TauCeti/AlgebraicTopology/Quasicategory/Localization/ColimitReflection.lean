/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.FullSubcategory
public import TauCeti.AlgebraicTopology.Quasicategory.Limit.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.Comma
import TauCeti.AlgebraicTopology.Quasicategory.FullSubcategory.TerminalVertex
import TauCeti.AlgebraicTopology.Quasicategory.Limit.SliceLifting
import TauCeti.AlgebraicTopology.SimplicialSet.Factorization
import TauCeti.CategoryTheory.Subfunctor.Pullback

/-!
# Reflections computed as colimits of enlarged diagrams

Let `S` be the full subcategory of a quasicategory `C` on the vertices satisfying `P`, and let `x`
be a vertex of `C` which is the colimit of a diagram `A ⟶ C`. Enlarge this diagram along a map
`k : A ⟶ E` to a diagram `p : E ⟶ C` whose colimit lies in `S`. If the enlargement is invisible from
`S`, that is, if `k` lifts over `p` against the restrictions of cones `C_{/τ} ⟶ C_{/∂τ}` for the
simplices `τ` of `S`, then the colimit of `p` is the reflection of `x` in `S`: the comma
quasicategory `S ×_C C_{x/}` has an initial vertex.

Indeed the hypothesis says that the restriction of cocones `C_{p/} ⟶ C_{k p/}` is a trivial
fibration over `S`.

## Main results

* `SSet.exists_isInitialVertex_comma_of_isColimit`: the existence of the reflection.
* `SSet.exists_isColimit_π_app_eq_of_hasLift`: an enlargement which is invisible from all of `C`
  does not change the colimit.

## References

* J. Lurie, *Higher Topos Theory*, Propositions 5.2.7.8 and 5.5.4.2.
-/

public section

open CategoryTheory Limits MorphismProperty Opposite Simplicial

universe u

namespace SSet

/-- If a map `f` lifts boundaries over the simplices whose vertices satisfy `Q`, then the full
subcategory on `Q` has an initial vertex exactly when the full subcategory on its preimage does. -/
private lemma exists_isInitialVertex_iff_of_lift {X Y : SSet.{u}} (f : X ⟶ Y) {R : X _⦋0⦌ → Prop}
    {Q : Y _⦋0⦌ → Prop} (hR : ∀ x, R x ↔ Q (f.app _ x))
    (h : ∀ (n : ℕ) (t : (∂Δ[n] : SSet.{u}) ⟶ X) (b : Δ[n] ⟶ Y), t ≫ f = ∂Δ[n].ι ≫ b →
      (∀ z : Δ[n] _⦋0⦌, Q (b.app _ z)) → ∃ l : Δ[n] ⟶ X, ∂Δ[n].ι ≫ l = t ∧ l ≫ f = b) :
    (∃ x, (X.fullEnhancedSubcategory R : SSet).IsInitialVertex x) ↔
      ∃ y, (Y.fullEnhancedSubcategory Q : SSet).IsInitialVertex y := by
  have hf (x) : R x → Q (f.app _ x) := (hR x).1
  refine exists_isInitialVertex_iff_of_rlp (f := fullEnhancedSubcategory.map f hf)
    fun K L i (_ : Mono i) ↦ ⟨fun {s t} sq ↦ ?_⟩
  have hv {W : SSet.{u}} (g : W ⟶ (Y.fullEnhancedSubcategory Q : SSet)) (z : W _⦋0⦌) :
      Q ((g ≫ (Y.fullEnhancedSubcategory Q).ι).app _ z) :=
    (mem_fullEnhancedSubcategory_obj_zero_iff _ _).1 (g.app _ z).property
  obtain ⟨l, h₁, h₂⟩ := exists_lift_of_forall_boundary f Q h i
    (s ≫ (X.fullEnhancedSubcategory _).ι) (t ≫ (Y.fullEnhancedSubcategory Q).ι)
    (by rw [Category.assoc, ← fullEnhancedSubcategory.map_ι f hf, sq.w_assoc]) (hv t)
  refine ⟨⟨Subcomplex.lift l ((range_le_fullEnhancedSubcategory_iff _ _).2 fun z ↦
    (hR _).2 ?_), ?_, ?_⟩⟩
  · rw [← NatTrans.comp_app_apply, h₂]
    exact hv t z
  · rw [← cancel_mono (X.fullEnhancedSubcategory _).ι, Category.assoc, Subcomplex.lift_ι, h₁]
  · rw [← cancel_mono (Y.fullEnhancedSubcategory Q).ι, Category.assoc,
      fullEnhancedSubcategory.map_ι, Subcomplex.lift_ι_assoc, h₂]

variable {A E C : SSet.{u}}

/-- The cocones with apex in a full subcategory have an initial object as soon as they do after a
restriction of cocones which is a trivial fibration, and conversely. -/
private lemma exists_isInitialVertex_coslice_iff_of_rlp (i : A ⟶ E) {p : E ⟶ C} {q : A ⟶ C}
    (h : i ≫ p ≫ 𝟙 C = q) (hi : (monomorphisms SSet.{u}).rlp (coslice.map i (𝟙 C) h))
    (P : C _⦋0⦌ → Prop) :
    (∃ x, ((coslice p).fullEnhancedSubcategory
      (fun x ↦ P ((coslice.π p).app _ x)) : SSet).IsInitialVertex x) ↔
    ∃ x, ((coslice q).fullEnhancedSubcategory
      (fun x ↦ P ((coslice.π q).app _ x)) : SSet).IsInitialVertex x := by
  refine exists_isInitialVertex_iff_of_lift (coslice.map i (𝟙 C) h) (fun x ↦ ?_)
    fun n t b w _ ↦ ?_
  · rw [← NatTrans.comp_app_apply, coslice.map_π, Category.comp_id]
  · have := hi ∂Δ[n].ι (monomorphisms.infer_property _)
    let sq : CommSq t ∂Δ[n].ι (coslice.map i (𝟙 C) h) b := ⟨w⟩
    exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩

/-- **Reflections as colimits of enlarged diagrams.** Let `x` be the colimit of `k ≫ p : A ⟶ C`,
where `k : A ⟶ E`, and suppose that the colimit of `p : E ⟶ C` satisfies `P`. If `k` lifts, over
`p`, against the restrictions of cones `C_{/τ} ⟶ C_{/∂τ}` for the simplices `τ` of `C` whose
vertices satisfy `P`, then `x` has a reflection in the full subcategory on `P`: the comma
quasicategory of its inclusion under `x` has an initial vertex. -/
theorem exists_isInitialVertex_comma_of_isColimit [Quasicategory C] (P : C _⦋0⦌ → Prop)
    (k : A ⟶ E) (p : E ⟶ C)
    (h : ∀ (m : ℕ) (τ : Δ[m] ⟶ C), (∀ z : Δ[m] _⦋0⦌, P (τ.app _ z)) →
      ∀ (s : A ⟶ slice τ) (t : E ⟶ slice (∂Δ[m].ι ≫ τ))
        (sq : CommSq s k (slice.map ∂Δ[m].ι (𝟙 C) (by simp)) t), t ≫ slice.π _ = p → sq.HasLift)
    {c : (coslice (k ≫ p)) _⦋0⦌} (hc : coslice.IsColimit (k ≫ p) c)
    {d : (coslice p) _⦋0⦌} (hd : coslice.IsColimit p d) (hP : P ((coslice.π p).app _ d)) :
    ∃ z, (comma (C.fullEnhancedSubcategory P).ι
      ((coslice.π (k ≫ p)).app _ c)).IsInitialVertex z := by
  -- Among the cocones under `p` with apex satisfying `P`, the colimit cocone is initial.
  have h₁ : ∃ x, ((coslice p).fullEnhancedSubcategory
      (fun x ↦ P ((coslice.π p).app _ x)) : SSet).IsInitialVertex x :=
    ⟨⟨d, (mem_fullEnhancedSubcategory_obj_zero_iff _ _).2 hP⟩,
      fullEnhancedSubcategory.isInitialVertex_of_app _ _ ((coslice.isColimit_iff _).1 hd)⟩
  -- Transfer to the cocones under `k ≫ p`, by the hypothesis on `k`.
  have h₂ : ∃ x, ((coslice (k ≫ p)).fullEnhancedSubcategory
      (fun x ↦ P ((coslice.π (k ≫ p)).app _ x)) : SSet).IsInitialVertex x := by
    refine (exists_isInitialVertex_iff_of_lift
      (coslice.map k (𝟙 C) (by simp) : coslice p ⟶ coslice (k ≫ p)) (fun x ↦ ?_)
        fun n t b w hb ↦ ?_).1 h₁
    · rw [← NatTrans.comp_app_apply, coslice.map_π, Category.comp_id]
    · let sq : CommSq t ∂Δ[n].ι (coslice.map k (𝟙 C) (by simp) : coslice p ⟶ coslice (k ≫ p)) b :=
        ⟨w⟩
      have := coslice.hasLift_of_slice k ∂Δ[n].ι _
        (h n (b ≫ coslice.π _) fun z ↦ by rw [NatTrans.comp_app_apply]; exact hb z) sq rfl
      exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩
  -- Transfer to the cocones under the colimit cocone, and then to the arrows from its apex.
  let r := (coslice.objEquiv c).val
  have h₃ : ∃ x, ((coslice (const ((coslice.π (k ≫ p)).app _ c) : Δ[0] ⟶ C)).fullEnhancedSubcategory
      (fun x ↦ P ((coslice.π _).app _ x)) : SSet).IsInitialVertex x := by
    have hr : join.inr A Δ[0] ≫ r = const ((coslice.π (k ≫ p)).app _ c) := by
      apply yonedaEquiv.injective
      rw [yonedaEquiv_const, coslice.π_app]
    have aux (q : Δ[0] ⟶ C) (hq : join.inr A Δ[0] ≫ r ≫ 𝟙 C = q) :
        (monomorphisms SSet.{u}).rlp (coslice.map (join.inr A Δ[0]) (𝟙 C) hq) := by
      obtain rfl : join.inr A Δ[0] ≫ r = q := by simpa using hq
      exact coslice.rlp_map_inr_stdSimplex_zero r
    exact (exists_isInitialVertex_coslice_iff_of_rlp (p := r) (join.inr A Δ[0])
      (by rw [Category.comp_id, hr]) (aux _ _) P).1
      ((exists_isInitialVertex_coslice_iff_of_rlp _ _
        ((coslice.isColimit_iff_rlp_map_inl _).1 hc) P).2 h₂)
  -- These are the comma quasicategory.
  let S := C.fullEnhancedSubcategory P
  let e := (comma.isPullback S.ι ((coslice.π (k ≫ p)).app _ c)).flip.isoIsPullback _ _
    (Subfunctor.isPullback_fromPreimage S (coslice.π _))
  obtain ⟨y, hy⟩ : ∃ y, (S.preimage (coslice.π (const ((coslice.π (k ≫ p)).app _ c))) :
      SSet).IsInitialVertex y := by
    rw [preimage_fullEnhancedSubcategory]
    exact h₃
  exact ⟨e.inv.app _ y, (isInitialVertex_iff_of_iso e.symm y).2 hy⟩

/-- **Enlarging a diagram without changing its colimit.** If `k : A ⟶ E` lifts, over `p : E ⟶ C`,
against the restrictions of cones `C_{/τ} ⟶ C_{/∂τ}` for all simplices `τ` of `C`, then `p` has a
colimit cocone with the same vertex as any given colimit cocone of `k ≫ p`. -/
theorem exists_isColimit_π_app_eq_of_hasLift [Quasicategory C] (k : A ⟶ E) (p : E ⟶ C)
    (h : ∀ (m : ℕ) (τ : Δ[m] ⟶ C) (s : A ⟶ slice τ) (t : E ⟶ slice (∂Δ[m].ι ≫ τ))
      (sq : CommSq s k (slice.map ∂Δ[m].ι (𝟙 C) (by simp)) t), t ≫ slice.π _ = p → sq.HasLift)
    {c : (coslice (k ≫ p)) _⦋0⦌} (hc : coslice.IsColimit (k ≫ p) c) :
    ∃ d, coslice.IsColimit p d ∧ (coslice.π p).app _ d = (coslice.π (k ≫ p)).app _ c := by
  have hk : (monomorphisms SSet.{u}).rlp
      (coslice.map k (𝟙 C) (by simp) : coslice p ⟶ coslice (k ≫ p)) := by
    rw [← modelCategoryQuillen.llp_rlp_I]
    refine fun _ _ i hi ↦ hi _ ?_
    rintro _ _ _ ⟨n⟩
    exact ⟨fun {_ b} sq ↦ coslice.hasLift_of_slice k ∂Δ[n].ι _ (h n (b ≫ coslice.π _)) sq rfl⟩
  obtain ⟨d, rfl⟩ := exists_app_eq_of_rlp hk c
  refine ⟨d, ?_, ?_⟩
  · rw [coslice.isColimit_iff] at hc ⊢
    exact (isInitialVertex_app_iff_of_rlp_monomorphisms hk d).1 hc
  · rw [← NatTrans.comp_app_apply, coslice.map_π, Category.comp_id]

end SSet
