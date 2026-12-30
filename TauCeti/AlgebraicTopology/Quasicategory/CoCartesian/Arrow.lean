/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Basic
public import TauCeti.AlgebraicTopology.Quasicategory.RelativeInitialVertex
public import TauCeti.AlgebraicTopology.SimplicialSet.WeaklyContractible
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Equivalence
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.HornCriterion
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.HornFilling
import TauCeti.AlgebraicTopology.SimplicialSet.Horn.Boundary

/-!
# CoCartesian edges as relatively initial arrows

Let `p : X ⟶ S` be an inner fibration. An arrow of `X` restricts to its source and to an arrow of
`S`, which gives a map `Fun(Δ[1], X) ⟶ X ×_S Fun(Δ[1], S)` (`SSet.arrowRestriction`). An edge of `X`
is `p`-coCartesian if and only if it is initial over the target of this map
(`SSet.isInitialVertexOver_arrowRestriction_iff`). So results on relatively initial vertices, for
instance their closure under colimits, apply to coCartesian edges.

## Main definitions

* `SSet.arrowRestriction p`: the map `Fun(Δ[1], X) ⟶ X ×_S Fun(Δ[1], S)`.

## Main results

* `SSet.isInitialVertexOver_arrowRestriction_iff`: the characterization of coCartesian edges.

## References

* J. Lurie, *Higher Topos Theory*, §§2.4.1 and 4.3.1.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial

namespace SSet

variable {X S : SSet.{u}}

/-- The boundary case: the lift exists in positive dimensions if the edge at the initial vertex of
the boundary is coCartesian. -/
private lemma exists_lift_boundary (p : X ⟶ S) [InnerFibration p] {n : ℕ}
    (t : Δ[1] ⊗ (∂Δ[n + 1] : SSet) ⟶ X) (b : Δ[n + 1] ⟶ X) (h : Δ[1] ⊗ Δ[n + 1] ⟶ S)
    (h₁ : lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ t = ∂Δ[n + 1].ι ≫ b)
    (h₂ : t ≫ p = _ ◁ ∂Δ[n + 1].ι ≫ h)
    (h₃ : b ≫ p = lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ h)
    (ht : (Edge.mk' (yonedaEquiv
      (lift (𝟙 Δ[1]) (const (boundary.vertex n 0)) ≫ t))).IsCoCartesian p) :
    ∃ l : Δ[1] ⊗ Δ[n + 1] ⟶ X, _ ◁ ∂Δ[n + 1].ι ≫ l = t ∧
      lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ l = b ∧ l ≫ p = h := by
  have hι (T : SSet.{u}) : Λ[1, 0].ι ▷ T = snd _ _ ≫
      lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [whiskerRight_fst, Category.assoc, lift_fst, comp_const]
      rw [horn_one_ι_eq_const, comp_const]
    · rw [whiskerRight_snd, Category.assoc, lift_snd, Category.comp_id]
  have hpush := Subcomplex.unionProd.isPushout Λ[1, 0] ∂Δ[n + 1]
  have hw : Λ[1, 0].ι ▷ _ ≫ t = _ ◁ ∂Δ[n + 1].ι ≫ snd _ _ ≫ b := by
    rw [hι, Category.assoc, h₁, whiskerLeft_snd_assoc]
  let a := hpush.desc t (snd _ _ ≫ b) hw
  let v : (∂Δ[n + 1] : SSet) _⦋0⦌ := ⟨stdSimplex.const (n + 1) 0 _, by
    rw [boundary_obj_eq_univ 0 (n + 1) (by omega)]
    trivial⟩
  have hv : boundary.vertex n 0 = v := Subtype.ext (boundary.vertex_val _ _)
  rw [hv] at ht
  obtain ⟨l, hl₁, hl₂⟩ := prodStdSimplex.exists_lift_unionProd_horn_zero p a h
    (hpush.hom_ext (by simp [a, h₂]) (by
      simp only [a, hpush.inr_desc_assoc, Category.assoc, h₃]
      rw [← Category.assoc, ← hι]
      simp))
    ((Subcomplex.unionProd.ι₁ _ _).app _
      (stdSimplex.edge 1 0 1 (Fin.zero_le _), (∂Δ[n + 1] : SSet).σ 0 v)).property (by
      refine ht.of_edge_eq ?_
      have h₄ := hpush.inl_desc t (snd _ _ ≫ b) hw
      refine .trans ?_ (congrArg (fun q ↦ q.app _
        (stdSimplex.edge 1 0 1 (Fin.zero_le _), (∂Δ[n + 1] : SSet).σ 0 v)) h₄).symm
      refine (yonedaEquiv_comp _ _).trans (congrArg (t.app _) ?_)
      refine Prod.ext (stdSimplex.ext _ _ fun j ↦ ?_) 
        (const_app_one (W := Δ[1]) v (yonedaEquiv (𝟙 Δ[1])))
      fin_cases j <;> rfl)
  refine ⟨l, ?_, ?_, hl₂⟩
  · rw [← Subcomplex.unionProd.ι₁_ι, Category.assoc, hl₁, hpush.inl_desc]
  · have h₄ : Λ[1, 0].ι ▷ _ ≫ l = snd _ _ ≫ b := by
      rw [← Subcomplex.unionProd.ι₂_ι, Category.assoc, hl₁, hpush.inr_desc]
    let x : (Λ[1, 0] : SSet) _⦋0⦌ := yonedaEquiv (horn.ι 0 1 (by decide))
    have h₅ := congrArg (lift (const x) (𝟙 _) ≫ ·) h₄
    rwa [lift_whiskerRight_assoc, horn_one_ι_eq_const, comp_const, lift_snd_assoc,
      Category.id_comp] at h₅

/-- The map `Fun(Δ[1], X) ⟶ X ×_S Fun(Δ[1], S)` which sends an arrow to its source and to its
image in `S`. -/
noncomputable def arrowRestriction (p : X ⟶ S) : (ihom Δ[1]).obj X ⟶
    pullback p (evalAt (stdSimplex.obj₀Equiv.symm 0 : (Δ[1] : SSet.{u}) _⦋0⦌) S) :=
  pullback.lift (evalAt _ X) ((ihom Δ[1]).map p) (ihom_map_evalAt _ p).symm

@[reassoc (attr := simp)]
lemma arrowRestriction_fst (p : X ⟶ S) :
    arrowRestriction p ≫ pullback.fst _ _ = evalAt (stdSimplex.obj₀Equiv.symm 0) X :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
lemma arrowRestriction_snd (p : X ⟶ S) :
    arrowRestriction p ≫ pullback.snd _ _ = (ihom Δ[1]).map p :=
  pullback.lift_snd _ _ _

/-- A coCartesian edge is initial over the pairs of a source and an arrow of the base. -/
lemma Edge.IsCoCartesian.isInitialVertexOver_arrowRestriction {p : X ⟶ S} [InnerFibration p]
    {a : ((ihom Δ[1]).obj X) _⦋0⦌}
    (h : (Edge.mk' (yonedaEquiv (ihomObj₀Equiv _ _ a))).IsCoCartesian p) :
    IsInitialVertexOver (arrowRestriction p) a := by
  rw [isInitialVertexOver_iff]
  intro n t b sq ht
  have h₁ : t ≫ evalAt (stdSimplex.obj₀Equiv.symm 0) X = ∂Δ[n + 1].ι ≫ b ≫ pullback.fst _ _ := by
    rw [← arrowRestriction_fst p, sq.w_assoc]
  have h₂ : t ≫ (ihom Δ[1]).map p = ∂Δ[n + 1].ι ≫ b ≫ pullback.snd _ _ := by
    rw [← arrowRestriction_snd p, sq.w_assoc]
  obtain ⟨l, hl₁, hl₂, hl₃⟩ := exists_lift_boundary p (uncurry t) (b ≫ pullback.fst _ _)
    (uncurry (b ≫ pullback.snd _ _)) (by rw [← h₁, ← curry_evalAt, curry_uncurry])
    (by rw [← uncurry_natural_right, h₂, uncurry_natural_left])
    (by rw [← curry_evalAt, curry_uncurry, Category.assoc, pullback.condition, Category.assoc])
    (by rwa [← ihomObj₀Equiv_app, ht])
  refine ⟨⟨⟨curry l, ?_, pullback.hom_ext ?_ ?_⟩⟩⟩
  · rw [← curry_natural_left, hl₁, curry_uncurry]
  · rw [Category.assoc, arrowRestriction_fst, curry_evalAt, hl₂]
  · rw [Category.assoc, arrowRestriction_snd, ← curry_natural_right, hl₃, curry_uncurry]

/-- The contraction of a simplex to its initial vertex restricts to the horn at this vertex. -/
private lemma exists_horn_contraction (n : ℕ) : ∃ k : (Λ[n + 1, 0] : SSet.{u}) ⊗ Δ[1] ⟶ Λ[n + 1, 0],
    k ≫ Λ[n + 1, 0].ι = Λ[n + 1, 0].ι ▷ _ ≫ (stdSimplex.contraction (n + 1)).h := by
  refine ⟨Subcomplex.lift (Λ[n + 1, 0].ι ▷ _ ≫ (stdSimplex.contraction (n + 1)).h) ?_, rfl⟩
  rintro ⟨⟨d⟩⟩ _ ⟨⟨x, t⟩, rfl⟩
  obtain ⟨j, hj, hx⟩ := (mem_horn_iff_notMem_range _ _).1 x.property
  refine (mem_horn_iff_notMem_range _ _).2 ⟨j, hj, ?_⟩
  rintro ⟨m, hm⟩
  have hm' : (if t m = 0 then 0 else x.val m) = j :=
    (stdSimplex.contraction_h_app_apply (x.val, t) m).symm.trans hm
  split_ifs at hm'
  · exact hj hm'.symm
  · exact hx ⟨m, hm'⟩

/-- An edge which is initial over the pairs of a source and an arrow of the base is
coCartesian. -/
theorem Edge.isCoCartesian_of_isInitialVertexOver_arrowRestriction [S.Quasicategory] {p : X ⟶ S}
    [InnerFibration p] {x y : X _⦋0⦌} (e : Edge x y)
    (h : IsInitialVertexOver (arrowRestriction p)
      ((ihomObj₀Equiv _ _).symm (yonedaEquiv.symm e.edge))) : e.IsCoCartesian p := by
  refine Edge.isCoCartesian_of_hornFilling_zero e p fun n σ₀ τ hσ₀ hτ ↦ ?_
  obtain ⟨k, hk⟩ := exists_horn_contraction (n + 1)
  have hk₀ : ι₀ ≫ k = const (horn.vertex (n + 1) 0) := by
    rw [← cancel_mono (Subcomplex.ι _), Category.assoc, hk, ι₀_comp_assoc, Homotopy.h₀,
      comp_const, const_comp]
    exact congrArg const (horn.vertex_val _ _).symm
  have hk₁ : ι₁ ≫ k = 𝟙 _ := by
    rw [← cancel_mono (Subcomplex.ι _), Category.assoc, hk, ι₁_comp_assoc, Homotopy.h₁,
      Category.comp_id, Category.id_comp]
  have hι₀ (A : SSet.{u}) : lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 A) ≫ (β_ _ _).hom = ι₀ := by
    rw [lift_braiding_hom]
    rfl
  have hι₁ (A : SSet.{u}) : lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 A) ≫ (β_ _ _).hom = ι₁ := by
    rw [lift_braiding_hom]
    rfl
  let c : (Λ[n + 2, 0] : SSet) ⟶ (ihom Δ[1]).obj X := curry ((β_ _ _).hom ≫ k ≫ σ₀)
  let d : Δ[n + 2] ⟶ pullback p (evalAt (stdSimplex.obj₀Equiv.symm 0 : (Δ[1] : SSet.{u}) _⦋0⦌) S) :=
    pullback.lift (const (σ₀.app _ (horn.vertex (n + 1) 0)))
      (curry ((β_ _ _).hom ≫ (stdSimplex.contraction (n + 2)).h ≫ τ)) (by
        rw [curry_evalAt, reassoc_of% hι₀, Homotopy.h₀_assoc, const_comp, const_comp,
          ← NatTrans.comp_app_apply, hτ]
        exact congrArg (fun v ↦ const (τ.app _ v)) (horn.vertex_val _ _))
  have hcd : c ≫ arrowRestriction p = Λ[n + 2, 0].ι ≫ d := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, arrowRestriction_fst, pullback.lift_fst, curry_evalAt,
        reassoc_of% hι₀, reassoc_of% hk₀, const_comp, comp_const]
    · rw [Category.assoc, Category.assoc, arrowRestriction_snd, pullback.lift_snd,
        ← curry_natural_right, ← curry_natural_left, Category.assoc, Category.assoc, hτ,
        reassoc_of% hk, BraidedCategory.braiding_naturality_right_assoc]
  have hc (z : (Λ[n + 2, 0] : SSet.{u}) _⦋0⦌) : ihomObj₀Equiv _ _ (c.app _ z) =
      lift (const z) (𝟙 _) ≫ k ≫ σ₀ := by
    rw [ihomObj₀Equiv_app, uncurry_curry, lift_braiding_hom_assoc]
  rw [isInitialVertexOver_iff] at h
  obtain ⟨⟨⟨l, hl, hl'⟩⟩⟩ := h
    (t := boundary.toHorn 0 ≫ c) (b := stdSimplex.δ 0 ≫ d) ⟨by rw [Category.assoc, hcd, boundary.toHorn_ι_assoc]⟩ (by
      apply (ihomObj₀Equiv _ _).injective
      rw [NatTrans.comp_app_apply, hc, Equiv.apply_symm_apply]
      apply yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, ← hσ₀, ← Category.assoc, yonedaEquiv_comp]
      refine congrArg _ (Subtype.ext ?_)
      change Λ[n + 2, 0].ι.app _ (yonedaEquiv _) = _
      rw [← yonedaEquiv_comp, Category.assoc, hk, lift_whiskerRight_assoc, const_comp]
      refine stdSimplex.ext _ _ fun j ↦ ?_
      have hv : Λ[n + 2, 0].ι.app _ ((boundary.toHorn 0).app _ (boundary.vertex.{u} n 0)) =
          stdSimplex.obj₀Equiv.symm 1 := by
        rw [← NatTrans.comp_app_apply, boundary.toHorn_ι]
        change (stdSimplex.δ 0).app _ (boundary.vertex n 0).val = _
        rw [boundary.vertex_val]
        ext j
        fin_cases j
        rfl
      have hv' := congrArg (fun v ↦ yonedaEquiv (lift (const v) (𝟙 Δ[1]) ≫
        (stdSimplex.contraction (n + 2)).h) j) hv
      refine hv'.trans ((stdSimplex.contraction_h_app_apply (_, _) j).trans ?_)
      fin_cases j <;> rfl)
  obtain ⟨t, ht, ht'⟩ := horn.exists_extension_boundary_zero c l hl.symm
  have : X.Quasicategory := quasicategory_of_innerFibration p
  have h₀ : IsInitialVertexOver (arrowRestriction p) (t.app _ (boundary.vertex _ 0)) := by
    refine Edge.IsCoCartesian.isInitialVertexOver_arrowRestriction ?_
    have ht₀ : t.app _ (boundary.vertex _ 0) = c.app _ (horn.vertex _ 0) := by
      rw [← ht]
      exact congrArg _ (Subtype.ext ((boundary.vertex_val _ _).trans (horn.vertex_val _ _).symm))
    rw [ht₀, hc]
    refine ((Edge.isEquivalence_id (σ₀.app _ (horn.vertex (n + 1) 0))).isCoCartesian p).of_edge_eq ?_
    have hk₂ : lift (const (horn.vertex (n + 1) 0)) (𝟙 Δ[1]) ≫ k = const (horn.vertex _ 0) := by
      rw [← cancel_mono (Subcomplex.ι _), Category.assoc, hk, lift_whiskerRight_assoc, const_comp]
      refine .trans ?_ ((stdSimplex.lift_const_zero_contraction_h (n + 2) (𝟙 Δ[1])).trans ?_)
      · exact congrArg (fun v ↦ lift (const v) (𝟙 _) ≫ (stdSimplex.contraction (n + 2)).h)
          (horn.vertex_val _ _)
      · exact congrArg const (horn.vertex_val _ _).symm
    rw [reassoc_of% hk₂, const_comp, Edge.id_edge, σ_zero_eq_yonedaEquiv_const, Edge.mk'_edge]
  rw [isInitialVertexOver_iff] at h₀
  obtain ⟨⟨⟨L, hL, hL'⟩⟩⟩ := h₀ (t := t) (b := d) ⟨by
    refine boundary.hom_ext fun j ↦ ?_
    rw [boundary.ι_ι_assoc]
    obtain rfl | hj := eq_or_ne j 0
    · rw [reassoc_of% ht', hl']
    · have : horn.ι 0 j hj ≫ Subcomplex.homOfLE (horn_le_boundary.{u} 0) = boundary.ι j := by
        rw [← cancel_mono (Subcomplex.ι _)]
        simp
      rw [← this, Category.assoc, reassoc_of% ht, hcd, horn.ι_ι_assoc]⟩ rfl
  refine ⟨L ≫ evalAt (stdSimplex.obj₀Equiv.symm 1) X, ?_, ?_⟩
  · have : Λ[n + 2, 0].ι = Subcomplex.homOfLE (horn_le_boundary.{u} 0) ≫ ∂Δ[n + 2].ι := by simp
    rw [this, Category.assoc, reassoc_of% hL, reassoc_of% ht, curry_evalAt, reassoc_of% hι₁,
      reassoc_of% hk₁]
  · have := hL' =≫ pullback.snd _ _
    rw [Category.assoc, arrowRestriction_snd, pullback.lift_snd] at this
    rw [Category.assoc, ← ihom_map_evalAt, reassoc_of% this, curry_evalAt, reassoc_of% hι₁,
      Homotopy.h₁_assoc, Category.id_comp]

/-- **An edge is coCartesian if and only if it is initial over the pairs of a source and an arrow
of the base.** -/
theorem isInitialVertexOver_arrowRestriction_iff [S.Quasicategory] {p : X ⟶ S} [InnerFibration p]
    (a : ((ihom Δ[1]).obj X) _⦋0⦌) : IsInitialVertexOver (arrowRestriction p) a ↔
      (Edge.mk' (yonedaEquiv (ihomObj₀Equiv _ _ a))).IsCoCartesian p := by
  refine ⟨fun h ↦ Edge.isCoCartesian_of_isInitialVertexOver_arrowRestriction _ ?_,
    fun h ↦ h.isInitialVertexOver_arrowRestriction⟩
  rwa [Edge.mk'_edge, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

end SSet
