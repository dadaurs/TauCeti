/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Basic
public import TauCeti.AlgebraicTopology.Quasicategory.MappingSpace.Precomposition
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.HornCriterion
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.HornFilling
import TauCeti.AlgebraicTopology.Quasicategory.FullSubcategory
import TauCeti.AlgebraicTopology.Quasicategory.MappingSpace.HornFilling
import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.TrivialFibration

/-!
# CoCartesian edges over a simplex

Let `p : E ⟶ Δ[k]` be an inner fibration and `e : x ⟶ y` a `p`-coCartesian edge. A vertex `z` of `E`
whose image is at least that of `y` sees `e` as an equivalence: precomposition with `e` is a weak
homotopy equivalence `Hom(y, z) ⟶ Hom(x, z)`, since the mapping spaces of `Δ[k]` involved are
points. Conversely, let `p : E ⟶ S` be an inner fibration over any simplicial set. An edge `e` of
`E` is `p`-coCartesian as soon as this holds after pulling `p` back along every simplex of `S` whose
first edge is `p e`, for `z` over the last vertex.

Together these statements test coCartesian edges on mapping spaces of quasicategories, without any
assumption on the base. They are used to transport coCartesian edges along adjunctions relative to a
base.

## Main results

* `SSet.Edge.IsCoCartesian.isWeakHomotopyEquivalence_precomp`: precomposition with a coCartesian
  edge over a simplex.
* `SSet.Edge.isCoCartesian_of_forall_isWeakHomotopyEquivalence_precomp`: the criterion.

## References

* J. Lurie, *Higher Topos Theory*, Proposition 2.4.4.3.
-/

public section

open CategoryTheory Limits MorphismProperty Simplicial

universe u

namespace SSet

/-- A cocone in `Δ[k]` on the edge from `a` to `b`, constant at the vertex `c`. -/
private lemma exists_join_stdSimplex {k : ℕ} (L : SSet.{u}) (σ : Δ[1] ⟶ (Δ[k] : SSet.{u}))
    (c : Fin (k + 1)) (hc : yonedaEquiv σ 1 ≤ c) :
    ∃ τ : join Δ[1] L ⟶ Δ[k], join.inl _ _ ≫ τ = σ ∧
      join.inr _ _ ≫ τ = const (stdSimplex.obj₀Equiv.symm c) := by
  have h01 : yonedaEquiv σ 0 ≤ yonedaEquiv σ 1 := stdSimplex.monotone_apply _ (Fin.zero_le _)
  let f : Fin 3 →o Fin (k + 1) := ⟨![yonedaEquiv σ 0, yonedaEquiv σ 1, c], by
    refine Fin.monotone_iff_le_succ.2 fun i ↦ ?_
    fin_cases i
    · exact h01
    · exact hc⟩
  let s : Δ[2] ⟶ (Δ[k] : SSet.{u}) := stdSimplex.map (SimplexCategory.mkHom f)
  refine ⟨join.map (𝟙 _) (stdSimplex.isTerminalObj₀.from L) ≫ (join.stdSimplexIso 1 0).hom ≫ s,
    ?_, ?_⟩
  · rw [join.inl_map_assoc, Category.id_comp]
    refine yonedaEquiv.injective (stdSimplex.ext _ _ fun j ↦ ?_)
    rw [← Category.assoc, stdSimplex.yonedaEquiv_comp_apply]
    refine (congrArg _ (join.yonedaEquiv_inl_comp_stdSimplexIso_hom j)).trans ?_
    fin_cases j <;> rfl
  · rw [join.inr_map_assoc]
    have : join.inr Δ[1] Δ[0] ≫ (join.stdSimplexIso 1 0).hom ≫ s =
        const (stdSimplex.obj₀Equiv.symm c) := by
      refine yonedaEquiv.injective (stdSimplex.ext _ _ fun j ↦ ?_)
      rw [← Category.assoc, stdSimplex.yonedaEquiv_comp_apply]
      refine (congrArg _ (join.yonedaEquiv_inr_comp_stdSimplexIso_hom j)).trans ?_
      fin_cases j
      rfl
    rw [this, comp_const]

variable {E S : SSet.{u}} {x y : E _⦋0⦌}

/-- Filling a horn along a coCartesian initial edge, with the horn written as the pushout-join
`(Λ[1, 0] ⋆ Δ[m]) ∪ (Δ[1] ⋆ ∂Δ[m])`. -/
private lemma exists_lift_unionJoin (p : E ⟶ S) (m : ℕ)
    (t : (Subcomplex.unionJoin Λ[1, 0] ∂Δ[m] : SSet.{u}) ⟶ E) (e : E.Edge x y)
    (hp : e.IsCoCartesian p)
    (he : yonedaEquiv (join.inl _ _ ≫ Subcomplex.unionJoin.ι₂ Λ[1, 0] ∂Δ[m] ≫ t) = e.edge)
    (τ : Δ[1].join Δ[m] ⟶ S) (hτ : t ≫ p = (Subcomplex.unionJoin Λ[1, 0] ∂Δ[m]).ι ≫ τ) :
    ∃ T : Δ[1].join Δ[m] ⟶ E, (Subcomplex.unionJoin Λ[1, 0] ∂Δ[m]).ι ≫ T = t ∧ T ≫ p = τ := by
  suffices ∀ N (_ : N = m + 2) (H : Finset.card {(0 : Fin (N + 1)), 0, 1} ≤ N)
      (σ₀ : (Λ[N, 0] : SSet.{u}) ⟶ E) (τ : Δ[N] ⟶ S),
      σ₀.app _ (horn.edge N 0 0 1 (Fin.zero_le _) H) = e.edge → σ₀ ≫ p = Λ[N, 0].ι ≫ τ →
        ∃ σ : Δ[N] ⟶ E, Λ[N, 0].ι ≫ σ = σ₀ ∧ σ ≫ p = τ by
    let J := join.stdSimplexIso.{u} 1 m
    have hU : (Subcomplex.unionJoin Λ[1, 0] ∂Δ[m]).preimage J.inv = Λ[1 + m + 1, 0] := by
      rw [join.preimage_unionJoin_horn_boundary m one_ne_zero 0, Fin.castLE_zero]
    let I := Subcomplex.isoOfPreimageEq J hU
    have H : Finset.card ({0, 0, 1} : Finset (Fin (1 + m + 1 + 1))) ≤ 1 + m + 1 := by
      rw [Finset.insert_eq_of_mem (by simp)]
      exact Finset.card_le_two.trans (by omega)
    have hedge : yonedaEquiv (join.inl _ _ ≫ Subcomplex.unionJoin.ι₂ Λ[1, 0] ∂Δ[m] ≫ I.hom) =
        horn.edge (1 + m + 1) 0 0 1 (Fin.zero_le _) H := by
      refine injective_of_mono (Subcomplex.ι.{u} Λ[1 + m + 1, 0] |>.app _) ?_
      rw [← yonedaEquiv_comp, Category.assoc, Category.assoc, Subcomplex.isoOfPreimageEq_hom_ι J hU,
        Subcomplex.unionJoin.ι₂_ι_assoc, join.inl_map_assoc, Category.id_comp]
      exact join.yonedaEquiv_inl_comp_stdSimplexIso_hom_eq_edge m
    obtain ⟨σ, hσ, hσp⟩ := this (1 + m + 1) (by omega) H (I.inv ≫ t) (J.inv ≫ τ)
      (by rw [← he, ← hedge, ← yonedaEquiv_comp, Category.assoc, Category.assoc,
        I.hom_inv_id_assoc])
      (by rw [Category.assoc, hτ, ← Subcomplex.isoOfPreimageEq_inv_ι_assoc J hU])
    refine ⟨J.hom ≫ σ, ?_, by rw [Category.assoc, hσp, J.hom_inv_id_assoc]⟩
    rw [← Subcomplex.isoOfPreimageEq_hom_ι_assoc J hU, hσ, I.hom_inv_id_assoc]
  rintro N rfl H σ₀ τ h₁ h₂
  exact hp.exists_lift_horn_zero σ₀ h₁ τ h₂

/-- **CoCartesian edges over a simplex and mapping spaces.** Let `p : E ⟶ Δ[k]` be an inner
fibration and `e : x ⟶ y` a `p`-coCartesian edge. For a vertex `z` with `p y ≤ p z`, precomposition
with `e` is a weak homotopy equivalence `Hom(y, z) ⟶ Hom(x, z)`. -/
theorem Edge.IsCoCartesian.isWeakHomotopyEquivalence_precomp [E.Quasicategory] {k : ℕ}
    {p : E ⟶ Δ[k]} {e : E.Edge x y} (he : e.IsCoCartesian p) (z : E _⦋0⦌)
    (hz : stdSimplex.obj₀Equiv (p.app _ y) ≤ stdSimplex.obj₀Equiv (p.app _ z)) :
    IsWeakHomotopyEquivalence (rightMappingSpace.precomp z e) := by
  let s : Δ[1] ⟶ E := yonedaEquiv.symm e.edge
  let q : coslice s ⟶ coslice (Λ[1, 0].ι ≫ s) := coslice.map Λ[1, 0].ι (𝟙 E) (by simp)
  have hq : q ≫ coslice.π _ = coslice.π s := by rw [coslice.map_π, Category.comp_id]
  have hrlp : (monomorphisms SSet.{u}).rlp (fiber.map q hq z) := by
    intro A B i hi
    have : Mono i := hi
    refine ⟨fun {t b} sq ↦ ?_⟩
    suffices ∃ l, i ≫ l = t ∧ l ≫ fiber.map q hq z = b by
      obtain ⟨l, h₁, h₂⟩ := this
      exact ⟨⟨l, h₁, h₂⟩⟩
    refine exists_lift_of_forall_boundary _ (fun _ ↦ True) (fun m a b w _ ↦ ?_) i t b sq.w
      fun _ ↦ trivial
    -- The lifting problem is a horn `(Λ[1, 0] ⋆ Δ[m]) ∪ (Δ[1] ⋆ ∂Δ[m]) ⟶ E`.
    let a' := coslice.homEquiv (a ≫ (fiber _ z).ι)
    let b' := coslice.homEquiv (b ≫ (fiber _ z).ι)
    have ha' : join.inr _ _ ≫ a'.val = const z := by
      rw [← coslice.comp_π, Category.assoc, fiber.ι_comp, comp_const]
    have hb' : join.inr _ _ ≫ b'.val = const z := by
      rw [← coslice.comp_π, Category.assoc, fiber.ι_comp, comp_const]
    have hw : join.map (𝟙 _) ∂Δ[m].ι ≫ b'.val = join.map Λ[1, 0].ι (𝟙 _) ≫ a'.val := by
      have h₁ : (a ≫ (fiber _ z).ι) ≫ q = ∂Δ[m].ι ≫ b ≫ (fiber _ z).ι := by
        rw [Category.assoc, ← fiber.map_ι q hq z, reassoc_of% w]
      have h₂ := congrArg (fun f ↦ (coslice.homEquiv f).val) h₁
      beta_reduce at h₂
      rw [coslice.homEquiv_comp_map_coe, Category.comp_id,
        coslice.homEquiv_comp_coe ∂Δ[m].ι] at h₂
      exact h₂.symm
    have hpush := Subcomplex.unionJoin.isPushout Λ[1, 0] ∂Δ[m]
    let t := hpush.desc b'.val a'.val hw
    obtain ⟨τ, hτl, hτr⟩ := exists_join_stdSimplex Δ[m] (s ≫ p)
      (stdSimplex.obj₀Equiv (p.app _ z)) (by
        refine le_of_eq_of_le ?_ hz
        rw [yonedaEquiv_comp, Equiv.apply_symm_apply]
        refine Eq.trans ?_ (congrArg (fun v : E _⦋0⦌ ↦ p.app (.op ⦋0⦌) v 0) e.tgt_eq)
        rw [δ_naturality_apply, stdSimplex.δ_apply]
        rfl)
    obtain ⟨T, hT, -⟩ := exists_lift_unionJoin p m t e he (by
        rw [hpush.inr_desc]
        exact (congrArg _ a'.property).trans (yonedaEquiv.apply_symm_apply _)) τ (by
        refine hpush.hom_ext ?_ ?_
        · rw [hpush.inl_desc_assoc, Subcomplex.unionJoin.ι₁_ι_assoc]
          refine join.hom_ext_stdSimplex ?_ ?_
          · rw [join.inl_map_assoc, hτl, ← Category.assoc, b'.property, Category.assoc]
          · rw [join.inr_map_assoc, hτr, ← Category.assoc, hb', Category.id_comp,
              Equiv.symm_apply_apply, const_comp]
        · rw [hpush.inr_desc_assoc, Subcomplex.unionJoin.ι₂_ι_assoc]
          refine join.hom_ext_stdSimplex ?_ ?_
          · rw [join.inl_map_assoc, hτl, ← Category.assoc, a'.property, Category.id_comp]
          · rw [join.inr_map_assoc, hτr, ← Category.assoc, ha',
              Equiv.symm_apply_apply, const_comp, comp_const])
    have hT₁ : join.map Λ[1, 0].ι (𝟙 _) ≫ T = b'.val := by
      rw [← Subcomplex.unionJoin.ι₁_ι_assoc, hT, hpush.inl_desc]
    have hT₂ : join.map (𝟙 _) ∂Δ[m].ι ≫ T = a'.val := by
      rw [← Subcomplex.unionJoin.ι₂_ι_assoc, hT, hpush.inr_desc]
    let l : Δ[m] ⟶ coslice s := coslice.homEquiv.symm ⟨T, by
      rw [← a'.property, ← hT₂, join.inl_map_assoc, Category.id_comp]⟩
    refine ⟨fiber.lift l _ z ?_, ?_, ?_⟩
    · rw [coslice.comp_π, Equiv.apply_symm_apply]
      refine Eq.trans ?_ hb'
      rw [← hT₁]
      exact ((join.inr_map_assoc _ _ _).trans (Category.id_comp _)).symm
    · rw [← cancel_mono (fiber _ z).ι, Category.assoc, fiber.lift_ι]
      refine coslice.hom_ext ?_
      rw [coslice.homEquiv_comp_coe, Equiv.apply_symm_apply, hT₂]
    · rw [← cancel_mono (fiber _ z).ι, Category.assoc, fiber.map_ι, fiber.lift_ι_assoc]
      refine coslice.hom_ext ?_
      rw [coslice.homEquiv_comp_map_coe, Category.comp_id, Equiv.apply_symm_apply, hT₁]
  exact (coslice.isWeakHomotopyEquivalence_fiber_map_horn_one_zero_iff s z e
    (yonedaEquiv.apply_symm_apply _)).1 (isWeakHomotopyEquivalence_of_rlp_monomorphisms hrlp)

/-- **The mapping space criterion for coCartesian edges, on simplices of the base.** Let
`p : E ⟶ S` be an inner fibration and `e : x ⟶ y` an edge of `E`. Suppose that for each simplex
`τ : Δ[n + 2] ⟶ S` whose edge from `0` to `1` is `p e`, and each vertex `z` of `E ×_S Δ[n + 2]` over
the last vertex, precomposition with the edge of `E ×_S Δ[n + 2]` given by `e` is a weak homotopy
equivalence on mapping spaces to `z`. Then `e` is `p`-coCartesian. -/
theorem Edge.isCoCartesian_of_forall_isWeakHomotopyEquivalence_precomp (p : E ⟶ S)
    [InnerFibration p] (e : E.Edge x y)
    (H : ∀ (n : ℕ) (τ : Δ[n + 2] ⟶ S) (x' y' z : (pullback p τ) _⦋0⦌) (e' : Edge x' y'),
      (e'.map (pullback.fst p τ)).edge = e.edge →
      (e'.map (pullback.snd p τ)).edge = stdSimplex.edge (n + 2) 0 1 (Fin.zero_le _) →
      (pullback.snd p τ).app _ z = stdSimplex.obj₀Equiv.symm (Fin.last _) →
      ∀ _ : (pullback p τ).Quasicategory,
        IsWeakHomotopyEquivalence (rightMappingSpace.precomp z e')) :
    e.IsCoCartesian p := by
  refine isCoCartesian_of_hornFilling_zero e p fun n σ₀ τ hσ hτ ↦ ?_
  have : InnerFibration (pullback.snd p τ) :=
    InnerFibration.of_isPullback (IsPullback.of_hasPullback p τ)
  have : (pullback p τ).Quasicategory := quasicategory_of_innerFibration (pullback.snd p τ)
  let σ' : (Λ[n + 2, 0] : SSet) ⟶ pullback p τ := pullback.lift σ₀ Λ[n + 2, 0].ι hτ
  let w : (Λ[n + 2, 0] : SSet.{u}) _⦋0⦌ := horn.const n 0 (Fin.last _) (.op ⦋0⦌)
  let e' := Edge.mk' (σ'.app _ (horn.edge (n + 2) 0 0 1 (Fin.zero_le _) (by simp)))
  obtain ⟨σ, h⟩ := exists_extension_horn_zero_of_precomp σ' (z := σ'.app _ w) e' rfl
    (fun v hv ↦ congrArg _ (Subtype.ext hv))
    (H n τ _ _ _ e' (by
      change (σ' ≫ pullback.fst p τ).app _ _ = _
      rw [pullback.lift_fst]
      exact hσ) (by
      change (σ' ≫ pullback.snd p τ).app _ _ = _
      rw [pullback.lift_snd]
      rfl) (by
      change (σ' ≫ pullback.snd p τ).app _ w = _
      rw [pullback.lift_snd]
      rfl) this)
  have hid : σ ≫ pullback.snd p τ = 𝟙 _ := by
    refine stdSimplex.hom_ext fun v ↦ ?_
    obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
    have hv : Λ[n + 2, 0].ι.app _ (horn.const n 0 j (.op ⦋0⦌)) = stdSimplex.obj₀Equiv.symm j := rfl
    rw [← hv, ← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, ← Category.assoc, ← h,
      pullback.lift_snd, Category.comp_id]
  refine ⟨σ ≫ pullback.fst p τ, ?_, ?_⟩
  · rw [← Category.assoc, ← h, pullback.lift_fst]
  · rw [Category.assoc, pullback.condition, ← Category.assoc, hid, Category.id_comp]

end SSet
