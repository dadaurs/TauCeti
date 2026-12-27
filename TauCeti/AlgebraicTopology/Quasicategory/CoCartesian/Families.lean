/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Basic
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.HornFilling
import TauCeti.AlgebraicTopology.Quasicategory.FullSubcategory
import TauCeti.AlgebraicTopology.SimplicialSet.WeaklyContractible
import TauCeti.AlgebraicTopology.SimplicialSet.Homotopy.OfEdge

/-!
# CoCartesian lifts of homotopies

Let `p : X ⟶ S` be a coCartesian fibration. A homotopy `K × Δ[1] ⟶ S` whose initial map lifts to a
map `K ⟶ X` lifts to a homotopy `K × Δ[1] ⟶ X` with this initial map, all of whose edges
`{x} × Δ[1]` are `p`-coCartesian. For a constant homotopy on a fibre this is the existence of the
functor of fibres associated to an edge of `S`.

For the proof, the edges of `X` are compared with the pairs of a vertex of `X` and an edge of `S`
starting at its image. The lifting problems of the boundary of a simplex of positive dimension
against this comparison map can be solved if the edges at the vertices are coCartesian.

## Main results

* `SSet.CoCartesianFibration.exists_lift_homotopy`: the existence of coCartesian lifts.
* `SSet.CoCartesianFibration.exists_transport`: the existence of transports of the fibres.

## References

* J. Lurie, *Higher Topos Theory*, Propositions 3.1.1.6 and 3.1.2.1 and §2.4.1 (dually).
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial

namespace SSet

variable {X S : SSet.{u}}

/-- The boundary case: the lift exists in positive dimensions if the edges at the vertices of the
boundary are coCartesian. -/
private lemma exists_lift_boundary (p : X ⟶ S) [InnerFibration p] {n : ℕ}
    (t : Δ[1] ⊗ (∂Δ[n + 1] : SSet) ⟶ X) (b : Δ[n + 1] ⟶ X) (h : Δ[1] ⊗ Δ[n + 1] ⟶ S)
    (h₁ : lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ t = ∂Δ[n + 1].ι ≫ b)
    (h₂ : t ≫ p = _ ◁ ∂Δ[n + 1].ι ≫ h)
    (h₃ : b ≫ p = lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ h)
    (ht : ∀ v, (Edge.mk' (yonedaEquiv (lift (𝟙 Δ[1]) (const v) ≫ t))).IsCoCartesian p) :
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
  obtain ⟨l, hl₁, hl₂⟩ := prodStdSimplex.exists_lift_unionProd_horn_zero p a h
    (hpush.hom_ext (by simp [a, h₂]) (by
      simp only [a, hpush.inr_desc_assoc, Category.assoc, h₃]
      rw [← Category.assoc, ← hι]
      simp))
    ((Subcomplex.unionProd.ι₁ _ _).app _
      (stdSimplex.edge 1 0 1 (Fin.zero_le _), (∂Δ[n + 1] : SSet).σ 0 v)).property (by
      refine (ht v).of_edge_eq ?_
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

/-- **CoCartesian lifts of homotopies.** Let `p : X ⟶ S` be a coCartesian fibration. A homotopy
`h : K × Δ[1] ⟶ S` whose initial map lifts to `f : K ⟶ X` lifts to a homotopy with initial map `f`
whose edges `{x} × Δ[1]` are all `p`-coCartesian. -/
theorem CoCartesianFibration.exists_lift_homotopy (p : X ⟶ S) [CoCartesianFibration p]
    {K : SSet.{u}} (f : K ⟶ X) (h : K ⊗ Δ[1] ⟶ S) (hf : ι₀ ≫ h = f ≫ p) :
    ∃ H : K ⊗ Δ[1] ⟶ X, ι₀ ≫ H = f ∧ H ≫ p = h ∧
      ∀ x, (Edge.mk' (yonedaEquiv (lift (const x) (𝟙 Δ[1]) ≫ H))).IsCoCartesian p := by
  let z : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let ρ : (ihom Δ[1]).obj X ⟶ pullback p (evalAt z S) :=
    pullback.lift (evalAt z X) ((ihom Δ[1]).map p) (ihom_map_evalAt z p).symm
  let Q (x : ((ihom Δ[1]).obj X) _⦋0⦌) : Prop :=
    (Edge.mk' (yonedaEquiv (ihomObj₀Equiv _ _ x))).IsCoCartesian p
  let b : K ⟶ pullback p (evalAt z S) := pullback.lift f (curry ((β_ _ _).hom ≫ h)) (by
    rw [curry_evalAt, ← hf, ← Category.assoc]
    congr 1)
  have hρ (n : ℕ) (t : (∂Δ[n + 1] : SSet) ⟶ (ihom Δ[1]).obj X)
      (b : Δ[n + 1] ⟶ pullback p (evalAt z S)) (hw : t ≫ ρ = ∂Δ[n + 1].ι ≫ b)
      (ht : ∀ v, Q (t.app _ v)) : ∃ l, ∂Δ[n + 1].ι ≫ l = t ∧ l ≫ ρ = b := by
    have h₁ : t ≫ evalAt z X = ∂Δ[n + 1].ι ≫ b ≫ pullback.fst _ _ := by
      have := congrArg (· ≫ pullback.fst _ _) hw
      simpa [ρ] using this
    have h₂ : t ≫ (ihom Δ[1]).map p = ∂Δ[n + 1].ι ≫ b ≫ pullback.snd _ _ := by
      have := congrArg (· ≫ pullback.snd _ _) hw
      simpa [ρ] using this
    obtain ⟨l, hl₁, hl₂, hl₃⟩ := exists_lift_boundary p (uncurry t) (b ≫ pullback.fst _ _)
      (uncurry (b ≫ pullback.snd _ _)) (by rw [← h₁, ← curry_evalAt, curry_uncurry])
      (by rw [← uncurry_natural_right, h₂, uncurry_natural_left])
      (by rw [← curry_evalAt, curry_uncurry, Category.assoc, pullback.condition, Category.assoc])
      fun v ↦ by
        rw [← ihomObj₀Equiv_app]
        exact ht v
    refine ⟨curry l, ?_, pullback.hom_ext ?_ ?_⟩
    · rw [← curry_natural_left, hl₁, curry_uncurry]
    · rw [Category.assoc, pullback.lift_fst, curry_evalAt, hl₂]
    · rw [Category.assoc, pullback.lift_snd, ← curry_natural_right, hl₃, curry_uncurry]
  have hb (x : K _⦋0⦌) : ∃ a, Q a ∧ ρ.app _ a = b.app _ x := by
    let e := yonedaEquiv (lift (const x) (𝟙 Δ[1]) ≫ h)
    have he : S.δ 1 e = p.app _ (f.app _ x) := by
      have hx : (const x : Δ[0] ⟶ K) ≫ ι₀ =
          stdSimplex.δ 1 ≫ lift (const x) (𝟙 Δ[1]) :=
        CartesianMonoidalCategory.hom_ext _ _ (by simp [comp_const, -const_comp])
          (by simp [comp_const, stdSimplex.δ_one_eq_const, -const_comp])
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← reassoc_of% hx, hf, const_comp,
        yonedaEquiv_const]
      rfl
    obtain ⟨y, g, hg, hge⟩ := CoCartesianFibration.exists_isCoCartesian_lift (p := p)
      (x := f.app _ x) (Edge.mk e he rfl)
    refine ⟨(ihomObj₀Equiv _ _).symm (yonedaEquiv.symm g.edge), ?_, ?_⟩
    · refine hg.of_edge_eq ?_
      rw [Edge.mk'_edge, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    · refine yonedaEquiv.symm.injective (pullback.hom_ext ?_ ?_)
      · rw [← yonedaEquiv_symm_comp, ← yonedaEquiv_symm_comp, Category.assoc, Category.assoc,
          pullback.lift_fst, pullback.lift_fst, yonedaEquiv_symm_comp, yonedaEquiv_symm_comp,
          evalAt_app_ihomObj₀Equiv_symm]
        exact congrArg _ g.yonedaEquiv_symm_edge_app_zero
      · rw [← yonedaEquiv_symm_comp, ← yonedaEquiv_symm_comp, Category.assoc, Category.assoc,
          pullback.lift_snd, pullback.lift_snd, yonedaEquiv_symm_comp, yonedaEquiv_symm_comp]
        refine congrArg _ ((ihomObj₀Equiv _ _).injective ?_)
        rw [ihomObj₀Equiv_ihom_map_app, ihomObj₀Equiv_app, uncurry_curry, Equiv.apply_symm_apply]
        have h₁ := congrArg yonedaEquiv.symm hge
        rw [Edge.map_edge, ← yonedaEquiv_symm_comp] at h₁
        refine h₁.trans ((Equiv.symm_apply_apply _ _).trans ?_)
        rw [← Category.assoc]
        congr 1
  have h₀ {n} (y : ((⊥ : K.Subcomplex) : SSet).obj n) : False := y.property
  obtain ⟨l, -, hl, hl'⟩ := exists_lift_of_forall_boundary_succ ρ Q hρ (⊥ : K.Subcomplex).ι
    { app _ := ↾fun y ↦ (h₀ y).elim, naturality _ _ _ := by ext y; exact (h₀ y).elim } b
    (NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun y ↦ (h₀ y).elim))
    (fun y ↦ (h₀ y).elim) hb
  have h₁ : l ≫ evalAt z X = f := by
    have := congrArg (· ≫ pullback.fst _ _) hl
    simpa [ρ, b] using this
  have h₂ : l ≫ (ihom Δ[1]).map p = curry ((β_ _ _).hom ≫ h) := by
    have := congrArg (· ≫ pullback.snd _ _) hl
    simpa [ρ, b] using this
  refine ⟨(β_ _ _).hom ≫ uncurry l, ?_, ?_, fun x ↦ (hl' x).of_edge_eq ?_⟩
  · rw [← h₁, ← curry_uncurry l, curry_evalAt, uncurry_curry, ← Category.assoc]
    congr 1
  · rw [Category.assoc, ← uncurry_natural_right, h₂, uncurry_curry,
      SymmetricCategory.symmetry_assoc]
  · rw [ihomObj₀Equiv_app, ← Category.assoc]
    congr 2

/-- **Transport of fibres.** Along every edge of the base of a coCartesian fibration there is a
coCartesian transport of the fibres. -/
theorem CoCartesianFibration.exists_transport (p : X ⟶ S) [CoCartesianFibration p] {s t : S _⦋0⦌}
    (e : Edge s t) : Nonempty (CoCartesianTransport p e) := by
  obtain ⟨H, h₀, h₁, h₂⟩ := exists_lift_homotopy p (fiber p s).ι (snd _ _ ≫ yonedaEquiv.symm e.edge)
    (by rw [Edge.ι₀_snd_yonedaEquiv_symm_edge e, fiber.ι_comp])
  exact ⟨{
    functor := fiber.lift (ι₁ ≫ H) p t (by
      rw [Category.assoc, h₁, Edge.ι₁_snd_yonedaEquiv_symm_edge e])
    homotopy := H
    ι₀_homotopy := h₀
    ι₁_homotopy := (fiber.lift_ι _ _ _ _).symm
    homotopy_comp := h₁
    isCoCartesian := h₂ }⟩

end SSet
