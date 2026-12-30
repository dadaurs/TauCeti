/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Basic
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Arrow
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
* `SSet.CoCartesianFibration.exists_lift_homotopy_extension`: the relative form.
* `SSet.CoCartesianFibration.exists_transport`: the existence of transports of the fibres.

## References

* J. Lurie, *Higher Topos Theory*, Propositions 3.1.1.6 and 3.1.2.1 and §2.4.1 (dually).
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial

namespace SSet

variable {X S : SSet.{u}}

/-- **CoCartesian lifts of homotopies, relative form.** Let `p : X ⟶ S` be a coCartesian fibration
and `h : K × Δ[1] ⟶ S` a homotopy whose initial map lifts to `f : K ⟶ X`. A lift of the restriction
of `h` to `A × Δ[1]`, for `A ⟶ K` a monomorphism, whose edges `{a} × Δ[1]` are all `p`-coCartesian,
extends to such a lift of `h` with initial map `f`. -/
theorem CoCartesianFibration.exists_lift_homotopy_extension (p : X ⟶ S) [CoCartesianFibration p]
    {A K : SSet.{u}} (i : A ⟶ K) [Mono i] (f : K ⟶ X) (h : K ⊗ Δ[1] ⟶ S) (hf : ι₀ ≫ h = f ≫ p)
    (H₀ : A ⊗ Δ[1] ⟶ X) (h₀ : ι₀ ≫ H₀ = i ≫ f) (h₀' : H₀ ≫ p = i ▷ _ ≫ h)
    (hH₀ : ∀ x, (Edge.mk' (yonedaEquiv (lift (const x) (𝟙 Δ[1]) ≫ H₀))).IsCoCartesian p) :
    ∃ H : K ⊗ Δ[1] ⟶ X, i ▷ _ ≫ H = H₀ ∧ ι₀ ≫ H = f ∧ H ≫ p = h ∧
      ∀ x, (Edge.mk' (yonedaEquiv (lift (const x) (𝟙 Δ[1]) ≫ H))).IsCoCartesian p := by
  let z : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let ρ := arrowRestriction p
  have hρ₁ : ρ ≫ pullback.fst _ _ = evalAt z X := arrowRestriction_fst p
  have hρ₂ : ρ ≫ pullback.snd _ _ = (ihom Δ[1]).map p := arrowRestriction_snd p
  let Q (x : ((ihom Δ[1]).obj X) _⦋0⦌) : Prop :=
    (Edge.mk' (yonedaEquiv (ihomObj₀Equiv _ _ x))).IsCoCartesian p
  let b : K ⟶ pullback p (evalAt z S) := pullback.lift f (curry ((β_ _ _).hom ≫ h)) (by
    rw [curry_evalAt, ← hf, ← Category.assoc]
    congr 1)
  have hρ (n : ℕ) (t : (∂Δ[n + 1] : SSet) ⟶ (ihom Δ[1]).obj X)
      (b : Δ[n + 1] ⟶ pullback p (evalAt z S)) (hw : t ≫ ρ = ∂Δ[n + 1].ι ≫ b)
      (ht : ∀ v, Q (t.app _ v)) : ∃ l, ∂Δ[n + 1].ι ≫ l = t ∧ l ≫ ρ = b := by
    obtain ⟨⟨⟨l, hl, hl'⟩⟩⟩ := (isInitialVertexOver_iff _ _).1
      (Edge.IsCoCartesian.isInitialVertexOver_arrowRestriction (ht _)) ⟨hw⟩ rfl
    exact ⟨l, hl, hl'⟩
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
          hρ₁, pullback.lift_fst, yonedaEquiv_symm_comp, yonedaEquiv_symm_comp,
          evalAt_app_ihomObj₀Equiv_symm]
        exact congrArg _ g.yonedaEquiv_symm_edge_app_zero
      · rw [← yonedaEquiv_symm_comp, ← yonedaEquiv_symm_comp, Category.assoc, Category.assoc,
          hρ₂, pullback.lift_snd, yonedaEquiv_symm_comp, yonedaEquiv_symm_comp]
        refine congrArg _ ((ihomObj₀Equiv _ _).injective ?_)
        rw [ihomObj₀Equiv_ihom_map_app, ihomObj₀Equiv_app, uncurry_curry, Equiv.apply_symm_apply]
        have h₁ := congrArg yonedaEquiv.symm hge
        rw [Edge.map_edge, ← yonedaEquiv_symm_comp] at h₁
        refine h₁.trans ((Equiv.symm_apply_apply _ _).trans ?_)
        rw [← Category.assoc]
        congr 1
  have hQ {T : SSet.{u}} (l : T ⟶ (ihom Δ[1]).obj X) (x : T _⦋0⦌) :
      yonedaEquiv (ihomObj₀Equiv _ _ (l.app _ x)) =
        yonedaEquiv (lift (const x) (𝟙 Δ[1]) ≫ (β_ _ _).hom ≫ uncurry l) := by
    rw [ihomObj₀Equiv_app, ← Category.assoc (lift _ _)]
    congr 2
  have hw : curry ((β_ _ _).hom ≫ H₀) ≫ ρ = i ≫ b := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, hρ₁, pullback.lift_fst, curry_evalAt, ← h₀,
        ← Category.assoc]
      congr 1
    · rw [Category.assoc, Category.assoc, hρ₂, pullback.lift_snd,
        ← curry_natural_right, ← curry_natural_left, Category.assoc, h₀',
        BraidedCategory.braiding_naturality_right_assoc]
  have hq (x : A _⦋0⦌) : Q ((curry ((β_ _ _).hom ≫ H₀)).app _ x) := (hH₀ x).of_edge_eq (by
    rw [Edge.mk'_edge, Edge.mk'_edge, hQ, uncurry_curry, SymmetricCategory.symmetry_assoc])
  obtain ⟨l, hi, hl, hl'⟩ := exists_lift_of_forall_boundary_succ ρ Q hρ i
    (curry ((β_ _ _).hom ≫ H₀)) b hw hq hb
  have h₁ : l ≫ evalAt z X = f := by
    have := congrArg (· ≫ pullback.fst _ _) hl
    rwa [Category.assoc, hρ₁, pullback.lift_fst] at this
  have h₂ : l ≫ (ihom Δ[1]).map p = curry ((β_ _ _).hom ≫ h) := by
    have := congrArg (· ≫ pullback.snd _ _) hl
    rwa [Category.assoc, hρ₂, pullback.lift_snd] at this
  refine ⟨(β_ _ _).hom ≫ uncurry l, ?_, ?_, ?_, fun x ↦ (hl' x).of_edge_eq (hQ l x)⟩
  · rw [BraidedCategory.braiding_naturality_left_assoc, ← uncurry_natural_left, hi, uncurry_curry,
      SymmetricCategory.symmetry_assoc]
  · rw [← h₁, ← curry_uncurry l, curry_evalAt, uncurry_curry, ← Category.assoc]
    congr 1
  · rw [Category.assoc, ← uncurry_natural_right, h₂, uncurry_curry,
      SymmetricCategory.symmetry_assoc]

/-- **CoCartesian lifts of homotopies.** Let `p : X ⟶ S` be a coCartesian fibration. A homotopy
`h : K × Δ[1] ⟶ S` whose initial map lifts to `f : K ⟶ X` lifts to a homotopy with initial map `f`
whose edges `{x} × Δ[1]` are all `p`-coCartesian. -/
theorem CoCartesianFibration.exists_lift_homotopy (p : X ⟶ S) [CoCartesianFibration p]
    {K : SSet.{u}} (f : K ⟶ X) (h : K ⊗ Δ[1] ⟶ S) (hf : ι₀ ≫ h = f ≫ p) :
    ∃ H : K ⊗ Δ[1] ⟶ X, ι₀ ≫ H = f ∧ H ≫ p = h ∧
      ∀ x, (Edge.mk' (yonedaEquiv (lift (const x) (𝟙 Δ[1]) ≫ H))).IsCoCartesian p := by
  have h₀ {n} (y : ((⊥ : K.Subcomplex) : SSet).obj n) : False := y.property
  have hT {T : SSet.{u}} (a b : ((⊥ : K.Subcomplex) : SSet) ⊗ Δ[1] ⟶ T) : a = b :=
    NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun y ↦ (h₀ y.1).elim)
  obtain ⟨H, -, hH⟩ := exists_lift_homotopy_extension p (⊥ : K.Subcomplex).ι f h hf
    { app _ := ↾fun y ↦ (h₀ y.1).elim, naturality _ _ _ := by ext y; exact (h₀ y.1).elim }
    (NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun y ↦ (h₀ y).elim)) (hT _ _)
    (fun y ↦ (h₀ y).elim)
  exact ⟨H, hH⟩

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
