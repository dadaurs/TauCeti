/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.Fiber
public import TauCeti.AlgebraicTopology.SimplicialSet.TrivialFibration
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Equivalence
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Families
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Local
import TauCeti.AlgebraicTopology.Quasicategory.OuterHorn.Parametrized

/-!
# Trivial fibrations between coCartesian fibrations

Let `f : P ⟶ E` be an inner fibration between coCartesian fibrations over `S` which preserves
coCartesian edges. If `f` is a trivial fibration on the fibre over every vertex of `S`, then `f` is
a trivial fibration.

To lift a simplex `σ : Δ[n] ⟶ E` with given lift of its boundary, push it along coCartesian edges
to the fibre over the last vertex of its image in `S`, lift there, and lift the homotopy back.

## Main results

* `SSet.CoCartesianFibration.rlp_monomorphisms_of_fiber`: the criterion for trivial fibrations.

## References

* J. Lurie, *Higher Topos Theory*, Corollary 2.4.4.4 and Proposition 3.3.1.5.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MorphismProperty Simplicial

namespace SSet.CoCartesianFibration

variable {P E S : SSet.{u}} (f : P ⟶ E) (q : E ⟶ S)

/-- The case of a base which is a quasicategory, for simplices of positive dimension. -/
private lemma exists_lift_boundary_succ [Quasicategory S] [InnerFibration f]
    [CoCartesianFibration (f ≫ q)] [CoCartesianFibration q]
    (hf : ∀ {x y : P _⦋0⦌} (e : Edge x y), e.IsCoCartesian (f ≫ q) → (e.map f).IsCoCartesian q)
    {n : ℕ} (hfib : ∀ (s : S _⦋0⦌) (u : (∂Δ[n + 1] : SSet) ⟶ P) (σ : Δ[n + 1] ⟶ E),
      u ≫ f = ∂Δ[n + 1].ι ≫ σ → σ ≫ q = const s → ∃ l, ∂Δ[n + 1].ι ≫ l = u ∧ l ≫ f = σ)
    (u : (∂Δ[n + 1] : SSet) ⟶ P) (σ : Δ[n + 1] ⟶ E) (h : u ≫ f = ∂Δ[n + 1].ι ≫ σ) :
    ∃ l, ∂Δ[n + 1].ι ≫ l = u ∧ l ≫ f = σ := by
  have : Quasicategory E := quasicategory_of_innerFibration q
  have : Quasicategory P := quasicategory_of_innerFibration f
  let c := (stdSimplex.contractionLast.{u} (n + 1)).h
  have hc₀ : ι₀ ≫ c = 𝟙 _ := (stdSimplex.contractionLast (n + 1)).h₀
  have hc₁ : ι₁ ≫ c = const (stdSimplex.obj₀Equiv.symm (Fin.last (n + 1))) :=
    (stdSimplex.contractionLast (n + 1)).h₁
  -- Push `u` and `σ` to the fibre over the last vertex.
  obtain ⟨H, hH₀, hHq, hH⟩ := exists_lift_homotopy (f ≫ q) u (∂Δ[n + 1].ι ▷ _ ≫ c ≫ σ ≫ q)
    (by rw [ι₀_comp_assoc, reassoc_of% hc₀, reassoc_of% h])
  obtain ⟨K, hK₁, hK₀, hKq, -⟩ := exists_lift_homotopy_extension q ∂Δ[n + 1].ι σ (c ≫ σ ≫ q)
    (by rw [reassoc_of% hc₀]) (H ≫ f) (by rw [reassoc_of% hH₀, h]) (by rw [Category.assoc, hHq])
    fun x ↦ (hf _ (hH x)).of_edge_eq (by
      rw [Edge.map_edge, Edge.mk'_edge, Edge.mk'_edge, ← yonedaEquiv_comp, Category.assoc])
  obtain ⟨g, hg₁, hg₂⟩ := hfib ((σ ≫ q).app _ (stdSimplex.obj₀Equiv.symm (Fin.last _)))
    (ι₁ ≫ H) (ι₁ ≫ K) (by rw [Category.assoc, ← hK₁, ι₁_comp_assoc])
    (by rw [Category.assoc, hKq, reassoc_of% hc₁, const_comp])
  -- Lift the homotopy.
  have hpush := Subcomplex.unionProd.isPushout Λ[1, 1] ∂Δ[n + 1]
  have hw : Λ[1, 1].ι ▷ (∂Δ[n + 1] : SSet.{u}) ≫ (β_ _ _).hom ≫ H =
      (Λ[1, 1] : SSet.{u}) ◁ ∂Δ[n + 1].ι ≫ snd _ _ ≫ g := by
    rw [BraidedCategory.braiding_naturality_left_assoc, whiskerLeft_horn_one_ι _ 1,
      lift_const_one_eq_comp_ι₁, Category.id_comp, Category.assoc, braiding_hom_fst_assoc, ← hg₁,
      whiskerLeft_snd_assoc]
  let a := hpush.desc ((β_ _ _).hom ≫ H) (snd _ _ ≫ g) hw
  have ha₁ : Subcomplex.unionProd.ι₁ _ _ ≫ a = (β_ _ _).hom ≫ H := hpush.inl_desc _ _ _
  have ha₂ : Subcomplex.unionProd.ι₂ _ _ ≫ a = snd _ _ ≫ g := hpush.inr_desc _ _ _
  let v : (∂Δ[n + 1] : SSet) _⦋0⦌ := ⟨stdSimplex.obj₀Equiv.symm (Fin.last _), by
    rw [boundary_obj_eq_univ 0 (n + 1) (by omega)]
    trivial⟩
  have hvc : lift (const v) (𝟙 Δ[1]) ≫ ∂Δ[n + 1].ι ▷ _ ≫ c =
      const (stdSimplex.obj₀Equiv.symm (Fin.last _)) := by
    rw [lift_whiskerRight_assoc, const_comp]
    exact stdSimplex.lift_const_last_contractionLast_h _ _
  -- The edge at the last vertex is an equivalence, since it lies over a degenerate edge.
  have he : (Edge.mk' (yonedaEquiv (lift (const v) (𝟙 Δ[1]) ≫ H))).IsEquivalence := by
    refine (Edge.isEquivalence_iff_isCoCartesian_and_isEquivalence_map _ (f ≫ q)).2 ⟨hH v, ?_⟩
    refine (Edge.isEquivalence_iff_of_edge_eq (e := Edge.id
      ((σ ≫ q).app _ (stdSimplex.obj₀Equiv.symm (Fin.last (n + 1))))) ?_).1
        (Edge.isEquivalence_id _)
    rw [Edge.map_edge, Edge.mk'_edge, ← yonedaEquiv_comp, Category.assoc, hHq, reassoc_of% hvc,
      const_comp]
    refine (const_app_one (W := Δ[1]) _ (yonedaEquiv (𝟙 Δ[1]))).symm.trans ?_
    rw [← yonedaEquiv_comp, Category.id_comp]
  obtain ⟨l, hl₁, hl₂⟩ := prodStdSimplex.exists_lift_unionProd_horn_one_one f a
    ((β_ _ _).hom ≫ K) (hpush.hom_ext
      (by rw [reassoc_of% ha₁, Subcomplex.unionProd.ι₁_ι_assoc,
        BraidedCategory.braiding_naturality_right_assoc, hK₁])
      (by rw [reassoc_of% ha₂, Subcomplex.unionProd.ι₂_ι_assoc,
        BraidedCategory.braiding_naturality_left_assoc, whiskerLeft_horn_one_ι _ 1,
        lift_const_one_eq_comp_ι₁, Category.id_comp, Category.assoc, braiding_hom_fst_assoc,
        hg₂])) (by
    refine (he.isCartesian f).of_edge_eq ?_
    have h₁ := congrArg (fun k ↦ k.app _ (stdSimplex.edge 1 0 1 (Fin.zero_le _),
      (∂Δ[n + 1] : SSet).σ 0 v)) ha₁
    refine .trans ?_ (h₁.symm.trans ?_)
    · refine (yonedaEquiv_comp _ _).trans (congrArg (H.app _) ?_)
      refine Prod.ext (const_app_one (W := Δ[1]) v (yonedaEquiv (𝟙 Δ[1])))
        (stdSimplex.ext _ _ fun j ↦ ?_)
      fin_cases j <;> rfl
    · rfl)
  refine ⟨ι₀ ≫ (β_ _ _).hom ≫ l, ?_, ?_⟩
  · have h₂ : _ ◁ ∂Δ[n + 1].ι ≫ l = (β_ _ _).hom ≫ H := by
      rw [← ha₁, ← hl₁, Subcomplex.unionProd.ι₁_ι_assoc]
    rw [← ι₀_comp_assoc, BraidedCategory.braiding_naturality_left_assoc, h₂,
      SymmetricCategory.symmetry_assoc, hH₀]
  · rw [Category.assoc, Category.assoc, hl₂, SymmetricCategory.symmetry_assoc, hK₀]

/-- **Trivial fibrations between coCartesian fibrations are detected on fibres.** Let `f : P ⟶ E`
be an inner fibration between coCartesian fibrations over `S` which preserves coCartesian edges. If
the map that `f` induces on the fibre over every vertex of `S` is a trivial fibration, then `f` is
a trivial fibration. -/
theorem rlp_monomorphisms_of_fiber {p : P ⟶ S} (hpq : f ≫ q = p) [InnerFibration f]
    [CoCartesianFibration p] [CoCartesianFibration q]
    (hf : ∀ {x y : P _⦋0⦌} (e : Edge x y), e.IsCoCartesian p → (e.map f).IsCoCartesian q)
    (hfib : ∀ s : S _⦋0⦌, (monomorphisms SSet.{u}).rlp (fiber.map f hpq s)) :
    (monomorphisms SSet.{u}).rlp f := by
  subst hpq
  have hfib' {n : ℕ} (s : S _⦋0⦌) (u : (∂Δ[n] : SSet) ⟶ P) (σ : Δ[n] ⟶ E)
      (h : u ≫ f = ∂Δ[n].ι ≫ σ) (hσ : σ ≫ q = const s) :
      ∃ l, ∂Δ[n].ι ≫ l = u ∧ l ≫ f = σ := by
    have sq : CommSq (fiber.lift u (f ≫ q) s (by rw [reassoc_of% h, hσ, comp_const])) ∂Δ[n].ι
        (fiber.map f rfl s) (fiber.lift σ q s hσ) := ⟨by
      rw [← cancel_mono (fiber q s).ι]
      simp [h]⟩
    have := hfib s _ (monomorphisms.infer_property ∂Δ[n].ι)
    refine ⟨sq.lift ≫ (fiber (f ≫ q) s).ι, by rw [sq.fac_left_assoc, fiber.lift_ι], ?_⟩
    rw [Category.assoc, ← fiber.map_ι f rfl s, sq.fac_right_assoc, fiber.lift_ι]
  rw [rlp_monomorphisms]
  rintro _ _ _ ⟨_ | n⟩
  · refine ⟨fun {u σ} sq ↦ ?_⟩
    obtain ⟨l, h₁, h₂⟩ := hfib' (yonedaEquiv (σ ≫ q)) u σ sq.w (by
      rw [← yonedaEquiv_symm_zero, Equiv.symm_apply_apply])
    exact ⟨⟨l, h₁, h₂⟩⟩
  refine ⟨fun {u σ} sq ↦ ?_⟩
  -- Change the base along the image of the simplex, which is a map from a quasicategory.
  have sqP := IsPullback.of_hasPullback (f ≫ q) (σ ≫ q)
  have sqE := IsPullback.of_hasPullback q (σ ≫ q)
  let f' : pullback (f ≫ q) (σ ≫ q) ⟶ pullback q (σ ≫ q) :=
    pullback.lift (pullback.fst _ _ ≫ f) (pullback.snd _ _) (by
      rw [Category.assoc, pullback.condition])
  have hf'₁ : f' ≫ pullback.fst _ _ = pullback.fst _ _ ≫ f := pullback.lift_fst _ _ _
  have hf'₂ : f' ≫ pullback.snd _ _ = pullback.snd _ _ := pullback.lift_snd _ _ _
  have sqf : IsPullback (pullback.fst (f ≫ q) (σ ≫ q)) f' f (pullback.fst q (σ ≫ q)) :=
    .of_bot (by rwa [hf'₂]) hf'₁.symm sqE
  have := InnerFibration.of_isPullback sqf
  have := CoCartesianFibration.of_isPullback sqE
  have : CoCartesianFibration (f' ≫ pullback.snd q (σ ≫ q)) := by
    rw [hf'₂]
    exact .of_isPullback sqP
  obtain ⟨l, hl₁, hl₂⟩ := exists_lift_boundary_succ f' (pullback.snd q (σ ≫ q))
    (fun e he ↦ by
      rw [hf'₂] at he
      refine (Edge.isCoCartesian_map_iff_of_isPullback sqE _).1 ?_
      refine (hf _ ((Edge.isCoCartesian_map_iff_of_isPullback sqP e).2 he)).of_edge_eq ?_
      simp only [Edge.map_edge, ← NatTrans.comp_app_apply, hf'₁])
    (fun s u' σ' h hσ' ↦ by
      obtain ⟨l, hl₁, hl₂⟩ := hfib' ((σ ≫ q).app _ s) (u' ≫ pullback.fst _ _)
        (σ' ≫ pullback.fst _ _) (by rw [Category.assoc, ← hf'₁, reassoc_of% h])
        (by rw [Category.assoc, pullback.condition, reassoc_of% hσ', const_comp])
      refine ⟨pullback.lift l (const s) (by rw [reassoc_of% hl₂, pullback.condition,
        reassoc_of% hσ']), pullback.hom_ext ?_ ?_, pullback.hom_ext ?_ ?_⟩
      · rw [Category.assoc, pullback.lift_fst, hl₁]
      · rw [Category.assoc, pullback.lift_snd, ← hf'₂, reassoc_of% h, hσ']
      · rw [Category.assoc, hf'₁, pullback.lift_fst_assoc, hl₂]
      · rw [Category.assoc, hf'₂, pullback.lift_snd, hσ'])
    (pullback.lift u ∂Δ[n + 1].ι (by rw [reassoc_of% sq.w]))
    (pullback.lift σ (𝟙 _) (by rw [Category.id_comp]))
    (pullback.hom_ext (by rw [Category.assoc, hf'₁, pullback.lift_fst_assoc, sq.w, Category.assoc,
      pullback.lift_fst]) (by rw [Category.assoc, hf'₂, pullback.lift_snd, Category.assoc,
        pullback.lift_snd, Category.comp_id]))
  refine ⟨⟨l ≫ pullback.fst _ _, ?_, ?_⟩⟩
  · rw [reassoc_of% hl₁, pullback.lift_fst]
  · rw [Category.assoc, ← hf'₁, reassoc_of% hl₂, pullback.lift_fst]

end SSet.CoCartesianFibration
