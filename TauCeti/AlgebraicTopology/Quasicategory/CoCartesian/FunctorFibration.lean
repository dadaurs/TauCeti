/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Basic
public import TauCeti.AlgebraicTopology.Quasicategory.MarkedFunctorFamily
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.HornCriterion
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Comparison
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Families
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.HornFilling

/-!
# CoCartesian fibrations of functor categories

Let `q : X ⟶ B` be a coCartesian fibration over a quasicategory. For each simplicial set `K`, the
induced map `Fun(K, X) ⟶ Fun(K, B)` is a coCartesian fibration, and an edge of `Fun(K, X)` is
coCartesian if and only if its components are. The same holds for the families of functor categories
`SSet.ihomFamily q f`, and for the full subcategories of functors which send given edges to
coCartesian edges.

## Main results

* `SSet.exists_lift_tensor_horn_zero_of_map`: families of horns with coCartesian initial edges, over
  a family of simplices, can be filled.
* `SSet.ihomFamily.coCartesianFibration_π`, `SSet.ihomFamily.isCoCartesian_iff_forall_evalAt`:
  the families of functor categories.
* `SSet.markedFamily.coCartesianFibration`, `SSet.markedFamily.isCoCartesian_iff_forall_evalAt`:
  the functors which preserve marked edges.

## References

* J. Lurie, *Higher Topos Theory*, Proposition 3.1.2.1 (dually).
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial
  Opposite

namespace SSet

open Subcomplex

variable {X B K Z : SSet.{u}}

section Horn

variable (q : X ⟶ B) (m : ℕ)

/-- The functors from a simplex to `X`, with their restriction to a horn and their image. -/
private noncomputable def hornRestriction : (ihom Δ[m + 2]).obj X ⟶
    pullback ((ihom (Λ[m + 2, 0] : SSet)).map q) ((pre Λ[m + 2, 0].ι).app B) :=
  pullback.lift ((pre Λ[m + 2, 0].ι).app X) ((ihom Δ[m + 2]).map q) (by simp)

private lemma exists_lift_boundary_hornRestriction [InnerFibration q] {n : ℕ}
    (t : (∂Δ[n] : SSet.{u}) ⟶ (ihom Δ[m + 2]).obj X) (b : Δ[n] ⟶ pullback
      ((ihom (Λ[m + 2, 0] : SSet)).map q) ((pre Λ[m + 2, 0].ι).app B))
    (w : t ≫ hornRestriction q m = ∂Δ[n].ι ≫ b)
    (hb : ∀ z : Δ[n] _⦋0⦌, (Edge.mk' ((ihomObj₀Equiv _ _ ((b ≫ pullback.fst _ _).app _ z)).app _
      (horn.edge (m + 2) 0 0 1 (Fin.zero_le _) (by simp)))).IsCoCartesian q) :
    ∃ l : Δ[n] ⟶ (ihom Δ[m + 2]).obj X, ∂Δ[n].ι ≫ l = t ∧ l ≫ hornRestriction q m = b := by
  have h₁ : t ≫ (pre Λ[m + 2, 0].ι).app X = ∂Δ[n].ι ≫ b ≫ pullback.fst _ _ := by
    rw [← Category.assoc, ← w, Category.assoc, hornRestriction, pullback.lift_fst]
  have h₂ : t ≫ (ihom Δ[m + 2]).map q = ∂Δ[n].ι ≫ b ≫ pullback.snd _ _ := by
    rw [← Category.assoc, ← w, Category.assoc, hornRestriction, pullback.lift_snd]
  have hpush := Subcomplex.unionProd.isPushout Λ[m + 2, 0] ∂Δ[n]
  have hw : Λ[m + 2, 0].ι ▷ _ ≫ uncurry t = _ ◁ ∂Δ[n].ι ≫ uncurry (b ≫ pullback.fst _ _) := by
    rw [← uncurry_pre_app, h₁, uncurry_natural_left]
  let a := hpush.desc (uncurry t) (uncurry (b ≫ pullback.fst _ _)) hw
  have hcond : (b ≫ pullback.fst _ _) ≫ (ihom (Λ[m + 2, 0] : SSet)).map q =
      (b ≫ pullback.snd _ _) ≫ (pre Λ[m + 2, 0].ι).app B := by
    rw [Category.assoc, pullback.condition, Category.assoc]
  obtain ⟨L, hL₁, hL₂⟩ := prodStdSimplex.exists_lift_unionProd_horn_zero q a
    (uncurry (b ≫ pullback.snd _ _)) (hpush.hom_ext
      (by rw [hpush.inl_desc_assoc, Subcomplex.unionProd.ι₁_ι_assoc, ← uncurry_natural_right, h₂,
        uncurry_natural_left])
      (by rw [hpush.inr_desc_assoc, Subcomplex.unionProd.ι₂_ι_assoc, ← uncurry_natural_right,
        hcond, uncurry_pre_app]))
    ((Subcomplex.unionProd.ι₂ _ _).app _
      (horn.edge (m + 2) 0 0 1 (Fin.zero_le _) (by simp), stdSimplex.const n 0 _)).property (by
      have hv := hb (stdSimplex.obj₀Equiv.symm 0)
      rw [ihomObj₀Equiv_app] at hv
      have h₁ : (lift (𝟙 _) (const (stdSimplex.obj₀Equiv.symm 0))).app _
          (horn.edge (m + 2) 0 0 1 (Fin.zero_le _) (by simp)) =
          (horn.edge (m + 2) 0 0 1 (Fin.zero_le _) (by simp), stdSimplex.const n 0 _) := by
        rw [lift_id_const_app_one, Edge.id_edge, SimplicialObject.σ_def,
          stdSimplex.obj₀Equiv_symm_apply, stdSimplex.map_const]
      have h₂ := hpush.inr_desc (uncurry t) (uncurry (b ≫ pullback.fst _ _)) hw
      exact hv.of_edge_eq ((congrArg ((uncurry (b ≫ pullback.fst _ _)).app _) h₁).trans
        (congrArg (fun (f : (Λ[m + 2, 0] : SSet.{u}) ⊗ Δ[n] ⟶ X) ↦ f.app _
          (horn.edge (m + 2) 0 0 1 (Fin.zero_le _) (by simp), stdSimplex.const n 0 _))
            h₂).symm))
  refine ⟨curry L, ?_, pullback.hom_ext ?_ ?_⟩
  · rw [← curry_natural_left, ← Subcomplex.unionProd.ι₁_ι, Category.assoc, hL₁, hpush.inl_desc,
      curry_uncurry]
  · rw [Category.assoc, hornRestriction, pullback.lift_fst, curry_pre_app,
      ← Subcomplex.unionProd.ι₂_ι, Category.assoc, hL₁, hpush.inr_desc, curry_uncurry]
  · rw [Category.assoc, hornRestriction, pullback.lift_snd, ← curry_natural_right, hL₂,
      curry_uncurry]

/-- **Filling families of horns with coCartesian initial edges.** Let `q : X ⟶ B` be an inner
fibration. A family `a : K ⊗ Λ[m + 2, 0] ⟶ X` of horns over a family `c : K ⊗ Δ[m + 2] ⟶ B` of
simplices, whose initial edges are `q`-coCartesian, extends to a family of simplices over `c`. -/
theorem exists_lift_tensor_horn_zero_of_map [InnerFibration q]
    (a : K ⊗ (Λ[m + 2, 0] : SSet) ⟶ X) (c : K ⊗ Δ[m + 2] ⟶ B)
    (h : a ≫ q = K ◁ Λ[m + 2, 0].ι ≫ c)
    (ha : ∀ k : K _⦋0⦌, (Edge.mk' (a.app _
      (K.σ 0 k, horn.edge (m + 2) 0 0 1 (Fin.zero_le _) (by simp)))).IsCoCartesian q) :
    ∃ l : K ⊗ Δ[m + 2] ⟶ X, K ◁ Λ[m + 2, 0].ι ≫ l = a ∧ l ≫ q = c := by
  let a' : K ⟶ (ihom (Λ[m + 2, 0] : SSet)).obj X := curry ((β_ _ _).hom ≫ a)
  let c' : K ⟶ (ihom Δ[m + 2]).obj B := curry ((β_ _ _).hom ≫ c)
  have w : a' ≫ (ihom _).map q = c' ≫ (pre Λ[m + 2, 0].ι).app B := by
    rw [← curry_natural_right, curry_pre_app, Category.assoc, h,
      BraidedCategory.braiding_naturality_left_assoc]
  obtain ⟨l, -, hl⟩ := exists_lift_of_forall_boundary (hornRestriction q m)
    (fun v ↦ (Edge.mk' ((ihomObj₀Equiv _ _ ((pullback.fst ((ihom (Λ[m + 2, 0] : SSet)).map q)
        ((pre Λ[m + 2, 0].ι).app B)).app _ v)).app _
      (horn.edge (m + 2) 0 0 1 (Fin.zero_le _) (by simp)))).IsCoCartesian q)
    (fun _ t b w hb ↦ exists_lift_boundary_hornRestriction q m t b w hb)
    (initial.to K) (initial.to _) (pullback.lift a' c' w) (initial.hom_ext _ _) fun k ↦ by
      rw [← NatTrans.comp_app_apply, pullback.lift_fst, ihomObj₀Equiv_app, uncurry_curry]
      have hz : (lift (𝟙 _) (const k)).app _ (horn.edge (m + 2) 0 0 1 (Fin.zero_le _) (by simp)) =
          (horn.edge (m + 2) 0 0 1 (Fin.zero_le _) (by simp), K.σ 0 k) :=
        lift_id_const_app_one k _
      exact (ha k).of_edge_eq (congrArg (fun p ↦ a.app _ ((β_ (Λ[m + 2, 0] : SSet) K).hom.app _ p))
        hz.symm)
  have h₁ : Λ[m + 2, 0].ι ▷ _ ≫ uncurry l = (β_ _ _).hom ≫ a := by
    have := congrArg (· ≫ pullback.fst _ _) hl
    rw [Category.assoc, hornRestriction, pullback.lift_fst, pullback.lift_fst] at this
    rw [← uncurry_pre_app, this, uncurry_curry]
  have h₂ : uncurry l ≫ q = (β_ _ _).hom ≫ c := by
    have := congrArg (· ≫ pullback.snd _ _) hl
    rw [Category.assoc, hornRestriction, pullback.lift_snd, pullback.lift_snd] at this
    rw [← uncurry_natural_right, this, uncurry_curry]
  refine ⟨(β_ _ _).hom ≫ uncurry l, ?_, ?_⟩
  · rw [BraidedCategory.braiding_naturality_right_assoc, h₁, SymmetricCategory.symmetry_assoc]
  · rw [Category.assoc, h₂, SymmetricCategory.symmetry_assoc]

end Horn

namespace ihomFamily

variable {q : X ⟶ B} {f : K ⊗ Z ⟶ B}

/-- An edge of a family of functor categories is coCartesian if its components are. -/
theorem isCoCartesian_of_forall_evalAt [InnerFibration q] {G G' : (ihomFamily q f) _⦋0⦌}
    (φ : Edge G G') (hφ : ∀ k, (φ.map (evalAt q f k)).IsCoCartesian q) :
    φ.IsCoCartesian (π q f) := by
  refine Edge.isCoCartesian_of_hornFilling_zero φ _ fun n σ₀ τ hσ₀ hτ ↦ ?_
  obtain ⟨l, hl, hlq⟩ := exists_lift_tensor_horn_zero_of_map q n (K ◁ σ₀ ≫ ev q f) (K ◁ τ ≫ f)
    (by rw [Category.assoc, ev_comp, ← MonoidalCategory.whiskerLeft_comp_assoc, hτ,
      MonoidalCategory.whiskerLeft_comp_assoc]) fun k ↦ (hφ k).of_edge_eq (by
        rw [Edge.map_edge, evalAt_eq, ← hσ₀]
        exact congrArg ((ev q f).app _) (lift_const_id_app_one k _))
  refine ⟨lift τ l hlq, hom_ext ?_ ?_, lift_π _ _ _⟩
  · rw [Category.assoc, lift_π, hτ]
  · rw [MonoidalCategory.whiskerLeft_comp_assoc, whiskerLeft_lift_ev, hl]

/-- A homotopy between functors over an edge of the parameters defines an edge of the family. -/
theorem exists_edge_of_homotopy {G : (ihomFamily q f) _⦋0⦌} {z : Z _⦋0⦌}
    (e : Edge ((π q f).app _ G) z) (H : K ⊗ Δ[1] ⟶ X)
    (hH₀ : ι₀ ≫ H = CartesianMonoidalCategory.lift (𝟙 K) (const G) ≫ ev q f)
    (hHq : H ≫ q = K ◁ yonedaEquiv.symm e.edge ≫ f) :
    ∃ (G' : (ihomFamily q f) _⦋0⦌) (φ : Edge G G'),
      yonedaEquiv.symm φ.edge = lift (yonedaEquiv.symm e.edge) H hHq := by
  let e' : Δ[1] ⟶ Z := yonedaEquiv.symm e.edge
  let u : Edge (stdSimplex.obj₀Equiv.symm 0 : (Δ[1] : SSet.{u}) _⦋0⦌)
      (stdSimplex.obj₀Equiv.symm 1) :=
    Edge.mk (yonedaEquiv (𝟙 Δ[1])) (by ext a; fin_cases a; rfl) (by ext a; fin_cases a; rfl)
  have hue : e'.app _ u.edge = e.edge :=
    (yonedaEquiv_comp (𝟙 _) e').symm.trans (by rw [Category.id_comp, Equiv.apply_symm_apply])
  have he₀ : e'.app _ (stdSimplex.obj₀Equiv.symm 0) = (π q f).app _ G := by
    rw [← (u.map e').src_eq, Edge.map_edge, hue, e.src_eq]
  let a : Δ[1] ⟶ ihomFamily q f := lift e' H hHq
  have ha₀ : a.app _ (stdSimplex.obj₀Equiv.symm 0) = G := by
    have : (const (stdSimplex.obj₀Equiv.symm 0) : Δ[0] ⟶ Δ[1]) ≫ a = const G := by
      refine hom_ext ?_ ?_
      · rw [Category.assoc, lift_π, const_comp, const_comp, he₀]
      · rw [MonoidalCategory.whiskerLeft_comp_assoc, whiskerLeft_lift_ev]
        have h₁ : K ◁ (const (stdSimplex.obj₀Equiv.symm 0) : Δ[0] ⟶ Δ[1]) = fst _ _ ≫ ι₀ :=
          CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
        have h₂ : K ◁ (const G : Δ[0] ⟶ _) = fst _ _ ≫
            CartesianMonoidalCategory.lift (𝟙 K) (const G) :=
          CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
        rw [h₁, h₂, Category.assoc, Category.assoc, hH₀]
    rw [const_comp] at this
    simpa only [yonedaEquiv_const] using congrArg yonedaEquiv this
  refine ⟨_, Edge.mk (u.map a).edge ((u.map a).src_eq.trans ha₀) (u.map a).tgt_eq, ?_⟩
  exact (Equiv.symm_apply_eq _).2 ((yonedaEquiv_comp (𝟙 _) a).symm.trans
    (by rw [Category.id_comp]))

/-- The image in the parameters of the edge defined by a homotopy. -/
lemma map_π_edge_of_eq_lift {G G' : (ihomFamily q f) _⦋0⦌} {φ : Edge G G'} {e : Δ[1] ⟶ Z}
    {H : K ⊗ Δ[1] ⟶ X} {h : H ≫ q = K ◁ e ≫ f} (hφ : yonedaEquiv.symm φ.edge = lift e H h) :
    (φ.map (π q f)).edge = yonedaEquiv e := by
  rw [Edge.map_edge, ← lift_π e H h, ← hφ, yonedaEquiv_symm_comp, Equiv.apply_symm_apply]

/-- The components of the edge defined by a homotopy. -/
lemma map_evalAt_edge_of_eq_lift {G G' : (ihomFamily q f) _⦋0⦌} {φ : Edge G G'} {e : Δ[1] ⟶ Z}
    {H : K ⊗ Δ[1] ⟶ X} {h : H ≫ q = K ◁ e ≫ f} (hφ : yonedaEquiv.symm φ.edge = lift e H h)
    (k : K _⦋0⦌) : (φ.map (evalAt q f k)).edge =
      yonedaEquiv (CartesianMonoidalCategory.lift (const k) (𝟙 Δ[1]) ≫ H) := by
  have h₁ : lift e H h ≫ evalAt q f k =
      CartesianMonoidalCategory.lift (const k) (𝟙 Δ[1]) ≫ H := by
    refine .trans ?_ (congrArg (CartesianMonoidalCategory.lift (const k) (𝟙 Δ[1]) ≫ ·)
      (whiskerLeft_lift_ev e H h))
    rw [comp_evalAt, lift_whiskerLeft_assoc, Category.id_comp]
  rw [← h₁, ← hφ, yonedaEquiv_comp, Equiv.apply_symm_apply, Edge.map_edge]

private lemma ι₀_whiskerLeft_edge {W : SSet.{u}} {w w' : W _⦋0⦌} (e : Edge w w') :
    ι₀ ≫ K ◁ yonedaEquiv.symm e.edge = CartesianMonoidalCategory.lift (𝟙 K) (const w) := by
  refine CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_
  simp only [Category.assoc, whiskerLeft_snd, lift_snd]
  refine .trans ?_ (congrArg const e.yonedaEquiv_symm_edge_app_zero)
  simp

private lemma ι₀_whiskerLeft_edge_comp {G : (ihomFamily q f) _⦋0⦌} {z : Z _⦋0⦌}
    (e : Edge ((π q f).app _ G) z) : ι₀ ≫ K ◁ yonedaEquiv.symm e.edge ≫ f =
      (CartesianMonoidalCategory.lift (𝟙 K) (const G) ≫ ev q f) ≫ q := by
  rw [← Category.assoc, ι₀_whiskerLeft_edge, Category.assoc, ev_comp, lift_whiskerLeft_assoc,
    const_comp]

/-- Every edge of the parameters lifts to an edge with coCartesian components. -/
theorem exists_edge_isCoCartesian_evalAt [CoCartesianFibration q] {G : (ihomFamily q f) _⦋0⦌}
    {z : Z _⦋0⦌} (e : Edge ((π q f).app _ G) z) :
    ∃ (G' : (ihomFamily q f) _⦋0⦌) (φ : Edge G G'),
      (∀ k, (φ.map (evalAt q f k)).IsCoCartesian q) ∧ (φ.map (π q f)).edge = e.edge := by
  obtain ⟨H, hH₀, hHq, hH⟩ := CoCartesianFibration.exists_lift_homotopy q
    (CartesianMonoidalCategory.lift (𝟙 K) (const G) ≫ ev q f)
    (K ◁ yonedaEquiv.symm e.edge ≫ f) (ι₀_whiskerLeft_edge_comp e)
  obtain ⟨G', φ, hφ⟩ := exists_edge_of_homotopy e H hH₀ hHq
  exact ⟨G', φ, fun k ↦ (hH k).of_edge_eq (map_evalAt_edge_of_eq_lift hφ k).symm,
    (map_π_edge_of_eq_lift hφ).trans (Equiv.apply_symm_apply _ _)⟩

/-- **Extending coCartesian edges along a monomorphism of shapes.** Let `j : K' ⟶ K` be a
monomorphism and `G` a functor on `K`. An edge out of the restriction of `G` to `K'` with
coCartesian components is the restriction of an edge out of `G` with coCartesian components. -/
theorem exists_edge_restr_eq [CoCartesianFibration q] {K' : SSet.{u}} (j : K' ⟶ K) [Mono j]
    {f' : K' ⊗ Z ⟶ B} (h : f' = j ▷ Z ≫ f) {G : (ihomFamily q f) _⦋0⦌}
    {G₁ : (ihomFamily q f') _⦋0⦌} (e : Edge ((restr q j h).app _ G) G₁)
    (he : ∀ k, (e.map (evalAt q f' k)).IsCoCartesian q) :
    ∃ (G' : (ihomFamily q f) _⦋0⦌) (φ : Edge G G'),
      (∀ k, (φ.map (evalAt q f k)).IsCoCartesian q) ∧ (restr q j h).app _ φ.edge = e.edge := by
  let e' : Δ[1] ⟶ ihomFamily q f' := yonedaEquiv.symm e.edge
  let z : Edge ((π q f).app _ G) ((π q f').app _ G₁) :=
    Edge.mk (e.map (π q f')).edge ((e.map (π q f')).src_eq.trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app (restr_π (q := q) j h) _) G)) (Edge.tgt_eq _)
  have hz : yonedaEquiv.symm z.edge = e' ≫ π q f' := (yonedaEquiv_symm_comp _ _).symm
  obtain ⟨H, hHj, hH₀, hHq, hH⟩ := CoCartesianFibration.exists_lift_homotopy_extension q j
    (CartesianMonoidalCategory.lift (𝟙 K) (const G) ≫ ev q f)
    (K ◁ yonedaEquiv.symm z.edge ≫ f) (ι₀_whiskerLeft_edge_comp z) (K' ◁ e' ≫ ev q f')
    (by
      rw [← Category.assoc, ι₀_whiskerLeft_edge, ← const_comp, ← lift_whiskerLeft_assoc,
        whiskerLeft_restr_ev, lift_whiskerRight_assoc, comp_lift_assoc, comp_const,
        Category.comp_id, Category.id_comp]) (by
      rw [Category.assoc, ev_comp, hz, ← MonoidalCategory.whiskerLeft_comp_assoc]
      exact (congrArg (K' ◁ (e' ≫ π q f') ≫ ·) h).trans
        (whisker_exchange_assoc _ _ _)) (fun k ↦ (he k).of_edge_eq (by
        have h₁ : CartesianMonoidalCategory.lift (const k) (𝟙 Δ[1]) ≫ K' ◁ e' ≫ ev q f' =
            e' ≫ evalAt q f' k := by
          rw [comp_evalAt, lift_whiskerLeft_assoc, Category.id_comp]
        rw [h₁, yonedaEquiv_symm_comp]
        exact (Equiv.apply_symm_apply _ _).symm))
  obtain ⟨G', φ, hφ⟩ := exists_edge_of_homotopy z H hH₀ hHq
  refine ⟨G', φ, fun k ↦ (hH k).of_edge_eq (map_evalAt_edge_of_eq_lift hφ k).symm, ?_⟩
  refine yonedaEquiv.symm.injective ?_
  rw [← yonedaEquiv_symm_comp, hφ]
  refine hom_ext ?_ ?_
  · rw [Category.assoc, restr_π, lift_π, hz]
  · rw [MonoidalCategory.whiskerLeft_comp_assoc, whiskerLeft_restr_ev, whisker_exchange_assoc,
      whiskerLeft_lift_ev, hHj]

/-- Functor categories into a coCartesian fibration form coCartesian fibrations. -/
instance coCartesianFibration_π [CoCartesianFibration q] : CoCartesianFibration (π q f) where
  exists_isCoCartesian_lift e := by
    obtain ⟨G', φ, hφ, hφe⟩ := exists_edge_isCoCartesian_evalAt e
    exact ⟨G', φ, isCoCartesian_of_forall_evalAt φ hφ, hφe⟩

/-- An edge of a family of functor categories into a coCartesian fibration is coCartesian if and
only if its components are. -/
theorem isCoCartesian_iff_forall_evalAt [B.Quasicategory] [CoCartesianFibration q]
    {G G' : (ihomFamily q f) _⦋0⦌} (φ : Edge G G') :
    φ.IsCoCartesian (π q f) ↔ ∀ k, (φ.map (evalAt q f k)).IsCoCartesian q := by
  refine ⟨fun h k ↦ ?_, isCoCartesian_of_forall_evalAt φ⟩
  obtain ⟨G₂, ψ, hψ, hψe⟩ := exists_edge_isCoCartesian_evalAt (φ.map (π q f))
  exact h.map_of_same_base (isCoCartesian_of_forall_evalAt ψ hψ) (hψ k) hψe

end ihomFamily

namespace markedFamily

open ihomFamily

variable {q : X ⟶ B} {f : K ⊗ Z ⟶ B} {M : Set (K _⦋1⦌)}

/-- An edge between functors which preserve marked edges is coCartesian if its components are. -/
theorem isCoCartesian_of_forall_evalAt [InnerFibration q] {G G' : (markedFamily q f M) _⦋0⦌}
    (φ : Edge G G') (hφ : ∀ k, (φ.map (ι q f M ≫ ihomFamily.evalAt q f k)).IsCoCartesian q) :
    φ.IsCoCartesian (ι q f M ≫ π q f) :=
  .of_map_fullEnhancedSubcategory_ι (ihomFamily.isCoCartesian_of_forall_evalAt _ fun k ↦
    (hφ k).of_edge_eq rfl)

variable [B.Quasicategory] [CoCartesianFibration q]

/-- Every edge of the parameters lifts to an edge with coCartesian components between functors
which preserve marked edges. -/
theorem exists_edge_isCoCartesian_evalAt {G : (markedFamily q f M) _⦋0⦌} {z : Z _⦋0⦌}
    (e : Edge ((ι q f M ≫ π q f).app _ G) z) :
    ∃ (G' : (markedFamily q f M) _⦋0⦌) (φ : Edge G G'),
      (∀ k, (φ.map (ι q f M ≫ ihomFamily.evalAt q f k)).IsCoCartesian q) ∧
        (φ.map (ι q f M ≫ π q f)).edge = e.edge := by
  obtain ⟨G', φ, hφ, hφe⟩ := ihomFamily.exists_edge_isCoCartesian_evalAt
    (G := G.val) (z := z) e
  have hG' : PreservesMarked M G' :=
    ((mem_fullEnhancedSubcategory_obj_zero_iff _ _).1 G.property).of_edge φ hφ
  have hφM : φ.edge ∈ ((ihomFamily q f).fullEnhancedSubcategory (PreservesMarked M)).obj _ :=
    (φ.mem_fullEnhancedSubcategory_obj_iff (PreservesMarked M)).2
      ⟨(mem_fullEnhancedSubcategory_obj_zero_iff _ _).1 G.property, hG'⟩
  exact ⟨⟨G', (mem_fullEnhancedSubcategory_obj_zero_iff _ _).2 hG'⟩, φ.toSubcomplex _ hφM,
    fun k ↦ (hφ k).of_edge_eq rfl, hφe⟩

/-- The functors which preserve marked edges form a coCartesian fibration over the parameters. -/
instance coCartesianFibration : CoCartesianFibration (ι q f M ≫ π q f) where
  toInnerFibration :=
    ⟨MorphismProperty.comp_mem _ _ _ (mem_innerFibrations _) (mem_innerFibrations _)⟩
  exists_isCoCartesian_lift {G z} e := by
    obtain ⟨G', φ, hφ, hφe⟩ := exists_edge_isCoCartesian_evalAt (G := G) (z := z) e
    exact ⟨G', φ, isCoCartesian_of_forall_evalAt φ hφ, hφe⟩

/-- An edge between functors which preserve marked edges is coCartesian if and only if its
components are. -/
theorem isCoCartesian_iff_forall_evalAt {G G' : (markedFamily q f M) _⦋0⦌} (φ : Edge G G') :
    φ.IsCoCartesian (ι q f M ≫ π q f) ↔
      ∀ k, (φ.map (ι q f M ≫ ihomFamily.evalAt q f k)).IsCoCartesian q := by
  refine ⟨fun h k ↦ ?_, isCoCartesian_of_forall_evalAt φ⟩
  obtain ⟨G₂, ψ, hψ, hψe⟩ := exists_edge_isCoCartesian_evalAt (φ.map (ι q f M ≫ π q f))
  exact h.map_of_same_base (isCoCartesian_of_forall_evalAt ψ hψ) (hψ k) hψe

end markedFamily

end SSet
