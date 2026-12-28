/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Basic
public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Uniqueness
public import TauCeti.AlgebraicTopology.SimplicialSet.CompStruct
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Composition
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Equivalence
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.HornCriterion
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Cancellation
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Comparison
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.HornFilling

/-!
# CoCartesian fibrations are local on the base

A map `p : X ⟶ S` of simplicial sets is a coCartesian fibration as soon as its base change to every
simplex of `S` is one (`SSet.CoCartesianFibration.of_forall_stdSimplex`). An edge of `X` is then
`p`-coCartesian when it is coCartesian over its image in `S`, that is, in the base change of `X` to
`Δ[1]`. Hence for an arbitrary base `S`, not necessarily a quasicategory:

* an edge of a base change of a coCartesian fibration is coCartesian exactly when its image is
  (`SSet.Edge.isCoCartesian_map_iff_of_isPullback`);
* an edge of a fibre is coCartesian exactly when it is an equivalence of the fibre
  (`SSet.Edge.isCoCartesian_map_fiber_ι_iff`);
* if two edges of a triangle are coCartesian, one of them being the first one, then so is the third
  (`SSet.CoCartesianFibration.isCoCartesian_of_compStruct`,
  `SSet.CoCartesianFibration.isCoCartesian_right_of_compStruct`).

## References

* J. Lurie, *Higher Topos Theory*, Proposition 2.4.2.8 and Corollary 2.4.2.10 (dually).
-/

public section

universe u

open CategoryTheory Limits Simplicial

namespace SSet

variable {X S : SSet.{u}} {p : X ⟶ S}

/-- If the base changes of `p` to all simplices are coCartesian fibrations, then an edge of `X`
which is coCartesian in the base change of `X` along an edge of `S` is `p`-coCartesian. -/
private lemma isCoCartesian_map_of_edge
    (h : ∀ {n : ℕ} (τ : Δ[n] ⟶ S), CoCartesianFibration (pullback.snd p τ))
    {X₁ : SSet.{u}} {t : X₁ ⟶ X} {p₁ : X₁ ⟶ Δ[1]} {e : Δ[1] ⟶ S} (sq : IsPullback t p₁ p e)
    {x y : X₁ _⦋0⦌} {f : Edge x y} (hf : f.IsCoCartesian p₁)
    (hfe : p₁.app _ f.edge = yonedaEquiv (𝟙 Δ[1])) : (f.map t).IsCoCartesian p := by
  refine Edge.isCoCartesian_of_hornFilling_zero _ p fun n σ₀ τ hσ₀ hτ ↦ ?_
  have sqP := IsPullback.of_hasPullback p τ
  have := h τ
  let a := horn.edge.{u} (n + 2) 0 0 1 (Fin.zero_le _) (by simp)
  let d : Δ[1] ⟶ Δ[n + 2] := yonedaEquiv.symm a.val
  have hd : d ≫ τ = e := by
    apply yonedaEquiv.injective
    have h₁ : p.app _ (t.app _ f.edge) = e.app _ (yonedaEquiv (𝟙 Δ[1])) := by
      rw [← hfe]
      exact congr($(sq.w).app _ f.edge)
    have h₂ : p.app _ (σ₀.app _ a) = τ.app _ a.val := congr($(hτ).app _ a)
    rw [yonedaEquiv_comp, Equiv.apply_symm_apply, ← h₂, hσ₀, Edge.map_edge, h₁, ← yonedaEquiv_comp,
      Category.id_comp]
  let u : X₁ ⟶ pullback p τ := sqP.lift t (p₁ ≫ d) (by rw [sq.w, Category.assoc, hd])
  have hu : u ≫ pullback.fst p τ = t := sqP.lift_fst _ _ _
  have hu' : u ≫ pullback.snd p τ = p₁ ≫ d := sqP.lift_snd _ _ _
  have squ : IsPullback u p₁ (pullback.snd p τ) d :=
    .of_right (by rw [hu, hd]; exact sq) hu' sqP
  have hfu := (Edge.isCoCartesian_iff_map_of_isPullback squ f).1 hf
  let σ₁ : (Λ[n + 2, 0] : SSet) ⟶ pullback p τ := sqP.lift σ₀ Λ[n + 2, 0].ι hτ
  have hσ₁ : σ₁ ≫ pullback.fst p τ = σ₀ := sqP.lift_fst _ _ _
  have hσ₁' : σ₁ ≫ pullback.snd p τ = Λ[n + 2, 0].ι := sqP.lift_snd _ _ _
  have ha : σ₁.app _ a = (f.map u).edge := by
    apply yonedaEquiv.symm.injective
    refine sqP.hom_ext ?_ ?_
    · rw [yonedaEquiv_symm_comp, yonedaEquiv_symm_comp, ← NatTrans.comp_app_apply, hσ₁, hσ₀,
        Edge.map_edge, Edge.map_edge, ← NatTrans.comp_app_apply, hu]
    · rw [yonedaEquiv_symm_comp, yonedaEquiv_symm_comp, ← NatTrans.comp_app_apply, hσ₁',
        Edge.map_edge, ← NatTrans.comp_app_apply, hu', NatTrans.comp_app_apply, hfe,
        ← yonedaEquiv_comp, Category.id_comp, Equiv.apply_symm_apply]
      rfl
  obtain ⟨σ, hσ, hσ'⟩ := hfu.exists_lift_horn_zero σ₁ ha (𝟙 _) (by rw [hσ₁', Category.comp_id])
  exact ⟨σ ≫ pullback.fst p τ, by rw [reassoc_of% hσ, hσ₁],
    by rw [Category.assoc, pullback.condition, reassoc_of% hσ']⟩

/-- An edge `f` of `X` is an edge of the base change of `X` along the image of `f`. -/
private lemma exists_edge_of_isPullback {X₁ : SSet.{u}} {t : X₁ ⟶ X} {p₁ : X₁ ⟶ Δ[1]}
    {x y : X _⦋0⦌} (f : Edge x y)
    (sq : IsPullback t p₁ p (yonedaEquiv.symm (p.app _ f.edge))) :
    ∃ (x₁ y₁ : X₁ _⦋0⦌) (f₁ : Edge x₁ y₁), t.app _ f₁.edge = f.edge ∧
      p₁.app _ f₁.edge = yonedaEquiv (𝟙 Δ[1]) := by
  let φ : Δ[1] ⟶ X₁ := sq.lift (yonedaEquiv.symm f.edge) (𝟙 _) (by
    rw [yonedaEquiv_symm_comp, Category.id_comp])
  refine ⟨_, _, Edge.mk' (yonedaEquiv φ), ?_, ?_⟩
  · rw [Edge.mk'_edge, ← yonedaEquiv_comp, sq.lift_fst, Equiv.apply_symm_apply]
  · rw [Edge.mk'_edge, ← yonedaEquiv_comp, sq.lift_snd]

/-- **CoCartesian fibrations are local on the base.** A map `p : X ⟶ S` is a coCartesian fibration
if its base change to every simplex of `S` is one. -/
theorem CoCartesianFibration.of_forall_stdSimplex
    (h : ∀ {n : ℕ} (τ : Δ[n] ⟶ S), CoCartesianFibration (pullback.snd p τ)) :
    CoCartesianFibration p where
  mem := by
    rintro _ _ _ ⟨i, h₀, h₁⟩
    refine ⟨fun {a b} sq ↦ ?_⟩
    have := h b
    have sq' : CommSq (pullback.lift a (horn _ i).ι sq.w) (horn _ i).ι (pullback.snd p b) (𝟙 _) :=
      ⟨by simp⟩
    have := (mem_innerFibrations (pullback.snd p b)) _ (horn_ι_mem_innerHornInclusions h₀ h₁)
    exact ⟨⟨{ l := sq'.lift ≫ pullback.fst p b
              fac_left := by rw [← Category.assoc, sq'.fac_left, pullback.lift_fst]
              fac_right := by
                rw [Category.assoc, pullback.condition, sq'.fac_right_assoc, Category.id_comp] }⟩⟩
  exists_isCoCartesian_lift {x z} e := by
    have sq := IsPullback.of_hasPullback p (yonedaEquiv.symm e.edge)
    have := h (yonedaEquiv.symm e.edge)
    let x₁ : (pullback p (yonedaEquiv.symm e.edge)) _⦋0⦌ :=
      yonedaEquiv (sq.lift (yonedaEquiv.symm x) (stdSimplex.δ 1) (by
        rw [stdSimplex.δ_comp_yonedaEquiv_symm, e.src_eq, yonedaEquiv_symm_comp]))
    have hx : (pullback.fst p (yonedaEquiv.symm e.edge)).app _ x₁ = x := by
      rw [← yonedaEquiv_comp, sq.lift_fst, Equiv.apply_symm_apply]
    have hx' : (pullback.snd p (yonedaEquiv.symm e.edge)).app _ x₁ =
        yonedaEquiv (stdSimplex.δ 1) := by
      rw [← yonedaEquiv_comp, sq.lift_snd]
    obtain ⟨y₁, f, hf, hfe⟩ := CoCartesianFibration.exists_isCoCartesian_lift
      (p := pullback.snd p (yonedaEquiv.symm e.edge)) (x := x₁)
      (Edge.mk (yonedaEquiv (𝟙 Δ[1])) (by
        rw [hx', ← stdSimplex.yonedaEquiv_δ_comp, Category.comp_id]) rfl)
    have hc := isCoCartesian_map_of_edge h sq hf hfe
    refine ⟨_, Edge.mk (f.map (pullback.fst p (yonedaEquiv.symm e.edge))).edge
      ((Edge.src_eq _).trans hx) rfl, hc.of_edge_eq rfl, ?_⟩
    have h₁ : p.app _ ((pullback.fst p (yonedaEquiv.symm e.edge)).app _ f.edge) =
        (yonedaEquiv.symm e.edge).app _ ((pullback.snd p (yonedaEquiv.symm e.edge)).app _ f.edge) :=
      congr($(sq.w).app _ f.edge)
    have h₂ : (pullback.snd p (yonedaEquiv.symm e.edge)).app _ f.edge = yonedaEquiv (𝟙 Δ[1]) := hfe
    exact h₁.trans (by rw [h₂, ← yonedaEquiv_comp, Category.id_comp, Equiv.apply_symm_apply])

/-- **CoCartesian edges of a base change.** An edge of the base change of a coCartesian fibration
is coCartesian exactly when its image is. -/
theorem Edge.isCoCartesian_map_iff_of_isPullback {X' S' : SSet.{u}} {t : X' ⟶ X} {p' : X' ⟶ S'}
    {b : S' ⟶ S} (sq : IsPullback t p' p b) [CoCartesianFibration p] {x y : X' _⦋0⦌}
    (e : Edge x y) : (e.map t).IsCoCartesian p ↔ e.IsCoCartesian p' := by
  refine ⟨fun h ↦ h.of_isPullback sq, fun h ↦ ?_⟩
  have sq₁ := IsPullback.of_hasPullback p' (yonedaEquiv.symm (p'.app _ e.edge))
  obtain ⟨x₁, y₁, f, hf, hf'⟩ := exists_edge_of_isPullback e sq₁
  have hc : f.IsCoCartesian (pullback.snd p' (yonedaEquiv.symm (p'.app _ e.edge))) :=
    (h.of_edge_eq (f' := f.map _) (by rw [Edge.map_edge, hf])).of_isPullback sq₁
  refine (isCoCartesian_map_of_edge (p := p)
    (fun τ ↦ CoCartesianFibration.of_isPullback (IsPullback.of_hasPullback p τ))
    (sq₁.paste_horiz sq) hc hf').of_edge_eq ?_
  rw [Edge.map_edge, Edge.map_edge, NatTrans.comp_app_apply, hf]

/-- An edge of a fibre of a coCartesian fibration `p` is `p`-coCartesian exactly when it is an
equivalence of the fibre. -/
theorem Edge.isCoCartesian_map_fiber_ι_iff [CoCartesianFibration p] {s : S _⦋0⦌}
    {x y : (fiber p s : SSet) _⦋0⦌} (e : Edge x y) :
    (e.map (fiber p s).ι).IsCoCartesian p ↔ e.IsEquivalence := by
  refine ⟨fun h ↦ h.isEquivalence_of_map_fiber_ι, fun h ↦ ?_⟩
  have sq := fiber.isPullback p s
  have := CoCartesianFibration.of_isPullback sq
  exact (Edge.isCoCartesian_map_iff_of_isPullback sq e).2 (h.isCoCartesian _)

/-- The degenerate edges of the total space of a coCartesian fibration are coCartesian. -/
theorem Edge.isCoCartesian_id [CoCartesianFibration p] (x : X _⦋0⦌) :
    (Edge.id x).IsCoCartesian p := by
  let x' := fiber.basePoint p (rfl : p.app _ x = p.app _ x)
  have hx : x'.val = x := fiber.coe_basePoint p rfl
  have h := (Edge.isCoCartesian_map_fiber_ι_iff (p := p) (Edge.id x')).2 (Edge.isEquivalence_id _)
  exact h.of_edge_eq (congrArg (X.σ 0) hx)

namespace CoCartesianFibration

variable [CoCartesianFibration p] {x y z : X _⦋0⦌} {f : Edge x y} {g : Edge y z} {k : Edge x z}

omit [CoCartesianFibration p] in
/-- A triangle of `X` lifts to the base change of `X` to the triangle of `S` below it. -/
private lemma exists_compStruct (c : Edge.CompStruct f g k) :
    ∃ (X₂ : SSet.{u}) (t : X₂ ⟶ X) (p₂ : X₂ ⟶ Δ[2]) (τ : Δ[2] ⟶ S) (_ : IsPullback t p₂ p τ)
      (x' y' z' : X₂ _⦋0⦌) (f' : Edge x' y') (g' : Edge y' z') (k' : Edge x' z')
      (_ : Edge.CompStruct f' g' k'), t.app _ f'.edge = f.edge ∧ t.app _ g'.edge = g.edge ∧
        t.app _ k'.edge = k.edge := by
  have sq := IsPullback.of_hasPullback p (yonedaEquiv.symm (p.app _ c.simplex))
  let P : SSet.{u} := pullback p (yonedaEquiv.symm (p.app _ c.simplex))
  let φ : P _⦋2⦌ := yonedaEquiv (sq.lift (yonedaEquiv.symm c.simplex) (𝟙 _) (by
    rw [yonedaEquiv_symm_comp, Category.id_comp]))
  have hφ : (pullback.fst p (yonedaEquiv.symm (p.app _ c.simplex))).app _ φ = c.simplex := by
    rw [← yonedaEquiv_comp, sq.lift_fst, Equiv.apply_symm_apply]
  refine ⟨_, _, _, _, sq, _, _, _, Edge.mk (P.δ 2 φ) rfl rfl,
    Edge.mk (P.δ 0 φ) ?_ rfl,
    Edge.mk (P.δ 1 φ) ?_ ?_, Edge.CompStruct.mk φ rfl rfl rfl, ?_, ?_, ?_⟩
  · exact (δ_comp_δ_apply (i := 0) (j := 1) (by simp) φ).symm
  · exact (δ_comp_δ_apply (i := 1) (j := 1) (by simp) φ).symm
  · exact δ_comp_δ_apply (i := 0) (j := 0) (by simp) φ
  · simp only [Edge.mk_edge]
    rw [δ_naturality_apply, hφ, c.d₂]
  · simp only [Edge.mk_edge]
    rw [δ_naturality_apply, hφ, c.d₀]
  · simp only [Edge.mk_edge]
    rw [δ_naturality_apply, hφ, c.d₁]

/-- A composite of coCartesian edges of a coCartesian fibration is coCartesian. -/
theorem isCoCartesian_of_compStruct (hf : f.IsCoCartesian p) (hg : g.IsCoCartesian p)
    (c : Edge.CompStruct f g k) : k.IsCoCartesian p := by
  obtain ⟨X₂, t, p₂, τ, sq, x', y', z', f', g', k', c', h₁, h₂, h₃⟩ :=
    exists_compStruct (p := p) c
  have := CoCartesianFibration.of_isPullback sq
  have hf' := (Edge.isCoCartesian_map_iff_of_isPullback sq f').1 (hf.of_edge_eq h₁.symm)
  have hg' := (Edge.isCoCartesian_map_iff_of_isPullback sq g').1 (hg.of_edge_eq h₂.symm)
  exact ((Edge.isCoCartesian_map_iff_of_isPullback sq k').2
    (hf'.of_compStruct hg' c')).of_edge_eq h₃

/-- If `f` and the composite of `f` and `g` are coCartesian edges of a coCartesian fibration, then
so is `g`. -/
theorem isCoCartesian_right_of_compStruct (hf : f.IsCoCartesian p) (hk : k.IsCoCartesian p)
    (c : Edge.CompStruct f g k) : g.IsCoCartesian p := by
  obtain ⟨X₂, t, p₂, τ, sq, x', y', z', f', g', k', c', h₁, h₂, h₃⟩ :=
    exists_compStruct (p := p) c
  have := CoCartesianFibration.of_isPullback sq
  have hf' := (Edge.isCoCartesian_map_iff_of_isPullback sq f').1 (hf.of_edge_eq h₁.symm)
  have hk' := (Edge.isCoCartesian_map_iff_of_isPullback sq k').1 (hk.of_edge_eq h₃.symm)
  exact ((Edge.isCoCartesian_map_iff_of_isPullback sq g').2
    (hf'.right_of_compStruct hk' c')).of_edge_eq h₂

end CoCartesianFibration

end SSet
