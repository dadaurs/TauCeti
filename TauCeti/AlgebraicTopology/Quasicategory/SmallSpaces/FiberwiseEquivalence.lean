/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.EquivalentFunctors
public import TauCeti.AlgebraicTopology.Quasicategory.SmallSpaces.Total
import TauCeti.AlgebraicTopology.Quasicategory.PointwiseEquivalence
import TauCeti.AlgebraicTopology.Quasicategory.SmallSpaces.Equivalence
import TauCeti.AlgebraicTopology.Quasicategory.SmallSpaces.Extension
import TauCeti.AlgebraicTopology.Quasicategory.SmallSpaces.NaturalTransformation
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.BaseChange
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.WeakHomotopyEquivalence

/-!
# Fibrewise equivalences between left fibrations and equivalences of functors to spaces

Let `φ` and `ψ` be functors from `X` to the quasicategory of spaces, and let `θ` be a map over `X`
between the left fibrations which they classify. If `θ` is a weak homotopy equivalence on all
fibres, then `φ` and `ψ` are equivalent functors.

The map `θ` is a vertex over `ψ` of the left fibration `SSet.smallSpaces.homTotal φ`, whose initial
vertex is the identity over `φ`. This gives a natural transformation `φ ⟶ ψ`, and its component at a
vertex `s` of `X` is the map of fibres of `θ` over `s`.

## Main results

* `SSet.smallSpaces.equivalentFunctors_of_fiber`: the statement above.

## References

* J. Lurie, *Higher Topos Theory*, Section 3.3.2.
-/

public section

universe w

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed

namespace SSet.smallSpaces

variable {X : SSet.{w + 1}}

/-- Let `H` be a map from `F ⊗ Δ[1]` to the left fibration classified by an edge of the
quasicategory of spaces, which is a weak homotopy equivalence from `F` to the fibres at both ends.
Then the edge is an equivalence. -/
private lemma isEquivalence_of_homotopy (e : Δ[1] ⟶ smallSpaces.{w}) {F F₀ F₁ : SSet.{w + 1}}
    (H : F ⊗ Δ[1] ⟶ (fibration e).total) {i₀ : F₀ ⟶ (fibration e).total} {q₀ : F₀ ⟶ Δ[0]}
    (sq₀ : IsPullback i₀ q₀ (fibration e).proj (stdSimplex.δ 1))
    {i₁ : F₁ ⟶ (fibration e).total} {q₁ : F₁ ⟶ Δ[0]}
    (sq₁ : IsPullback i₁ q₁ (fibration e).proj (stdSimplex.δ 0)) {a₀ : F ⟶ F₀} {a₁ : F ⟶ F₁}
    (h₀ : a₀ ≫ i₀ = ι₀ ≫ H) (h₁ : a₁ ≫ i₁ = ι₁ ≫ H)
    (ha₀ : IsWeakHomotopyEquivalence a₀) (ha₁ : IsWeakHomotopyEquivalence a₁) :
    (Edge.mk' (yonedaEquiv e)).IsEquivalence := by
  refine isEquivalence_of_isWeakHomotopyEquivalence e ?_
  rw [(fibration e).isWeakHomotopyEquivalence_pullbackMap_iff_of_isPullback _ sq₀]
  have hδ : rightAnodyneExtensions (stdSimplex.{w + 1}.δ (0 : Fin 2)) := by
    rw [CosimplicialObject.δ, SimplexCategory.δ_zero_eq_const]
    exact rightAnodyneExtensions_last 0
  have : IsWeakHomotopyEquivalence i₁ := (rightAnodyneExtensions_le_anodyneExtensions _
    (rightAnodyneExtensions.of_isPullback sq₁.flip hδ)).isWeakHomotopyEquivalence
  have h₀' : IsWeakHomotopyEquivalence (ι₀ : F ⟶ F ⊗ Δ[1]) :=
    (leftAnodyneExtensions_le_anodyneExtensions _
      (leftAnodyneExtensions_ι₀ F)).isWeakHomotopyEquivalence
  have h₁' : IsWeakHomotopyEquivalence (ι₁ : F ⟶ F ⊗ Δ[1]) :=
    (rightAnodyneExtensions_le_anodyneExtensions _
      (rightAnodyneExtensions_ι₁ F)).isWeakHomotopyEquivalence
  have : IsWeakHomotopyEquivalence (ι₁ ≫ H) := h₁ ▸ inferInstance
  have : IsWeakHomotopyEquivalence H := .of_precomp ι₁ H
  have : IsWeakHomotopyEquivalence (a₀ ≫ i₀) := h₀ ▸ inferInstance
  exact .of_precomp a₀ i₀

/-- A map over `X` between the left fibrations classified by `φ` and `ψ` is a vertex over `ψ` of
`homTotal φ`. -/
private lemma exists_vertex {φ ψ : X ⟶ smallSpaces.{w}}
    (θ : ((fibration φ).total : SSet) ⟶ (fibration ψ).total)
    (hθ : θ ≫ (fibration ψ).proj = (fibration φ).proj) :
    ∃ y : (homTotal φ) _⦋0⦌, (homTotal.proj φ).app _ y = (ihomObj₀Equiv _ _).symm ψ ∧
      lift (𝟙 _) (const y) ≫ homTotal.ev φ = θ ≫ totalMap ψ (𝟙 _) (Category.comp_id _) := by
  let l : Δ[0] ⟶ homTotal φ := homTotal.lift (curry (fst _ _ ≫ ψ))
    (fst _ _ ≫ θ ≫ totalMap ψ (𝟙 _) (Category.comp_id _)) (by
      have h := totalMap_proj ψ (𝟙 _) (Category.comp_id _)
      rw [uncurry_curry, whiskerRight_fst_assoc, Category.assoc, Category.assoc, h,
        ← Category.assoc θ, hθ])
  have hl (Z : SSet.{w + 1}) : (const (yonedaEquiv l) : Z ⟶ _) =
      const (stdSimplex.obj₀Equiv.symm 0) ≫ l := by
    have h : l = const (yonedaEquiv l) := by
      rw [← yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
    conv_rhs => rw [h, comp_const]
  refine ⟨yonedaEquiv l, ?_, ?_⟩
  · apply yonedaEquiv.symm.injective
    rw [yonedaEquiv_symm_ihomObj₀Equiv_symm]
    apply yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, ← yonedaEquiv_comp, homTotal.lift_proj]
  · have : lift (𝟙 ((fibration φ).total : SSet)) (const (yonedaEquiv l)) =
        lift (𝟙 _) (const (stdSimplex.obj₀Equiv.symm 0)) ≫ _ ◁ l := by
      rw [lift_whiskerLeft, hl]
    rw [this, Category.assoc, homTotal.whiskerLeft_lift_ev, lift_fst_assoc, Category.id_comp]

/-- Two functors to spaces are equivalent if there is a map over the source between the left
fibrations which they classify and this map is a weak homotopy equivalence on all fibres. -/
theorem equivalentFunctors_of_fiber {φ ψ : X ⟶ smallSpaces.{w}}
    (θ : ((fibration φ).total : SSet) ⟶ (fibration ψ).total)
    (hθ : θ ≫ (fibration ψ).proj = (fibration φ).proj)
    (h : ∀ s : X _⦋0⦌, IsWeakHomotopyEquivalence (fiber.map θ hθ s)) :
    EquivalentFunctors φ ψ := by
  obtain ⟨x, hx, hxr⟩ := exists_vertex (𝟙 ((fibration φ).total : SSet)) (Category.id_comp _)
  rw [Category.id_comp] at hxr
  obtain ⟨y, hy, hyr⟩ := exists_vertex θ hθ
  obtain ⟨e⟩ := (isInitialVertex_homTotal φ hx hxr).nonempty_edge y
  let l : Δ[1] ⟶ homTotal φ := yonedaEquiv.symm e.edge
  have hl₀ : (const (stdSimplex.obj₀Equiv.symm 0) : ((fibration φ).total : SSet) ⟶ Δ[1]) ≫ l =
      const x := by
    rw [const_comp, Edge.yonedaEquiv_symm_edge_app_zero]
  have hl₁ : (const (stdSimplex.obj₀Equiv.symm 1) : ((fibration φ).total : SSet) ⟶ Δ[1]) ≫ l =
      const y := by
    rw [const_comp, Edge.yonedaEquiv_symm_edge_app_one]
  rw [EquivalentFunctors.iff_exists_edge, ← hx, ← hy]
  refine ⟨e.map (homTotal.proj φ), ?_⟩
  rw [Edge.isEquivalence_iff_forall_isEquivalence_map_evalAt]
  intro s
  let ε : Δ[1] ⟶ smallSpaces.{w} := l ≫ homTotal.proj φ ≫ evalAt s _
  refine (Edge.isEquivalence_iff_of_edge_eq (e := Edge.mk' (yonedaEquiv ε)) ?_).1 ?_
  · rw [Edge.mk'_edge, Edge.map_edge, Edge.map_edge]
    change yonedaEquiv (l ≫ homTotal.proj φ ≫ evalAt s _) = _
    rw [yonedaEquiv_comp, Equiv.apply_symm_apply, NatTrans.comp_app_apply]
  have hε : ε = lift (const s) l ≫ uncurry (homTotal.proj φ) := by
    have h : l ≫ homTotal.proj φ = curry (_ ◁ l ≫ uncurry (homTotal.proj φ)) := by
      rw [curry_natural_left, curry_uncurry]
    change l ≫ homTotal.proj φ ≫ evalAt s _ = _
    rw [reassoc_of% h, curry_evalAt, lift_whiskerLeft_assoc, Category.id_comp]
  have sqε := isPullback_totalMap ε (𝟙 _) (Category.comp_id _)
  let H : (fiber (fibration φ).proj s : SSet) ⊗ Δ[1] ⟶ (fibration ε).total :=
    sqε.lift ((fiber (fibration φ).proj s).ι ▷ _ ≫ _ ◁ l ≫ homTotal.ev φ) (snd _ _) (by
      rw [Category.assoc, Category.assoc, homTotal.ev_universalProj, hε, ← Category.assoc,
        ← Category.assoc, ← Category.assoc]
      congr 1
      ext1
      · simp only [Category.assoc, whiskerRight_fst, whiskerLeft_fst_assoc, whiskerRight_fst_assoc,
          fiber.ι_comp, lift_fst, comp_const]
      · simp)
  have hεδ₁ : stdSimplex.δ 1 ≫ ε = const s ≫ φ := by
    change _ ≫ l ≫ homTotal.proj φ ≫ evalAt s _ = _
    rw [stdSimplex.δ_one_eq_const, const_comp, const_comp, NatTrans.comp_app_apply,
      NatTrans.comp_app_apply, Edge.yonedaEquiv_symm_edge_app_zero, hx,
      evalAt_app_ihomObj₀Equiv_symm]
  have hεδ₀ : stdSimplex.δ 0 ≫ ε = const s ≫ ψ := by
    change _ ≫ l ≫ homTotal.proj φ ≫ evalAt s _ = _
    rw [stdSimplex.δ_zero_eq_const, const_comp, const_comp, NatTrans.comp_app_apply,
      NatTrans.comp_app_apply, Edge.yonedaEquiv_symm_edge_app_one, hy,
      evalAt_app_ihomObj₀Equiv_symm]
  have T (χ : X ⟶ smallSpaces.{w}) (i : Fin 2) (hχ : stdSimplex.δ i ≫ ε = const s ≫ χ) :
      ∃ j : (fiber (fibration χ).proj s : SSet) ⟶ (fibration ε).total,
        j ≫ totalMap ε (𝟙 _) (Category.comp_id _) = (fiber (fibration χ).proj s).ι ≫
          totalMap χ (𝟙 _) (Category.comp_id _) ∧
        IsPullback j (stdSimplex.isTerminalObj₀.from _) (fibration ε).proj (stdSimplex.δ i) := by
    have h := (fiber.isPullback (fibration χ).proj s).paste_horiz
      (isPullback_totalMap χ (𝟙 _) (Category.comp_id _))
    rw [← hχ] at h
    exact ⟨sqε.lift _ _ (h.w.trans (Category.assoc _ _ _).symm), sqε.lift_fst _ _ _,
      .of_right (by rw [sqε.lift_fst]; exact h) (sqε.lift_snd _ _ _) sqε⟩
  obtain ⟨i₀, hi₀, sq₀⟩ := T φ 1 hεδ₁
  obtain ⟨i₁, hi₁, sq₁⟩ := T ψ 0 hεδ₀
  refine isEquivalence_of_homotopy ε H sq₀ sq₁ (a₀ := 𝟙 _) (a₁ := fiber.map θ hθ s) ?_ ?_
    inferInstance (h s)
  · refine sqε.hom_ext ?_ ?_
    · rw [Category.id_comp, hi₀, Category.assoc, sqε.lift_fst, ← hxr, ← hl₀,
        ← lift_whiskerLeft_assoc]
      rfl
    · rw [Category.id_comp, sq₀.w, Category.assoc, sqε.lift_snd, ι₀_snd, stdSimplex.δ_one_eq_const,
        comp_const]
  · refine sqε.hom_ext ?_ ?_
    · rw [Category.assoc, hi₁, fiber.map_ι_assoc, Category.assoc, sqε.lift_fst, ← hyr, ← hl₁,
        ← lift_whiskerLeft_assoc]
      rfl
    · rw [Category.assoc, sq₁.w, Category.assoc, sqε.lift_snd, ι₁_snd, stdSimplex.δ_zero_eq_const,
        comp_const, comp_const]

end SSet.smallSpaces
