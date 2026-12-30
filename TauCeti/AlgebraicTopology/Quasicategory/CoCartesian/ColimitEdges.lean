/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Arrow
public import TauCeti.AlgebraicTopology.Quasicategory.Limit.Shapes
public import TauCeti.AlgebraicTopology.Quasicategory.SplitDiagram
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.HornFilling
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Equivalence

/-!
# Colimits of coCartesian edges

Let `p : X ⟶ S` be a categorical fibration of quasicategories. This file constructs coCartesian
lifts at the cone point of a colimit from coCartesian lifts at the vertices of the diagram. The
proof uses that coCartesian edges are the arrows that are initial over the pairs of a source and an
arrow of the base (`SSet.isInitialVertexOver_arrowRestriction_iff`), and that relatively initial
vertices are closed under colimits (`SSet.IsColimitCocone.isInitialVertexOver`).

## Main results

* `SSet.IsColimitCocone.of_isPullback`: a cocone in a fibre product is a colimit cocone if its
  images in the three factors are.
* `SSet.IsColimitCocone.exists_isCoCartesian_lift`: coCartesian lifts exist at the cone point of a
  colimit cocone if they exist at the vertices of the diagram.
* `SSet.IsColimitCocone.exists_isCoCartesian_lift_simplicialShape`: the case of a simplicial
  diagram in a fibre.

## References

* J. Lurie, *Higher Topos Theory*, §§2.4.1 and 4.3.1.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial

namespace SSet

variable {K X S : SSet.{u}}

/-- Every cocone in the terminal simplicial set is a colimit cocone. -/
private lemma isColimitCocone_toUnit (φ : join K Δ[0] ⟶ (𝟙_ SSet.{u})) : IsColimitCocone φ :=
  isColimitCocone_of_exists_extension fun _ _ _ _ _ ↦
    ⟨toUnit _, toUnit_unique _ _, toUnit_unique _ _⟩

/-- **Colimits in fibre products.** A cocone in `X ×_S T`, where `X ⟶ S` is an inner fibration, is
a colimit cocone if its images in `X`, `T` and `S` are colimit cocones. -/
theorem IsColimitCocone.of_isPullback {P T : SSet.{u}} [T.Quasicategory] {f : P ⟶ X} {g : P ⟶ T}
    {p : X ⟶ S} {q : T ⟶ S} [InnerFibration p] (h : IsPullback f g p q)
    {φ : join K Δ[0] ⟶ P} (hf : IsColimitCocone (φ ≫ f)) (hg : IsColimitCocone (φ ≫ g))
    (hp : IsColimitCocone (φ ≫ f ≫ p)) : IsColimitCocone φ := by
  refine isColimitCocone_of_exists_extension fun n a b ha hab ↦ ?_
  let Q := pushout (join.map (join.inl K Δ[0]) (𝟙 (∂Δ[n] : SSet))) (join.map (𝟙 K) ∂Δ[n].ι)
  let u : Q ⟶ join (join K Δ[0]) Δ[n] := pushout.desc (join.map (𝟙 _) ∂Δ[n].ι)
    (join.map (join.inl K Δ[0]) (𝟙 _)) (by simp [← join.map_comp])
  let t : Q ⟶ P := pushout.desc a b hab
  have hu : pushout.inl _ _ ≫ u = join.map (𝟙 _) ∂Δ[n].ι := pushout.inl_desc _ _ _
  have hu' : pushout.inr _ _ ≫ u = join.map (join.inl K Δ[0]) (𝟙 _) := pushout.inr_desc _ _ _
  have ht : join.inl _ _ ≫ pushout.inl _ _ ≫ t = φ := by rw [pushout.inl_desc, ha]
  -- Extend the image in `T` first, and then the image in `X` relative to `S`.
  have sq : CommSq (t ≫ g) u (toUnit T) (toUnit _) := ⟨toUnit_unique _ _⟩
  have : InnerFibration (toUnit T) :=
    (quasicategory_iff_of_isTerminal _ isTerminalTensorUnit).1 inferInstance
  have := IsColimitCocone.hasLift (p := toUnit T) (K := K) (j := ∂Δ[n].ι)
    (IsPushout.of_hasPushout _ _) hu hu' sq (by rwa [reassoc_of% ht]) (isColimitCocone_toUnit _)
  have sq' : CommSq (t ≫ f) u p (sq.lift ≫ q) := ⟨by
    rw [sq.fac_left_assoc, Category.assoc, Category.assoc, h.w]⟩
  have := IsColimitCocone.hasLift (K := K) (j := ∂Δ[n].ι)
    (IsPushout.of_hasPushout _ _) hu hu' sq' (by rwa [reassoc_of% ht]) (by
      rwa [show join.inl _ Δ[n] ≫ sq.lift ≫ q = φ ≫ f ≫ p by
        rw [← ht, Category.assoc, Category.assoc, ← Category.assoc t, sq'.w, reassoc_of% hu,
          join.inl_map_assoc, Category.id_comp]])
  have hw : u ≫ h.lift sq'.lift sq.lift sq'.fac_right = t := h.hom_ext
    (by rw [Category.assoc, h.lift_fst, sq'.fac_left])
    (by rw [Category.assoc, h.lift_snd, sq.fac_left])
  exact ⟨_, by rw [← hu, Category.assoc, hw, pushout.inl_desc],
    by rw [← hu', Category.assoc, hw, pushout.inr_desc]⟩

/-- **CoCartesian lifts at the cone point of a colimit.** Let `p : X ⟶ S` be a categorical fibration
of quasicategories, `φ` a colimit cocone in `X` whose image in `S` is a colimit cocone, and `α` a
cocone of arrows of `S` with source `φ ≫ p`, which is a colimit cocone. Suppose that at every vertex
of the diagram the arrow `α` has a coCartesian lift with source `φ`, and that every lift to `X` of
the diagram of targets has a colimit cocone in `X` with image a colimit cocone in `S`. Then
the arrow `α` at the cone point has a coCartesian lift with source the colimit `φ`. -/
theorem IsColimitCocone.exists_isCoCartesian_lift [S.Quasicategory] {p : X ⟶ S}
    [CategoricalFibration p] {φ : join K Δ[0] ⟶ X} (hφ : IsColimitCocone φ)
    (hφp : IsColimitCocone (φ ≫ p)) {α : join K Δ[0] ⟶ (ihom Δ[1]).obj S}
    (hα : IsColimitCocone α)
    (h₀ : α ≫ evalAt (stdSimplex.obj₀Equiv.symm 0) S = φ ≫ p)
    (hK : ∀ k : K _⦋0⦌, ∃ a : ((ihom Δ[1]).obj X) _⦋0⦌,
      (Edge.mk' (yonedaEquiv (ihomObj₀Equiv _ _ a))).IsCoCartesian p ∧
      (evalAt (stdSimplex.obj₀Equiv.symm 0) X).app _ a = (join.inl _ _ ≫ φ).app _ k ∧
      ((ihom Δ[1]).map p).app _ a = (join.inl _ _ ≫ α).app _ k)
    (h₁ : ∀ d : K ⟶ X, d ≫ p = join.inl _ _ ≫ α ≫ evalAt (stdSimplex.obj₀Equiv.symm 1) S →
      ∃ ψ : join K Δ[0] ⟶ X, join.inl _ _ ≫ ψ = d ∧ IsColimitCocone ψ ∧ IsColimitCocone (ψ ≫ p)) :
    ∃ a : ((ihom Δ[1]).obj X) _⦋0⦌,
      (Edge.mk' (yonedaEquiv (ihomObj₀Equiv _ _ a))).IsCoCartesian p ∧
      (evalAt (stdSimplex.obj₀Equiv.symm 0) X).app _ a = yonedaEquiv (join.inr _ _ ≫ φ) ∧
      ((ihom Δ[1]).map p).app _ a = yonedaEquiv (join.inr _ _ ≫ α) := by
  have : X.Quasicategory := quasicategory_of_innerFibration p
  let β : join K Δ[0] ⟶ pullback p (evalAt (stdSimplex.obj₀Equiv.symm 0) S) :=
    pullback.lift φ α h₀.symm
  have hβ₁ : β ≫ pullback.fst _ _ = φ := pullback.lift_fst _ _ _
  have hβ₂ : β ≫ pullback.snd _ _ = α := pullback.lift_snd _ _ _
  have hβ : IsColimitCocone β := .of_isPullback (IsPullback.of_hasPullback _ _)
    (by rwa [hβ₁]) (by rwa [hβ₂]) (by rwa [reassoc_of% hβ₁])
  -- Lift the diagram to coCartesian arrows.
  obtain ⟨l, hl, hl'⟩ := exists_lift_of_isInitialVertexOver (p := arrowRestriction p)
    (join.inl _ _ ≫ β) fun k ↦ by
      obtain ⟨a, ha, ha₁, ha₂⟩ := hK k
      refine ⟨a, (isInitialVertexOver_arrowRestriction_iff a).2 ha, ?_⟩
      apply yonedaEquiv.symm.injective
      refine pullback.hom_ext ?_ ?_
      · rw [yonedaEquiv_symm_comp, yonedaEquiv_symm_comp, ← NatTrans.comp_app_apply,
          ← NatTrans.comp_app_apply, arrowRestriction_fst, Category.assoc, hβ₁, ha₁]
      · rw [yonedaEquiv_symm_comp, yonedaEquiv_symm_comp, ← NatTrans.comp_app_apply,
          ← NatTrans.comp_app_apply, arrowRestriction_snd, Category.assoc, hβ₂, ha₂]
  have hl₀ : l ≫ evalAt (stdSimplex.obj₀Equiv.symm 0) X = join.inl _ _ ≫ φ := by
    rw [← arrowRestriction_fst p, reassoc_of% hl, hβ₁]
  have hl₁ : l ≫ (ihom Δ[1]).map p = join.inl _ _ ≫ α := by
    rw [← arrowRestriction_snd p, reassoc_of% hl, hβ₂]
  obtain ⟨ψ, hψ, hψc, hψp⟩ := h₁ (l ≫ evalAt (stdSimplex.obj₀Equiv.symm 1) X) (by
    rw [Category.assoc, ← ihom_map_evalAt, reassoc_of% hl₁])
  -- The lifted diagram has a pointwise colimit.
  have hpt (s : (Δ[1] : SSet.{u}) _⦋0⦌) : ∃ θ : join K Δ[0] ⟶ X,
      join.inl _ _ ≫ θ = l ≫ evalAt s X ∧ IsColimitCocone θ ∧ IsColimitCocone (θ ≫ p) := by
    obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective s
    fin_cases j
    · exact ⟨φ, hl₀.symm, hφ, hφp⟩
    · exact ⟨ψ, hψ, hψc, hψp⟩
  obtain ⟨θ, hθ, hθc⟩ := (exists_isColimitCocone_iff l).2
    (coslice.exists_isColimit_of_forall_evalAt fun s ↦ (exists_isColimitCocone_iff _).1
      ((hpt s).imp fun _ h ↦ ⟨h.1, h.2.1⟩))
  have hθs (s) : IsColimitCocone (θ ≫ evalAt s X) := hθc.comp_evalAt
    (fun s ↦ by rw [hθ]; exact (hpt s).imp fun _ h ↦ ⟨h.1, h.2.1⟩) s
  have hθp (s) : IsColimitCocone (θ ≫ evalAt s X ≫ p) := by
    obtain ⟨θ', h, hc, hp⟩ := hpt s
    rw [← Category.assoc]
    exact hc.comp_of_comp (hθs s) (by rw [h, reassoc_of% hθ]) hp
  have hθr : IsColimitCocone (θ ≫ arrowRestriction p) :=
    .of_isPullback (IsPullback.of_hasPullback _ _)
      (by rw [Category.assoc, arrowRestriction_fst]; exact hθs _)
      (isColimitCocone_of_forall_evalAt _ fun s ↦ by
        rw [Category.assoc, Category.assoc, arrowRestriction_snd_assoc, ihom_map_evalAt]
        exact hθp s)
      (by rw [Category.assoc, arrowRestriction_fst_assoc]; exact hθp _)
  obtain ⟨m, hm, hml, hmβ⟩ := exists_isColimitCocone_lift (p := arrowRestriction p) hθ hθc hθr hβ
    hl.symm
  have hi := hm.isInitialVertexOver (p := arrowRestriction p) (by rwa [hmβ]) fun k ↦ by
    have := hl' k
    rwa [← hml] at this
  refine ⟨_, (isInitialVertexOver_arrowRestriction_iff _).1 hi, ?_, ?_⟩
  · rw [← yonedaEquiv_comp, Category.assoc, ← arrowRestriction_fst p, reassoc_of% hmβ, hβ₁]
  · rw [← yonedaEquiv_comp, Category.assoc, ← arrowRestriction_snd p, reassoc_of% hmβ, hβ₂]

/-- **CoCartesian lifts at the colimit of a simplicial object of a fibre.** Let `φ` be a colimit
cocone of a simplicial object of the fibre of `p` over `s`, and `e : s ⟶ s'` an edge of `S`. If the
terms of the simplicial object have coCartesian lifts of `e`, and simplicial objects of the fibre
over `s'` have colimits in this fibre which are colimits in `X`, then the colimit has a coCartesian
lift of `e`. -/
theorem IsColimitCocone.exists_isCoCartesian_lift_simplicialShape [S.Quasicategory] {p : X ⟶ S}
    [CategoricalFibration p] {s s' : S _⦋0⦌} (e : Edge s s')
    {φ : join simplicialShape.{u} Δ[0] ⟶ X} (hφ : IsColimitCocone φ) (hφp : φ ≫ p = const s)
    (hK : ∀ k : simplicialShape.{u} _⦋0⦌, ∃ (y : X _⦋0⦌)
      (e' : Edge ((join.inl _ _ ≫ φ).app _ k) y), e'.IsCoCartesian p ∧ p.app _ e'.edge = e.edge)
    (h₁ : ∀ d : simplicialShape.{u} ⟶ X, d ≫ p = const s' →
      ∃ ψ : join simplicialShape.{u} Δ[0] ⟶ X,
        join.inl _ _ ≫ ψ = d ∧ IsColimitCocone ψ ∧ ψ ≫ p = const s') :
    ∃ (y : X _⦋0⦌) (e' : Edge (yonedaEquiv (join.inr _ _ ≫ φ)) y),
      e'.IsCoCartesian p ∧ p.app _ e'.edge = e.edge := by
  let α : join simplicialShape.{u} Δ[0] ⟶ (ihom Δ[1]).obj S :=
    const ((ihomObj₀Equiv _ _).symm (yonedaEquiv.symm e.edge))
  have hs : (yonedaEquiv.symm e.edge).app _ (stdSimplex.obj₀Equiv.symm 0) = s :=
    e.yonedaEquiv_symm_edge_app_zero
  have ht : (yonedaEquiv.symm e.edge).app _ (stdSimplex.obj₀Equiv.symm 1) = s' :=
    e.yonedaEquiv_symm_edge_app_one
  obtain ⟨a, ha, ha₁, ha₂⟩ := hφ.exists_isCoCartesian_lift (α := α)
    (by rw [hφp]; exact simplicialShape.isColimitCocone_const s)
    (simplicialShape.isColimitCocone_const _)
    (by rw [const_comp, evalAt_app_ihomObj₀Equiv_symm, hs, hφp])
    (fun k ↦ by
      obtain ⟨y, e', he', h⟩ := hK k
      refine ⟨(ihomObj₀Equiv _ _).symm (yonedaEquiv.symm e'.edge), ?_, ?_, ?_⟩
      · refine he'.of_edge_eq ?_
        rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, Edge.mk'_edge]
      · rw [evalAt_app_ihomObj₀Equiv_symm, Edge.yonedaEquiv_symm_edge_app_zero]
      · refine (ihomObj₀Equiv _ _).injective ?_
        rw [ihomObj₀Equiv_ihom_map_app, Equiv.apply_symm_apply, yonedaEquiv_symm_comp, h,
          comp_const]
        simp)
    (fun d hd ↦ by
      obtain ⟨ψ, h, hψ, hp⟩ := h₁ d (by
        rw [hd, const_comp, evalAt_app_ihomObj₀Equiv_symm, ht, comp_const])
      exact ⟨ψ, h, hψ, by rw [hp]; exact simplicialShape.isColimitCocone_const s'⟩)
  have ha₁' : (yonedaEquiv.symm (yonedaEquiv (ihomObj₀Equiv _ _ a))).app _
      (stdSimplex.obj₀Equiv.symm 0) = yonedaEquiv (join.inr _ _ ≫ φ) := by
    rw [← ha₁, Equiv.symm_apply_apply, ← evalAt_app_ihomObj₀Equiv_symm, Equiv.symm_apply_apply]
  let e' := Edge.mk' (yonedaEquiv (ihomObj₀Equiv _ _ a))
  refine ⟨_, e'.ofEq (e'.yonedaEquiv_symm_edge_app_zero.symm.trans ha₁') rfl,
    ha.of_edge_eq (Edge.ofEq_edge _ _ _).symm, (congrArg _ (Edge.ofEq_edge _ _ _)).trans ?_⟩
  have h := congrArg (fun z ↦ yonedaEquiv (ihomObj₀Equiv _ _ z)) ha₂
  dsimp only at h
  rw [ihomObj₀Equiv_ihom_map_app, comp_const, yonedaEquiv_const] at h
  rw [Edge.mk'_edge, ← yonedaEquiv_comp, h, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

end SSet
