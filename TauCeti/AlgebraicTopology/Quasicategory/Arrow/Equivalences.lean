/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.Isom
public import TauCeti.AlgebraicTopology.Quasicategory.Limit.Basic
import TauCeti.AlgebraicTopology.Quasicategory.HomotopyCategory
import TauCeti.AlgebraicTopology.Quasicategory.HomotopyCategory.TwoMorphism
import TauCeti.AlgebraicTopology.SimplicialSet.Homotopy.Component
import TauCeti.AlgebraicTopology.Quasicategory.Comma.Edge
import TauCeti.AlgebraicTopology.Quasicategory.Limit.Edge
import TauCeti.AlgebraicTopology.Quasicategory.Limit.Interchange
import TauCeti.AlgebraicTopology.Quasicategory.Limit.Objectwise
import TauCeti.AlgebraicTopology.Quasicategory.PointwiseEquivalence
import TauCeti.AlgebraicTopology.Quasicategory.Slice.Edge

/-!
# Equivalences in the quasicategory of arrows

Let `D` be a quasicategory. The equivalences of `D` form a class of objects of the quasicategory
`Fun(Δ[1], D)` of arrows of `D` which is closed under colimits
(`SSet.mem_isom_of_forall_isColimit`). It is a reflective subcategory: an arrow `a₀ ⟶ a₁` maps to
the identity of `a₁`, and every map from it to an equivalence factors through the identity of `a₁`
(`SSet.slice.exists_edge_constMaps`).
-/

public section

universe u

open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory Limits Simplicial

namespace SSet

open HomotopyCategory

/-- The natural transformation from the identity of `Fun(K, Z)` to evaluation at `x` followed by the
constant functors, for a contraction of `K` onto `x`. -/
private noncomputable def homotopyConstMapsEvalAt {K : SSet.{u}} {x : K _⦋0⦌}
    (H : Homotopy (𝟙 K) (const x)) (Z : SSet.{u}) :
    Homotopy (𝟙 _) (evalAt x Z ≫ constMaps K Z) := by
  let h : (ihom K).obj Z ⊗ Δ[1] ⟶ (ihom K).obj Z :=
    curry (lift (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ H.h) (snd _ _ ≫ fst _ _) ≫ (ihom.ev K).app Z)
  have key (i : Δ[1] _⦋0⦌) : lift (𝟙 _) (const i) ≫ h =
      curry (lift (fst _ _ ≫ lift (𝟙 K) (const i) ≫ H.h) (snd _ _) ≫ (ihom.ev K).app Z) := by
    have hi : K ◁ lift (𝟙 ((ihom K).obj Z)) (const i) ≫ lift (fst _ _) (snd _ _ ≫ snd _ _) =
        fst _ _ ≫ lift (𝟙 K) (const i) := by
      ext : 1 <;> simp
    rw [← curry_natural_left]
    simp [comp_lift_assoc, reassoc_of% hi]
  refine Homotopy.mk' h ?_ ?_
  · rw [ι₀, key, ← ι₀, H.h₀]
    simp [← uncurry_id_eq_ev]
  · rw [ι₁, key, ← ι₁, H.h₁, evalAt_constMaps, evalAt_eq, comp_lift_assoc]
    simp

/-- Naturality of the components of a homotopy, in the homotopy category. -/
lemma Homotopy.homMk_component_naturality {X Y : SSet.{u}} {f g : X ⟶ Y}
    (H : Homotopy f g) {x y : X _⦋0⦌} (e : Edge x y) :
    homMk (e.map f) ≫ homMk (H.component y) = homMk (H.component x) ≫ homMk (e.map g) := by
  have key {x y₁ y₂ z x' y₁' y₂' z' : Y _⦋0⦌} {e₁ : Edge x y₁} {f₁ : Edge y₁ z} {e₂ : Edge x y₂}
      {f₂ : Edge y₂ z} {e₁' : Edge x' y₁'} {f₁' : Edge y₁' z'} {e₂' : Edge x' y₂'}
      {f₂' : Edge y₂' z'} (he₁ : e₁.edge = e₁'.edge) (hf₁ : f₁.edge = f₁'.edge)
      (he₂ : e₂.edge = e₂'.edge) (hf₂ : f₂.edge = f₂'.edge)
      (h : homMk e₁ ≫ homMk f₁ = homMk e₂ ≫ homMk f₂) :
      homMk e₁' ≫ homMk f₁' = homMk e₂' ≫ homMk f₂' := by
    obtain rfl : x = x' := by rw [← e₁.src_eq, ← e₁'.src_eq, he₁]
    obtain rfl : z = z' := by rw [← f₁.tgt_eq, ← f₁'.tgt_eq, hf₁]
    exact homMk_comp_homMk_eq_comp_of_edge_eq he₁ hf₁ he₂ hf₂ h
  let v : Edge (yonedaEquiv (stdSimplex.δ 1) : (Δ[1] : SSet.{u}) _⦋0⦌)
      (yonedaEquiv (stdSimplex.δ 0)) := Edge.mk (yonedaEquiv (𝟙 _))
        (by rw [← stdSimplex.yonedaEquiv_δ_comp, Category.comp_id])
        (by rw [← stdSimplex.yonedaEquiv_δ_comp, Category.comp_id])
  have h₁ := homMk_comp_homMk (((Edge.CompStruct.compId e).tensor (.idComp v)).map H.h)
  have h₂ := homMk_comp_homMk (((Edge.CompStruct.idComp e).tensor (.compId v)).map H.h)
  have hv (x : X _⦋0⦌) : (((Edge.id x).tensor v).map H.h).edge = (H.component x).edge := by
    rw [component_edge, yonedaEquiv_comp, Edge.map_edge, Edge.tensor_edge, Edge.id_edge,
      σ_zero_eq_yonedaEquiv_const]
    rfl
  refine key ?_ (hv y) (hv x) ?_ (h₁.trans h₂.symm)
  · rw [Edge.map_edge, Edge.map_edge, Edge.tensor_edge]
    refine .trans (congrArg _ (Prod.ext (ι₀_app_fst _).symm (stdSimplex.ext _ _ fun i ↦ ?_)))
      (congrArg (fun t ↦ t.app _ e.edge) H.h₀)
    rw [ι₀_app_snd_apply]
    fin_cases i <;> rfl
  · rw [Edge.map_edge, Edge.map_edge, Edge.tensor_edge]
    refine .trans (congrArg _ (Prod.ext (ι₁_app_fst _).symm (stdSimplex.ext _ _ fun i ↦ ?_)))
      (congrArg (fun t ↦ t.app _ e.edge) H.h₁)
    rw [ι₁_app_snd_apply]
    fin_cases i <;> rfl

private lemma lift_homotopyConstMapsEvalAt_h {K : SSet.{u}} {x : K _⦋0⦌}
    (H : Homotopy (𝟙 K) (const x)) (Z : SSet.{u}) (v : ((ihom K).obj Z) _⦋0⦌) (i : K _⦋0⦌) :
    lift (const v) (𝟙 Δ[1]) ≫ (homotopyConstMapsEvalAt H Z).h ≫ evalAt i Z =
      lift (const i) (𝟙 Δ[1]) ≫ H.h ≫ ihomObj₀Equiv K Z v := by
  rw [homotopyConstMapsEvalAt, Homotopy.mk'_h, curry_evalAt, ihomObj₀Equiv_apply]
  simp only [comp_lift_assoc, lift_fst, lift_snd, lift_snd_assoc, comp_const,
    Category.comp_id, Category.id_comp]

/-- The natural transformation from an arrow to the identity of its target is an equivalence at
the equivalences. -/
private lemma isEquivalence_component_homotopyConstMapsEvalAt {D : SSet.{u}} [Quasicategory D]
    (x : ((ihom Δ[1]).obj D) _⦋0⦌) (hx : x ∈ (isom D).obj (Opposite.op ⦋0⦌)) :
    ((homotopyConstMapsEvalAt (stdSimplex.contractionLast.{u} 1) D).component x).IsEquivalence := by
  rw [mem_isom_obj_zero_iff] at hx
  rw [Edge.isEquivalence_iff_forall_isEquivalence_map_evalAt]
  intro i
  have he : ((homotopyConstMapsEvalAt (stdSimplex.contractionLast.{u} 1) D).component x |>.map
      (evalAt i D)).edge = (ihomObj₀Equiv _ D x).app _ (yonedaEquiv
        (lift (const i) (𝟙 Δ[1]) ≫ (stdSimplex.contractionLast.{u} 1).h)) := by
    rw [Edge.map_edge, Homotopy.component_edge, ← yonedaEquiv_comp, Category.assoc,
      lift_homotopyConstMapsEvalAt_h, ← yonedaEquiv_comp, Category.assoc]
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective i
  fin_cases i
  · refine (Edge.isEquivalence_iff_of_edge_eq ?_).1 hx
    refine (Edge.mk'_edge _).trans (.trans (congrArg _ (stdSimplex.ext _ _ fun k ↦ ?_)) he.symm)
    refine .trans ?_ (stdSimplex.contractionLast_h_app_apply _ _ k).symm
    fin_cases k <;> rfl
  · refine (Edge.isEquivalence_iff_of_edge_eq ?_).2 (Edge.isEquivalence_id
      ((ihomObj₀Equiv _ D x).app _ (stdSimplex.obj₀Equiv.symm 1)))
    refine he.trans (.trans (congrArg (fun t ↦ (ihomObj₀Equiv _ D x).app _ (yonedaEquiv t))
      (stdSimplex.lift_const_last_contractionLast_h 1 (𝟙 _))) ?_)
    rw [← σ_zero_eq_yonedaEquiv_const, Edge.id_edge, σ_naturality_apply]
    rfl

/-- Every map `u` from an arrow `a` of `D` to an equivalence factors through the identity of the
target of `a`. -/
theorem slice.exists_edge_constMaps {D : SSet.{u}} [Quasicategory D]
    {x : ((ihom Δ[1]).obj D) _⦋0⦌} (hx : x ∈ (isom D).obj (Opposite.op ⦋0⦌))
    (u : (slice (const x : Δ[0] ⟶ (ihom Δ[1]).obj D)) _⦋0⦌) :
    ∃ q, (slice.π (const x : Δ[0] ⟶ (ihom Δ[1]).obj D)).app _ q = (constMaps Δ[1] D).app _
      ((evalAt (stdSimplex.obj₀Equiv.symm 1) D).app _ ((slice.π _).app _ u)) ∧
      Nonempty (Edge u q) := by
  let H := homotopyConstMapsEvalAt (stdSimplex.contractionLast.{u} 1) D
  let f : Edge ((slice.π _).app _ u) x := Edge.mk (leg u (yonedaEquiv (𝟙 Δ[0]))).edge
    (leg u _).src_eq ((leg u _).tgt_eq.trans (by simp))
  have hη : IsIso (homMk (H.component x)) :=
    (Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk _).1
      (isEquivalence_component_homotopyConstMapsEvalAt x hx)
  have hn := H.homMk_component_naturality f
  rw [← IsIso.eq_comp_inv, Category.assoc] at hn
  obtain ⟨β, hβ⟩ := homMk_surjective (homMk (f.map (evalAt _ D ≫ constMaps Δ[1] D)) ≫
    inv (homMk (H.component x)))
  rw [← hβ] at hn
  obtain ⟨h⟩ := (homMk_comp_homMk_eq_iff _ _ _).1 hn.symm
  obtain ⟨q, hq, -, hq'⟩ := slice.exists_edge_of_compStruct u _ β h rfl
  exact ⟨q, hq, hq'⟩

/-- The generic arrow, as a cocone under its source. -/
private lemma exists_coslice_edge_eq : ∃ e : (coslice (const (stdSimplex.obj₀Equiv.symm 0) :
    Δ[0] ⟶ (Δ[1] : SSet.{u}))) _⦋0⦌, ∀ {D : SSet.{u}} [Quasicategory D]
      (F : ((ihom Δ[1]).obj D) _⦋0⦌) {r : Δ[0] ⟶ D}
      (h : 𝟙 _ ≫ const (stdSimplex.obj₀Equiv.symm 0) ≫ ihomObj₀Equiv _ D F = r),
      coslice.IsColimit r ((coslice.map (𝟙 Δ[0]) _ h).app _ e) ↔
        F ∈ (isom D).obj (Opposite.op ⦋0⦌) := by
  let a : Edge (X := (Δ[1] : SSet.{u})) (stdSimplex.obj₀Equiv.symm 0)
      (stdSimplex.obj₀Equiv.symm 1) :=
    Edge.mk (stdSimplex.edge 1 0 1 (Fin.zero_le _)) (by ext i; fin_cases i; rfl)
      (by ext i; fin_cases i; rfl)
  let e := (join.coneEdgeEquiv _ _).symm a
  refine ⟨coslice.objEquiv.symm ⟨e.val, e.property.1⟩, fun F _ h ↦ ?_⟩
  rw [coslice.isColimit_iff_isEquivalence_edge _ (stdSimplex.obj₀Equiv.symm 0),
    mem_isom_obj_zero_iff]
  refine Edge.isEquivalence_iff_of_edge_eq ((coslice.edge_map_app (𝟙 _) _ h _ _).trans ?_)
  refine .trans (congrArg _ ?_) (Edge.mk'_edge _).symm
  rw [coslice.edge_edge, stdSimplex.isTerminalObj₀.hom_ext (const _) (𝟙 Δ[0]), join.map_id]
  simp [e, a]

/-- **Colimits of equivalences are equivalences.** If the values at both vertices of `Δ[1]` of a
cocone under a diagram of equivalences of `D` in `Fun(Δ[1], D)` are colimit cocones, then its cone
point is an equivalence. -/
theorem mem_isom_of_forall_isColimit {D K : SSet.{u}} [Quasicategory D]
    {p : K ⟶ (ihom Δ[1]).obj D} (c : (coslice p) _⦋0⦌)
    (hc : ∀ i, coslice.IsColimit (p ≫ evalAt i D)
      ((coslice.map (𝟙 K) (evalAt i D) (Category.id_comp _)).app _ c))
    (hp : ∀ k, p.app _ k ∈ (isom D).obj (Opposite.op ⦋0⦌)) :
    (coslice.π p).app _ c ∈ (isom D).obj (Opposite.op ⦋0⦌) := by
  obtain ⟨e, he⟩ := exists_coslice_edge_eq.{u}
  exact (he _ rfl).1 (coslice.isColimit_map_of_forall_isColimit c hc e
    (fun k ↦ (he _ (Category.id_comp _)).2 (hp k)) rfl)

end SSet

end
