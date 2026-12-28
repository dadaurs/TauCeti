/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.PushforwardSquare
public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.SegalCondition
import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Square
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Families
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.BaseSimplex
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.JointDetection
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Local
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.RelativeTransport
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.SegalTransport
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.TransportComposition

/-!
# Locally Cartesian edges of a coCartesian fibration

Let `q : Y ⟶ B` be a coCartesian fibration. An edge `f : y ⟶ z` of `Y` over an edge `e` of `B` is
Cartesian as soon as it is Cartesian in the base change of `q` along `e : Δ[1] ⟶ B`: a map from `x`
to `y` in `Y` is the same as a map to `y` from the pushforward of `x` to the fibre which contains
`y`. Hence the Cartesian edges of a base change of `q` are those with Cartesian image in `Y`.

## Main results

* `SSet.Edge.isCartesian_map_of_isPullback_stdSimplex`: Cartesian edges are detected over an edge of
  the base.
* `SSet.Edge.isCartesian_map_iff_of_isPullback`: Cartesian edges in a base change.
* `SSet.pushforwardPreservesCartesian_comp_iff`: whether pushforward along a square preserves
  Cartesian edges can be checked after base change.

## References

* J. Lurie, *Higher Topos Theory*, Corollary 5.2.2.4 and Proposition 2.4.2.8.
-/

public section

universe v u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite

namespace SSet

variable {Y B Y' B' : SSet.{u}} {q : Y ⟶ B}

/-- The Segal condition holds along a single equivalence. -/
lemma isSegalAlong_of_isEquivalence [CoCartesianFibration q] {ι : Type v} [Unique ι] {s : B _⦋0⦌}
    {r : ι → B _⦋0⦌} {e : ∀ i, Edge s (r i)} (he : ∀ i, (e i).IsEquivalence) :
    IsSegalAlong q e := by
  let T i := (CoCartesianFibration.exists_transport q (e i)).some
  refine (isSegalAlong_iff q e).2 ⟨T, ?_⟩
  let d : (⟨fiber q (r default), inferInstance⟩ : QCat.{u}) ≅
      ⟨∏ᶜ fun i ↦ (fiber q (r i) : SSet), inferInstance⟩ :=
    ObjectProperty.isoMk _ (productUniqueIso fun i ↦ (fiber q (r i) : SSet)).symm
  have hd : ObjectProperty.homMk (CoCartesianTransport.piFunctor T) =
      (ObjectProperty.homMk (T default).functor : (⟨fiber q s, inferInstance⟩ : QCat.{u}) ⟶
        ⟨fiber q (r default), inferInstance⟩) ≫ d.hom := by
    refine ObjectProperty.hom_ext _ ?_
    refine Pi.hom_ext _ _ fun i ↦ ?_
    obtain rfl := Unique.eq_default i
    have : (T default).functor ≫ (productUniqueIso fun i ↦ (fiber q (r i) : SSet)).inv ≫
        Pi.π (fun i ↦ (fiber q (r i) : SSet)) default = (T default).functor := by simp
    exact (CoCartesianTransport.piFunctor_π _ _).trans
      (this.symm.trans (Category.assoc _ _ _).symm)
  rw [hd]
  exact ((T default).isCategoricalEquivalence_functor (he default)).comp (.of_isIso d.hom)

namespace Edge

/-- The homotopy on `Δ[2]` from the identity to the retraction onto the last edge. -/
private def lastEdgeHomotopy : (Δ[2] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[2] where
  app _ := ↾fun x ↦ stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    ⟨fun i ↦ max ((stdSimplex.objEquiv x.1).toOrderHom i)
      ((stdSimplex.objEquiv x.2).toOrderHom i).castSucc, fun _ _ hij ↦ max_le_max
        ((stdSimplex.objEquiv x.1).toOrderHom.monotone hij)
        ((stdSimplex.objEquiv x.2).toOrderHom.monotone hij)⟩)
  naturality _ _ _ := rfl

private lemma ι₀_comp_lastEdgeHomotopy : ι₀ ≫ lastEdgeHomotopy.{u} = 𝟙 _ := by
  refine NatTrans.ext (funext fun d ↦ ?_)
  refine ConcreteCategory.hom_ext _ _ fun x ↦ stdSimplex.ext _ _ fun i ↦ ?_
  exact max_eq_left (Fin.zero_le _)

private lemma ι₁_comp_lastEdgeHomotopy : ι₁ ≫ lastEdgeHomotopy.{u} =
    stdSimplex.σ 0 ≫ stdSimplex.δ 0 := by
  refine NatTrans.ext (funext fun d ↦ ?_)
  refine ConcreteCategory.hom_ext _ _ fun x ↦ stdSimplex.ext _ _ fun i ↦ ?_
  exact (by decide : ∀ a : Fin 3, max a 1 = (0 : Fin 3).succAbove (Fin.predAbove 0 a))
    ((stdSimplex.objEquiv x).toOrderHom i)

private lemma δ_whiskerRight_lastEdgeHomotopy :
    stdSimplex.δ 0 ▷ Δ[1] ≫ lastEdgeHomotopy.{u} = fst _ _ ≫ stdSimplex.δ 0 := by
  refine NatTrans.ext (funext fun d ↦ ?_)
  refine ConcreteCategory.hom_ext _ _ fun x ↦ stdSimplex.ext _ _ fun i ↦ ?_
  exact (by decide : ∀ (a b : Fin 2), max ((0 : Fin 3).succAbove a) b.castSucc =
    (0 : Fin 3).succAbove a) ((stdSimplex.objEquiv x.1).toOrderHom i)
      ((stdSimplex.objEquiv x.2).toOrderHom i)

variable [CoCartesianFibration q] [Quasicategory B]

/-- **Cartesian edges are detected over an edge of the base.** -/
theorem isCartesian_map_of_isPullback_stdSimplex {K₁ : SSet.{u}} {t₁ : K₁ ⟶ Y} {p₁ : K₁ ⟶ Δ[1]}
    {φ : Δ[1] ⟶ B} (sq₁ : IsPullback t₁ p₁ q φ) {y z : K₁ _⦋0⦌} {f : Edge y z}
    (hf : f.IsCartesian p₁) (hfe : p₁.app _ f.edge = yonedaEquiv (𝟙 _)) :
    (f.map t₁).IsCartesian q := by
  refine isCartesian_of_forall_isPullback _ fun {K t r τ} sq a b f' hf' hr ↦ ?_
  have : CoCartesianFibration r := .of_isPullback sq
  let i : Δ[1] ⟶ K := yonedaEquiv.symm f'.edge
  have hir : i ≫ r = stdSimplex.δ 0 := by
    rw [yonedaEquiv_symm_comp, ← Edge.map_edge, hr, Equiv.symm_apply_apply]
  have hit : i ≫ t = yonedaEquiv.symm (f.map t₁).edge := by
    rw [yonedaEquiv_symm_comp, ← Edge.map_edge, hf']
  have hτ : stdSimplex.δ 0 ≫ τ = φ := by
    rw [← hir, Category.assoc, ← sq.w, reassoc_of% hit, yonedaEquiv_symm_comp, Edge.map_edge,
      ← NatTrans.comp_app_apply, sq₁.w, NatTrans.comp_app_apply, hfe, ← yonedaEquiv_comp,
      Category.id_comp, Equiv.symm_apply_apply]
  have : Mono i := by
    have : Mono (i ≫ r) := by rw [hir]; infer_instance
    exact mono_of_mono i r
  let θ : Δ[2] ⊗ Δ[1] ⟶ B := lastEdgeHomotopy ≫ τ
  have hθ : ι₀ ≫ θ = τ := by rw [reassoc_of% ι₀_comp_lastEdgeHomotopy]
  have hθ₁ : ι₁ ≫ θ = stdSimplex.σ 0 ≫ φ := by
    rw [reassoc_of% ι₁_comp_lastEdgeHomotopy, hτ]
  -- The constant transport of `f`, extended to the base change along `τ`.
  let R₀ : RelativeTransport q (i ≫ t) (i ≫ r) θ :=
    { homotopy := fst _ _ ≫ i ≫ t
      ι₀_homotopy := by simp
      homotopy_comp := by
        rw [hir, reassoc_of% δ_whiskerRight_lastEdgeHomotopy, ← hir, Category.assoc,
          Category.assoc, Category.assoc, sq.w]
      isCoCartesian x := (Edge.isCoCartesian_id (p := q) ((i ≫ t).app _ x)).of_edge_eq (by
        rw [Edge.mk'_edge, lift_fst_assoc, const_comp, yonedaEquiv_const_one]) }
  obtain ⟨S, hS⟩ := RelativeTransport.exists_extension (q := q) (t := t) (r := r)
    (θ := θ) (by rw [hθ, sq.w]) i R₀
  have key (j : Fin 2) (x w : K _⦋0⦌) (hw : i.app _ (stdSimplex.obj₀Equiv.symm j) = w)
      (hx : r.app _ x = r.app _ w) :
      IsWeakHomotopyEquivalence (Pi.lift fun _ : PUnit.{u + 1} ↦
        mappingSpace.map x w S.functor) := by
    subst hw
    refine RelativeTransport.isWeakHomotopyEquivalence_piLift_mappingSpace_map (fun _ ↦ S) sq
      (fun _ ↦ hθ) (isSegalAlong_of_isEquivalence fun _ ↦ ?_) hx rfl
    refine (Edge.isEquivalence_iff_of_edge_eq (e := Edge.id (τ.app _ (r.app _ (i.app _
      (stdSimplex.obj₀Equiv.symm j))))) ?_).1 (Edge.isEquivalence_id _)
    have hj : r.app _ (i.app _ (stdSimplex.obj₀Equiv.symm j)) =
        (stdSimplex.δ 0).app _ (stdSimplex.obj₀Equiv.symm j) := by
      rw [← NatTrans.comp_app_apply, hir]
    rw [homotopyEdge_edge, hj, Edge.id_edge, σ_zero_eq_yonedaEquiv_const, ← const_comp,
      ← const_comp, ← Category.comp_id (𝟙 Δ[1]), ← lift_whiskerRight_assoc,
      reassoc_of% δ_whiskerRight_lastEdgeHomotopy, lift_fst_assoc, Category.assoc]
    
  have : InnerFibration (pullback.snd q (ι₁ ≫ θ)) :=
    .of_isPullback (IsPullback.of_hasPullback q (ι₁ ≫ θ))
  refine isCartesian_of_forall_isCartesian_map (fun _ : PUnit.{u + 1} ↦ S.functor)
    (fun _ ↦ S.functor_snd)
    (fun _ _ _ c hc ↦ S.isCoCartesian_map_functor c (by rw [hθ]; exact sq) hc) f'
    (fun x ↦ key 0 x a f'.yonedaEquiv_symm_edge_app_zero)
    (fun x ↦ key 1 x b f'.yonedaEquiv_symm_edge_app_one) fun _ ↦ ?_
  -- The target of the transport is a base change of `K₁`.
  have hp : IsPullback (pullback.fst q (ι₁ ≫ θ)) (pullback.snd q (ι₁ ≫ θ)) q
      (stdSimplex.σ 0 ≫ φ) := by
    have {P : SSet.{u}} {a : P ⟶ Y} {b : P ⟶ Δ[2]} {c c' : Δ[2] ⟶ B} (h : c = c')
        (h' : IsPullback a b q c) : IsPullback a b q c' := h ▸ h'
    exact this hθ₁ (.of_hasPullback _ _)
  let g : pullback q (ι₁ ≫ θ) ⟶ K₁ := sq₁.lift (pullback.fst _ _) (pullback.snd _ _ ≫
    stdSimplex.σ 0) (by rw [hp.w, Category.assoc])
  have hg : IsPullback g (pullback.snd q (ι₁ ≫ θ)) p₁ (stdSimplex.σ 0) :=
    .of_right (h₁₂ := t₁) (h₂₂ := φ) (by rwa [sq₁.lift_fst]) (sq₁.lift_snd _ _ _) sq₁
  refine .of_isPullback hg (hf.of_edge_eq ?_)
  refine yonedaEquiv.symm.injective (sq₁.hom_ext ?_ ?_)
  · rw [yonedaEquiv_symm_comp, yonedaEquiv_symm_comp, Edge.map_edge, Edge.map_edge,
      ← NatTrans.comp_app_apply, sq₁.lift_fst, ← NatTrans.comp_app_apply,
      ← yonedaEquiv.apply_symm_apply f'.edge, S.functor_fst_app_yonedaEquiv, hS,
      ι₁_fst_assoc, hit, Equiv.apply_symm_apply, Edge.map_edge]
  · rw [yonedaEquiv_symm_comp, yonedaEquiv_symm_comp, Edge.map_edge, Edge.map_edge,
      ← NatTrans.comp_app_apply, sq₁.lift_snd, ← NatTrans.comp_app_apply, S.functor_snd_assoc, hfe,
      NatTrans.comp_app_apply, ← Edge.map_edge f' r, hr, ← yonedaEquiv_comp,
      show stdSimplex.δ 0 ≫ stdSimplex.σ 0 = 𝟙 Δ[1] from
        CosimplicialObject.δ_comp_σ_self stdSimplex (i := 0)]

variable {t : Y' ⟶ Y} {q' : Y' ⟶ B'} {b : B' ⟶ B}

/-- **Cartesian edges in a base change** of a coCartesian fibration are those with Cartesian
image. -/
theorem isCartesian_map_iff_of_isPullback (sq : IsPullback t q' q b) {x y : Y' _⦋0⦌}
    (e : Edge x y) : (e.map t).IsCartesian q ↔ e.IsCartesian q' := by
  refine ⟨fun h ↦ h.of_isPullback sq, fun h ↦ ?_⟩
  have sq₁ := IsPullback.of_hasPullback q' (yonedaEquiv.symm (q'.app _ e.edge))
  let l := sq₁.lift (yonedaEquiv.symm e.edge) (𝟙 _) (by rw [yonedaEquiv_symm_comp,
    Category.id_comp])
  let f := Edge.mk' (yonedaEquiv l)
  have hf : (pullback.fst q' (yonedaEquiv.symm (q'.app _ e.edge))).app _ f.edge = e.edge := by
    rw [Edge.mk'_edge, ← yonedaEquiv_comp, sq₁.lift_fst, Equiv.apply_symm_apply]
  refine (isCartesian_map_of_isPullback_stdSimplex (f := f) (sq₁.paste_horiz sq)
    (.of_isPullback sq₁ (h.of_edge_eq (by rw [Edge.map_edge, hf]))) ?_).of_edge_eq ?_
  · rw [Edge.mk'_edge, ← yonedaEquiv_comp, sq₁.lift_snd]
  · rw [Edge.map_edge, Edge.map_edge, NatTrans.comp_app_apply, hf]

end Edge

/-- Whether pushforward along a square preserves Cartesian edges can be checked after base
change. -/
theorem pushforwardPreservesCartesian_comp_iff [CoCartesianFibration q] [Quasicategory B]
    {t : Y' ⟶ Y} {q' : Y' ⟶ B'} {b : B' ⟶ B} (sq : IsPullback t q' q b) (c : Δ[1] ⊗ Δ[1] ⟶ B') :
    PushforwardPreservesCartesian q (c ≫ b) ↔ PushforwardPreservesCartesian q' c := by
  have h₁ (σ : Δ[1] ⊗ Δ[1] ⟶ Y') (i : Fin 2) : (square.edgeFst (σ ≫ t) i).IsCoCartesian q ↔
      (square.edgeFst σ i).IsCoCartesian q' := by
    rw [← Edge.isCoCartesian_map_iff_of_isPullback sq]
    exact ⟨fun h ↦ h.of_edge_eq (square.edgeFst_comp_edge _ _ _),
      fun h ↦ h.of_edge_eq (square.edgeFst_comp_edge _ _ _).symm⟩
  have h₂ (σ : Δ[1] ⊗ Δ[1] ⟶ Y') (i : Fin 2) : (square.edgeSnd (σ ≫ t) i).IsCartesian q ↔
      (square.edgeSnd σ i).IsCartesian q' := by
    rw [← Edge.isCartesian_map_iff_of_isPullback sq]
    exact ⟨fun h ↦ h.of_edge_eq (square.edgeSnd_comp_edge _ _ _),
      fun h ↦ h.of_edge_eq (square.edgeSnd_comp_edge _ _ _).symm⟩
  refine ⟨fun h σ hσ hc hc' ↦ ?_, fun h σ hσ hc hc' ↦ ?_⟩
  · rw [← h₂]
    exact h _ (by rw [Category.assoc, sq.w, reassoc_of% hσ]) (fun i ↦ (h₁ σ i).2 (hc i))
      ((h₂ σ 0).2 hc')
  · obtain ⟨σ, rfl, hσ'⟩ : ∃ σ', σ' ≫ t = σ ∧ σ' ≫ q' = c :=
      ⟨sq.lift σ c hσ, sq.lift_fst _ _ _, sq.lift_snd _ _ _⟩
    rw [h₂]
    exact h σ hσ' (fun i ↦ (h₁ σ i).1 (hc i)) ((h₂ σ 0).1 hc')

end SSet
