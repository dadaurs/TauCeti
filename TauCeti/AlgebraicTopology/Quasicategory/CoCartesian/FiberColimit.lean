/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Pushforward
public import TauCeti.AlgebraicTopology.Quasicategory.Limit.RelativeColimit
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Comparison
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.LastFiber
import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.ColimitDetection
import TauCeti.AlgebraicTopology.Quasicategory.RightFibration.Fiberwise
import TauCeti.AlgebraicTopology.SimplicialSet.Join.StrictSegal

/-!
# Colimits in a fibre of a coCartesian fibration

Let `p : X ⟶ S` be a coCartesian fibration over the nerve of a category, or any strict Segal
quasicategory, and let `φ : K ⋆ Δ[0] ⟶ X_c` be a cocone in the fibre over `c`. Assume that the
pushforward of `φ` along every edge `c ⟶ c'` is a colimit cocone in the fibre over `c'`. Then `φ` is
a colimit cocone in `X`. This is a case of Lurie, *Higher Topos Theory*, Proposition 4.3.1.10.
We assume that `K` has a vertex with edges to all other vertices.

A family of cocones under `φ` with cone point `y` over `c'` lies over an edge `e : c ⟶ c'`, since
`K` is connected. The extension problem for such families takes place in the pullback `E` of `X`
along `e : Δ[1] ⟶ S`. The inclusion of the last fibre `X_{c'}` in `E` has a left adjoint, given by
the pushforward along `e` on `X_c`, and `y` is in the image of its right adjoint. Hence the
extensions exist, because the pushforward of `φ` is a colimit cocone.

## Main results

* `SSet.isColimitCocone_comp_fiber_ι`: colimits in the fibre which are preserved by pushforward are
  colimits.

## References

* J. Lurie, *Higher Topos Theory*, Proposition 4.3.1.10.
-/

public section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits

namespace SSet

variable {X S K E Z : SSet.{u}} {p : X ⟶ S}

/-- The contraction of `Δ[1]` to its last vertex is the identity on the edge at the vertex `0`. -/
private lemma const_zero_whiskerRight_comp_contractionLast_h :
    (const (stdSimplex.obj₀Equiv.symm 0) : Z ⟶ Δ[1]) ▷ Δ[1] ≫
      (stdSimplex.contractionLast.{u} 1).h = snd _ _ := by
  ext ⟨⟨m⟩⟩ ⟨z, w⟩ i
  refine congrArg Fin.val ((stdSimplex.contractionLast_h_app_apply _ _ i).trans ?_)
  have h : (const (stdSimplex.obj₀Equiv.symm 0) : Z ⟶ Δ[1]).app _ z i = 0 :=
    stdSimplex.const_app_apply _ z i
  split_ifs with hw
  · exact h.trans hw.symm
  · exact (Fin.eq_one_of_ne_zero _ hw).symm

/-- Isomorphisms preserve and reflect colimit cocones. -/
private lemma isColimitCocone_comp_iff_of_isIso {Y : SSet.{u}} (φ : join K Δ[0] ⟶ X) (f : X ⟶ Y)
    [IsIso f] : IsColimitCocone (φ ≫ f) ↔ IsColimitCocone φ := by
  let c : (coslice (join.inl _ _ ≫ φ)) _⦋0⦌ := coslice.objEquiv.symm ⟨φ, rfl⟩
  have hc : (coslice.objEquiv c).val = φ := congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have h := coslice.isColimit_map_iff_of_isIso (𝟙 K) f (Category.id_comp (_ ≫ f)) c
  have h₁ : (coslice.objEquiv ((coslice.map (𝟙 K) f (Category.id_comp _)).app _ c)).val =
      φ ≫ f := by
    rw [coslice.objEquiv_map_app_coe, join.map_id, Category.id_comp, hc]
  rwa [← isColimitCocone_iff, ← isColimitCocone_iff, h₁, hc] at h

/-- Let `E` be the pullback of `p` along an edge `e : s ⟶ t`. The reflection to the last fibre of
`E`, restricted to the first fibre, is the pushforward along `e`. -/
private lemma isCoCartesianPushforward_of_isPullback [CoCartesianFibration p] [S.Quasicategory]
    {s t : S _⦋0⦌} {e : Edge s t} {q : E ⟶ X}
    {r : E ⟶ Δ[1]} (sq : IsPullback q r p (yonedaEquiv.symm e.edge)) {φ : Z ⟶ (fiber p s : SSet)}
    {φ' : Z ⟶ E} (h : φ' ≫ q = φ ≫ (fiber p s).ι)
    (h' : φ' ≫ r = const (stdSimplex.obj₀Equiv.symm 0))
    {L : E ⟶ fiber r (stdSimplex.obj₀Equiv.symm (Fin.last 1))}
    (H : Homotopy (𝟙 E) (L ≫ (fiber r _).ι))
    (hH : H.h ≫ r = r ▷ _ ≫ (stdSimplex.contractionLast 1).h)
    (hc : ∀ x, (H.component x).IsCoCartesian r)
    (ht : (yonedaEquiv.symm e.edge).app _ (stdSimplex.obj₀Equiv.symm (Fin.last 1)) = t) :
    IsCoCartesianPushforward p e (φ ≫ (fiber p s).ι)
      (φ' ≫ L ≫ (fiber.isoOfIsPullbackOfEq sq ht).hom) := by
  refine ⟨Homotopy.mk' (φ' ▷ Δ[1] ≫ H.h ≫ q) ?_ ?_, ?_, fun x ↦ ?_⟩
  · rw [ι₀_comp_assoc, reassoc_of% H.h₀, h]
  · rw [ι₁_comp_assoc, reassoc_of% H.h₁, Category.assoc, Category.assoc,
      fiber.isoOfIsPullbackOfEq_hom_ι]
  · rw [Homotopy.mk'_h, Category.assoc, Category.assoc, sq.w, reassoc_of% hH,
      ← comp_whiskerRight_assoc, h',
      reassoc_of% const_zero_whiskerRight_comp_contractionLast_h]
  · refine ((Edge.isCoCartesian_iff_map_of_isPullback sq _).1 (hc (φ'.app _ x))).of_edge_eq ?_
    rw [Edge.map_edge, Homotopy.component_edge, Edge.mk'_edge, Homotopy.mk'_h,
      ← yonedaEquiv_comp, Category.assoc,
      lift_whiskerRight_assoc, const_comp]

/-- A vertex of a cone `K ⋆ Δ[0]` receives an edge from a vertex `k₀` of `K`, if all vertices of `K`
do. -/
private lemma nonempty_edge_join_inl {k₀ : K _⦋0⦌} (hK : ∀ k, Nonempty (Edge k₀ k))
    (x : (join K Δ[0]) _⦋0⦌) : Nonempty (Edge ((join.inl K Δ[0]).app _ k₀) x) := by
  obtain ⟨x, rfl⟩ := yonedaEquiv.surjective x
  obtain ⟨i, hi⟩ : ∃ i, x ≫ join.π K Δ[0] = const (stdSimplex.const 1 i _) := by
    refine ⟨yonedaEquiv (x ≫ join.π K Δ[0]) 0, ?_⟩
    refine stdSimplex.eq_const_of_forall_yonedaEquiv_apply fun j ↦ ?_
    fin_cases j
    rfl
  fin_cases i
  · obtain ⟨a, rfl⟩ := join.exists_comp_inl_eq_iff.2 hi
    rw [yonedaEquiv_comp]
    exact ⟨(hK _).some.map _⟩
  · obtain ⟨a, rfl⟩ := join.exists_comp_inr_eq_iff.2 hi
    rw [yonedaEquiv_comp]
    exact ⟨join.edgeMk _ _⟩

/-- The vertex `0` of a standard simplex has an edge to every vertex. -/
private lemma nonempty_edge_stdSimplex {m : ℕ} (v : (Δ[m] : SSet.{u}) _⦋0⦌) :
    Nonempty (Edge (stdSimplex.obj₀Equiv.symm 0) v) := by
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
  exact ⟨Edge.mk (stdSimplex.edge m 0 i (Fin.zero_le _)) (by ext t; fin_cases t; rfl)
    (by ext t; fin_cases t; rfl)⟩

variable [S.IsStrictSegal] [S.Quasicategory] [CoCartesianFibration p]

/-- The extension property of a colimit cocone in a fibre, for families of cocones with constant
cone point which are parametrized by a simplicial set `B` with a vertex with edges to all others. -/
private lemma exists_lift_coslice {c : S _⦋0⦌} {k₀ : K _⦋0⦌} (hK : ∀ k, Nonempty (Edge k₀ k))
    (φ : join K Δ[0] ⟶ (fiber p c : SSet))
    (H : ∀ (c' : S _⦋0⦌) (e : Edge c c') (ψ : join K Δ[0] ⟶ (fiber p c' : SSet)),
      IsCoCartesianPushforward p e (φ ≫ (fiber p c).ι) ψ → IsColimitCocone ψ)
    {A B : SSet.{u}} (j : A ⟶ B) [Mono j] {v₀ : B _⦋0⦌} (hB : ∀ v, Nonempty (Edge v₀ v))
    (y : X _⦋0⦌) (a : A ⟶ coslice (φ ≫ (fiber p c).ι))
    (b : B ⟶ coslice (join.inl _ _ ≫ φ ≫ (fiber p c).ι))
    (ha : a ≫ coslice.π _ = const y) (hb : b ≫ coslice.π _ = const y)
    (hab : a ≫ coslice.map (join.inl _ _) (𝟙 _) (by simp) = j ≫ b) :
    ∃ l : B ⟶ coslice (φ ≫ (fiber p c).ι),
      j ≫ l = a ∧ l ≫ coslice.map (join.inl _ _) (𝟙 _) (by simp) = b := by
  let a' := (coslice.homEquiv a).val
  let b' := (coslice.homEquiv b).val
  have ha₀ : join.inl _ _ ≫ a' = φ ≫ (fiber p c).ι := (coslice.homEquiv a).property
  have hb₀ : join.inl _ _ ≫ b' = join.inl _ _ ≫ φ ≫ (fiber p c).ι := (coslice.homEquiv b).property
  have ha₁ : join.inr _ _ ≫ a' = const y := (coslice.comp_π a).symm.trans ha
  have hb₁ : join.inr _ _ ≫ b' = const y := (coslice.comp_π b).symm.trans hb
  have hab' : join.map (join.inl _ _) (𝟙 _) ≫ a' = join.map (𝟙 _) j ≫ b' := by
    have := congrArg (fun f ↦ (coslice.homEquiv f).val) hab
    rwa [coslice.homEquiv_comp_map_coe, coslice.homEquiv_comp_coe, Category.comp_id] at this
  -- All these cocones lie over one edge `e` of the base.
  obtain ⟨e, he⟩ := join.exists_eq_π_comp (g := b' ≫ p) (c := c) (c' := p.app _ y)
    (by rw [reassoc_of% hb₀, fiber.ι_comp, comp_const, comp_const])
    (by rw [reassoc_of% hb₁, const_comp]) hK hB
  have he' : a' ≫ p = join.π _ _ ≫ yonedaEquiv.symm e.edge := by
    refine join.hom_ext_of_inl_eq_const (c := c) ?_ ?_ ?_ (nonempty_edge_join_inl hK) fun v ↦ ?_
    · rw [reassoc_of% ha₀, fiber.ι_comp, comp_const]
    · rw [join.inl_π_assoc, const_comp]
      exact congrArg const e.yonedaEquiv_symm_edge_app_zero
    · rw [reassoc_of% ha₁, const_comp, join.inr_π_assoc, const_comp]
      exact congrArg const e.yonedaEquiv_symm_edge_app_one.symm
    · have h (v : A _⦋0⦌) : join.map (const ((join.inl K Δ[0]).app _ k₀) : Δ[0] ⟶ _)
          (const v : Δ[0] ⟶ A) = join.map (const k₀) (const v) ≫ join.map (join.inl _ _) (𝟙 _) := by
        rw [← join.map_comp, const_comp, Category.comp_id]
      rw [join.map_π_assoc, h, Category.assoc, reassoc_of% hab', he, join.map_π_assoc,
        join.map_π_assoc]
  -- Pull back along `e`, and lift the cocones to the pullback `E`.
  let e' : Δ[1] ⟶ S := yonedaEquiv.symm e.edge
  let r : pullback p e' ⟶ Δ[1] := pullback.snd _ _
  have sq : IsPullback (pullback.fst p e') r p e' := .of_hasPullback _ _
  have := CoCartesianFibration.of_isPullback sq
  have : (pullback p e').Quasicategory := quasicategory_of_innerFibration r
  obtain ⟨L, G, ⟨adj⟩, hG, hG'⟩ := exists_adjunction_fiber_last r
  have ht : e'.app _ (stdSimplex.obj₀Equiv.symm (Fin.last 1)) = p.app _ y :=
    e.yonedaEquiv_symm_edge_app_one
  let φ' : join K Δ[0] ⟶ pullback p e' := pullback.lift (φ ≫ (fiber p c).ι)
    (const (stdSimplex.obj₀Equiv.symm 0)) (by
      rw [Category.assoc, fiber.ι_comp, comp_const, const_comp]
      exact congrArg const e.yonedaEquiv_symm_edge_app_zero.symm)
  have hφ' : φ' ≫ pullback.fst p e' = φ ≫ (fiber p c).ι := pullback.lift_fst _ _ _
  have hL : IsColimitCocone (φ' ≫ L.hom) := by
    have := H _ e _ (isCoCartesianPushforward_of_isPullback sq hφ' (pullback.lift_snd _ _ _) G hG
      hG' ht)
    rwa [← Category.assoc, isColimitCocone_comp_iff_of_isIso] at this
  let y' : (pullback p e') _⦋0⦌ := yonedaEquiv (pullback.lift (const y : Δ[0] ⟶ X)
    (const (stdSimplex.obj₀Equiv.symm (Fin.last 1))) (by rw [const_comp, const_comp, ht]))
  have hy₀ : (pullback.fst p e').app _ y' = y := by
    rw [← yonedaEquiv_comp, pullback.lift_fst, yonedaEquiv_const]
  have hy₁ : r.app _ y' = stdSimplex.obj₀Equiv.symm (Fin.last 1) := by
    rw [← yonedaEquiv_comp, pullback.lift_snd, yonedaEquiv_const]
  let d : (fiber r (stdSimplex.obj₀Equiv.symm (Fin.last 1)) : SSet) _⦋0⦌ :=
    ⟨y', mem_fiber_of_app_eq_map _ _ _ (𝟙 _) (hy₁.trans (by simp))⟩
  have hd {W : SSet.{u}} {f : W ⟶ pullback p e'} (h₀ : f ≫ pullback.fst p e' = const y)
      (h₁ : f ≫ r = const (stdSimplex.obj₀Equiv.symm (Fin.last 1))) : f = const y' := by
    apply pullback.hom_ext
    · rw [h₀, const_comp, hy₀]
    · rw [const_comp]
      exact h₁.trans (congrArg const hy₁.symm)
  let α : A ⟶ coslice φ' := coslice.homEquiv.symm ⟨pullback.lift a' (join.π _ _) he', by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, ha₀, hφ']
    · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, join.inl_π]
      rfl⟩
  let β : B ⟶ coslice (join.inl _ _ ≫ φ') := coslice.homEquiv.symm
    ⟨pullback.lift b' (join.π _ _) he, by
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, hb₀, Category.assoc, hφ']
      · rw [Category.assoc, pullback.lift_snd, Category.assoc, pullback.lift_snd, join.inl_π,
          comp_const]
        rfl⟩
  obtain ⟨l, hl, hl'⟩ := adj.exists_lift_of_isColimitCocone_comp hL d j α β
    (by
      rw [coslice.comp_π, Equiv.apply_symm_apply]
      refine hd ?_ ?_
      · rw [Category.assoc, pullback.lift_fst, ha₁]
      · rw [Category.assoc, pullback.lift_snd, join.inr_π]
        rfl)
    (by
      rw [coslice.comp_π, Equiv.apply_symm_apply]
      refine hd ?_ ?_
      · rw [Category.assoc, pullback.lift_fst, hb₁]
      · rw [Category.assoc, pullback.lift_snd, join.inr_π]
        rfl)
    (coslice.hom_ext (by
      rw [coslice.homEquiv_comp_map_coe, coslice.homEquiv_comp_coe, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply, Category.comp_id]
      apply pullback.hom_ext
      · simpa using hab'
      · simp))
  have hl₀ : join.inl _ _ ≫ (coslice.homEquiv l).val = φ' := (coslice.homEquiv l).property
  refine ⟨coslice.homEquiv.symm ⟨(coslice.homEquiv l).val ≫ pullback.fst p e', by
    rw [reassoc_of% hl₀, hφ']⟩, coslice.hom_ext ?_, coslice.hom_ext ?_⟩
  · rw [coslice.homEquiv_comp_coe, Equiv.apply_symm_apply, ← Category.assoc,
      ← coslice.homEquiv_comp_coe, hl, Equiv.apply_symm_apply, pullback.lift_fst]
  · have := congrArg (fun f ↦ (coslice.homEquiv f).val ≫ pullback.fst p e') hl'
    simp only [coslice.homEquiv_comp_map_coe, Category.comp_id, β, Equiv.apply_symm_apply,
      pullback.lift_fst, Category.assoc] at this
    rw [coslice.homEquiv_comp_map_coe, Equiv.apply_symm_apply, Category.comp_id, this]

/-- **Colimits in a fibre are colimits if they are preserved by pushforward.** Let `p : X ⟶ S` be a
coCartesian fibration over a strict Segal quasicategory, such as the nerve of a category. A cocone
in the fibre over `c` is a colimit cocone in `X`, if its pushforward along every edge `c ⟶ c'` is a
colimit cocone in the fibre over `c'`. -/
theorem isColimitCocone_comp_fiber_ι [X.Quasicategory] {c : S _⦋0⦌} {k₀ : K _⦋0⦌}
    (hK : ∀ k, Nonempty (Edge k₀ k)) (φ : join K Δ[0] ⟶ (fiber p c : SSet))
    (H : ∀ (c' : S _⦋0⦌) (e : Edge c c') (ψ : join K Δ[0] ⟶ (fiber p c' : SSet)),
      IsCoCartesianPushforward p e (φ ≫ (fiber p c).ι) ψ → IsColimitCocone ψ) :
    IsColimitCocone (φ ≫ (fiber p c).ι) := by
  have hπ : coslice.map (p := φ ≫ (fiber p c).ι) (q := join.inl _ _ ≫ φ ≫ (fiber p c).ι)
      (join.inl _ _) (𝟙 X) (by simp) ≫ coslice.π _ = coslice.π _ := by
    exact coslice.map_π _ _ _
  rw [isColimitCocone_iff_rlp,
    LeftFibration.rlp_monomorphisms_iff_forall_rlp_monomorphisms_fiber_map _ (coslice.π _) hπ]
  intro y
  rw [rlp_monomorphisms]
  rintro _ _ _ ⟨m⟩
  constructor
  intro a b sq
  obtain ⟨l, hl, hl'⟩ := exists_lift_coslice hK φ H (∂Δ[m].ι) nonempty_edge_stdSimplex y
    (a ≫ (fiber _ y).ι) (b ≫ (fiber _ y).ι)
    (by rw [Category.assoc, fiber.ι_comp, comp_const])
    (by rw [Category.assoc, fiber.ι_comp, comp_const])
    (by rw [Category.assoc, ← fiber.map_ι _ hπ, sq.w_assoc])
  refine ⟨⟨⟨fiber.lift l _ y ?_, ?_, ?_⟩⟩⟩
  · rw [← hπ, reassoc_of% hl', fiber.ι_comp, comp_const]
  · rw [← cancel_mono (fiber _ y).ι, Category.assoc, fiber.lift_ι, hl]
  · rw [← cancel_mono (fiber _ y).ι, Category.assoc, fiber.map_ι, fiber.lift_ι_assoc, hl']

end SSet
