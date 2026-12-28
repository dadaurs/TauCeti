/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.PushforwardSquare
public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.RelativeTransport
public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.SegalCondition
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.BaseSimplex
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Composition
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Equivalence
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.JointDetection
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.PullbackDescent
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.SegalTransport
import TauCeti.AlgebraicTopology.Quasicategory.Limit.Pasting

/-!
# Cartesian edges of a coCartesian fibration with a Segal condition

Let `q : Y ⟶ B` be a coCartesian fibration of quasicategories and `φ : s ⟶ s'` an edge of `B`.
Consider a finite family of squares `θ k` in `B` whose first edge is `φ`, with opposite edge
`φ k : r k ⟶ r' k`, and suppose that `q` satisfies the Segal condition along the families of edges
`s ⟶ r k` and `s' ⟶ r' k`. So the fibres over `s` and `s'` are the products of the fibres over the
`r k` and the `r' k`, and the functor attached to `φ` is the product of those attached to the `φ k`.
Hence it has a right adjoint if these have one, and this is computed componentwise. In terms of
Cartesian edges:

* an edge over `φ` is Cartesian if its components, the edges over `φ k` obtained by transport along
  `θ k`, are Cartesian (`SSet.Edge.isCartesian_of_forall_isCartesian_transport`);
* if the edges `φ k` have Cartesian lifts, then so does `φ`
  (`SSet.exists_isCartesian_lift_of_isSegalAlong`), and the components of a Cartesian edge over `φ`
  are Cartesian (`SSet.pushforwardPreservesCartesian_of_isSegalAlong`).

## References

* J. Lurie, *Higher Algebra*, §2.1.3 and Corollary 7.3.2.7.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Opposite Simplicial

universe v u

namespace SSet

variable {Y B : SSet.{u}}

/-- The Segal condition along a family of edges only depends on their underlying `1`-simplices. -/
private lemma IsSegalAlong.of_edge_eq_of_eq {ι : Type v} {q : Y ⟶ B} [InnerFibration q]
    {s s' : B _⦋0⦌} {r r' : ι → B _⦋0⦌} {e : ∀ i, Edge s (r i)} {e' : ∀ i, Edge s' (r' i)}
    [HasProduct fun i ↦ (fiber q (r i) : SSet)] [HasProduct fun i ↦ (fiber q (r' i) : SSet)]
    (h : IsSegalAlong q e) (hs : s = s') (he : ∀ i, (e i).edge = (e' i).edge) :
    IsSegalAlong q e' := by
  subst hs
  exact h.of_edge_eq he

private lemma yonedaEquiv_ι₀_comp (σ : Δ[1] ⊗ Δ[1] ⟶ B) :
    yonedaEquiv (ι₀ ≫ σ) = (square.edgeFst σ 0).edge := by
  rw [square.edgeFst_edge, ← stdSimplex.obj₀Equiv_symm_apply, lift_const_zero_eq_comp_ι₀,
    Category.id_comp]

private lemma yonedaEquiv_ι₁_comp (σ : Δ[1] ⊗ Δ[1] ⟶ B) :
    yonedaEquiv (ι₁ ≫ σ) = (square.edgeFst σ 1).edge := by
  rw [square.edgeFst_edge, ← stdSimplex.obj₀Equiv_symm_apply, lift_const_one_eq_comp_ι₁,
    Category.id_comp]

/-- A square extends along a triangle whose last edge is its first horizontal edge. -/
private lemma exists_rectangle [Quasicategory B] (θ : Δ[1] ⊗ Δ[1] ⟶ B) (τ : Δ[2] ⟶ B)
    (h : stdSimplex.δ 0 ≫ τ = ι₀ ≫ θ) :
    ∃ θ' : Δ[2] ⊗ Δ[1] ⟶ B, ι₀ ≫ θ' = τ ∧ stdSimplex.δ 0 ▷ Δ[1] ≫ θ' = θ := by
  have h₀ : B.δ 0 (yonedaEquiv τ) = (square.edgeFst θ 0).edge := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, h, yonedaEquiv_ι₀_comp]
  let f : Edge (B.δ 1 (B.δ 2 (yonedaEquiv τ))) (square.vertex θ 0 0) :=
    Edge.mk (B.δ 2 (yonedaEquiv τ)) rfl (by
      rw [← (square.edgeFst θ 0).src_eq, ← h₀]
      exact δ_comp_δ_apply (i := 0) (j := 1) (by simp) _)
  let d : Edge (B.δ 1 (B.δ 2 (yonedaEquiv τ))) (square.vertex θ 1 0) :=
    Edge.mk (B.δ 1 (yonedaEquiv τ)) (δ_comp_δ_apply (i := 1) (j := 1) le_rfl _).symm (by
      rw [← (square.edgeFst θ 0).tgt_eq, ← h₀]
      exact δ_comp_δ_apply (i := 0) (j := 0) le_rfl _)
  let c : Edge.CompStruct f (square.edgeFst θ 0) d := .mk (yonedaEquiv τ) rfl h₀ rfl
  obtain ⟨g, ⟨c'⟩⟩ := f.exists_compStruct (square.edgeSnd θ 0)
  obtain ⟨σ, -, -, h₁, h₂, -, -⟩ := c'.exists_square (Edge.CompStruct.idComp g)
  obtain ⟨p, -, hp, hp'⟩ := rectangle.exists_of_squares_of_compStruct 0 σ θ h₂ h₁ rfl c
  refine ⟨p, yonedaEquiv.injective ?_, by rwa [rectangle.face_def, tensorHom_id] at hp⟩
  rw [← stdSimplex.obj₀Equiv_symm_apply, lift_const_zero_eq_comp_ι₀, Category.id_comp] at hp'
  exact hp'

variable {q : Y ⟶ B} [CoCartesianFibration q] [Quasicategory B] {ι : Type v} [Finite ι]
  {θ : ι → (Δ[1] ⊗ Δ[1] ⟶ B)} {φ : Δ[1] ⟶ B} (hθ : ∀ k, ι₀ ≫ θ k = φ)
  (hs : ∀ i : Fin 2, IsSegalAlong q fun k ↦ homotopyEdge (hθ k) (stdSimplex.obj₀Equiv.symm i))

include hs in
/-- **Cartesian edges are detected on components.** -/
theorem Edge.isCartesian_of_forall_isCartesian_transport {y y' : Y _⦋0⦌} (f : Edge y y')
    (hf : q.app _ f.edge = yonedaEquiv φ)
    (R : ∀ k, RelativeTransport q (yonedaEquiv.symm f.edge) (𝟙 Δ[1]) (θ k))
    (hR : ∀ k, (Edge.mk' (yonedaEquiv (ι₁ ≫ (R k).homotopy))).IsCartesian q) :
    f.IsCartesian q := by
  refine isCartesian_of_forall_isPullback f fun {K t r τ} sq a b f' hf' hr ↦ ?_
  have : CoCartesianFibration r := .of_isPullback sq
  let i : Δ[1] ⟶ K := yonedaEquiv.symm f'.edge
  have hir : i ≫ r = stdSimplex.δ 0 := by
    rw [yonedaEquiv_symm_comp, ← Edge.map_edge, hr, Equiv.symm_apply_apply]
  have hit : i ≫ t = yonedaEquiv.symm f.edge := by
    rw [yonedaEquiv_symm_comp, ← Edge.map_edge, hf']
  have hτ : stdSimplex.δ 0 ≫ τ = φ := by
    rw [← hir, Category.assoc, ← sq.w, reassoc_of% hit, yonedaEquiv_symm_comp, hf,
      Equiv.symm_apply_apply]
  have : Mono i := by
    have : Mono (i ≫ r) := by rw [hir]; infer_instance
    exact mono_of_mono i r
  -- Extend the squares along `τ` and the transports of `f` to the base change along `τ`.
  choose θ' hθ' hθ₀ using fun k ↦ exists_rectangle (θ k) τ (hτ.trans (hθ k).symm)
  let R₀ (k : ι) : RelativeTransport q (i ≫ t) (i ≫ r) (θ' k) :=
    { homotopy := (R k).homotopy
      ι₀_homotopy := by rw [(R k).ι₀_homotopy, hit]
      homotopy_comp := by
        rw [(R k).homotopy_comp, hir, hθ₀, id_whiskerRight, Category.id_comp]
      isCoCartesian := (R k).isCoCartesian }
  choose S hS using fun k ↦ RelativeTransport.exists_extension (q := q) (t := t) (r := r)
    (θ := θ' k) (by rw [hθ', sq.w]) i (R₀ k)
  have hs' (j : Fin 2) : IsSegalAlong q fun k ↦
      homotopyEdge (hθ' k) (r.app _ (i.app _ (stdSimplex.obj₀Equiv.symm j))) := by
    have hj : r.app _ (i.app _ (stdSimplex.obj₀Equiv.symm j)) =
        (stdSimplex.δ 0).app _ (stdSimplex.obj₀Equiv.symm j) := by
      rw [← NatTrans.comp_app_apply, hir]
    refine (hs j).of_edge_eq_of_eq ?_ fun k ↦ ?_
    · rw [hj, ← NatTrans.comp_app_apply, hτ]
    · rw [homotopyEdge_edge, homotopyEdge_edge, hj, ← const_comp, ← hθ₀ k, lift_whiskerRight_assoc]
  have key (j : Fin 2) (x w : K _⦋0⦌) (hw : i.app _ (stdSimplex.obj₀Equiv.symm j) = w)
      (hx : r.app _ x = r.app _ w) :
      IsWeakHomotopyEquivalence (Pi.lift fun k ↦ mappingSpace.map x w (S k).functor) := by
    subst hw
    exact RelativeTransport.isWeakHomotopyEquivalence_piLift_mappingSpace_map S sq hθ' (hs' j) hx
      rfl
  have (k : ι) : InnerFibration (pullback.snd q (ι₁ ≫ θ' k)) :=
    .of_isPullback (IsPullback.of_hasPullback q (ι₁ ≫ θ' k))
  refine isCartesian_of_forall_isCartesian_map (fun k ↦ (S k).functor) (fun k ↦ (S k).functor_snd)
    (fun k _ _ c hc ↦ (S k).isCoCartesian_map_functor c (by rw [hθ']; exact sq) hc) f'
    (fun x ↦ key 0 x a f'.yonedaEquiv_symm_edge_app_zero)
    (fun x ↦ key 1 x b f'.yonedaEquiv_symm_edge_app_one) fun k ↦ ?_
  refine .of_isPullback (IsPullback.of_hasPullback q (ι₁ ≫ θ' k)) ((hR k).of_edge_eq ?_)
  rw [Edge.mk'_edge, Edge.map_edge, Edge.map_edge, ← NatTrans.comp_app_apply,
    ← yonedaEquiv.apply_symm_apply f'.edge, (S k).functor_fst_app_yonedaEquiv, hS]

-- The edges `φ k` of the squares `θ k` opposite to `φ` have Cartesian lifts.
variable (hl : ∀ (k : ι) (y : Y _⦋0⦌), q.app _ y = (ι₁ ≫ θ k).app _ (stdSimplex.obj₀Equiv.symm 1) →
  ∃ (y' : Y _⦋0⦌) (g : Edge y' y), g.IsCartesian q ∧ q.app _ g.edge = yonedaEquiv (ι₁ ≫ θ k))

include hs hl in
/-- The construction of a Cartesian edge from its components, in the base change `K` of `q` along
`φ`. -/
private lemma exists_isCartesian_baseChange {K : SSet.{u}} {t : K ⟶ Y} {r : K ⟶ Δ[1]}
    (sq : IsPullback t r q φ) (S : ∀ k, RelativeTransport q t r (θ k)) {z : K _⦋0⦌}
    (hz : r.app _ z = stdSimplex.obj₀Equiv.symm 1) :
    ∃ (a : K _⦋0⦌) (f : Edge a z), (f.map r).edge = yonedaEquiv (𝟙 _) ∧ (f.map t).IsCartesian q ∧
      ∀ k, (f.map ((S k).functor ≫ pullback.fst _ _)).IsCartesian q := by
  have := quasicategory_of_innerFibration q
  have : CoCartesianFibration r := .of_isPullback sq
  have := quasicategory_of_innerFibration r
  have hZ (k : ι) : InnerFibration (pullback.snd q (ι₁ ≫ θ k)) :=
    .of_isPullback (IsPullback.of_hasPullback q (ι₁ ≫ θ k))
  have (k : ι) := quasicategory_of_innerFibration (pullback.snd q (ι₁ ≫ θ k))
  let E : Edge (X := Δ[1]) (stdSimplex.obj₀Equiv.symm 0) (stdSimplex.obj₀Equiv.symm 1) :=
    Edge.mk (yonedaEquiv (𝟙 Δ[1]))
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, Category.comp_id, stdSimplex.δ_one_eq_const]; rfl)
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, Category.comp_id, stdSimplex.δ_zero_eq_const]; rfl)
  -- The Cartesian lifts of the edges `φ k`, in the base changes of `q` along these edges.
  have hy (k : ι) : q.app _ (((S k).functor ≫ pullback.fst _ _).app _ z) =
      (ι₁ ≫ θ k).app _ (stdSimplex.obj₀Equiv.symm 1) := by
    rw [← NatTrans.comp_app_apply, Category.assoc, pullback.condition,
      RelativeTransport.functor_snd_assoc, NatTrans.comp_app_apply, hz]
  choose y' g hg hgq using fun k ↦ hl k _ (hy k)
  let l (k : ι) : Δ[1] ⟶ pullback q (ι₁ ≫ θ k) :=
    pullback.lift (yonedaEquiv.symm (g k).edge) (𝟙 _)
      (by rw [yonedaEquiv_symm_comp, hgq, Equiv.symm_apply_apply, Category.id_comp])
  have hlf (k : ι) : l k ≫ pullback.fst _ _ = yonedaEquiv.symm (g k).edge :=
    pullback.lift_fst _ _ _
  have hls (k : ι) : l k ≫ pullback.snd _ _ = 𝟙 _ := pullback.lift_snd _ _ _
  have h₁ (k : ι) : (l k).app _ (stdSimplex.obj₀Equiv.symm 1) = (S k).functor.app _ z := by
    refine yonedaEquiv.symm.injective (pullback.hom_ext ?_ ?_)
    · rw [yonedaEquiv_symm_comp, yonedaEquiv_symm_comp, ← NatTrans.comp_app_apply, hlf,
        Edge.yonedaEquiv_symm_edge_app_one, ← NatTrans.comp_app_apply]
    · rw [yonedaEquiv_symm_comp, yonedaEquiv_symm_comp, ← NatTrans.comp_app_apply, hls,
        ← NatTrans.comp_app_apply, RelativeTransport.functor_snd, hz]
      rfl
  let g' (k : ι) : Edge ((l k).app _ (stdSimplex.obj₀Equiv.symm 0)) ((S k).functor.app _ z) :=
    (E.map (l k)).ofEq rfl (h₁ k)
  have hg' (k : ι) : ((g' k).map (pullback.fst _ _)).IsCartesian q := by
    refine (hg k).of_edge_eq ?_
    have h : (g' k).edge = yonedaEquiv (l k) :=
      (Edge.ofEq_edge _ rfl (h₁ k)).trans (by simp [E, ← yonedaEquiv_comp])
    rw [Edge.map_edge, h, ← yonedaEquiv_comp, hlf, Equiv.apply_symm_apply]
  -- Their sources come from a vertex `a` of `K`, and their composites from an edge `a ⟶ z`.
  obtain ⟨a, ha, hae⟩ := RelativeTransport.exists_isEquivalence_functor S sq hθ (hs 0)
    (fun k ↦ (l k).app _ (stdSimplex.obj₀Equiv.symm 0))
    (fun k ↦ by rw [← NatTrans.comp_app_apply, hls]; rfl)
  choose e he using hae
  choose h c using fun k ↦ (e k).exists_compStruct (g' k)
  have hh (k : ι) : ((h k).map (pullback.fst _ _)).IsCartesian q :=
    ((he k).map _).isCartesian q |>.of_compStruct (hg' k) ((c k).some.map _)
  obtain ⟨f, hf⟩ := exists_edge_of_isWeakHomotopyEquivalence_piLift (fun k ↦ (S k).functor)
    (isWeakHomotopyEquivalence_piLift_rightMappingSpace_map_of_fiber (fun k ↦ (S k).functor)
      (fun k ↦ (S k).functor_snd)
      (fun k _ _ c hc ↦ (S k).isCoCartesian_map_functor c (by rw [hθ]; exact sq) hc)
      (fun x hx ↦ RelativeTransport.isWeakHomotopyEquivalence_piLift_mappingSpace_map S sq hθ
        (hs 1) (hx.trans hz) hz) (E.ofEq ha.symm hz.symm)) h
  have hfr : (f.map r).edge = yonedaEquiv (𝟙 _) := by
    rw [Subsingleton.elim (f.map r) (E.ofEq ha.symm hz.symm)]
    exact Edge.ofEq_edge _ ha.symm hz.symm
  have hfc (k : ι) : (f.map ((S k).functor ≫ pullback.fst _ _)).IsCartesian q := by
    obtain ⟨c⟩ := (HomotopyCategory.homMk_comp_homMk_eq_iff (.id _) (h k)
      (f.map (S k).functor)).1 (by rw [HomotopyCategory.homMk_id, Category.id_comp, hf])
    have := (((Edge.isEquivalence_id _).map (pullback.fst q (ι₁ ≫ θ k))).isCartesian q
      ).of_compStruct (hh k) (c.map _)
    exact this.of_edge_eq (by
      rw [Edge.map_edge, Edge.map_edge, Edge.map_edge, ← NatTrans.comp_app_apply])
  refine ⟨a, f, hfr, ?_, hfc⟩
  let i : Δ[1] ⟶ K := yonedaEquiv.symm f.edge
  have hi : yonedaEquiv i = f.edge := Equiv.apply_symm_apply _ _
  have hir : i ≫ r = 𝟙 _ := yonedaEquiv.injective (by rw [yonedaEquiv_comp, hi, ← hfr, f.map_edge])
  have hit : yonedaEquiv.symm (f.map t).edge = i ≫ t :=
    yonedaEquiv.injective (by rw [yonedaEquiv_comp, hi, Equiv.apply_symm_apply, f.map_edge])
  let R (k : ι) : RelativeTransport q (yonedaEquiv.symm (f.map t).edge) (𝟙 Δ[1]) (θ k) :=
    { homotopy := ((S k).precomp i).homotopy
      ι₀_homotopy := by rw [RelativeTransport.ι₀_homotopy, hit]
      homotopy_comp := by rw [RelativeTransport.homotopy_comp, hir]
      isCoCartesian := ((S k).precomp i).isCoCartesian }
  refine Edge.isCartesian_of_forall_isCartesian_transport hθ hs (f.map t) ?_ R fun k ↦ ?_
  · rw [f.map_edge, ← hi, ← yonedaEquiv_comp, ← yonedaEquiv_comp, Category.assoc, sq.w,
      reassoc_of% hir]
  · refine (hfc k).of_edge_eq ?_
    rw [Edge.map_edge, ← hi, RelativeTransport.functor_fst_app_yonedaEquiv]
    simp [R]

include hs hl in
/-- **Cartesian lifts exist componentwise.** If the edges `φ k` have Cartesian lifts, then so
does `φ`. -/
theorem exists_isCartesian_lift_of_isSegalAlong {y : Y _⦋0⦌}
    (hy : q.app _ y = φ.app _ (stdSimplex.obj₀Equiv.symm 1)) :
    ∃ (x : Y _⦋0⦌) (f : Edge x y), f.IsCartesian q ∧ q.app _ f.edge = yonedaEquiv φ := by
  have sq := IsPullback.of_hasPullback q φ
  let S (k : ι) : RelativeTransport q (pullback.fst q φ) (pullback.snd q φ) (θ k) :=
    (RelativeTransport.nonempty (by rw [hθ, sq.w])).some
  let z : Δ[0] ⟶ pullback q φ := pullback.lift (yonedaEquiv.symm y)
    (yonedaEquiv.symm (stdSimplex.obj₀Equiv.symm 1))
    (by rw [yonedaEquiv_symm_comp, yonedaEquiv_symm_comp, hy])
  have hz : (pullback.snd q φ).app _ (yonedaEquiv z) = stdSimplex.obj₀Equiv.symm 1 := by
    rw [← yonedaEquiv_comp, pullback.lift_snd, Equiv.apply_symm_apply]
  have hz' : (pullback.fst q φ).app _ (yonedaEquiv z) = y := by
    rw [← yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]
  obtain ⟨a, f, hf, hf', -⟩ := exists_isCartesian_baseChange hθ hs hl sq S hz
  refine ⟨_, (f.map (pullback.fst q φ)).ofEq rfl hz',
    hf'.of_edge_eq (Edge.ofEq_edge _ rfl hz').symm, ?_⟩
  refine (congrArg _ (Edge.ofEq_edge _ rfl hz')).trans ?_
  rw [Edge.map_edge, ← NatTrans.comp_app_apply, sq.w, NatTrans.comp_app_apply, ← Edge.map_edge, hf,
    ← yonedaEquiv_comp, Category.id_comp]

include hs hl in
/-- **Components of Cartesian edges are Cartesian.** If the edges `φ k` have Cartesian lifts, then
the transport along the square `θ k` of a Cartesian edge over `φ` is Cartesian. -/
theorem pushforwardPreservesCartesian_of_isSegalAlong (k₀ : ι) :
    PushforwardPreservesCartesian q ((β_ _ _).hom ≫ θ k₀) := by
  classical
  intro σ hσ hc hσ₀
  have := quasicategory_of_innerFibration q
  have sq := IsPullback.of_hasPullback q φ
  have : InnerFibration (pullback.snd q φ) := .of_isPullback sq
  have := quasicategory_of_innerFibration (pullback.snd q φ)
  have hσ' : (β_ _ _).hom ≫ σ ≫ q = θ k₀ := by rw [hσ, SymmetricCategory.symmetry_assoc]
  have hι : yonedaEquiv.symm (square.edgeSnd σ 0).edge = ι₀ ≫ (β_ _ _).hom ≫ σ :=
    yonedaEquiv.injective (by
      rw [yonedaEquiv_ι₀_comp, square.edgeFst_flip_edge, Equiv.apply_symm_apply])
  let i : Δ[1] ⟶ pullback q φ := pullback.lift (yonedaEquiv.symm (square.edgeSnd σ 0).edge) (𝟙 _)
    (by rw [hι, Category.assoc, Category.assoc, hσ', hθ, Category.id_comp])
  have hif : i ≫ pullback.fst q φ = yonedaEquiv.symm (square.edgeSnd σ 0).edge :=
    pullback.lift_fst _ _ _
  have his : i ≫ pullback.snd q φ = 𝟙 _ := pullback.lift_snd _ _ _
  have : Mono i := by
    have : Mono (i ≫ pullback.snd q φ) := by rw [his]; infer_instance
    exact mono_of_mono i (pullback.snd q φ)
  -- Relative transports along the `θ k`, the one along `θ k₀` extending the given square.
  have hS (k : ι) : ∃ S : RelativeTransport q (pullback.fst q φ) (pullback.snd q φ) (θ k),
      k = k₀ → i ▷ _ ≫ S.homotopy = (β_ _ _).hom ≫ σ := by
    by_cases hk : k = k₀
    · subst hk
      obtain ⟨S, h⟩ := RelativeTransport.exists_extension (q := q) (t := pullback.fst q φ)
        (r := pullback.snd q φ) (θ := θ k) (by rw [hθ, sq.w]) i
        { homotopy := (β_ _ _).hom ≫ σ
          ι₀_homotopy := by rw [← hι, hif]
          homotopy_comp := by rw [Category.assoc, hσ', his, id_whiskerRight, Category.id_comp]
          isCoCartesian x := by
            obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
            refine (hc j).of_edge_eq ?_
            rw [Edge.mk'_edge, ← square.edgeSnd_flip_edge, square.edgeSnd_edge,
              stdSimplex.obj₀Equiv_symm_apply] }
      exact ⟨S, fun _ ↦ h⟩
    · obtain ⟨S⟩ := RelativeTransport.nonempty (q := q) (t := pullback.fst q φ)
        (r := pullback.snd q φ) (θ := θ k) (by rw [hθ, sq.w])
      exact ⟨S, fun h ↦ (hk h).elim⟩
  choose S hS using hS
  let f : Edge (i.app _ (stdSimplex.obj₀Equiv.symm 0)) (i.app _ (stdSimplex.obj₀Equiv.symm 1)) :=
    Edge.mk (yonedaEquiv i)
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_one_eq_const, const_comp,
        yonedaEquiv_const])
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_zero_eq_const, const_comp,
        yonedaEquiv_const])
  have hfe : f.edge = yonedaEquiv i := rfl
  have hf : f.IsCartesian (pullback.snd q φ) := .of_isPullback sq (hσ₀.of_edge_eq (by
    rw [Edge.map_edge, hfe, ← yonedaEquiv_comp, hif, Equiv.apply_symm_apply]))
  obtain ⟨a, g, hg, hg', hg''⟩ := exists_isCartesian_baseChange hθ hs hl sq S
    (z := i.app _ (stdSimplex.obj₀Equiv.symm 1)) (by rw [← NatTrans.comp_app_apply, his]; rfl)
  obtain ⟨u, hu, -, ⟨c⟩⟩ :=
    (Edge.IsCartesian.of_isPullback sq hg').exists_isEquivalence_compStruct hf
    (by rw [← Edge.map_edge g, hg, hfe, ← yonedaEquiv_comp, his])
  refine Edge.IsCartesian.of_edge_eq (((hu.map ((S k₀).functor ≫ pullback.fst _ _)).isCartesian
    q).of_compStruct (hg'' k₀) (c.map _)) ?_
  rw [Edge.map_edge, hfe, RelativeTransport.functor_fst_app_yonedaEquiv, hS k₀ rfl,
    yonedaEquiv_ι₁_comp, square.edgeFst_flip_edge]

end SSet
