/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Stable
import TauCeti.AlgebraicTopology.Quasicategory.InitialVertex
import TauCeti.AlgebraicTopology.Quasicategory.Limit.Leg
import TauCeti.AlgebraicTopology.Quasicategory.Limit.TwoPoints
import TauCeti.AlgebraicTopology.SimplicialSet.Join.Associator

/-!
# Pullbacks over a terminal vertex

Let `V` be a terminal vertex of a quasicategory `C`. A pullback of `X ⟶ V ⟵ Y` is a product of `X`
and `Y`: more generally, the limit of a diagram `K ⋆ Δ[0] ⟶ C` with a terminal cone point is the
limit of its restriction to `K` (`SSet.slice.rlp_map_inl_of_isTerminalVertex`). We conclude that a
morphism of the homotopy category into the corner of such a pullback square is determined by its
composites with the two projections (`SSet.IsPullbackSquare.homMk_eq_of_isTerminalVertex`). Dually,
a morphism out of the corner of a pushout square whose first vertex is initial is determined by its
composites with the two edges into this corner (`SSet.IsPushoutSquare.homMk_eq_of_isInitialVertex`).

For a general pullback square such a morphism exists (`SSet.IsPullbackSquare.exists_compStruct`),
but need not be unique. We also prove the dual existence statement
(`SSet.IsPushoutSquare.exists_compStruct`).

## References

* J. Lurie, *Higher Topos Theory*, §4.4.2.
-/

public section

universe u

open CategoryTheory Limits MorphismProperty Opposite Simplicial MonoidalCategory

namespace SSet

open HomotopyCategory

variable {C K : SSet.{u}}

namespace slice

/-- If the cone point of a diagram `q : K ⋆ Δ[0] ⟶ C` is terminal, the restriction of cones over `q`
to cones over the diagram on `K` is a trivial fibration. -/
lemma rlp_map_inl_of_isTerminalVertex (q : join K Δ[0] ⟶ C)
    (hq : C.IsTerminalVertex (yonedaEquiv (join.inr _ _ ≫ q))) {p : K ⟶ C}
    (hp : join.inl _ _ ≫ q ≫ 𝟙 C = p) :
    (monomorphisms SSet.{u}).rlp (slice.map (join.inl _ _) (𝟙 C) hp : slice q ⟶ slice p) := by
  intro A B j (_ : Mono j)
  refine ⟨fun {f g} sq ↦ ?_⟩
  have hπ := (isTerminalVertex_iff_rlp_monomorphisms_π _).1 hq
  rw [Equiv.symm_apply_apply] at hπ
  have := hπ (join.map j (𝟙 K)) (monomorphisms.infer_property _)
  have hf : join.inr _ _ ≫ (join.associator A K Δ[0]).hom ≫ (homEquiv f).val =
      join.inr _ _ ≫ q := by
    rw [join.inr_associator_hom_assoc, (homEquiv f).property]
  have hsq : join.map j (𝟙 K) ≫ (homEquiv g).val = join.map (𝟙 A) (join.inl _ _) ≫
      (homEquiv f).val := by
    simpa using (congrArg (fun F ↦ (homEquiv F).val) sq.w).symm
  have sq' : CommSq (homEquiv.symm ⟨_, hf⟩) (join.map j (𝟙 K)) (slice.π _) (homEquiv g).val :=
    ⟨by rw [slice.comp_π, Equiv.apply_symm_apply, join.inl_associator_hom_assoc, hsq]⟩
  let l := (homEquiv sq'.lift).val
  have hl₁ : join.map (join.map j (𝟙 K)) (𝟙 _) ≫ l =
      (join.associator A K Δ[0]).hom ≫ (homEquiv f).val := by
    rw [← slice.homEquiv_comp_coe, sq'.fac_left, Equiv.apply_symm_apply]
  have hl₂ : join.inl _ _ ≫ l = (homEquiv g).val := by
    exact (slice.comp_π _).symm.trans sq'.fac_right
  have key : join.map j (𝟙 _) ≫ (join.associator B K Δ[0]).inv ≫ l = (homEquiv f).val := by
    have h := join.map_associator_inv_assoc j (𝟙 K) (𝟙 (Δ[0] : SSet.{u})) l
    rw [join.map_id] at h
    rw [h, hl₁, Iso.inv_hom_id_assoc]
  refine ⟨⟨⟨homEquiv.symm ⟨(join.associator B K Δ[0]).inv ≫ l, ?_⟩, ?_, ?_⟩⟩⟩
  · rw [← (homEquiv f).property, ← key, join.inr_map_assoc, Category.id_comp]
  · refine hom_ext ?_
    rw [slice.homEquiv_comp_coe, Equiv.apply_symm_apply, key]
  · refine hom_ext ?_
    rw [homEquiv_comp_map_coe, Equiv.apply_symm_apply, Category.comp_id,
      ← join.inl_associator_hom_assoc, Iso.hom_inv_id_assoc, hl₂]

/-- A cone over two points is determined by its two legs. -/
lemma ext_of_leg_edge_eq {p : (∂Δ[1] : SSet.{u}) ⟶ C} {c d : (slice p) _⦋0⦌}
    (h : ∀ i, (leg c (yonedaEquiv (boundary.ι i))).edge =
      (leg d (yonedaEquiv (boundary.ι i))).edge) :
    c = d := by
  refine objEquiv.injective (Subtype.ext
    ((join.isPushout_map_id_left Δ[0] boundary.isPushout_ι_one_ι_zero).hom_ext ?_ ?_))
  · have h₁ := map_id_comp_objEquiv c (yonedaEquiv (boundary.ι 1))
    have h₂ := map_id_comp_objEquiv d (yonedaEquiv (boundary.ι 1))
    rw [Equiv.symm_apply_apply] at h₁ h₂
    exact h₁.trans ((congrArg _ (congrArg _ (h 1))).trans h₂.symm)
  · have h₁ := map_id_comp_objEquiv c (yonedaEquiv (boundary.ι 0))
    have h₂ := map_id_comp_objEquiv d (yonedaEquiv (boundary.ι 0))
    rw [Equiv.symm_apply_apply] at h₁ h₂
    exact h₁.trans ((congrArg _ (congrArg _ (h 0))).trans h₂.symm)

/-- Two `2`-simplices with the same first edge `φ` form an edge over `φ` in the simplicial set of
cones over two points. -/
lemma exists_edge_of_forall_compStruct {p : (∂Δ[1] : SSet.{u}) ⟶ C} {z w : C _⦋0⦌} {φ : C.Edge z w}
    {x : Fin 2 → C _⦋0⦌} {a : ∀ i, C.Edge w (x i)} {b : ∀ i, C.Edge z (x i)}
    (s : ∀ i, Edge.CompStruct φ (a i) (b i))
    (hx : ∀ i, boundary.ι i ≫ p = yonedaEquiv.symm (x i)) :
    ∃ (d c : (slice p) _⦋0⦌) (η : (slice p).Edge d c), (slice.π p).app _ η.edge = φ.edge ∧
      (∀ i, (leg c (yonedaEquiv (boundary.ι i))).edge = (a i).edge) ∧
        ∀ i, (leg d (yonedaEquiv (boundary.ι i))).edge = (b i).edge := by
  let F (i : Fin 2) : join Δ[1] Δ[0] ⟶ C :=
    (join.stdSimplexIso 1 0).hom ≫ yonedaEquiv.symm (s i).simplex
  have hF₁ (i : Fin 2) : join.inl _ _ ≫ F i = yonedaEquiv.symm φ.edge := by
    rw [← join.δ_last_comp_stdSimplexIso_inv, Category.assoc, Iso.inv_hom_id_assoc]
    exact yonedaEquiv.injective (by
      rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact (s i).d₂)
  have hF₂ (j : Fin 2) (i : Fin 2) : (join.stdSimplexIso 0 0).inv ≫
      join.map (stdSimplex.δ j) (𝟙 _) ≫ F i =
        stdSimplex.δ j.castSucc ≫ yonedaEquiv.symm (s i).simplex := by
    rw [← join.δ_castSucc_comp_stdSimplexIso_inv_assoc, Iso.inv_hom_id_assoc]
  have hF₃ (i : Fin 2) : join.inr _ _ ≫ F i = yonedaEquiv.symm (x i) := by
    have h := join.inr_map_assoc (stdSimplex.δ (0 : Fin 2)) (𝟙 (Δ[0] : SSet.{u})) (F i)
    rw [Category.id_comp] at h
    rw [← h, ← join.δ_zero_comp_stdSimplexIso_inv, Category.assoc, hF₂]
    refine yonedaEquiv.injective ?_
    rw [stdSimplex.yonedaEquiv_δ_comp, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply]
    exact (congrArg (C.δ 0) (s i).d₀).trans (a i).tgt_eq
  let P := join.isPushout_map_id_left Δ[1] boundary.isPushout_ι_one_ι_zero.{u}
  have hP : join.map (𝟙 _) (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι ≫ F 1 =
      join.map (𝟙 _) (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι ≫ F 0 := by
    have := join.isIso_inl (K := Δ[1]) (Subcomplex.not_nonempty_bot (X := (Δ[0] : SSet.{u})))
    rw [← cancel_epi (join.inl _ _), join.inl_map_assoc, join.inl_map_assoc, hF₁, hF₁]
  let G := P.desc _ _ hP
  have hG (i : Fin 2) : join.map (𝟙 _) (boundary.ι i) ≫ G = F i := by
    fin_cases i
    exacts [P.inr_desc _ _ _, P.inl_desc _ _ _]
  have hGp : join.inr _ _ ≫ G = p := boundary.hom_ext fun i ↦ by
    rw [← join.inr_map_assoc (𝟙 _), hG, hF₃, hx]
  let g : Δ[1] ⟶ slice p := homEquiv.symm ⟨G, hGp⟩
  have hg (j i : Fin 2) : (leg ((slice p).δ j (yonedaEquiv g)) (yonedaEquiv (boundary.ι i))).edge =
      C.δ j.castSucc (s i).simplex := by
    rw [leg_edge, Equiv.symm_apply_apply, ← stdSimplex.yonedaEquiv_δ_comp, objEquiv_apply,
      Equiv.symm_apply_apply, slice.homEquiv_comp_coe, Equiv.apply_symm_apply,
      ← join.map_comp_assoc, Category.id_comp, Category.comp_id]
    have h : join.map (stdSimplex.δ j) (boundary.ι i) ≫ G =
        join.map (stdSimplex.δ j) (𝟙 _) ≫ F i := by
      rw [← hG, ← join.map_comp_assoc, Category.comp_id, Category.id_comp]
    rw [h, hF₂, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
  have hGφ : join.inl _ _ ≫ G = yonedaEquiv.symm φ.edge := by
    rw [← hF₁ 0, ← hG 0, join.inl_map_assoc, Category.id_comp]
  refine ⟨_, _, Edge.mk' (yonedaEquiv g), ?_, fun i ↦ (hg 0 i).trans (s i).d₀,
    fun i ↦ (hg 1 i).trans (s i).d₁⟩
  change (slice.π p).app _ (yonedaEquiv g) = _
  rw [← yonedaEquiv_comp, slice.comp_π, Equiv.apply_symm_apply]
  exact (congrArg _ hGφ).trans (Equiv.apply_symm_apply _ _)

/-- Let `c` be a limit cone over two points, with legs `a i`. Two edges `φ` and `ψ` into its cone
point such that `φ` followed by `a i` is homotopic to `ψ` followed by `a i` for both `i` are
homotopic. -/
lemma homMk_eq_of_isTerminalVertex [C.Quasicategory] {p : (∂Δ[1] : SSet.{u}) ⟶ C}
    {c : (slice p) _⦋0⦌} (hc : (slice p).IsTerminalVertex c) {z w : C _⦋0⦌} {φ ψ : C.Edge z w}
    {x : Fin 2 → C _⦋0⦌} {a : ∀ i, C.Edge w (x i)}
    (ha : ∀ i, (leg c (yonedaEquiv (boundary.ι i))).edge = (a i).edge)
    (hx : ∀ i, boundary.ι i ≫ p = yonedaEquiv.symm (x i))
    (h : ∀ i, homMk φ ≫ homMk (a i) = homMk ψ ≫ homMk (a i)) : homMk φ = homMk ψ := by
  choose b s using fun i ↦ φ.exists_compStruct (a i)
  have t (i : Fin 2) : Nonempty (Edge.CompStruct ψ (a i) (b i)) :=
    (homMk_comp_homMk_eq_iff _ _ _).1 ((h i).symm.trans (homMk_comp_homMk (s i).some))
  obtain ⟨d, c₁, η, hη, h₁, h₂⟩ := exists_edge_of_forall_compStruct (fun i ↦ (s i).some) hx
  obtain ⟨d', c₂, η', hη', h₁', h₂'⟩ := exists_edge_of_forall_compStruct (fun i ↦ (t i).some) hx
  obtain rfl : c₁ = c := ext_of_leg_edge_eq fun i ↦ (h₁ i).trans (ha i).symm
  obtain rfl : c₂ = c₁ := ext_of_leg_edge_eq fun i ↦ (h₁' i).trans (ha i).symm
  obtain rfl : d' = d := ext_of_leg_edge_eq fun i ↦ (h₂' i).trans (h₂ i).symm
  have := slice.quasicategory p
  obtain ⟨r⟩ := (homMk_eq_homMk_iff _ _).1 (hc.isTerminalMk.hom_ext (homMk η) (homMk η'))
  exact (homMk_eq_homMk_iff _ _).2 ⟨(r.map (slice.π p)).ofEq (by
    rw [Edge.map_id, Edge.id_edge, Edge.id_edge, ← φ.src_eq, ← hη]
    exact congrArg (C.σ 0) (η.map (slice.π p)).src_eq.symm) hη hη'⟩

end slice

namespace IsPullbackSquare

/-- **A pullback over a terminal vertex is a product**: a morphism of the homotopy category into the
corner of a pullback square over a terminal vertex is determined by its two components. -/
theorem homMk_eq_of_isTerminalVertex [C.Quasicategory] {τ : Δ[1] ⊗ Δ[1] ⟶ C}
    (hτ : IsPullbackSquare τ) (hV : C.IsTerminalVertex (square.vertex τ 1 1)) {z w x y : C _⦋0⦌}
    {φ ψ : C.Edge z w} {a : C.Edge w x} {b : C.Edge w y} (ha : (square.edgeFst τ 0).edge = a.edge)
    (hb : (square.edgeSnd τ 0).edge = b.edge) (h₁ : homMk φ ≫ homMk a = homMk ψ ≫ homMk a)
    (h₂ : homMk φ ≫ homMk b = homMk ψ ≫ homMk b) : homMk φ = homMk ψ := by
  let u := square.toUnder (τ := τ) rfl
  let z := (slice.under.π _).app _ u
  let q := (coslice.homEquiv (yonedaEquiv.symm z)).val
  have hq : join.inl _ _ ≫ q ≫ 𝟙 C = square.corners τ := by
    rw [Category.comp_id]
    exact (coslice.homEquiv (yonedaEquiv.symm z)).property
  have hqV : yonedaEquiv (join.inr _ _ ≫ q) = square.vertex τ 1 1 := by
    rw [← square.π_toUnder rfl, coslice.π_app, coslice.objEquiv_apply]
  -- The square is a limit cone over its corners.
  have key : (slice.map (join.inl _ _) (𝟙 C) hq).app _ (slice.under.toOver u) =
      square.toSlice (τ := τ) rfl := by
    refine slice.objEquiv.injective (Subtype.ext ?_)
    rw [slice.objEquiv_map_app_coe, square.objEquiv_toOver_toUnder, Category.comp_id,
      square.objEquiv_toSlice, square.span_def, ← join.inl_associator_hom_assoc,
      ← square.map_spanIso_hom_comp_coconeIso_hom_assoc, join.inl_map_assoc]
  have hc := (isTerminalVertex_app_iff_of_rlp_monomorphisms
    (slice.rlp_map_inl_of_isTerminalVertex q (hqV ▸ hV) hq) _).2
      ((square.isTerminalVertex_toOver_toUnder_iff (τ := τ) rfl).2 hτ)
  rw [key] at hc
  have hx : square.vertex τ 1 0 = x := by rw [← (square.edgeFst τ 0).tgt_eq, ha, a.tgt_eq]
  have hy : square.vertex τ 0 1 = y := by rw [← (square.edgeSnd τ 0).tgt_eq, hb, b.tgt_eq]
  refine slice.homMk_eq_of_isTerminalVertex hc (x := ![y, x])
    (a := Fin.cons b (Fin.cons a finZeroElim)) ?_ ?_ ?_
  · refine Fin.forall_fin_two.2 ⟨(square.leg_toSlice_ι_zero _).trans hb,
      (square.leg_toSlice_ι_one _).trans ha⟩
  · refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · rw [square.corners_def, boundary.ι_zero_comp_descOne, hy]
      rfl
    · rw [square.corners_def, boundary.ι_one_comp_descOne, hx]
      rfl
  · exact Fin.forall_fin_two.2 ⟨h₂, h₁⟩

end IsPullbackSquare

/-- Reversing both coordinates of a square, read in the opposite simplicial set, exchanges its two
vertical edges and reverses their direction. -/
lemma square.edgeSnd_opIso_inv_comp_edge (τ : Δ[1] ⊗ Δ[1] ⟶ C) (a : Fin 2) :
    (square.edgeSnd ((prodStdSimplex.opIso 1 1).inv ≫ opFunctor.map τ) a).edge =
      C.opObjEquiv.symm (square.edgeSnd τ a.rev).edge := by
  have h : (β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫ (prodStdSimplex.opIso 1 1).inv =
      (prodStdSimplex.opIso.{u} 1 1).inv ≫ opFunctor.map (β_ (Δ[1] : SSet.{u}) Δ[1]).hom := by
    apply (cancel_mono (prodStdSimplex.opIso 1 1).hom).1
    apply CartesianMonoidalCategory.hom_ext
    · simp [← CategoryTheory.Functor.map_comp_assoc]
    · simp [← CategoryTheory.Functor.map_comp_assoc]
  rw [← square.edgeFst_flip_edge, reassoc_of% h, ← CategoryTheory.Functor.map_comp,
    square.edgeFst_opIso_inv_comp_edge, square.edgeFst_flip_edge]

namespace IsPushoutSquare

/-- **Morphisms out of a pushout**: let `σ` be a pushout square and `τ` a square with the same edges
out of `(0, 0)`. There is an edge from `σ(1, 1)` to `τ(1, 1)` whose composites with the two edges of
`σ` into `(1, 1)` are the corresponding edges of `τ`. -/
lemma exists_compStruct {σ τ : Δ[1] ⊗ Δ[1] ⟶ C} (hσ : IsPushoutSquare σ)
    (h₁ : (square.edgeFst τ 0).edge = (square.edgeFst σ 0).edge)
    (h₂ : (square.edgeSnd τ 0).edge = (square.edgeSnd σ 0).edge) {v w a b : C _⦋0⦌}
    {u : C.Edge a v} {u' : C.Edge b v} {p : C.Edge a w} {p' : C.Edge b w}
    (hu : (square.edgeSnd τ 1).edge = u.edge) (hu' : (square.edgeFst τ 1).edge = u'.edge)
    (hp : (square.edgeSnd σ 1).edge = p.edge) (hp' : (square.edgeFst σ 1).edge = p'.edge) :
    ∃ e : C.Edge w v, Nonempty (Edge.CompStruct p e u) ∧ Nonempty (Edge.CompStruct p' e u') := by
  obtain ⟨e, ⟨s⟩, ⟨t⟩⟩ := ((square.isPushoutSquare_iff_isPullbackSquare_op σ).1
    hσ).exists_compStruct (τ := (prodStdSimplex.opIso 1 1).inv ≫ opFunctor.map τ)
      (u := Edge.opEquiv u') (u' := Edge.opEquiv u) (p := Edge.opEquiv p') (p' := Edge.opEquiv p)
      (by rw [square.edgeFst_opIso_inv_comp_edge, square.edgeFst_opIso_inv_comp_edge]
          exact congrArg _ h₁)
      (by rw [square.edgeSnd_opIso_inv_comp_edge, square.edgeSnd_opIso_inv_comp_edge]
          exact congrArg _ h₂)
      (by rw [square.edgeFst_opIso_inv_comp_edge, Edge.opEquiv_edge, ← hu']; rfl)
      (by rw [square.edgeSnd_opIso_inv_comp_edge, Edge.opEquiv_edge, ← hu]; rfl)
      (by rw [square.edgeFst_opIso_inv_comp_edge, Edge.opEquiv_edge, ← hp']; rfl)
      (by rw [square.edgeSnd_opIso_inv_comp_edge, Edge.opEquiv_edge, ← hp]; rfl)
  obtain ⟨e, rfl⟩ := Edge.opEquiv.surjective e
  exact ⟨e, ⟨Edge.CompStruct.opEquiv.symm t⟩, ⟨Edge.CompStruct.opEquiv.symm s⟩⟩

/-- **A pushout under an initial vertex is a coproduct**: a morphism of the homotopy category out of
the corner of a pushout square under an initial vertex is determined by its two components. -/
theorem homMk_eq_of_isInitialVertex [C.Quasicategory] {τ : Δ[1] ⊗ Δ[1] ⟶ C}
    (hτ : IsPushoutSquare τ) (hV : C.IsInitialVertex (square.vertex τ 0 0)) {z w x y : C _⦋0⦌}
    {φ ψ : C.Edge w z} {a : C.Edge x w} {b : C.Edge y w} (ha : (square.edgeSnd τ 1).edge = a.edge)
    (hb : (square.edgeFst τ 1).edge = b.edge) (h₁ : homMk a ≫ homMk φ = homMk a ≫ homMk ψ)
    (h₂ : homMk b ≫ homMk φ = homMk b ≫ homMk ψ) : homMk φ = homMk ψ := by
  have key {φ : C.Edge w z} {ψ : C.Edge w z} {v : C _⦋0⦌} {c : C.Edge v w}
      (h : homMk c ≫ homMk φ = homMk c ≫ homMk ψ) :
      homMk (Edge.opEquiv φ) ≫ homMk (Edge.opEquiv c) =
        homMk (Edge.opEquiv ψ) ≫ homMk (Edge.opEquiv c) := by
    obtain ⟨d, ⟨s⟩⟩ := c.exists_compStruct φ
    obtain ⟨t⟩ := (homMk_comp_homMk_eq_iff _ _ _).1 (h.symm.trans (homMk_comp_homMk s))
    exact (homMk_comp_homMk (Edge.CompStruct.opEquiv s)).trans
      (homMk_comp_homMk (Edge.CompStruct.opEquiv t)).symm
  have hτ' := (square.isPushoutSquare_iff_isPullbackSquare_op τ).1 hτ
  have hV' : square.vertex ((prodStdSimplex.opIso 1 1).inv ≫ opFunctor.map τ) 1 1 =
      C.opObjEquiv.symm (square.vertex τ 0 0) := by
    rw [← (square.edgeFst _ 1).tgt_eq, square.edgeFst_opIso_inv_comp_edge,
      ← (Edge.opEquiv (square.edgeFst τ 0)).tgt_eq, Edge.opEquiv_edge]
    rfl
  have h := hτ'.homMk_eq_of_isTerminalVertex
    (hV' ▸ (isInitialVertex_iff_isTerminalVertex_op _).1 hV) (φ := Edge.opEquiv φ)
    (ψ := Edge.opEquiv ψ) (a := Edge.opEquiv b) (b := Edge.opEquiv a)
    (by rw [square.edgeFst_opIso_inv_comp_edge, Edge.opEquiv_edge, ← hb]; rfl)
    (by rw [square.edgeSnd_opIso_inv_comp_edge, Edge.opEquiv_edge, ← ha]; rfl) (key h₂) (key h₁)
  obtain ⟨s⟩ := (homMk_eq_homMk_iff _ _).1 h
  have t := homMk_comp_homMk (Edge.CompStruct.opEquiv.symm (s.ofEq (by simp) rfl rfl :
    Edge.CompStruct (Edge.opEquiv (Edge.id z)) (Edge.opEquiv φ) (Edge.opEquiv ψ)))
  rwa [homMk_id, Category.comp_id] at t

end IsPushoutSquare

end SSet
