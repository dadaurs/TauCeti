/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.GeometricSetup
public import TauCeti.AlgebraicTopology.Quasicategory.Limit.PosetSquare
import TauCeti.AlgebraicTopology.Quasicategory.MappingSpace.TerminalVertex

/-!
# Squares whose comparison map belongs to a class

Consider a commutative square in a quasicategory whose cospan has a pullback, and let `E` be a class
of edges. We say that the comparison map of the square belongs to `E` if the initial vertex of the
square maps to the pullback by an edge in `E`, compatibly with the projections. For a class which
contains the equivalences and is closed under composition this does not depend on the choice of the
pullback.

## Main declarations

* `SSet.IsBaseChangeStable`: classes of edges which contain the equivalences and are closed under
  composition and base change.
* `SSet.HasComparisonIn`: squares whose comparison map belongs to a class.
* `CategoryTheory.nerve.hasComparisonIn_square_iff`: the comparison map in a diagram on a poset
  which contains the pullback.
* `SSet.hasComparisonIn_core_iff`: the comparison map is an equivalence if and only if
  the square is a pullback square.

## References

* Y. Liu, W. Zheng, *Gluing restricted nerves of ∞-categories*, arXiv:1211.5294, Section 5.
-/

@[expose] public section

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  CategoryTheory.nerve

namespace SSet

variable {C : SSet.{u}} {E E' : Set (C _⦋1⦌)}

/-- A class of edges which contains the equivalences and is closed under composition and base
change. -/
structure IsBaseChangeStable (E : Set (C _⦋1⦌)) : Prop where
  mem_of_isEquivalence {x y : C _⦋0⦌} (e : C.Edge x y) (he : e.IsEquivalence) : e.edge ∈ E
  mem_of_compStruct {x y z : C _⦋0⦌} {f : C.Edge x y} {g : C.Edge y z} {h : C.Edge x z}
    (hfg : Edge.CompStruct f g h) (hf : f.edge ∈ E) (hg : g.edge ∈ E) : h.edge ∈ E
  mem_of_isPullbackSquare {σ : Δ[1] ⊗ Δ[1] ⟶ C} (hσ : IsPullbackSquare σ)
    (h : (square.edgeFst σ 1).edge ∈ E) : (square.edgeFst σ 0).edge ∈ E

lemma IsGeometricSetup.isBaseChangeStable (hE : IsGeometricSetup C E) : IsBaseChangeStable E where
  mem_of_isEquivalence := hE.mem_of_isEquivalence
  mem_of_compStruct := hE.mem_of_compStruct
  mem_of_isPullbackSquare := hE.mem_of_isPullbackSquare

lemma IsBaseChangeStable.edgeSnd_mem_of_isPullbackSquare (hE : IsBaseChangeStable E)
    {σ : Δ[1] ⊗ Δ[1] ⟶ C} (hσ : IsPullbackSquare σ) (h : (square.edgeSnd σ 1).edge ∈ E) :
    (square.edgeSnd σ 0).edge ∈ E := by
  have := hE.mem_of_isPullbackSquare ((square.isPullbackSquare_flip_iff σ).2 hσ)
    (by rwa [square.edgeFst_flip_edge])
  rwa [square.edgeFst_flip_edge] at this

section Slice

variable {K : SSet.{u}} {q : K ⟶ C}

/-- A map `Δ[1] ⋆ K ⟶ C` extending `q` is an edge of the slice over `q`. -/
lemma slice.exists_edge_of_join (t : join Δ[1] K ⟶ C) (ht : join.inr _ _ ≫ t = q)
    {c d : (slice q) _⦋0⦌} (hc : (slice.objEquiv c).val = join.map (SSet.stdSimplex.δ 1) (𝟙 _) ≫ t)
    (hd : (slice.objEquiv d).val = join.map (SSet.stdSimplex.δ 0) (𝟙 _) ≫ t) :
    ∃ η : (slice q).Edge c d, (η.map (slice.π q)).edge = SSet.yonedaEquiv (join.inl _ _ ≫ t) := by
  refine ⟨Edge.mk (slice.objEquiv.symm ⟨t, ht⟩) ?_ ?_, ?_⟩
  · refine slice.objEquiv.injective (Subtype.ext ?_)
    rw [hc]
    exact (slice.objEquiv_map_coe (SimplexCategory.δ 1).op _).trans
      (congrArg (_ ≫ ·) (congrArg Subtype.val (Equiv.apply_symm_apply _ _)))
  · refine slice.objEquiv.injective (Subtype.ext ?_)
    rw [hd]
    exact (slice.objEquiv_map_coe (SimplexCategory.δ 0).op _).trans
      (congrArg (_ ≫ ·) (congrArg Subtype.val (Equiv.apply_symm_apply _ _)))
  · exact (slice.π_app _).trans (congrArg (fun s ↦ SSet.yonedaEquiv (join.inl _ _ ≫ s))
      (congrArg Subtype.val (Equiv.apply_symm_apply slice.objEquiv ⟨t, ht⟩)))

end Slice

/-- A diagram on the nerve of a preorder sends identities to `E`. -/
lemma IsBaseChangeStable.app_leEdge_mem_of_eq (hE : IsBaseChangeStable E) {P : Type u}
    [PartialOrder P] (F : nerve P ⟶ C) {x y : P} (h : x ≤ y) (hxy : x = y) :
    F.app _ (leEdge h).edge ∈ E := by
  subst hxy
  have : (leEdge h).edge = ((Edge.id (vert x)).edge) := edge_eq_of_eq _ _ rfl rfl
  rw [this, ← Edge.map_edge, Edge.map_id]
  exact hE.mem_of_isEquivalence _ (Edge.isEquivalence_id _)

/-- `E` is closed under the composites of a diagram on the nerve of a preorder. -/
lemma IsBaseChangeStable.app_leEdge_mem_of_le (hE : IsBaseChangeStable E) {P : Type u}
    [Preorder P] (F : nerve P ⟶ C) {x y z : P} (h : x ≤ y) (h' : y ≤ z)
    (hF : F.app _ (leEdge h).edge ∈ E) (hF' : F.app _ (leEdge h').edge ∈ E) :
    F.app _ (leEdge (h.trans h')).edge ∈ E := by
  obtain ⟨k⟩ := (nerve.nonempty_compStruct_iff (homOfLE h) (homOfLE h')
    (homOfLE (h.trans h'))).2 rfl
  exact hE.mem_of_compStruct (k.map F) hF hF'

/-- The comparison map of a square belongs to `E` if there is a morphism of cones over its cospan,
from the square to a limit cone, whose underlying edge belongs to `E`. -/
def HasComparisonIn (E : Set (C _⦋1⦌)) (σ : Δ[1] ⊗ Δ[1] ⟶ C) : Prop :=
  ∃ (c : (slice (square.cospan σ)) _⦋0⦌) (η : (slice (square.cospan σ)).Edge (square.cone σ) c),
    slice.IsLimit _ c ∧ (η.map (slice.π _)).edge ∈ E

lemma HasComparisonIn.mono {σ : Δ[1] ⊗ Δ[1] ⟶ C} (h : HasComparisonIn E σ) (hE : E ⊆ E') :
    HasComparisonIn E' σ := by
  obtain ⟨c, η, hc, h⟩ := h
  exact ⟨c, η, hc, hE h⟩

/-- For a class which contains the equivalences and is closed under composition, the comparison map
may be computed with any morphism to any limit cone. -/
lemma IsBaseChangeStable.map_π_mem_iff [Quasicategory C] (hE : IsBaseChangeStable E) {K : SSet.{u}}
    {q : K ⟶ C} {x c c' : (slice q) _⦋0⦌} (η : (slice q).Edge x c) (η' : (slice q).Edge x c')
    (hc : slice.IsLimit _ c) (hc' : slice.IsLimit _ c') :
    (η.map (slice.π _)).edge ∈ E ↔ (η'.map (slice.π _)).edge ∈ E := by
  have key : ∀ {c c' : (slice q) _⦋0⦌} (η : (slice q).Edge x c) (η' : (slice q).Edge x c'),
      slice.IsLimit _ c → slice.IsLimit _ c' → (η.map (slice.π _)).edge ∈ E →
        (η'.map (slice.π _)).edge ∈ E := by
    intro c c' η η' hc hc' h
    rw [slice.isLimit_iff] at hc hc'
    obtain ⟨g⟩ := IsTerminalVertex.nonempty_edge hc' c
    obtain ⟨i⟩ := IsTerminalVertex.nonempty_invStruct hc hc' g
    obtain ⟨s⟩ := IsTerminalVertex.nonempty_compStruct hc' η g η'
    exact hE.mem_of_compStruct (s.map (slice.π _)) h
      (hE.mem_of_isEquivalence _ (i.isEquivalence.map _))
  exact ⟨key η η' hc hc', key η' η hc' hc⟩

lemma hasComparisonIn_iff_of_edge [Quasicategory C] (hE : IsBaseChangeStable E)
    {σ : Δ[1] ⊗ Δ[1] ⟶ C} {c : (slice (square.cospan σ)) _⦋0⦌}
    (η : (slice (square.cospan σ)).Edge (square.cone σ) c) (hc : slice.IsLimit _ c) :
    HasComparisonIn E σ ↔ (η.map (slice.π _)).edge ∈ E :=
  ⟨fun ⟨_, η', hc', h⟩ ↦ (hE.map_π_mem_iff η' η hc' hc).1 h, fun h ↦ ⟨c, η, hc, h⟩⟩

/-- The comparison map of a square is an equivalence if and only if it is a pullback square. -/
theorem hasComparisonIn_core_iff [Quasicategory C] (σ : Δ[1] ⊗ Δ[1] ⟶ C) :
    HasComparisonIn (C.core.obj (op ⦋1⦌)) σ ↔ IsPullbackSquare σ := by
  constructor
  · rintro ⟨c, η, hc, h⟩
    have hη : η.IsEquivalence := (Edge.isEquivalence_map_iff_of_rightFibration (slice.π _) _).1
      ((Edge.edge_mem_core_iff _).1 h)
    exact (isPullbackSquare_iff σ).2 ((slice.isLimit_iff _).2
      ((isTerminalVertex_iff_of_isEquivalence η hη).2 ((slice.isLimit_iff _).1 hc)))
  · intro h
    exact ⟨_, .id _, (isPullbackSquare_iff σ).1 h, (Edge.edge_mem_core_iff _).2
      ((Edge.isEquivalence_id (square.cone σ)).map (slice.π (square.cospan σ)))⟩

/-- The comparison map of a pullback square belongs to every class containing the equivalences. -/
lemma IsPullbackSquare.hasComparisonIn [Quasicategory C] (hE : IsBaseChangeStable E)
    {σ : Δ[1] ⊗ Δ[1] ⟶ C} (h : IsPullbackSquare σ) : HasComparisonIn E σ :=
  ((hasComparisonIn_core_iff σ).2 h).mono fun _ he ↦
    hE.mem_of_isEquivalence (Edge.mk' _) ((Edge.edge_mem_core_iff (Edge.mk' _)).1 he)

lemma IsBaseChangeStable.inter (hE : IsBaseChangeStable E) (hE' : IsBaseChangeStable E') :
    IsBaseChangeStable (E ∩ E') where
  mem_of_isEquivalence e he := ⟨hE.mem_of_isEquivalence e he, hE'.mem_of_isEquivalence e he⟩
  mem_of_compStruct s hf hg :=
    ⟨hE.mem_of_compStruct s hf.1 hg.1, hE'.mem_of_compStruct s hf.2 hg.2⟩
  mem_of_isPullbackSquare hσ h :=
    ⟨hE.mem_of_isPullbackSquare hσ h.1, hE'.mem_of_isPullbackSquare hσ h.2⟩

/-- The comparison map belongs to an intersection if and only if it belongs to both classes. -/
lemma hasComparisonIn_inter_iff [Quasicategory C] (hE' : IsBaseChangeStable E')
    {σ : Δ[1] ⊗ Δ[1] ⟶ C} :
    HasComparisonIn (E ∩ E') σ ↔ HasComparisonIn E σ ∧ HasComparisonIn E' σ := by
  refine ⟨fun h ↦ ⟨h.mono Set.inter_subset_left, h.mono Set.inter_subset_right⟩, ?_⟩
  rintro ⟨⟨c, η, hc, h⟩, h'⟩
  exact ⟨c, η, hc, h, (hasComparisonIn_iff_of_edge hE' η hc).1 h'⟩

/-- The comparison map, computed with a pullback square over the same cospan, is compatible with the
two projections. -/
private lemma exists_comparison {σ τ : Δ[1] ⊗ Δ[1] ⟶ C}
    (hτ : IsPullbackSquare τ) (h₁ : (square.edgeFst τ 1).edge = (square.edgeFst σ 1).edge)
    (h₂ : (square.edgeSnd τ 1).edge = (square.edgeSnd σ 1).edge) :
    ∃ (c : (slice (square.cospan σ)) _⦋0⦌) (η : (slice (square.cospan σ)).Edge (square.cone σ) c)
      (e : C.Edge (square.vertex σ 0 0) (square.vertex τ 0 0))
      (p : C.Edge (square.vertex τ 0 0) (square.vertex σ 1 0))
      (p' : C.Edge (square.vertex τ 0 0) (square.vertex σ 0 1)),
      slice.IsLimit _ c ∧ e.edge = (η.map (slice.π _)).edge ∧
        p.edge = (square.edgeFst τ 0).edge ∧ p'.edge = (square.edgeSnd τ 0).edge ∧
        Nonempty (Edge.CompStruct e p (square.edgeFst σ 0)) ∧
        Nonempty (Edge.CompStruct e p' (square.edgeSnd σ 0)) := by
  have hc := (isPullbackSquare_iff_isLimit (square.cospan_eq_of_edge_eq h₁ h₂)).1 hτ
  obtain ⟨η⟩ := ((slice.isLimit_iff _).1 hc).nonempty_edge (square.cone σ)
  have hv : square.vertex τ 1 0 = square.vertex σ 1 0 := by
    rw [← (square.edgeSnd τ 1).src_eq, h₂, (square.edgeSnd σ 1).src_eq]
  have hw : square.vertex τ 0 1 = square.vertex σ 0 1 := by
    rw [← (square.edgeFst τ 1).src_eq, h₁, (square.edgeFst σ 1).src_eq]
  obtain ⟨e, he, s, s'⟩ := square.exists_compStruct_of_edge η
    (congrArg Subtype.val (Equiv.apply_symm_apply _ _)) (square.objEquiv_cone σ)
    (u := square.edgeFst σ 0) (u' := square.edgeSnd σ 0) (p := (square.edgeFst τ 0).ofEq rfl hv)
    (p' := (square.edgeSnd τ 0).ofEq rfl hw) rfl rfl rfl rfl
  exact ⟨_, η, e, _, _, hc, he, rfl, rfl, s, s'⟩

/-- If the edges `(0, i) ⟶ (1, i)` of a square belong to a geometric setup, so does its comparison
map. -/
theorem IsGeometricSetup.hasComparisonIn [Quasicategory C] (hE : IsGeometricSetup C E)
    {σ : Δ[1] ⊗ Δ[1] ⟶ C} (h : ∀ i, (square.edgeFst σ i).edge ∈ E) : HasComparisonIn E σ := by
  obtain ⟨τ, h₂, h₁, hτ⟩ :=
    hE.exists_isPullbackSquare_of_mem (square.edgeSnd σ 1) (square.edgeFst σ 1) (h 1)
  obtain ⟨c, η, e, p, -, hc, he, hp, -, ⟨s⟩, -⟩ := exists_comparison hτ h₁ h₂
  exact ⟨c, η, hc, he ▸ hE.mem_of_postcomp s
    (hp ▸ hE.mem_of_isPullbackSquare hτ (h₁ ▸ h 1)) (h 0)⟩

/-- If the edges `(i, 0) ⟶ (i, 1)` of a square belong to a geometric setup, so does its comparison
map. -/
theorem IsGeometricSetup.hasComparisonIn_of_edgeSnd [Quasicategory C] (hE : IsGeometricSetup C E)
    {σ : Δ[1] ⊗ Δ[1] ⟶ C} (h : ∀ i, (square.edgeSnd σ i).edge ∈ E) : HasComparisonIn E σ := by
  obtain ⟨τ, h₂, h₁, hτ⟩ :=
    hE.exists_isPullbackSquare_of_mem (square.edgeFst σ 1) (square.edgeSnd σ 1) (h 1)
  rw [← square.edgeFst_flip_edge] at h₂
  rw [← square.edgeSnd_flip_edge] at h₁
  replace hτ := (square.isPullbackSquare_flip_iff τ).2 hτ
  obtain ⟨c, η, e, -, p, hc, he, -, hp, -, ⟨s⟩⟩ := exists_comparison hτ h₂ h₁
  exact ⟨c, η, hc, he ▸ hE.mem_of_postcomp s
    (hp ▸ hE.edgeSnd_mem_of_isPullbackSquare hτ (h₁ ▸ h 1)) (h 0)⟩

end SSet

namespace CategoryTheory.nerve

variable {C : SSet.{u}} [Quasicategory C] {E : Set (C _⦋1⦌)} {P : Type u} [Preorder P]

/-- **The comparison map in a diagram on a poset.** Let `d ≤ e ≤ a, b ≤ c`. If a diagram sends the
square with vertices `e`, `a`, `b` and `c` to a pullback square, the comparison map of the square
with vertices `d`, `a`, `b` and `c` is the value of the diagram at `d ≤ e`. -/
theorem hasComparisonIn_square_iff (hE : IsBaseChangeStable E) (F : nerve P ⟶ C) {d e a b c : P}
    (hde : d ≤ e) (hea : e ≤ a) (heb : e ≤ b) (hac : a ≤ c) (hbc : b ≤ c)
    (h : IsPullbackSquare (square hea heb hac hbc ≫ F)) :
    HasComparisonIn E (square (hde.trans hea) (hde.trans heb) hac hbc ≫ F) ↔
      F.app _ (leEdge hde).edge ∈ E := by
  let σ : Δ[1] ⊗ Δ[1] ⟶ C := square (hde.trans hea) (hde.trans heb) hac hbc ≫ F
  have hq : square.cospan σ = cospan hac hbc ≫ F := by rw [square.cospan_comp, cospan_square]
  have hq' : square.cospan (square hea heb hac hbc ≫ F) = square.cospan σ := by
    rw [hq, square.cospan_comp, cospan_square]
  have hle (k : (Δ[1] : SSet.{u}) _⦋0⦌) (l : (Λ[2, 2] : SSet.{u}) _⦋0⦌) :
      nerveEquiv ((SSet.yonedaEquiv.symm (leEdge hde).edge).app _ k) ≤
        nerveEquiv ((cospan hac hbc).app _ l) := by
    obtain ⟨ε⟩ := (stdSimplex.isTerminalVertex_last 1).nonempty_edge k
    have hk := le_of_edge (SSet.yonedaEquiv.symm (leEdge hde).edge) ε
    have hl : nerveEquiv ((join.inl _ _ ≫ square.coneIso.hom ≫ square hea heb hac hbc).app _
        (stdSimplex.obj₀Equiv.symm 0)) ≤
        nerveEquiv ((join.inr _ _ ≫ square.coneIso.hom ≫ square hea heb hac hbc).app _ l) :=
      le_of_edge (square.coneIso.hom ≫ square hea heb hac hbc) (join.edgeMk _ l)
    rw [inl_coneIso_square, const_app_zero_apply, ← square.cospan_def, cospan_square] at hl
    refine (hk.trans_eq ?_).trans hl
    exact congrArg nerveEquiv (Edge.yonedaEquiv_symm_edge_app_one (leEdge hde))
  let t : join Δ[1] (Λ[2, 2] : SSet.{u}) ⟶ nerve P :=
    joinDesc (SSet.yonedaEquiv.symm (leEdge hde).edge) (cospan hac hbc) hle
  have h₁ : join.map (SSet.stdSimplex.δ 1) (𝟙 _) ≫ t =
      square.coneIso.hom ≫ square (hde.trans hea) (hde.trans heb) hac hbc := by
    refine join_hom_ext_of_preorder ?_ ?_
    · rw [inl_coneIso_square, join.inl_map_assoc, inl_joinDesc,
        stdSimplex.δ_comp_yonedaEquiv_symm]
      exact SSet.yonedaEquiv.injective (by
        rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_const]
        exact (leEdge hde).src_eq)
    · rw [← square.cospan_def, cospan_square, join.inr_map_assoc, inr_joinDesc, Category.id_comp]
  have h₀ : join.map (SSet.stdSimplex.δ 0) (𝟙 _) ≫ t =
      square.coneIso.hom ≫ square hea heb hac hbc := by
    refine join_hom_ext_of_preorder ?_ ?_
    · rw [inl_coneIso_square, join.inl_map_assoc, inl_joinDesc,
        stdSimplex.δ_comp_yonedaEquiv_symm]
      exact SSet.yonedaEquiv.injective (by
        rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_const]
        exact (leEdge hde).tgt_eq)
    · rw [← square.cospan_def, cospan_square, join.inr_map_assoc, inr_joinDesc, Category.id_comp]
  obtain ⟨η, hη⟩ := slice.exists_edge_of_join (t ≫ F) (q := square.cospan σ)
    (by rw [hq, inr_joinDesc_assoc]) (c := square.cone σ)
    (d := slice.objEquiv.symm ⟨_, (square.cospan_def _).symm.trans hq'⟩)
    (by rw [square.objEquiv_cone, reassoc_of% h₁])
    (by rw [Equiv.apply_symm_apply, reassoc_of% h₀])
  rw [hasComparisonIn_iff_of_edge hE η ((isPullbackSquare_iff_isLimit hq').1 h), hη,
    inl_joinDesc_assoc, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]

end CategoryTheory.nerve
