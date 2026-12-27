/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Limit.Objectwise
public import TauCeti.AlgebraicTopology.Quasicategory.PointwiseZero
public import TauCeti.AlgebraicTopology.Quasicategory.Stable.Fiber
public import TauCeti.CategoryTheory.Monoidal.Closed.Pushout

/-!
# Families of fibre squares and of loop squares

A *fibre square* in a simplicial set `C` is a pullback square whose vertex `(0, 1)` is a zero
vertex. It exhibits its edge from `(0, 0)` to `(1, 0)` as the fibre of its edge from `(1, 0)` to
`(1, 1)`. A *loop square* is a fibre square whose vertex `(1, 0)` is a zero vertex as well. It
exhibits its vertex `(0, 0)` as a loop object of its vertex `(1, 1)`.

If `C` is a quasicategory with a zero vertex and pullbacks, then fibres and loop objects are
functorial: families of fibre squares with prescribed bases extend along monomorphisms. Equivalently
the functor taking a fibre square to its base is a trivial fibration, and so is the functor taking
a loop square to its vertex `(1, 1)`.

## Main definitions

* `SSet.IsFiberSq`, `SSet.IsLoopSq`: fibre squares and loop squares.
* `SSet.fiberSquares C`, `SSet.loopSquares C`: the quasicategories that they form, with the functors
  `SSet.fiberSquares.base`, `SSet.fiberSquares.fiber`, `SSet.loopSquares.base` and
  `SSet.loopSquares.loop`.

## Main results

* `SSet.exists_extension_of_isPullbackSquare`: families of pullback squares extend along
  monomorphisms.
* `SSet.fiberSquares.rlp_base`, `SSet.loopSquares.rlp_base`: the functors taking a fibre square to
  its base, and a loop square to its vertex `(1, 1)`, are trivial fibrations.

## References

* J. Lurie, *Higher Algebra*, Sections 1.1.1 and 1.1.2.
-/

public section

universe u

open CategoryTheory Limits Simplicial MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open Opposite MorphismProperty

namespace SSet

variable {A Z C : SSet.{u}} (i : A ⟶ Z) [Mono i]

/-- Families of zero vertices extend along monomorphisms. -/
lemma exists_extension_of_isZeroVertex (h₀ : C.HasZeroVertex) (t : A ⟶ C)
    (ht : ∀ a : A _⦋0⦌, C.IsZeroVertex (t.app _ a)) :
    ∃ l : Z ⟶ C, i ≫ l = t ∧ ∀ z : Z _⦋0⦌, C.IsZeroVertex (l.app _ z) := by
  obtain ⟨o, ho⟩ := hasZeroVertex_iff.1 h₀
  obtain ⟨l, h₁, -, h₂⟩ := exists_lift_of_forall_boundary_succ (stdSimplex.isTerminalObj₀.from C)
    C.IsZeroVertex (fun n t b _ ht ↦ by
      obtain ⟨σ, hσ⟩ := (isInitialVertex_iff _).1 (ht (boundary.vertex n 0)).isInitialVertex t rfl
      exact ⟨σ, hσ.symm, stdSimplex.isTerminalObj₀.hom_ext _ _⟩)
    i t (stdSimplex.isTerminalObj₀.from Z) (stdSimplex.isTerminalObj₀.hom_ext _ _) ht
    fun z ↦ ⟨o, ho, yonedaEquiv.symm.injective (stdSimplex.isTerminalObj₀.hom_ext _ _)⟩
  exact ⟨l, h₁, h₂⟩

/-- The face of `∂Δ[1]` opposite to the vertex `1` is the vertex `0`. -/
lemma yonedaEquiv_boundary_ι_one :
    yonedaEquiv (boundary.ι (n := 0) 1) = boundary.vertex.{u} 0 0 := by
  refine Subtype.ext ?_
  change yonedaEquiv (boundary.ι (n := 0) 1 ≫ ∂Δ[1].ι) = _
  rw [boundary.ι_ι, boundary.vertex_val]
  refine stdSimplex.ext _ _ fun t ↦ ?_
  fin_cases t
  rfl

/-- The face of `∂Δ[1]` opposite to the vertex `0` is the vertex `1`. -/
lemma yonedaEquiv_boundary_ι_zero :
    yonedaEquiv (boundary.ι (n := 0) 0) = boundary.vertex.{u} 0 1 := by
  refine Subtype.ext ?_
  change yonedaEquiv (boundary.ι (n := 0) 0 ≫ ∂Δ[1].ι) = _
  rw [boundary.ι_ι, boundary.vertex_val]
  refine stdSimplex.ext _ _ fun t ↦ ?_
  fin_cases t
  rfl

/-- Two families of maps out of `∂Δ[1]` agree when their two ends agree. -/
lemma hom_ext_ihom_boundary_one {Y X : SSet.{u}} {f g : Y ⟶ (ihom (∂Δ[1] : SSet.{u})).obj X}
    (h : ∀ j, f ≫ evalAt (boundary.vertex 0 j) X = g ≫ evalAt (boundary.vertex 0 j) X) :
    f = g := by
  apply (ihomSwapEquiv _ _ _).injective
  refine boundary.isPushout_ι_one_ι_zero.hom_ext ?_ ?_ <;>
    apply yonedaEquiv.injective <;> apply (ihomObj₀Equiv _ _).injective <;>
    rw [yonedaEquiv_comp, yonedaEquiv_comp, ihomObj₀Equiv_ihomSwapEquiv_app,
      ihomObj₀Equiv_ihomSwapEquiv_app]
  · rw [yonedaEquiv_boundary_ι_one]
    exact h 0
  · rw [yonedaEquiv_boundary_ι_zero]
    exact h 1

/-- Two families of vertices, as a family of maps out of `∂Δ[1]`. -/
noncomputable def ihomBoundaryOne {Y X : SSet.{u}} (f g : Y ⟶ X) :
    Y ⟶ (ihom (∂Δ[1] : SSet.{u})).obj X :=
  ihomSwapEquiv _ _ _ (boundary.descOne ((ihomObj₀Equiv Y X).symm f) ((ihomObj₀Equiv Y X).symm g))

@[reassoc (attr := simp)]
lemma ihomBoundaryOne_evalAt_zero {Y X : SSet.{u}} (f g : Y ⟶ X) :
    ihomBoundaryOne f g ≫ evalAt (boundary.vertex 0 0) X = f := by
  rw [ihomBoundaryOne, ← ihomObj₀Equiv_ihomSwapEquiv_app, ← ihomSwapEquiv_symm,
    Equiv.symm_apply_apply, ← yonedaEquiv_boundary_ι_one, ← yonedaEquiv_comp,
    boundary.ι_one_comp_descOne, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

@[reassoc (attr := simp)]
lemma ihomBoundaryOne_evalAt_one {Y X : SSet.{u}} (f g : Y ⟶ X) :
    ihomBoundaryOne f g ≫ evalAt (boundary.vertex 0 1) X = g := by
  rw [ihomBoundaryOne, ← ihomObj₀Equiv_ihomSwapEquiv_app, ← ihomSwapEquiv_symm,
    Equiv.symm_apply_apply, ← yonedaEquiv_boundary_ι_zero, ← yonedaEquiv_comp,
    boundary.ι_zero_comp_descOne, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- Families of edges whose source is a zero vertex extend along monomorphisms, with a prescribed
extension of the family of targets. -/
lemma exists_edge_extension_of_isZeroVertex (h₀ : C.HasZeroVertex)
    (t : A ⟶ (ihom Δ[1]).obj C) (y : Z ⟶ C)
    (w : t ≫ evalAt (stdSimplex.const 1 1 _) C = i ≫ y)
    (ht : ∀ a : A _⦋0⦌, C.IsZeroVertex ((t ≫ evalAt (stdSimplex.const 1 0 _) C).app _ a)) :
    ∃ l : Z ⟶ (ihom Δ[1]).obj C, i ≫ l = t ∧ l ≫ evalAt (stdSimplex.const 1 1 _) C = y ∧
      ∀ z : Z _⦋0⦌, C.IsZeroVertex ((l ≫ evalAt (stdSimplex.const 1 0 _) C).app _ z) := by
  -- Extend the family of sources, and then the family of edges, whose sources are initial.
  obtain ⟨x, hx, hx₀⟩ := exists_extension_of_isZeroVertex i h₀ _ ht
  let b := ihomBoundaryOne x y
  have hb₀ : b ≫ evalAt (boundary.vertex 0 0) C = x := ihomBoundaryOne_evalAt_zero _ _
  have hb₁ : b ≫ evalAt (boundary.vertex 0 1) C = y := ihomBoundaryOne_evalAt_one _ _
  have hv (j : Fin 2) : ∂Δ[1].ι.app _ (boundary.vertex.{u} 0 j) = stdSimplex.const 1 j _ :=
    boundary.vertex_val _ _
  obtain ⟨l, hl₁, hl₂⟩ := exists_lift_pre_boundary_of_isInitialVertex i t b (by
      refine hom_ext_ihom_boundary_one fun j ↦ ?_
      simp only [Category.assoc, pre_app_comp_evalAt, hv]
      fin_cases j
      · exact hx.symm.trans (congrArg (i ≫ ·) hb₀.symm)
      · exact w.trans (congrArg (i ≫ ·) hb₁.symm)) fun z ↦ by
    have h := congrArg (fun f ↦ f.app _ z) hb₀
    rw [← evalAt_app_ihomObj₀Equiv_symm, Equiv.symm_apply_apply]
    exact h ▸ (hx₀ z).isInitialVertex
  have hl (j : Fin 2) : l ≫ evalAt (stdSimplex.const 1 j _) C =
      b ≫ evalAt (boundary.vertex 0 j) C := by
    rw [← hl₂, Category.assoc, pre_app_comp_evalAt, hv]
  refine ⟨l, hl₁, (hl 1).trans hb₁, fun z ↦ ?_⟩
  rw [hl 0, hb₀]
  exact hx₀ z

namespace square

/-- The inclusion `a ↦ (a, b)` of the edge `Δ[1] ⊗ {b}` into the square. -/
noncomputable abbrev inclFst (b : Fin 2) : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1] :=
  lift (𝟙 Δ[1]) (const (stdSimplex.const 1 b _))

/-- The inclusion `b ↦ (a, b)` of the edge `{a} ⊗ Δ[1]` into the square. -/
noncomputable abbrev inclSnd (a : Fin 2) : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1] :=
  lift (const (stdSimplex.const 1 a _)) (𝟙 Δ[1])

/-- The edges of the square meet at its vertices. -/
lemma inclFst_app_const (a b : Fin 2) : (inclFst.{u} b).app _ (stdSimplex.const 1 a _) =
    (inclSnd a).app (op ⦋0⦌) (stdSimplex.const 1 b _) := by
  refine Prod.ext ?_ ?_ <;> refine stdSimplex.ext _ _ fun t ↦ ?_ <;> fin_cases t <;> rfl

/-- The vertex `(a, b)` of the square. -/
noncomputable abbrev pt (a b : Fin 2) : (Δ[1] ⊗ Δ[1] : SSet.{u}) _⦋0⦌ :=
  (inclFst b).app _ (stdSimplex.const 1 a _)

/-- Every vertex of the square is one of the four vertices `(a, b)`. -/
lemma exists_eq_pt (x : (Δ[1] ⊗ Δ[1] : SSet.{u}) _⦋0⦌) : ∃ a b, x = pt a b := by
  refine ⟨x.1 0, x.2 0, Prod.ext (stdSimplex.ext _ _ fun t ↦ ?_) (stdSimplex.ext _ _ fun t ↦ ?_)⟩ <;>
    fin_cases t <;> rfl

/-- The vertex `(a, b)` of the square, as a pair of face maps. -/
lemma yonedaEquiv_lift_δ_δ (a b : Fin 2) :
    yonedaEquiv (lift (stdSimplex.δ a.rev) (stdSimplex.δ b.rev)) =
      (inclFst.{u} b).app _ (stdSimplex.const 1 a _) := by
  refine Prod.ext ?_ ?_ <;> refine stdSimplex.ext _ _ fun t ↦ ?_ <;> fin_cases t <;>
    fin_cases a <;> fin_cases b <;> rfl

/-- The vertices of a square are its values at the vertices `(a, b)`. -/
lemma vertex_eq_app (τ : Δ[1] ⊗ Δ[1] ⟶ C) (a b : Fin 2) : vertex τ a b = τ.app _ (pt a b) := by
  rw [vertex_def, yonedaEquiv_comp, yonedaEquiv_lift_δ_δ]

end square

/-- A square is a *fibre square* if it is a pullback square and its vertex `(0, 1)` is a zero
vertex: it exhibits its vertex `(0, 0)` as a fibre of its edge from `(1, 0)` to `(1, 1)`. -/
structure IsFiberSq (τ : Δ[1] ⊗ Δ[1] ⟶ C) : Prop where
  isZeroVertex : C.IsZeroVertex (square.vertex τ 0 1)
  isPullbackSquare : IsPullbackSquare τ

/-- A square is a *loop square* if it is a fibre square whose vertex `(1, 0)` is a zero vertex
as well: it exhibits its vertex `(0, 0)` as a loop object of its vertex `(1, 1)`. -/
structure IsLoopSq (τ : Δ[1] ⊗ Δ[1] ⟶ C) : Prop extends IsFiberSq τ where
  isZeroVertex' : C.IsZeroVertex (square.vertex τ 1 0)

/-- The vertices of a square, as the values of evaluation. -/
lemma square.evalAt_inclFst_app (x : ((ihom (Δ[1] ⊗ Δ[1])).obj C) _⦋0⦌) (a b : Fin 2) :
    (evalAt ((square.inclFst b).app _ (stdSimplex.const 1 a _)) C).app _ x =
      square.vertex (ihomObj₀Equiv _ C x) a b := by
  obtain ⟨g, rfl⟩ := (ihomObj₀Equiv _ C).symm.surjective x
  rw [evalAt_app_ihomObj₀Equiv_symm, Equiv.apply_symm_apply, square.vertex_def, yonedaEquiv_comp]
  rw [square.yonedaEquiv_lift_δ_δ]

section

variable [Quasicategory C]

/-- **Families of pullback squares extend**, with prescribed families of cospans. -/
lemma exists_extension_of_isPullbackSquare
    (hC : ∀ q : (Λ[2, 2] : SSet.{u}) ⟶ C, ∃ c, slice.IsLimit q c)
    (t : A ⟶ (ihom (Δ[1] ⊗ Δ[1])).obj C) (e f : Z ⟶ (ihom Δ[1]).obj C)
    (hef : e ≫ evalAt (stdSimplex.const 1 1 _) C = f ≫ evalAt (stdSimplex.const 1 1 _) C)
    (he : t ≫ (pre (square.inclSnd 1)).app C = i ≫ e)
    (hf : t ≫ (pre (square.inclFst 1)).app C = i ≫ f)
    (ht : ∀ a : A _⦋0⦌, IsPullbackSquare (ihomObj₀Equiv _ C (t.app _ a))) :
    ∃ l : Z ⟶ (ihom (Δ[1] ⊗ Δ[1])).obj C, i ≫ l = t ∧
      l ≫ (pre (square.inclSnd 1)).app C = e ∧ l ≫ (pre (square.inclFst 1)).app C = f ∧
      ∀ z : Z _⦋0⦌, IsPullbackSquare (ihomObj₀Equiv _ C (l.app _ z)) := by
  let k : (Λ[2, 2] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1] := join.inr _ _ ≫ square.coneIso.hom
  have hk₀ : horn₂₂.ι₁₂ ≫ k = square.inclFst 1 := square.ι_zero_comp_inr_comp_coneIso_hom
  have hk₁ : horn₂₂.ι₀₂ ≫ k = square.inclSnd 1 := square.ι_one_comp_inr_comp_coneIso_hom
  have hP := horn₂₂.isPushout.isPullback_pre_app C
  have hp {K L M : SSet.{u}} (x : K ⟶ L) (y : L ⟶ M) :
      (pre y).app C ≫ (pre x).app C = (pre (x ≫ y)).app C := by
    rw [← NatTrans.comp_app, ← pre_map]
  -- The two families of edges form a family of cospans.
  let b : Z ⟶ (ihom (Λ[2, 2] : SSet.{u})).obj C := hP.lift e f (by
    rw [← cancel_mono (evalAt (stdSimplex.const 0 0 _) C)]
    have h : (stdSimplex.δ.{u} (0 : Fin 2)).app (op ⦋0⦌) (stdSimplex.const 0 0 _) =
        stdSimplex.const 1 1 (op ⦋0⦌) := by
      refine stdSimplex.ext _ _ fun t ↦ ?_
      fin_cases t
      rfl
    simpa only [Category.assoc, pre_app_comp_evalAt, h] using hef)
  have hb₀ : b ≫ (pre horn₂₂.ι₁₂).app C = f := hP.lift_snd _ _ _
  have hb₁ : b ≫ (pre horn₂₂.ι₀₂).app C = e := hP.lift_fst _ _ _
  have w : t ≫ (pre k).app C = i ≫ b := hP.hom_ext
    (by rw [Category.assoc, Category.assoc, hb₁, ← he, hp, hk₁])
    (by rw [Category.assoc, Category.assoc, hb₀, ← hf, hp, hk₀])
  -- Read squares as cones on `Λ[2, 2]`.
  obtain ⟨l, hl₁, hl₂, hl₃⟩ := slice.exists_lift_of_forall_exists_isLimit i
    (t ≫ (pre square.coneIso.hom).app C) b (by rw [Category.assoc, hp, w])
    (fun a ↦ ⟨_, _, (isPullbackSquare_iff _).1 (ht a), by
      rw [square.objEquiv_cone]
      obtain ⟨g, hg⟩ := (ihomObj₀Equiv _ C).symm.surjective (t.app _ a)
      rw [NatTrans.comp_app_apply, ← hg, pre_app_app_ihomObj₀Equiv_symm, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply]⟩) fun z ↦ hC _
  refine ⟨l ≫ (pre square.coneIso.inv).app C, ?_, ?_, ?_, fun z ↦ ?_⟩
  · rw [reassoc_of% hl₁, hp, Iso.inv_hom_id, pre_id, NatTrans.id_app, Category.comp_id]
  · rw [Category.assoc, hp, ← hk₁, Category.assoc, Category.assoc, Iso.hom_inv_id,
      Category.comp_id, ← hp, reassoc_of% hl₂, hb₁]
  · rw [Category.assoc, hp, ← hk₀, Category.assoc, Category.assoc, Iso.hom_inv_id,
      Category.comp_id, ← hp, reassoc_of% hl₂, hb₀]
  · obtain ⟨q, d, hd, hdv⟩ := hl₃ z
    obtain ⟨g, hg⟩ := (ihomObj₀Equiv _ C).symm.surjective (l.app _ z)
    rw [NatTrans.comp_app_apply, ← hg, pre_app_app_ihomObj₀Equiv_symm, Equiv.apply_symm_apply]
    refine (isPullbackSquare_iff _).2 ((slice.isLimit_iff_of_val_eq ?_).2 hd)
    rw [square.objEquiv_cone, hdv, ← hg, Equiv.apply_symm_apply, Iso.hom_inv_id_assoc]

/-- **Families of fibre squares extend**: if `C` has a zero vertex and pullbacks, the restriction
of fibre squares to their edges from `(1, 0)` to `(1, 1)` is a trivial fibration. -/
theorem exists_extension_of_isFiberSq (h₀ : C.HasZeroVertex)
    (hC : ∀ q : (Λ[2, 2] : SSet.{u}) ⟶ C, ∃ c, slice.IsLimit q c)
    (t : A ⟶ (ihom (Δ[1] ⊗ Δ[1])).obj C) (e : Z ⟶ (ihom Δ[1]).obj C)
    (he : t ≫ (pre (square.inclSnd 1)).app C = i ≫ e)
    (ht : ∀ a : A _⦋0⦌, IsFiberSq (ihomObj₀Equiv _ C (t.app _ a))) :
    ∃ l : Z ⟶ (ihom (Δ[1] ⊗ Δ[1])).obj C, i ≫ l = t ∧
      l ≫ (pre (square.inclSnd 1)).app C = e ∧
      ∀ z : Z _⦋0⦌, IsFiberSq (ihomObj₀Equiv _ C (l.app _ z)) := by
  obtain ⟨f, hf₁, hf₂, hf₃⟩ := exists_edge_extension_of_isZeroVertex i h₀
    (t ≫ (pre (square.inclFst 1)).app C) (e ≫ evalAt (stdSimplex.const 1 1 _) C)
    (by rw [← reassoc_of% he, Category.assoc, pre_app_comp_evalAt, pre_app_comp_evalAt,
      square.inclFst_app_const])
    fun a ↦ by
      rw [Category.assoc, pre_app_comp_evalAt, NatTrans.comp_app_apply, square.evalAt_inclFst_app]
      exact (ht a).isZeroVertex
  obtain ⟨l, hl₁, hl₂, hl₃, hl₄⟩ := exists_extension_of_isPullbackSquare i hC t e f hf₂.symm he
    hf₁.symm fun a ↦ (ht a).isPullbackSquare
  refine ⟨l, hl₁, hl₂, fun z ↦ ⟨?_, hl₄ z⟩⟩
  have := hf₃ z
  rwa [← hl₃, Category.assoc, pre_app_comp_evalAt, NatTrans.comp_app_apply,
    square.evalAt_inclFst_app] at this

/-- **Families of loop squares extend**: if `C` has a zero vertex and pullbacks, a family of
fibre squares whose vertices `(1, 0)` are zero vertices extends, with a prescribed extension of
the family of vertices `(1, 1)`. -/
theorem exists_extension_of_isLoopSq (h₀ : C.HasZeroVertex)
    (hC : ∀ q : (Λ[2, 2] : SSet.{u}) ⟶ C, ∃ c, slice.IsLimit q c)
    (t : A ⟶ (ihom (Δ[1] ⊗ Δ[1])).obj C) (y : Z ⟶ C)
    (hy : t ≫ evalAt ((square.inclFst 1).app _ (stdSimplex.const 1 1 _)) C = i ≫ y)
    (ht : ∀ a : A _⦋0⦌, IsLoopSq (ihomObj₀Equiv _ C (t.app _ a))) :
    ∃ l : Z ⟶ (ihom (Δ[1] ⊗ Δ[1])).obj C, i ≫ l = t ∧
      l ≫ evalAt ((square.inclFst 1).app _ (stdSimplex.const 1 1 _)) C = y ∧
      ∀ z : Z _⦋0⦌, IsLoopSq (ihomObj₀Equiv _ C (l.app _ z)) := by
  obtain ⟨e, he₁, he₂, he₃⟩ := exists_edge_extension_of_isZeroVertex i h₀
    (t ≫ (pre (square.inclSnd 1)).app C) y
    (by rw [Category.assoc, pre_app_comp_evalAt, ← square.inclFst_app_const, hy])
    fun a ↦ by
      rw [Category.assoc, pre_app_comp_evalAt, NatTrans.comp_app_apply,
        ← square.inclFst_app_const, square.evalAt_inclFst_app]
      exact (ht a).isZeroVertex'
  obtain ⟨l, hl₁, hl₂, hl₃⟩ := exists_extension_of_isFiberSq i h₀ hC t e he₁.symm
    fun a ↦ (ht a).toIsFiberSq
  refine ⟨l, hl₁, ?_, fun z ↦ ⟨hl₃ z, ?_⟩⟩
  · rw [← he₂, ← hl₂, Category.assoc, pre_app_comp_evalAt, square.inclFst_app_const]
  · have := he₃ z
    rwa [← hl₂, Category.assoc, pre_app_comp_evalAt, NatTrans.comp_app_apply,
      ← square.inclFst_app_const, square.evalAt_inclFst_app] at this

end

variable (C) in
/-- The quasicategory of fibre squares in `C`. -/
noncomputable def fiberSquares : ((ihom (Δ[1] ⊗ Δ[1])).obj C).Subcomplex :=
  fullEnhancedSubcategory _ fun σ ↦ IsFiberSq (ihomObj₀Equiv _ C σ)

variable (C) in
/-- The quasicategory of loop squares in `C`. -/
noncomputable def loopSquares : ((ihom (Δ[1] ⊗ Δ[1])).obj C).Subcomplex :=
  fullEnhancedSubcategory _ fun σ ↦ IsLoopSq (ihomObj₀Equiv _ C σ)

/-- The definition of `SSet.fiberSquares` as a full subcategory. -/
lemma fiberSquares_def : fiberSquares C =
    fullEnhancedSubcategory _ fun σ ↦ IsFiberSq (ihomObj₀Equiv _ C σ) := (rfl)

namespace fiberSquares

/-- The vertices of `SSet.fiberSquares` are the fibre squares. -/
lemma mem_iff (σ : ((ihom (Δ[1] ⊗ Δ[1])).obj C) _⦋0⦌) :
    σ ∈ (fiberSquares C).obj _ ↔ IsFiberSq (ihomObj₀Equiv _ C σ) :=
  mem_fullEnhancedSubcategory_obj_zero_iff _ _

/-- A family of fibre squares, as a map to `SSet.fiberSquares`. -/
noncomputable def lift (f : Z ⟶ (ihom (Δ[1] ⊗ Δ[1])).obj C)
    (hf : ∀ z : Z _⦋0⦌, IsFiberSq (ihomObj₀Equiv _ C (f.app _ z))) : Z ⟶ (fiberSquares C : SSet) :=
  Subcomplex.lift f ((range_le_fullEnhancedSubcategory_iff _ _).2 hf)

/-- The family of squares underlying `SSet.fiberSquares.lift`. -/
@[reassoc (attr := simp)]
lemma lift_ι (f : Z ⟶ (ihom (Δ[1] ⊗ Δ[1])).obj C)
    (hf : ∀ z : Z _⦋0⦌, IsFiberSq (ihomObj₀Equiv _ C (f.app _ z))) :
    lift f hf ≫ (fiberSquares C).ι = f :=
  Subcomplex.lift_ι _ _

instance [Quasicategory C] : Quasicategory (fiberSquares C : SSet) := by
  unfold fiberSquares
  infer_instance

variable (C) in
/-- The functor taking a fibre square to its edge from `(1, 0)` to `(1, 1)`. -/
noncomputable def base : (fiberSquares C : SSet) ⟶ (ihom Δ[1]).obj C :=
  (fiberSquares C).ι ≫ (pre (square.inclSnd 1)).app C

/-- The definition of `SSet.fiberSquares.base`. -/
lemma base_def : base C = (fiberSquares C).ι ≫ (pre (square.inclSnd 1)).app C := (rfl)

variable (C) in
/-- The functor taking a fibre square to its edge from `(0, 0)` to `(1, 0)`. -/
noncomputable def fiber : (fiberSquares C : SSet) ⟶ (ihom Δ[1]).obj C :=
  (fiberSquares C).ι ≫ (pre (square.inclFst 0)).app C

/-- The definition of `SSet.fiberSquares.fiber`. -/
lemma fiber_def : fiber C = (fiberSquares C).ι ≫ (pre (square.inclFst 0)).app C := (rfl)

/-- **Fibres are functorial**: if `C` has a zero vertex and pullbacks, then sending a fibre square
to the edge whose fibre it exhibits is a trivial fibration. -/
theorem rlp_base [Quasicategory C] (h₀ : C.HasZeroVertex)
    (hC : ∀ q : (Λ[2, 2] : SSet.{u}) ⟶ C, ∃ c, slice.IsLimit q c) :
    (monomorphisms SSet.{u}).rlp (base C) := by
  intro A Z i (_ : Mono i)
  refine ⟨fun {t e} sq ↦ ?_⟩
  obtain ⟨l, hl₁, hl₂, hl₃⟩ := exists_extension_of_isFiberSq i h₀ hC (t ≫ (fiberSquares C).ι) e
    ((Category.assoc _ _ _).trans sq.w)
    fun a ↦ (mem_iff _).1 (t.app _ a).property
  exact ⟨⟨{ l := lift l hl₃
            fac_left := by rw [← cancel_mono (fiberSquares C).ι, Category.assoc,
              lift_ι, hl₁]
            fac_right := by rw [base, lift_ι_assoc, hl₂] }⟩⟩

end fiberSquares

namespace loopSquares

/-- The vertices of `SSet.loopSquares` are the loop squares. -/
lemma mem_iff (σ : ((ihom (Δ[1] ⊗ Δ[1])).obj C) _⦋0⦌) :
    σ ∈ (loopSquares C).obj _ ↔ IsLoopSq (ihomObj₀Equiv _ C σ) :=
  mem_fullEnhancedSubcategory_obj_zero_iff _ _

/-- A family of loop squares, as a map to `SSet.loopSquares`. -/
noncomputable def lift (f : Z ⟶ (ihom (Δ[1] ⊗ Δ[1])).obj C)
    (hf : ∀ z : Z _⦋0⦌, IsLoopSq (ihomObj₀Equiv _ C (f.app _ z))) : Z ⟶ (loopSquares C : SSet) :=
  Subcomplex.lift f ((range_le_fullEnhancedSubcategory_iff _ _).2 hf)

/-- The family of squares underlying `SSet.loopSquares.lift`. -/
@[reassoc (attr := simp)]
lemma lift_ι (f : Z ⟶ (ihom (Δ[1] ⊗ Δ[1])).obj C)
    (hf : ∀ z : Z _⦋0⦌, IsLoopSq (ihomObj₀Equiv _ C (f.app _ z))) :
    lift f hf ≫ (loopSquares C).ι = f :=
  Subcomplex.lift_ι _ _

instance [Quasicategory C] : Quasicategory (loopSquares C : SSet) := by
  unfold loopSquares
  infer_instance

variable (C) in
/-- The functor taking a loop square to its vertex `(1, 1)`. -/
noncomputable def base : (loopSquares C : SSet) ⟶ C :=
  (loopSquares C).ι ≫ evalAt ((square.inclFst 1).app _ (stdSimplex.const 1 1 _)) C

/-- The definition of `SSet.loopSquares.base`. -/
lemma base_def : base C =
    (loopSquares C).ι ≫ evalAt ((square.inclFst 1).app _ (stdSimplex.const 1 1 _)) C := (rfl)

variable (C) in
/-- The functor taking a loop square to its vertex `(0, 0)`. -/
noncomputable def loop : (loopSquares C : SSet) ⟶ C :=
  (loopSquares C).ι ≫ evalAt ((square.inclFst 0).app _ (stdSimplex.const 1 0 _)) C

/-- The definition of `SSet.loopSquares.loop`. -/
lemma loop_def : loop C =
    (loopSquares C).ι ≫ evalAt ((square.inclFst 0).app _ (stdSimplex.const 1 0 _)) C := (rfl)

/-- **Loop objects are functorial**: if `C` has a zero vertex and pullbacks, then sending a loop
square to its vertex `(1, 1)` is a trivial fibration. -/
theorem rlp_base [Quasicategory C] (h₀ : C.HasZeroVertex)
    (hC : ∀ q : (Λ[2, 2] : SSet.{u}) ⟶ C, ∃ c, slice.IsLimit q c) :
    (monomorphisms SSet.{u}).rlp (base C) := by
  intro A Z i (_ : Mono i)
  refine ⟨fun {t e} sq ↦ ?_⟩
  obtain ⟨l, hl₁, hl₂, hl₃⟩ := exists_extension_of_isLoopSq i h₀ hC (t ≫ (loopSquares C).ι) e
    ((Category.assoc _ _ _).trans sq.w)
    fun a ↦ (mem_iff _).1 (t.app _ a).property
  exact ⟨⟨{ l := lift l hl₃
            fac_left := by rw [← cancel_mono (loopSquares C).ι, Category.assoc,
              lift_ι, hl₁]
            fac_right := by rw [base, lift_ι_assoc, hl₂] }⟩⟩

end loopSquares

end SSet
