/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.GeometricSetup
public import TauCeti.AlgebraicTopology.Quasicategory.Limit.Objectwise
public import TauCeti.AlgebraicTopology.Quasicategory.Limit.Cube
import TauCeti.AlgebraicTopology.Quasicategory.Limit.EquivalenceSquare
import TauCeti.AlgebraicTopology.Quasicategory.Limit.Pasting
import TauCeti.AlgebraicTopology.Quasicategory.PointwiseEquivalence

/-!
# Cartesian transformations

Let `C` be a quasicategory and `K` a simplicial set. An edge of `Fun(K, C)`, a natural
transformation between maps `K ⟶ C`, is *cartesian* if its naturality squares at all edges of `K`
are pullback squares. For a class `E` of edges of `C` we consider the class of the cartesian
transformations all of whose components lie in `E`.

If `C` has pullbacks and `(C, E)` is a geometric setup, then so is `Fun(K, C)` with this class
(`SSet.isGeometricSetup_cartesianEdges`).

## Main declarations

* `SSet.naturalitySquare k α`: the naturality square of `α` at an edge `k` of `K`.
* `SSet.cartesianEdges K E`: the cartesian transformations with components in `E`.
-/

@[expose] public section

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite MonoidalClosed

namespace SSet

variable {C K : SSet.{u}}

/-- The naturality square of an edge `α` of `Fun(K, C)` at an edge `k` of `K`. Its first direction
is that of `k` and its second direction that of `α`. -/
noncomputable def naturalitySquare (k : K _⦋1⦌) (α : ((ihom K).obj C) _⦋1⦌) :
    (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ C :=
  (yonedaEquiv.symm k ⊗ₘ yonedaEquiv.symm α) ≫ (ihom.ev K).app C

/-- The ends of an edge, as constant maps. -/
private lemma const_comp_yonedaEquiv_symm {Y : SSet.{u}} (k : K _⦋1⦌) (a : Fin 2) :
    const (stdSimplex.const 1 a (op ⦋0⦌)) ≫ yonedaEquiv.symm k = const (X := Y) (K.δ a.rev k) := by
  rw [const_comp]
  refine congrArg const ?_
  fin_cases a
  · exact (Edge.mk' k).yonedaEquiv_symm_edge_app_zero
  · exact (Edge.mk' k).yonedaEquiv_symm_edge_app_one

lemma edgeSnd_naturalitySquare (k : K _⦋1⦌) (α : ((ihom K).obj C) _⦋1⦌) (a : Fin 2) :
    (square.edgeSnd (naturalitySquare k α) a).edge = (evalAt (K.δ a.rev k) C).app _ α := by
  rw [square.edgeSnd_edge, naturalitySquare, lift_map_assoc, const_comp_yonedaEquiv_symm,
    Category.id_comp, evalAt_eq,
    ← yonedaEquiv.apply_symm_apply α, ← yonedaEquiv_comp,
    comp_lift_assoc, comp_const, Category.comp_id, Equiv.apply_symm_apply]

lemma edgeFst_naturalitySquare (k : K _⦋1⦌) (α : ((ihom K).obj C) _⦋1⦌) (b : Fin 2) :
    (square.edgeFst (naturalitySquare k α) b).edge =
      (ihomObj₀Equiv K C (((ihom K).obj C).δ b.rev α)).app _ k := by
  rw [square.edgeFst_edge, naturalitySquare, lift_map_assoc, const_comp_yonedaEquiv_symm,
    Category.id_comp, ihomObj₀Equiv_apply, ← yonedaEquiv.apply_symm_apply k, ← yonedaEquiv_comp,
    comp_lift_assoc, comp_const, Category.comp_id, Equiv.apply_symm_apply]

/-- The faces of the cube given by an edge `k` of `K` and a square of maps `K ⟶ C` on which the
first coordinate is constant are the values of the square at the ends of `k`. -/
lemma faceFirst_cube (k : K _⦋1⦌) (σ : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ (ihom K).obj C) (a : Fin 2) :
    cube.faceFirst ((yonedaEquiv.symm k ⊗ₘ σ) ≫ (ihom.ev K).app C) a =
      σ ≫ evalAt (K.δ a.rev k) C := by
  rw [cube.faceFirst, lift_map_assoc, const_comp_yonedaEquiv_symm, Category.id_comp, evalAt_eq,
    comp_lift_assoc, comp_const, Category.comp_id]

/-- The faces of the cube given by an edge `k` of `K` and a square `σ` of maps `K ⟶ C` on which the
last coordinate is constant are the naturality squares of the edges of `σ`. -/
lemma faceLast_cube (k : K _⦋1⦌) (σ : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ (ihom K).obj C) (b : Fin 2) :
    cube.faceLast ((yonedaEquiv.symm k ⊗ₘ σ) ≫ (ihom.ev K).app C) b =
      naturalitySquare k (square.edgeFst σ b).edge := by
  rw [cube.faceLast, naturalitySquare, square.edgeFst_edge, Equiv.symm_apply_apply,
    ← Category.assoc]
  refine congrArg (· ≫ _) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
  · simp
  · rw [Category.assoc, tensorHom_snd, lift_snd_assoc, tensorHom_snd, ← Category.assoc,
      comp_lift, Category.comp_id, comp_const]

variable (K) in
/-- The *cartesian transformations* with components in `E`: the edges of `Fun(K, C)` whose
components lie in `E` and whose naturality squares are pullback squares. -/
def cartesianEdges (E : Set (C _⦋1⦌)) : Set (((ihom K).obj C) _⦋1⦌) :=
  {α | (∀ x, (evalAt x C).app _ α ∈ E) ∧ ∀ k, IsPullbackSquare (naturalitySquare k α)}

variable {E E' : Set (C _⦋1⦌)}

lemma cartesianEdges_mono (h : E ⊆ E') : cartesianEdges K E ⊆ cartesianEdges K E' :=
  fun _ hα ↦ ⟨fun x ↦ h (hα.1 x), hα.2⟩

/-- The rectangle of naturality squares of a composite. -/
private lemma face_comp_naturality (k : K _⦋1⦌) (s : ((ihom K).obj C) _⦋2⦌) (i : Fin 3) :
    rectangle.face i ≫ (yonedaEquiv.symm s ⊗ₘ yonedaEquiv.symm k) ≫ (β_ _ _).hom ≫
      (ihom.ev K).app C = (β_ _ _).hom ≫ naturalitySquare k (((ihom K).obj C).δ i s) := by
  rw [rectangle.face_def, tensorHom_comp_tensorHom_assoc, Category.id_comp,
    BraidedCategory.braiding_naturality_assoc, naturalitySquare, stdSimplex.δ_comp_yonedaEquiv_symm]

section

variable [Quasicategory C]

/-- If the second of two composable transformations is cartesian, then the first one is cartesian if
and only if the composite is. -/
lemma isPullbackSquare_naturalitySquare_iff {F G H : ((ihom K).obj C) _⦋0⦌}
    {α : ((ihom K).obj C).Edge F G} {β : ((ihom K).obj C).Edge G H} {γ : ((ihom K).obj C).Edge F H}
    (s : Edge.CompStruct α β γ) (k : K _⦋1⦌) (h : IsPullbackSquare (naturalitySquare k β.edge)) :
    IsPullbackSquare (naturalitySquare k α.edge) ↔
      IsPullbackSquare (naturalitySquare k γ.edge) := by
  have key := rectangle.isPullbackSquare_paste_horiz_iff
    (C := C) ((yonedaEquiv.symm s.simplex ⊗ₘ yonedaEquiv.symm k) ≫ (β_ _ _).hom ≫
      (ihom.ev K).app C) (by
      rw [face_comp_naturality, square.isPullbackSquare_flip_iff, s.d₀]
      exact h)
  rwa [face_comp_naturality, face_comp_naturality, square.isPullbackSquare_flip_iff,
    square.isPullbackSquare_flip_iff, s.d₂, s.d₁] at key

/-- Pullback squares in `Fun(K, C)` are computed pointwise if `C` has pullbacks. -/
lemma isPullbackSquare_iff_forall_evalAt (hC : IsGeometricSetup C Set.univ)
    {σ : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ (ihom K).obj C} :
    IsPullbackSquare σ ↔ ∀ x, IsPullbackSquare (σ ≫ evalAt x C) := by
  rw [isPullbackSquare_iff, slice.isLimit_iff_forall_evalAt fun x ↦ ?_]
  · exact forall_congr' fun x ↦ (isPullbackSquare_comp_iff_isLimit _ _).symm
  · obtain ⟨τ, hτ, h⟩ := hC.exists_isPullbackSquare (square.cospan σ ≫ evalAt x C) (Set.mem_univ _)
    exact ⟨_, (isPullbackSquare_iff_isLimit hτ).1 h⟩

variable (K) in
/-- If `C` has pullbacks, so does `Fun(K, C)`. -/
lemma isGeometricSetup_univ_ihom (hC : IsGeometricSetup C Set.univ) :
    IsGeometricSetup ((ihom K).obj C) Set.univ := by
  refine isGeometricSetup_univ_iff.2 fun q ↦ ?_
  obtain ⟨c, hc⟩ := slice.exists_isLimit_of_forall_evalAt (p := q) fun x ↦ by
    obtain ⟨τ, hτ, h⟩ := hC.exists_isPullbackSquare (q ≫ evalAt x C) (Set.mem_univ _)
    exact ⟨_, (isPullbackSquare_iff_isLimit hτ).1 h⟩
  exact exists_isPullbackSquare_of_isLimit hc

variable (K) in
/-- **The cartesian transformations with components in `E` form a geometric setup** if `(C, E)` is
one and `C` has pullbacks. -/
theorem isGeometricSetup_cartesianEdges (hC : IsGeometricSetup C Set.univ)
    (hE : IsGeometricSetup C E) : IsGeometricSetup ((ihom K).obj C) (cartesianEdges K E) := by
  refine IsBaseChangeStable.isGeometricSetup_of_postcomp ⟨fun e he ↦ ⟨fun x ↦ ?_, fun k ↦ ?_⟩,
    fun s hf hg ↦ ⟨fun x ↦ ?_, fun k ↦ ?_⟩, fun {σ} hσ h ↦ ⟨fun x ↦ ?_, fun k ↦ ?_⟩⟩
    (isGeometricSetup_univ_ihom K hC) fun s hf hh ↦ ⟨fun x ↦ ?_, fun k ↦ ?_⟩
  · exact hE.mem_of_isEquivalence _ (he.map (evalAt x C))
  · rw [← square.isPullbackSquare_flip_iff, square.isPullbackSquare_iff_isEquivalence_edgeFst]
    all_goals exact (Edge.isEquivalence_iff_of_edge_eq
      (by rw [square.edgeFst_flip_edge, edgeSnd_naturalitySquare]; rfl)).2 (he.map (evalAt _ C))
  · exact hE.mem_of_compStruct (s.map (evalAt x C)) (hf.1 x) (hg.1 x)
  · exact (isPullbackSquare_naturalitySquare_iff s k (hg.2 k)).1 (hf.2 k)
  · have := hE.mem_of_isPullbackSquare ((isPullbackSquare_iff_forall_evalAt hC).1 hσ x)
    rw [square.edgeFst_edge, square.edgeFst_edge] at this
    have h' := h.1 x
    rw [square.edgeFst_edge] at h' ⊢
    exact this h'
  · rw [← faceLast_cube]
    refine cube.isPullbackSquare_faceLast_zero _ (fun a ↦ ?_) ?_
    · rw [faceFirst_cube]
      exact (isPullbackSquare_iff_forall_evalAt hC).1 hσ _
    · rw [faceLast_cube]
      exact h.2 k
  · exact hE.mem_of_postcomp (s.map (evalAt x C)) (hf.1 x) (hh.1 x)
  · exact (isPullbackSquare_naturalitySquare_iff s k (hf.2 k)).2 (hh.2 k)

end

end SSet
