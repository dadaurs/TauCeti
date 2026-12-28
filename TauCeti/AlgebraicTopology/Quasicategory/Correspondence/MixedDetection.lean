/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.PullbackBaseChange
public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.SegalFamily
public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.Grid
public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.MultinerveAxis
public import TauCeti.AlgebraicTopology.Quasicategory.Limit.IsBaseChange
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.CubeBaseChange
import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.GridCube
import TauCeti.AlgebraicTopology.Quasicategory.Limit.Cube

/-!
# Detection of base change for mixed squares of correspondences

Let `q : U ⟶ corr C I` be a coCartesian fibration and `σ` a pullback square in `C` whose edges `f'`,
`f` in the first direction lie in `I`, and whose edges in the second direction are `g'`, `g`. The
condition that pushforward along the mixed square of `σ` preserves Cartesian edges says that `f_!`
commutes with the right adjoints of `g^*` and `g'^*`. We show that it can be checked for the base
changes of `σ` along a family of edges `y k ⟶ y` for which `q` satisfies the Segal condition
(`SSet.corr.pushforwardPreservesCartesian_mixedSquare`).
-/

public section

universe v u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace SSet.corr

variable {U C : SSet.{u}} [Quasicategory C] {I : Set (C _⦋1⦌)}

lemma contravariantSquare_eq (hI : IsGeometricSetup C I) (σ : Δ[1] ⊗ Δ[1] ⟶ C) :
    contravariantSquare hI σ = opSquare σ ≫ contravariant hI := by
  have : reverseSquare.{u} = (prodStdSimplex.opIso 1 1).inv := by
    refine NatTrans.ext (funext fun d ↦ ?_)
    refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    exact Prod.ext congr(($(prodStdSimplex.opIso_inv_fst.{u} 1 1)).app d x).symm
      congr(($(prodStdSimplex.opIso_inv_snd.{u} 1 1)).app d x).symm
  rw [opSquare_eq, contravariantSquare, this, Category.assoc]

lemma edgeFst_contravariantSquare_edge (hI : IsGeometricSetup C I) (σ : Δ[1] ⊗ Δ[1] ⟶ C)
    (b : Fin 2) : (square.edgeFst (contravariantSquare hI σ) b).edge =
      contravariantEdge hI (square.edgeFst σ b.rev).edge := by
  rw [contravariantSquare_eq, square.edgeFst_edge, ← Category.assoc, yonedaEquiv_comp,
    ← square.edgeFst_edge, edgeFst_opSquare_edge]
  rfl

lemma inclSnd_comp_mixedSquare (hI : IsGeometricSetup C I) {σ : Δ[1] ⊗ Δ[1] ⟶ C}
    (hσ : IsPullbackSquare σ) (h : (square.edgeFst σ 1).edge ∈ I) (a : Fin 2) :
    lift (const (stdSimplex.const 1 a _)) (𝟙 _) ≫ mixedSquare hI hσ h =
      (stdSimplex.opIso ⦋1⦌).inv ≫
        opFunctor.map (lift (const (stdSimplex.const 1 a _)) (𝟙 _) ≫ σ) ≫ contravariant hI := by
  rw [← lift_const_comp_ofGrid hI (isGrid_of_isPullbackSquare hI hσ h), mixedSquare,
    lift_whiskerLeft_assoc, comp_lift_assoc, comp_const, Category.id_comp, Category.comp_id]

/-- **Detection of base change for mixed squares.** -/
theorem pushforwardPreservesCartesian_mixedSquare {q : U ⟶ corr C I} [CoCartesianFibration q]
    (hC : IsGeometricSetup C Set.univ) (hI : IsGeometricSetup C I) {σ : Δ[1] ⊗ Δ[1] ⟶ C}
    (hσ : IsPullbackSquare σ) (hσI : (square.edgeFst σ 1).edge ∈ I) {ι : Type v} [Finite ι]
    {ρ : ι → (Δ[1] ⊗ Δ[1] ⟶ C)} (hρ : ∀ k, IsPullbackSquare (ρ k))
    (hρσ : ∀ k, (square.edgeSnd (ρ k) 1).edge = (square.edgeSnd σ 1).edge)
    (hs : ∀ j : Fin 2, IsSegalFamily q
      ((contravariant hI).app _ (opObjEquiv.symm (square.vertex σ 1 j)))
      fun k ↦ contravariantEdge hI (square.edgeFst (ρ k) j).edge)
    (h₀ : ∀ τ, IsPullbackSquare τ → (square.edgeSnd τ 1).edge = (square.edgeSnd σ 0).edge →
      PushforwardPreservesCartesian q (contravariantSquare hI τ))
    (h₁ : ∀ (k : ι) (τ) (hτ : IsPullbackSquare τ) (hτI : (square.edgeFst τ 1).edge ∈ I),
      (square.edgeSnd τ 1).edge = (square.edgeSnd (ρ k) 0).edge →
        IsBaseChange (square.edgeFst σ 1).edge (square.edgeFst (ρ k) 1).edge
          (square.edgeFst τ 1).edge → PushforwardPreservesCartesian q (mixedSquare hI hτ hτI)) :
    PushforwardPreservesCartesian q (mixedSquare hI hσ hσI) := by
  have := corr.quasicategory hI
  choose φ hφ h₂ h₃ using fun k ↦ exists_isGrid_cube hC hI hσ hσI (hρσ k)
  have hι (i : Fin 2) (X : SSet.{u}) : lift (𝟙 X) (const (stdSimplex.const 1 i _)) =
      if i = 0 then ι₀ else ι₁ := by
    rw [← stdSimplex.obj₀Equiv_symm_apply]
    fin_cases i
    · exact (lift_const_zero_eq_comp_ι₀ _).trans (Category.id_comp _)
    · exact (lift_const_one_eq_comp_ι₁ _).trans (Category.id_comp _)
  have hf (k : ι) (a : Fin 2) := lift_const_whiskerRight_comp_gridCube hI (hφ k)
    (stdSimplex.const 1 a _)
  have hv {X : SSet.{u}} (k : ι) (a : Fin 2) (u : X ⟶ Δ[1]) (v : X ⟶ Δ[1]) :
      lift (const (stdSimplex.const 1 a _)) (lift u v) ≫ φ k =
        lift u v ≫ lift (const (stdSimplex.const 1 a _)) (𝟙 _) ≫ φ k := by
    rw [comp_lift_assoc, comp_const, Category.comp_id]
  -- The faces of the cubes.
  have hB (k : ι) (g : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1]) :
      IsPullbackSquare (Δ[1] ◁ g ≫ φ k) ∧ (square.edgeFst (Δ[1] ◁ g ≫ φ k) 1).edge ∈ I := by
    have h := (hφ k).comp (𝟙 _) g
    have h' := h.isPullbackSquare (yonedaEquiv (𝟙 _)) (yonedaEquiv (𝟙 _))
    rw [Equiv.symm_apply_apply, id_tensorHom_id, Category.id_comp] at h'
    refine ⟨h', Set.mem_of_eq_of_mem ?_ (h.mem (yonedaEquiv (𝟙 _)) (stdSimplex.const 1 1 _))⟩
    rw [square.edgeFst_edge]
    rfl
  have hφ₂ (k : ι) : IsPullbackSquare (lift (const (stdSimplex.const 1 0 _)) (𝟙 _) ≫ φ k) := by
    let H : (Δ[1] ⊗ (Δ[1] ⊗ Δ[1]) : SSet.{u}) ⟶ C :=
      lift (snd _ _ ≫ snd _ _) (lift (fst _ _) (snd _ _ ≫ fst _ _)) ≫ φ k
    have h (a : Fin 2) : cube.faceLast H a =
        lift (const (stdSimplex.const 1 a _)) (𝟙 _) ≫ φ k := by
      refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ φ k) ?_)
      ext1
      · simp
      · ext1 <;> simp
    have h' (t : Fin 2) : cube.faceFirst H t =
        (β_ _ _).hom ≫ Δ[1] ◁ lift (const (stdSimplex.const 1 t _)) (𝟙 _) ≫ φ k := by
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ φ k) ?_).trans
        (Category.assoc _ _ _))
      ext1
      · simp
      · ext1 <;> simp
    rw [← h]
    refine cube.isPullbackSquare_faceLast_zero H (fun t ↦ ?_) ?_
    · rw [h', square.isPullbackSquare_flip_iff]
      exact (hB k _).1
    · rw [h, h₃]
      exact hρ k
  have hE (k : ι) (a t : Fin 2) :
      (square.edgeSnd (lift (const (stdSimplex.const 1 a _)) (𝟙 _) ≫ φ k) t).edge =
        (square.edgeSnd (Δ[1] ◁ lift (const (stdSimplex.const 1 t _)) (𝟙 _) ≫ φ k) a).edge := by
    rw [square.edgeSnd_edge, square.edgeSnd_edge, ← hv, lift_whiskerLeft_assoc, Category.id_comp]
  have hE' (k : ι) (t b : Fin 2) :
      (square.edgeFst (Δ[1] ◁ lift (const (stdSimplex.const 1 t _)) (𝟙 _) ≫ φ k) b).edge =
        (square.edgeFst (Δ[1] ◁ lift (𝟙 _) (const (stdSimplex.const 1 b _)) ≫ φ k) t).edge := by
    rw [square.edgeFst_edge, square.edgeFst_edge, lift_whiskerLeft_assoc, lift_whiskerLeft_assoc,
      comp_lift, comp_lift, Category.comp_id]
    simp only [comp_const, Category.comp_id]
  have hE'' (k : ι) (a b : Fin 2) :
      (square.edgeFst (lift (const (stdSimplex.const 1 a _)) (𝟙 _) ≫ φ k) b).edge =
        (square.edgeSnd (Δ[1] ◁ lift (𝟙 _) (const (stdSimplex.const 1 b _)) ≫ φ k) a).edge := by
    rw [square.edgeSnd_edge, square.edgeFst_edge, ← hv, lift_whiskerLeft_assoc, Category.id_comp]
  have hΨ (k : ι) : ι₀ ≫ gridCube (hφ k) = mixedSquare hI hσ hσI :=
    (congrArg (· ≫ gridCube (hφ k)) (hι 0 _)).symm.trans
      (lift_const_comp_gridCube (hφ k) 0 (h₂ k) (isGrid_of_isPullbackSquare hI hσ hσI))
  refine PushforwardPreservesCartesian.of_isSegalAlong_cube (Ψ := fun k ↦ gridCube (hφ k)) hΨ
    (fun k ↦ ?_) (fun i ↦ ?_) (fun k ↦ ?_) (fun k ↦ ?_)
  · rw [ι₀_comp_assoc, hΨ]
  · refine (hs i.rev).isSegalAlong _ ?_ fun k ↦ ?_
    · rw [inclSnd_comp_mixedSquare, stdSimplex.obj₀Equiv_symm_apply, square.vertex_def,
        ← stdSimplex.const_const_eq_δ_rev, ← stdSimplex.const_const_eq_δ_rev, yonedaEquiv_comp]
      exact congrArg (fun x ↦ (contravariant hI).app _ (opObjEquiv.symm (σ.app (op ⦋0⦌) x)))
        (Prod.ext rfl (stdSimplex.ext _ _ fun _ ↦ rfl))
    · rw [homotopyEdge_edge, hf, h₃, stdSimplex.obj₀Equiv_symm_apply, ← square.edgeSnd_edge,
        square.edgeSnd_flip_edge, edgeFst_contravariantSquare_edge]
  · rw [hf, SymmetricCategory.symmetry_assoc]
    exact h₀ _ (hφ₂ k) (by rw [hE, h₂])
  · obtain ⟨hτ, hτI⟩ := hB k (lift (const (stdSimplex.const 1 0 _)) (𝟙 _))
    have := h₁ k _ hτ hτI (by rw [← hE, h₃]) (by
      have := (hB k (lift (𝟙 _) (const (stdSimplex.const 1 1 _)))).1.isBaseChange
      rwa [← hE', ← hE', ← hE'', h₂, h₃] at this)
    refine Set.mem_of_eq_of_mem (s := Set.ofPred (PushforwardPreservesCartesian q)) ?_ this
    exact (congrArg (· ≫ gridCube (hφ k)) (hι 1 _)).symm.trans
      (lift_const_comp_gridCube (hφ k) 1 rfl (isGrid_of_isPullbackSquare hI hτ hτI))

end SSet.corr
