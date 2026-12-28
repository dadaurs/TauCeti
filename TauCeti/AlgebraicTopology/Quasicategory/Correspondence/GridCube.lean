/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.Grid
import TauCeti.AlgebraicTopology.Quasicategory.Gluing.CartesianTransformation
import TauCeti.AlgebraicTopology.Quasicategory.GeometricSetup.Diagram
import TauCeti.AlgebraicTopology.Quasicategory.Limit.Pasting

/-!
# Cubes of correspondences

Let `σ` be a pullback square in `C` whose edges in the first direction lie in `E`, and let `ρ` be a
square whose last edge in the second direction is that of `σ`. The base change of `σ` along `ρ` is a
map `φ : Δ[1] ⊗ (Δ[1] ⊗ Δ[1]) ⟶ C` which is a grid (`SSet.corr.exists_isGrid_cube`), and hence
gives a cube of correspondences `SSet.corr.gridCube`, covariant in the first direction and
contravariant in the other two. We compute its faces.
-/

public section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite MonoidalClosed

namespace SSet.corr

variable {A A' B B' C : SSet.{u}} {E : Set (C _⦋1⦌)} {n : SimplexCategory}

/-- The restriction of a grid is a grid. -/
lemma IsGrid.comp {φ : A ⊗ B ⟶ C} (hφ : IsGrid E φ) (f : A' ⟶ A) (g : B' ⟶ B) :
    IsGrid E ((f ⊗ₘ g) ≫ φ) where
  mem a b := by
    refine Set.mem_of_eq_of_mem ?_ (hφ.mem (f.app _ a) (g.app _ b))
    exact congrArg (φ.app _) (Prod.ext rfl (σ_naturality_apply g 0 b))
  isPullbackSquare a b := by
    have := hφ.isPullbackSquare (f.app _ a) (g.app _ b)
    rwa [← yonedaEquiv_symm_comp, ← yonedaEquiv_symm_comp, ← tensorHom_comp_tensorHom,
      Category.assoc] at this

/-- The correspondences given by a grid are natural in the grid. -/
lemma ofGrid_naturality {φ : A ⊗ B ⟶ C} (hφ : IsGrid E φ) (f : A' ⟶ A) (g : B' ⟶ B) :
    (f ⊗ₘ opFunctor.map g) ≫ ofGrid φ hφ = ofGrid ((f ⊗ₘ g) ≫ φ) (hφ.comp f g) := by
  refine NatTrans.ext (funext fun d ↦ ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext ?_)
  change gridDiagram φ (f.app _ x.1) (g.app _ (opObjEquiv x.2)) = gridDiagram _ x.1 (opObjEquiv x.2)
  rw [gridDiagram, gridDiagram, lift_map_assoc, Category.assoc, Category.assoc,
    yonedaEquiv_symm_comp, yonedaEquiv_symm_comp]

/-- On a vertex of the first factor, a grid gives contravariant correspondences. -/
lemma lift_const_comp_ofGrid [Quasicategory C] (hE : IsGeometricSetup C E) {φ : A ⊗ B ⟶ C}
    (hφ : IsGrid E φ) (a : A _⦋0⦌) :
    lift (const a) (𝟙 _) ≫ ofGrid φ hφ =
      opFunctor.map (lift (const a) (𝟙 _) ≫ φ) ≫ contravariant hE := by
  refine NatTrans.ext (funext fun d ↦ ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext ?_)
  change gridDiagram φ ((const a).app _ x) (opObjEquiv x) =
    upper _ ≫ yonedaEquiv.symm ((lift (const a) (𝟙 _) ≫ φ).app _ (opObjEquiv x))
  rw [gridDiagram, ← yonedaEquiv_symm_comp, ← yonedaEquiv_symm_comp, comp_const,
    ← Category.assoc, ← Category.assoc, comp_lift, Category.comp_id]
  simp only [comp_const]

variable [Quasicategory C]

/-- A map out of `Δ[1] ⊗ B` is a grid if its restrictions to the edges of `B` are pullback squares
and its restrictions to the vertices of `B` are admissible. -/
lemma isGrid_of_forall_edge (hE : IsGeometricSetup C E) {φ : Δ[1] ⊗ B ⟶ C}
    (h : ∀ b : B _⦋0⦌, yonedaEquiv (lift (𝟙 _) (const b) ≫ φ) ∈ E)
    (h' : ∀ b : B _⦋1⦌, IsPullbackSquare (Δ[1] ◁ yonedaEquiv.symm b ≫ φ)) : IsGrid E φ := by
  have key (b : B _⦋1⦌) : IsGrid E (Δ[1] ◁ yonedaEquiv.symm b ≫ φ) := by
    refine isGrid_of_isPullbackSquare hE (h' b) ?_
    refine Set.mem_of_eq_of_mem ?_ (h (B.δ 0 b))
    rw [square.edgeFst_edge, lift_whiskerLeft_assoc, const_comp_yonedaEquiv_symm]
    rfl
  constructor
  · intro a b
    refine Set.mem_of_eq_of_mem ?_ ((key (B.σ 0 b)).mem a (stdSimplex.const 1 0 _))
    refine congrArg (φ.app _) (Prod.ext rfl ?_)
    change B.σ 0 b = (yonedaEquiv.symm (B.σ 0 b)).app _
      ((Δ[1] : SSet.{u}).σ 0 (stdSimplex.const 1 0 _))
    rw [σ_naturality_apply]
    exact congrArg _ ((δ_comp_σ_succ_apply (0 : Fin 1) b).symm.trans
      (Edge.mk' (B.σ 0 b)).yonedaEquiv_symm_edge_app_zero.symm)
  · intro a b
    have := (key b).isPullbackSquare a (yonedaEquiv (𝟙 _))
    rwa [Equiv.symm_apply_apply, tensorHom_id, ← tensorHom_def_assoc] at this

/-- The restrictions of a map out of `Δ[1] ⊗ B` to composable edges of `B` are pullback squares only
if that to their composite is. -/
lemma isPullbackSquare_whiskerLeft_comp (φ : Δ[1] ⊗ B ⟶ C) (s : B _⦋2⦌)
    (h₂ : IsPullbackSquare (Δ[1] ◁ yonedaEquiv.symm (B.δ 2 s) ≫ φ))
    (h₀ : IsPullbackSquare (Δ[1] ◁ yonedaEquiv.symm (B.δ 0 s) ≫ φ)) :
    IsPullbackSquare (Δ[1] ◁ yonedaEquiv.symm (B.δ 1 s) ≫ φ) := by
  let p := (β_ (Δ[2] : SSet.{u}) Δ[1]).hom ≫ Δ[1] ◁ yonedaEquiv.symm s ≫ φ
  have hp (i : Fin 3) : rectangle.face i ≫ p =
      (β_ _ _).hom ≫ Δ[1] ◁ yonedaEquiv.symm (B.δ i s) ≫ φ := by
    rw [rectangle.face_def, tensorHom_id, BraidedCategory.braiding_naturality_left_assoc,
      ← stdSimplex.δ_comp_yonedaEquiv_symm, whiskerLeft_comp_assoc]
  have key (i : Fin 3) : IsPullbackSquare (rectangle.face i ≫ p) ↔
      IsPullbackSquare (Δ[1] ◁ yonedaEquiv.symm (B.δ i s) ≫ φ) := by
    rw [hp, square.isPullbackSquare_flip_iff]
  exact (key 1).1 ((rectangle.isPullbackSquare_paste_horiz_iff p ((key 0).2 h₀)).1 ((key 2).2 h₂))

/-- **Base change of a pullback square, as a grid.** -/
theorem exists_isGrid_cube (hC : IsGeometricSetup C Set.univ) (hE : IsGeometricSetup C E)
    {σ ρ : Δ[1] ⊗ Δ[1] ⟶ C} (hσ : IsPullbackSquare σ) (h : (square.edgeFst σ 1).edge ∈ E)
    (hρ : (square.edgeSnd ρ 1).edge = (square.edgeSnd σ 1).edge) :
    ∃ φ : Δ[1] ⊗ (Δ[1] ⊗ Δ[1]) ⟶ C, IsGrid E φ ∧
      Δ[1] ◁ lift (const (stdSimplex.const 1 1 _)) (𝟙 _) ≫ φ = σ ∧
      lift (const (stdSimplex.const 1 1 _)) (𝟙 _) ≫ φ = ρ := by
  have hD := isGeometricSetup_cartesianEdges Δ[1] hC hE
  have hσE := isGrid_of_isPullbackSquare hE hσ h
  let α : Δ[1] ⟶ (ihom Δ[1]).obj C := curry ((β_ _ _).hom ≫ σ)
  let β : Δ[1] ⟶ (ihom Δ[1]).obj C := curry ((β_ _ _).hom ≫ ρ)
  have hα : yonedaEquiv α ∈ cartesianEdges Δ[1] E := by
    refine ⟨fun x ↦ ?_, fun k ↦ ?_⟩
    · refine Set.mem_of_eq_of_mem ?_ (hσE.mem (yonedaEquiv (𝟙 _)) x)
      rw [← Category.id_comp α, yonedaEquiv_comp, evalAt_app_curry_app]
      exact congrArg (σ.app _) (Prod.ext rfl (const_app_one x (yonedaEquiv (𝟙 Δ[1]))))
    · have := hσE.isPullbackSquare (yonedaEquiv (𝟙 _)) k
      rw [Equiv.symm_apply_apply, id_tensorHom] at this
      rw [naturalitySquare, Equiv.symm_apply_apply, tensorHom_def_assoc,
        whiskerLeft_curry_ihom_ev_app, BraidedCategory.braiding_naturality_left_assoc,
        square.isPullbackSquare_flip_iff]
      exact this
  have hαβ : stdSimplex.δ 0 ≫ α = stdSimplex.δ 0 ≫ β := by
    have key (τ : Δ[1] ⊗ Δ[1] ⟶ C) : stdSimplex.δ 0 ≫ curry ((β_ _ _).hom ≫ τ) =
        curry (fst _ _ ≫ yonedaEquiv.symm (square.edgeSnd τ 1).edge) := by
      rw [← curry_natural_left, square.edgeSnd_edge, Equiv.symm_apply_apply, ← Category.assoc,
        ← Category.assoc]
      refine congrArg (fun t ↦ curry (t ≫ τ)) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
      · simp [stdSimplex.δ_zero_eq_const]
      · simp
    rw [key, key, hρ]
  obtain ⟨ζ, h₁, h₂, hζ⟩ := hD.exists_isPullbackSquare_of_mem
    ((Edge.mk' (yonedaEquiv β)).ofEq (y₁ := ((ihom Δ[1]).obj C).δ 0 (yonedaEquiv α)) rfl (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← stdSimplex.yonedaEquiv_δ_comp, hαβ]))
    (Edge.mk' (yonedaEquiv α)) hα
  have hζE := isGrid_of_isPullbackSquare hD hζ (h₂ ▸ hα)
  let π : (Δ[1] ⊗ (Δ[1] ⊗ Δ[1]) : SSet.{u}) ⟶ Δ[1] ⊗ (Δ[1] ⊗ Δ[1]) :=
    lift (snd _ _ ≫ snd _ _) (lift (fst _ _) (snd _ _ ≫ fst _ _))
  have hφ {X : SSet.{u}} (f g h : X ⟶ Δ[1]) : lift f (lift g h) ≫ π ≫ uncurry ζ =
      lift h (lift f g ≫ ζ) ≫ (ihom.ev _).app C := by
    rw [uncurry_eq, ← lift_whiskerLeft_assoc, ← Category.assoc]
    congr 1
  have hf {X Y : SSet.{u}} (g : X ⟶ Δ[1]) (h : X ⟶ Y) (τ : Y ⟶ (ihom Δ[1]).obj C) :
      lift g (h ≫ τ) ≫ (ihom.ev _).app C = lift g h ≫ uncurry τ := by
    rw [uncurry_eq, lift_whiskerLeft_assoc]
  have hc {X : SSet.{u}} (x : (Δ[1] : SSet.{u}) _⦋0⦌) (τ : X ⟶ (ihom Δ[1]).obj C) :
      lift (const x) τ ≫ (ihom.ev _).app C = τ ≫ evalAt x C := by
    rw [evalAt_eq, comp_lift_assoc, comp_const, Category.comp_id]
  have hp {n : ℕ} (k l : (Δ[1] : SSet.{u}) _⦋n⦌) :
      yonedaEquiv.symm ((k, l) : (Δ[1] ⊗ Δ[1] : SSet.{u}) _⦋n⦌) =
        lift (yonedaEquiv.symm k) (yonedaEquiv.symm l) :=
    yonedaEquiv.symm_apply_eq.2 (Prod.ext (yonedaEquiv.apply_symm_apply k).symm
      (yonedaEquiv.apply_symm_apply l).symm)
  have hw (k l : (Δ[1] : SSet.{u}) _⦋1⦌) :
      Δ[1] ◁ yonedaEquiv.symm ((k, l) : (Δ[1] ⊗ Δ[1] : SSet.{u}) _⦋1⦌) ≫ π ≫ uncurry ζ =
        lift (snd _ _ ≫ yonedaEquiv.symm l) (Δ[1] ◁ yonedaEquiv.symm k ≫ ζ) ≫
          (ihom.ev _).app C := by
    have h₁ : Δ[1] ◁ lift (yonedaEquiv.symm k) (yonedaEquiv.symm l) =
        lift (fst _ _) (lift (snd _ _ ≫ yonedaEquiv.symm k) (snd _ _ ≫ yonedaEquiv.symm l)) := by
      ext1 <;> simp
    have h₂ : (Δ[1] ◁ yonedaEquiv.symm k : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ _) =
        lift (fst _ _) (snd _ _ ≫ yonedaEquiv.symm k) := by
      ext1 <;> simp
    rw [hp, h₁, hφ, h₂]
  refine ⟨π ≫ uncurry ζ, isGrid_of_forall_edge hE (fun b ↦ ?_) (fun b ↦ ?_), ?_, ?_⟩
  · obtain ⟨t, x⟩ := b
    have : const (X := Δ[1]) ((t, x) : (Δ[1] ⊗ Δ[1] : SSet.{u}) _⦋0⦌) =
        lift (const t) (const x) := rfl
    rw [this, hφ, hc, yonedaEquiv_comp]
    refine Set.mem_of_eq_of_mem (congrArg _ ?_) ((hζE.mem (yonedaEquiv (𝟙 _)) t).1 x)
    rw [yonedaEquiv_comp]
    exact congrArg (ζ.app _) (Prod.ext rfl (const_app_one t (yonedaEquiv (𝟙 Δ[1]))))
  · obtain ⟨k, l⟩ := b
    have h' := isPullbackSquare_whiskerLeft_comp (π ≫ uncurry ζ)
      (((Δ[1] : SSet.{u}).σ 1 k, (Δ[1] : SSet.{u}).σ 0 l) : (Δ[1] ⊗ Δ[1] : SSet.{u}) _⦋2⦌)
    have e₁ : (Δ[1] ⊗ Δ[1] : SSet.{u}).δ 1 (((Δ[1] : SSet.{u}).σ 1 k, (Δ[1] : SSet.{u}).σ 0 l) :
        (Δ[1] ⊗ Δ[1] : SSet.{u}) _⦋2⦌) = (k, l) :=
      Prod.ext (δ_comp_σ_self_apply (1 : Fin 2) k) (δ_comp_σ_succ_apply (0 : Fin 2) l)
    have e₂ : (Δ[1] ⊗ Δ[1] : SSet.{u}).δ 2 (((Δ[1] : SSet.{u}).σ 1 k, (Δ[1] : SSet.{u}).σ 0 l) :
        (Δ[1] ⊗ Δ[1] : SSet.{u}) _⦋2⦌) = (k, (Δ[1] : SSet.{u}).σ 0 ((Δ[1] : SSet.{u}).δ 1 l)) :=
      Prod.ext (δ_comp_σ_succ_apply (1 : Fin 2) k)
        (δ_comp_σ_of_gt'_apply (n := 0) (i := 2) (j := 0) (by decide) l)
    have e₀ : (Δ[1] ⊗ Δ[1] : SSet.{u}).δ 0 (((Δ[1] : SSet.{u}).σ 1 k, (Δ[1] : SSet.{u}).σ 0 l) :
        (Δ[1] ⊗ Δ[1] : SSet.{u}) _⦋2⦌) = ((Δ[1] : SSet.{u}).σ 0 ((Δ[1] : SSet.{u}).δ 0 k), l) :=
      Prod.ext (δ_comp_σ_of_le_apply (n := 0) (i := 0) (j := 0) (by decide) k)
        (δ_comp_σ_self_apply (0 : Fin 2) l)
    rw [e₀, e₁, e₂] at h'
    refine h' ?_ ?_
    · rw [hw, σ_zero_eq_yonedaEquiv_const, Equiv.symm_apply_apply, comp_const, hc]
      have := hζE.isPullbackSquare (yonedaEquiv (𝟙 _)) k
      rw [Equiv.symm_apply_apply, id_tensorHom] at this
      exact (isPullbackSquare_iff_forall_evalAt hC).1 this _
    · rw [hw, σ_zero_eq_yonedaEquiv_const, Equiv.symm_apply_apply]
      have := (hζE.mem (yonedaEquiv (𝟙 _)) ((Δ[1] : SSet.{u}).δ 0 k)).2 l
      rw [← square.isPullbackSquare_flip_iff] at this
      refine Set.mem_of_eq_of_mem (s := Set.ofPred IsPullbackSquare) ?_ this
      have h₁ : yonedaEquiv.symm (ζ.app _ ((yonedaEquiv (𝟙 _), (Δ[1] : SSet.{u}).σ 0
          ((Δ[1] : SSet.{u}).δ 0 k)) : (Δ[1] ⊗ Δ[1] : SSet.{u}) _⦋1⦌)) =
          lift (𝟙 _) (const ((Δ[1] : SSet.{u}).δ 0 k)) ≫ ζ := by
        rw [← yonedaEquiv_symm_comp, hp, Equiv.symm_apply_apply, σ_zero_eq_yonedaEquiv_const,
          Equiv.symm_apply_apply]
      rw [naturalitySquare, h₁, ← Category.assoc]
      congr 1
  · have h₁ : (Δ[1] ◁ lift (const (stdSimplex.const 1 1 _)) (𝟙 _) :
        (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ _) =
          lift (fst _ _) (lift (const (stdSimplex.const 1 1 _)) (snd _ _)) := by
      ext1
      · simp
      · ext1 <;> simp
    have h₃ : lift (fst _ _) (const (stdSimplex.const 1 1 _)) ≫ ζ = fst Δ[1] Δ[1] ≫ α := by
      rw [square.edgeFst_edge] at h₂
      rw [← yonedaEquiv.injective h₂, comp_lift_assoc, comp_const, Category.comp_id]
    rw [h₁, hφ, h₃, hf, uncurry_curry, ← Category.assoc]
    exact (congrArg (· ≫ σ) (by ext1 <;> simp)).trans (Category.id_comp σ)
  · have h₃ : lift (const (stdSimplex.const 1 1 _)) (fst _ _) ≫ ζ = fst Δ[1] Δ[1] ≫ β := by
      rw [square.edgeSnd_edge] at h₁
      rw [← yonedaEquiv.injective h₁, comp_lift_assoc, comp_const, Category.comp_id]
    rw [← lift_fst_snd (X := Δ[1]) (Y := Δ[1]), hφ, h₃, hf, uncurry_curry, ← Category.assoc]
    exact (congrArg (· ≫ ρ) (by ext1 <;> simp)).trans (Category.id_comp ρ)

/-- The cube of correspondences given by a grid, regarded as a homotopy between squares. It is
covariant in the first direction of the squares, and contravariant in their second direction and in
the direction of the homotopy, which correspond to the last and the second factor. -/
@[expose]
def gridCube {φ : Δ[1] ⊗ (Δ[1] ⊗ Δ[1]) ⟶ C} (hφ : IsGrid E φ) :
    (Δ[1] ⊗ Δ[1]) ⊗ Δ[1] ⟶ corr C E :=
  lift (fst _ _ ≫ fst _ _) (lift (snd _ _) (fst _ _ ≫ snd _ _) ≫ reverseSquare) ≫ ofGrid φ hφ

lemma const_comp_opIso_inv {X : SSet.{u}} (i : Fin 2) :
    (const (stdSimplex.const 1 i _) : X ⟶ Δ[1]) ≫ (stdSimplex.opIso ⦋1⦌).inv =
      const (opObjEquiv.symm (stdSimplex.const 1 i.rev _)) := by
  rw [const_comp]
  refine congrArg const (opObjEquiv.injective (stdSimplex.ext _ _ fun j ↦ ?_))
  rfl

omit [Quasicategory C] in
/-- The restriction of the cube to a vertex in the direction of the homotopy. -/
lemma lift_const_comp_gridCube {φ : Δ[1] ⊗ (Δ[1] ⊗ Δ[1]) ⟶ C} (hφ : IsGrid E φ) (i : Fin 2)
    {σ : Δ[1] ⊗ Δ[1] ⟶ C}
    (h : Δ[1] ◁ lift (const (stdSimplex.const 1 i.rev _)) (𝟙 _) ≫ φ = σ) (hσ : IsGrid E σ) :
    lift (𝟙 _) (const (stdSimplex.const 1 i _)) ≫ gridCube hφ =
      Δ[1] ◁ (stdSimplex.opIso ⦋1⦌).inv ≫ ofGrid σ hσ := by
  subst h
  have := ofGrid_naturality hφ (𝟙 Δ[1]) (lift (const (stdSimplex.const 1 i.rev _)) (𝟙 Δ[1]))
  refine .trans ?_ (congrArg (Δ[1] ◁ (stdSimplex.opIso ⦋1⦌).inv ≫ ·) this)
  rw [gridCube, ← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ ofGrid φ hφ) ?_
  refine NatTrans.ext (funext fun d ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
  exact Prod.ext rfl (Prod.ext (ConcreteCategory.congr_hom (NatTrans.congr_app
    (const_comp_opIso_inv (X := Δ[1] ⊗ Δ[1]) i) d) x) rfl)

/-- The restriction of the cube to a vertex in the covariant direction. -/
lemma lift_const_whiskerRight_comp_gridCube (hE : IsGeometricSetup C E)
    {φ : Δ[1] ⊗ (Δ[1] ⊗ Δ[1]) ⟶ C} (hφ : IsGrid E φ) (a : (Δ[1] : SSet.{u}) _⦋0⦌) :
    lift (const a) (𝟙 _) ▷ Δ[1] ≫ gridCube hφ =
      (β_ _ _).hom ≫ contravariantSquare hE (lift (const a) (𝟙 _) ≫ φ) := by
  rw [contravariantSquare, ← lift_const_comp_ofGrid hE hφ, gridCube]
  simp only [← Category.assoc]
  congr 1

end SSet.corr
