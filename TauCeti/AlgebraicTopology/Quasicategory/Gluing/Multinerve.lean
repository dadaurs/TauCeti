/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Gluing.CartesianTransformation
public import TauCeti.AlgebraicTopology.Quasicategory.Gluing.ExactDiagram
public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Multigrid.MultiIndex

/-!
# The cartesian multinerve of an ∞-category

Let `C` be a simplicial set, typically a quasicategory, `ι` a set of directions, `E i` a class of
edges of `C` for every direction `i`, and `L` a set of directions. A *cartesian multigrid* is a map
from the nerve of the multi-indices `ι → [n]`, with the directions in `L` reversed, to `C`, which
sends the edges in the direction `i` into `E i` and the squares in two different directions to
pullback squares. The *cartesian multinerve* is the simplicial set whose `n`-simplices are these
multigrids, a monotone map acting by precomposition in all directions at once. For `ι = {1, …, k}`
it is the simplicial set `δ*_{k,L} C^cart_{E₁,…,E_k}` of Liu and Zheng.

For a category this is `TauCeti.cartesianMultinerve`.

## Main declarations

* `SSet.IsCartesianMultigrid E F`: the diagram `F` is a cartesian multigrid.
* `SSet.cartesianMultinerve C E L`: the cartesian multinerve.
* `SSet.IsCartesianMultigrid.of_mem_cartesianEdges`: the source of a cartesian transformation to a
  cartesian multigrid is one, if the classes are stable under base change along the components.

## References

* Y. Liu, W. Zheng, *Gluing restricted nerves of ∞-categories*, arXiv:1211.5294, Section 3
  and Theorem 5.4.
-/

@[expose] public section

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  CategoryTheory.nerve TauCeti

namespace SSet

variable {C : SSet.{u}}

/-- A class `E` of edges is stable under base change along a class `E₁`: in a pullback square whose
edge from `(0, 1)` to `(1, 1)` lies in `E` and whose edge from `(1, 0)` to `(1, 1)` lies in `E₁`,
the edge from `(0, 0)` to `(1, 0)` lies in `E`. -/
def IsBaseChangeStableAlong (E E₁ : Set (C _⦋1⦌)) : Prop :=
  ∀ ⦃σ : Δ[1] ⊗ Δ[1] ⟶ C⦄, IsPullbackSquare σ → (square.edgeFst σ 1).edge ∈ E →
    (square.edgeSnd σ 1).edge ∈ E₁ → (square.edgeFst σ 0).edge ∈ E

section Transformation

variable {K : SSet.{u}} {α : ((ihom K).obj C) _⦋1⦌} {E E₁ : Set (C _⦋1⦌)}

/-- The values of the source of a cartesian transformation are base changes of those of its
target. -/
lemma ihomObj₀Equiv_app_mem_of_mem_cartesianEdges (h : IsBaseChangeStableAlong E E₁)
    (hα : α ∈ cartesianEdges K E₁) (k : K _⦋1⦌)
    (hk : (ihomObj₀Equiv K C (((ihom K).obj C).δ 0 α)).app _ k ∈ E) :
    (ihomObj₀Equiv K C (((ihom K).obj C).δ 1 α)).app _ k ∈ E := by
  have := h (hα.2 k)
  rw [edgeFst_naturalitySquare, edgeFst_naturalitySquare, edgeSnd_naturalitySquare] at this
  exact this hk (hα.1 _)

/-- A square on which the target of a cartesian transformation is a pullback square is one for the
source. -/
lemma isPullbackSquare_comp_ihomObj₀Equiv_of_mem_cartesianEdges [Quasicategory C]
    (hα : α ∈ cartesianEdges K E₁) (ρ : Δ[1] ⊗ Δ[1] ⟶ K)
    (hρ : IsPullbackSquare (ρ ≫ ihomObj₀Equiv K C (((ihom K).obj C).δ 0 α))) :
    IsPullbackSquare (ρ ≫ ihomObj₀Equiv K C (((ihom K).obj C).δ 1 α)) := by
  let H : (Δ[1] ⊗ (Δ[1] ⊗ Δ[1]) : SSet.{u}) ⟶ C :=
    (α_ _ _ _).inv ≫ (ρ ⊗ₘ yonedaEquiv.symm α) ≫ (ihom.ev K).app C
  have h₁ (a : Fin 2) : cube.faceFirst H a = naturalitySquare (square.edgeSnd ρ a).edge α := by
    rw [cube.faceFirst, naturalitySquare, square.edgeSnd_edge, Equiv.symm_apply_apply,
      ← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ _) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
    · simp only [Category.assoc, tensorHom_fst]
      refine ((Category.assoc _ _ _).symm.trans ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ ρ) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)))).trans
          (Category.assoc _ _ _) <;> simp [comp_const]
    · simp
  have h₂ (b : Fin 2) : cube.faceLast H b =
      ρ ≫ ihomObj₀Equiv K C (((ihom K).obj C).δ b.rev α) := by
    rw [cube.faceLast, ihomObj₀Equiv_apply, ← const_comp_yonedaEquiv_symm, comp_lift_assoc,
      Category.comp_id, ← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ _) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
    · simp only [Category.assoc, tensorHom_fst, lift_fst]
      refine ((Category.assoc _ _ _).symm.trans ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ ρ) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)))).trans
          (Category.id_comp ρ) <;> simp
    · simp [comp_const]
  have := cube.isPullbackSquare_faceLast_zero H (fun a ↦ by rw [h₁]; exact hα.2 _)
    (by rw [h₂]; exact hρ)
  rwa [h₂] at this

end Transformation

variable {ι : Type u} {L : Set ι} {n m : ℕ}

/-- A diagram `F` on the multi-indices is a cartesian multigrid if it sends the edges in the
direction `i` into `E i` and all squares in two different directions to pullback squares. -/
structure IsCartesianMultigrid (E : ι → Set (C _⦋1⦌)) (F : nerve (MultiIndex L n) ⟶ C) : Prop where
  /-- The edges in the direction `i` lie in `E i`. -/
  mem : ∀ (i : ι) ⦃x y : MultiIndex L n⦄ (h : x ≤ y), (∀ j ≠ i, x j = y j) →
    F.app _ (leEdge h).edge ∈ E i
  /-- The squares in two different directions are pullback squares. -/
  isPullbackSquare : ∀ ⦃i j : ι⦄, i ≠ j → ∀ ⦃w x y z : MultiIndex L n⦄ (hwx : w ≤ x) (hwy : w ≤ y)
    (hxz : x ≤ z) (hyz : y ≤ z), (∀ l ≠ i, w l = x l) → (∀ l ≠ j, w l = y l) →
    (∀ l ≠ j, x l = z l) → (∀ l ≠ i, y l = z l) → IsPullbackSquare (square hwx hwy hxz hyz ≫ F)

/-- The nerve of a monotone map between multi-indices acting in all directions at once. -/
def multiIndexMap (L : Set ι) (θ : Fin (m + 1) →o Fin (n + 1)) :
    nerve (MultiIndex L m) ⟶ nerve (MultiIndex L n) :=
  nerveMap (MultiIndex.map L θ).monotone.functor

/-- Cartesian multigrids are stable under reindexing along a monotone map. -/
lemma IsCartesianMultigrid.map_comp {E : ι → Set (C _⦋1⦌)} {F : nerve (MultiIndex L n) ⟶ C}
    (hF : IsCartesianMultigrid E F) (θ : Fin (m + 1) →o Fin (n + 1)) :
    IsCartesianMultigrid E (multiIndexMap L θ ≫ F) where
  mem i x y h hxy := by
    refine Set.mem_of_eq_of_mem (congrArg (F.app _) ?_) (hF.mem i ((MultiIndex.map L θ).monotone h)
      fun j hj ↦ congrArg θ (hxy j hj))
    exact edge_eq_of_eq ((leEdge h).map (multiIndexMap L θ)) _ rfl rfl
  isPullbackSquare _ _ hij _ _ _ _ hwx hwy hxz hyz h₁ h₂ h₃ h₄ := by
    rw [multiIndexMap, ← Category.assoc, square_comp_nerveMap (MultiIndex.map L θ).monotone]
    exact hF.isPullbackSquare hij _ _ _ _ (fun l hl ↦ congrArg θ (h₁ l hl))
      (fun l hl ↦ congrArg θ (h₂ l hl)) (fun l hl ↦ congrArg θ (h₃ l hl))
      (fun l hl ↦ congrArg θ (h₄ l hl))

/-- The source of a cartesian transformation to a cartesian multigrid is a cartesian multigrid if
the classes are stable under base change along the class of the components. -/
lemma IsCartesianMultigrid.of_mem_cartesianEdges [Quasicategory C] {E : ι → Set (C _⦋1⦌)}
    {E₁ : Set (C _⦋1⦌)} (hE : ∀ i, IsBaseChangeStableAlong (E i) E₁)
    {α : ((ihom (nerve (MultiIndex L n))).obj C) _⦋1⦌} (hα : α ∈ cartesianEdges _ E₁)
    (h : IsCartesianMultigrid E
      (ihomObj₀Equiv _ C (((ihom (nerve (MultiIndex L n))).obj C).δ 0 α))) :
    IsCartesianMultigrid E
      (ihomObj₀Equiv _ C (((ihom (nerve (MultiIndex L n))).obj C).δ 1 α)) where
  mem i _ _ hxy h' := ihomObj₀Equiv_app_mem_of_mem_cartesianEdges (hE i) hα _ (h.mem i hxy h')
  isPullbackSquare _ _ hij _ _ _ _ hwx hwy hxz hyz h₁ h₂ h₃ h₄ :=
    isPullbackSquare_comp_ihomObj₀Equiv_of_mem_cartesianEdges hα _
      (h.isPullbackSquare hij hwx hwy hxz hyz h₁ h₂ h₃ h₄)

variable (C) in
/-- The cartesian multinerve of `C` with respect to the classes `E i`, with the directions in `L`
reversed: its `n`-simplices are the cartesian multigrids of size `n`. -/
def cartesianMultinerve (E : ι → Set (C _⦋1⦌)) (L : Set ι) : SSet.{u} where
  obj n := {F : nerve (MultiIndex L n.unop.len) ⟶ C // IsCartesianMultigrid E F}
  map θ := TypeCat.ofHom fun F ↦
    ⟨multiIndexMap L θ.unop.toOrderHom ≫ F.val, F.property.map_comp _⟩
  map_id _ := rfl
  map_comp _ _ := rfl

@[simp]
lemma cartesianMultinerve_map_apply_coe {E : ι → Set (C _⦋1⦌)} {m n : SimplexCategoryᵒᵖ}
    (θ : m ⟶ n) (F : (cartesianMultinerve C E L).obj m) :
    ((cartesianMultinerve C E L).map θ F).val = multiIndexMap L θ.unop.toOrderHom ≫ F.val :=
  (rfl)

end SSet
