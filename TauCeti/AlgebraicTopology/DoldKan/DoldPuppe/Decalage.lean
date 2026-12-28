/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Single
public import Mathlib.AlgebraicTopology.DoldKan.FunctorGamma
public import Mathlib.AlgebraicTopology.SimplexCategory.ToMkOne

/-!
# Coordinates on the denormalization of a module in degree one

For the décalage comparisons of DerivedModuleAlgebra §0.17 we identify the simplices
of the Dold–Kan image of a complex concentrated in degree one. Each epimorphism
`[k] ⟶ [1]` has a single cut. The summands indexed by these cuts form a coproduct of
`k` copies of the coefficient object. All summands except the one indexed by `i` factor
through the degeneracy `σ i`.
-/

public noncomputable section

open CategoryTheory Limits Opposite SimplicialObject HomologicalComplex SimplexCategory
open scoped Simplicial

namespace AlgebraicTopology.DoldKan

namespace SingleOne

variable {k : ℕ}

/-- The epimorphism `[k] ⟶ [1]` with its jump between `i` and `i + 1`. -/
def cut (i : Fin k) : ⦋k⦌ ⟶ ⦋1⦌ := toMk₁ i.succ.castSucc

instance (i : Fin k) : Epi (cut i) := by
  rw [SimplexCategory.epi_iff_surjective]
  intro x
  change Fin 2 at x
  fin_cases x
  · exact ⟨i.castSucc, toMk₁_of_castSucc_lt _ _ (by simp)⟩
  · exact ⟨i.succ, toMk₁_of_le_castSucc _ _ le_rfl⟩

lemma cut_injective : Function.Injective (cut (k := k)) := by
  intro i j h
  simpa using toMk₁_injective h

lemma exists_cut_of_epi (f : ⦋k⦌ ⟶ ⦋1⦌) [hf : Epi f] : ∃ i, cut i = f := by
  obtain ⟨a, rfl⟩ := toMk₁_surjective f
  rw [SimplexCategory.epi_iff_surjective] at hf
  obtain ⟨x, hx⟩ := hf 0
  obtain ⟨y, hy⟩ := hf 1
  have h₀ := (toMk₁_apply_eq_zero_iff a x).mp hx
  have h₁ := (toMk₁_apply_eq_one_iff a y).mp hy
  change Fin (k + 1) at x y
  change x.val < a.val at h₀
  change a.val ≤ y.val at h₁
  refine ⟨⟨a.val - 1, by omega⟩, congrArg toMk₁ ?_⟩
  ext
  simp only [Fin.val_castSucc, Fin.val_succ]
  omega

lemma cut_factor {i j : Fin (k + 1)} (h : i ≠ j) :
    ∃ f : ⦋k⦌ ⟶ ⦋1⦌, SimplexCategory.σ j ≫ f = cut i := by
  rcases lt_or_gt_of_ne h with h | h
  · exact ⟨toMk₁ i.succ, σ_comp_toMk₁_of_le _ _ (by simpa using h)⟩
  · refine ⟨toMk₁ i.castSucc, ?_⟩
    rw [σ_comp_toMk₁_of_lt _ _ (by simpa using h)]
    rfl

private def index (i : Fin k) : Splitting.IndexSet (op ⦋k⦌) :=
  Splitting.IndexSet.mk (cut i)

private lemma index_injective : Function.Injective (index (k := k)) := by
  intro i j h
  apply cut_injective
  exact congrArg Subtype.val (eq_of_heq (Sigma.mk.inj h).2)

variable {C : Type*} [Category* C] [Preadditive C] [HasFiniteCoproducts C]
    [HasZeroObject C] (M : C)

/-- The Dold–Kan model `Γ₀(M[1])`, with homological grading. -/
abbrev model : SimplicialObject C :=
  Γ₀.obj ((single C (ComplexShape.down ℕ) 1).obj M)

private abbrev splitting : Splitting (model M) :=
  Γ₀.splitting ((single C (ComplexShape.down ℕ) 1).obj M)

/-- Inclusion of the summand associated to the jump at `i`. -/
def ι (i : Fin k) : M ⟶ (model M) _⦋k⦌ :=
  (splitting M).ι 1 ≫ (model M).map (cut i).op

lemma ι_factor {i j : Fin (k + 1)} (h : i ≠ j) :
    ∃ f : M ⟶ (model M) _⦋k⦌, f ≫ (model M).σ j = ι M i := by
  obtain ⟨f, hf⟩ := cut_factor h
  refine ⟨(splitting M).ι 1 ≫ (model M).map f.op, ?_⟩
  rw [ι, ← hf, op_comp, Functor.map_comp]
  exact Category.assoc ((splitting M).ι 1) ((model M).map f.op) ((model M).σ j)

lemma hom_ext {Z : C} {f g : (model M) _⦋k⦌ ⟶ Z}
    (h : ∀ i : Fin k, ι M i ≫ f = ι M i ≫ g) : f = g := by
  apply (splitting M).hom_ext'
  rintro ⟨⟨Δ⟩, e, he⟩
  induction Δ using SimplexCategory.rec with
  | _ m =>
    by_cases hm : m = 1
    · subst m
      obtain ⟨i, rfl⟩ := exists_cut_of_epi e
      exact h i
    · exact (isZero_single_obj_X (ComplexShape.down ℕ) 1 M m hm).eq_of_src _ _

private def extend {Z : C} (f : Fin k → (M ⟶ Z)) (A : Splitting.IndexSet (op ⦋k⦌)) :
    (splitting M).N A.1.unop.len ⟶ Z := by
  classical
  exact if h : ∃ i, A = index i then
    eqToHom (by rw [h.choose_spec]; rfl) ≫ f h.choose else 0

private lemma extend_index {Z : C} (f : Fin k → (M ⟶ Z)) (i : Fin k) :
    extend M f (index i) = f i := by
  have h : ∃ j, index i = index j := ⟨i, rfl⟩
  rw [extend, dite_eq_left h]
  have e := index_injective h.choose_spec
  rw [← e]
  exact Category.id_comp _

/-- In degree `k`, the denormalization of `M[1]` is the coproduct of `k` copies of `M`. -/
def isColimit (k : ℕ) :
    IsColimit (Cofan.mk (f := fun _ : Fin k ↦ M) ((model M) _⦋k⦌) (ι M)) := by
  have fac : ∀ {Z : C} (f : Fin k → (M ⟶ Z)) (i : Fin k),
      ι M i ≫ (splitting M).desc _ (extend M f) = f i := by
    intro Z f i
    exact ((splitting M).ι_desc _ (extend M f) (index i)).trans (extend_index M f i)
  refine Cofan.IsColimit.mk _ (fun s ↦ (splitting M).desc _ (extend M s.inj))
    (fun s i ↦ fac s.inj i) ?_
  intro s m h
  exact hom_ext M (fun i ↦ (h i).trans (fac s.inj i).symm)

end SingleOne

end AlgebraicTopology.DoldKan
