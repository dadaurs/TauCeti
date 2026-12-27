/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Stable.FiberFamily
import TauCeti.AlgebraicTopology.SimplicialSet.SmallSimplices

/-!
# The staircase

The staircase is the simplicial set obtained from squares `Δ[1] ⊗ Δ[1]`, one for each natural
number `n`, by identifying the vertex `(1, 1)` of the square `n` with the vertex `(0, 0)` of the
square `n + 1`. A diagram on the staircase is a sequence of squares of which each ends where the
next one begins. Sequences of loop squares are the spectrum objects of a quasicategory
(`SSet.spectrumObjects`).

## Main definitions

* `SSet.staircase`: the staircase, with its squares `SSet.staircase.square n`.
* `SSet.staircase.desc`, `SSet.staircase.lift`: diagrams on the staircase, and families of them,
  from sequences of squares.
* `SSet.staircase.shift`: the self-map of the staircase which sends the square `n` to the transpose
  of the square `n + 1`.
-/

public section

universe w u

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial
open Opposite

namespace SSet

namespace staircase

/-- A sequence of squares. -/
private noncomputable abbrev squares : SSet.{u} := ∐ fun _ : ℕ ↦ (Δ[1] ⊗ Δ[1] : SSet.{u})

/-- A sequence of points. -/
private noncomputable abbrev points : SSet.{u} := ∐ fun _ : ℕ ↦ (Δ[0] : SSet.{u})

/-- The vertices `(1, 1)` of the squares. -/
private noncomputable abbrev ends : points.{u} ⟶ squares :=
  Sigma.desc fun n ↦ const (square.pt 1 1) ≫ Sigma.ι (fun _ : ℕ ↦ (Δ[1] ⊗ Δ[1] : SSet.{u})) n

/-- The vertices `(0, 0)` of the squares with positive index. -/
private noncomputable abbrev starts : points.{u} ⟶ squares :=
  Sigma.desc fun n ↦ const (square.pt 0 0) ≫
    Sigma.ι (fun _ : ℕ ↦ (Δ[1] ⊗ Δ[1] : SSet.{u})) (n + 1)

end staircase

/-- The staircase: the squares `Δ[1] ⊗ Δ[1]`, indexed by `ℕ`, with the vertex `(1, 1)` of each
identified with the vertex `(0, 0)` of the next. -/
noncomputable def staircase : SSet.{u} := coequalizer staircase.ends.{u} staircase.starts

namespace staircase

variable {C Z : SSet.{u}}

/-- The square `n` of the staircase. -/
noncomputable def square (n : ℕ) : Δ[1] ⊗ Δ[1] ⟶ staircase.{u} :=
  Sigma.ι (fun _ : ℕ ↦ (Δ[1] ⊗ Δ[1] : SSet.{u})) n ≫ coequalizer.π ends.{u} starts.{u}

/-- The square `n` ends where the square `n + 1` begins. -/
lemma square_app_one_one (n : ℕ) :
    (square n).app _ (square.pt 1 1) = (square.{u} (n + 1)).app _ (square.pt 0 0) := by
  have h := Sigma.ι (fun _ : ℕ ↦ (Δ[0] : SSet.{u})) n ≫= coequalizer.condition ends.{u} starts
  rw [Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc_assoc] at h
  rw [Category.assoc, Category.assoc, const_comp, const_comp] at h
  have h' := congrArg yonedaEquiv h
  rwa [yonedaEquiv_const, yonedaEquiv_const] at h'

/-- Diagrams on the staircase are equal when they agree on all squares. -/
@[ext]
lemma hom_ext {f g : staircase.{u} ⟶ C} (h : ∀ n, square n ≫ f = square n ≫ g) : f = g := by
  refine coequalizer.hom_ext (f := ends.{u}) (g := starts.{u}) (Sigma.hom_ext _ _ fun n ↦ ?_)
  exact (Category.assoc _ _ _).symm.trans ((h n).trans (Category.assoc _ _ _))

/-- The diagram on the staircase given by a sequence of squares of which each ends where the next
one begins. -/
noncomputable def desc (f : ℕ → (Δ[1] ⊗ Δ[1] ⟶ C))
    (h : ∀ n, (f n).app _ (square.pt 1 1) = (f (n + 1)).app _ (square.pt 0 0)) :
    staircase.{u} ⟶ C :=
  coequalizer.desc (f := ends.{u}) (g := starts.{u}) (Sigma.desc f) (by
    refine Sigma.hom_ext _ _ fun n ↦ ?_
    rw [Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc_assoc, Category.assoc, Category.assoc,
      Sigma.ι_comp_desc, Sigma.ι_comp_desc, const_comp, const_comp, h])

@[reassoc (attr := simp)]
lemma square_desc (f : ℕ → (Δ[1] ⊗ Δ[1] ⟶ C))
    (h : ∀ n, (f n).app _ (square.pt 1 1) = (f (n + 1)).app _ (square.pt 0 0)) (n : ℕ) :
    square n ≫ desc f h = f n :=
  (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (coequalizer.π_desc _ _)).trans
    (Sigma.ι_comp_desc _ _))

/-- Every simplex of the staircase is a simplex of one of its squares. -/
lemma exists_square_app_eq {m : SimplexCategoryᵒᵖ} (x : staircase.{u}.obj m) :
    ∃ n y, (square n).app _ y = x := by
  let S : staircase.{u}.Subcomplex := ⨆ n, Subcomplex.range (square n)
  let r : staircase.{u} ⟶ (S : SSet) := desc
    (fun n ↦ Subcomplex.lift (square n) (le_iSup (fun n ↦ Subcomplex.range (square n)) n))
    fun n ↦ Subtype.ext (square_app_one_one n)
  have hr : r ≫ S.ι = 𝟙 _ := hom_ext fun n ↦ by simp [r]
  have hx : x ∈ S.obj _ := by
    have h := congrArg (fun f ↦ f.app _ x) hr
    have h' : S.ι.app _ (r.app _ x) = x := h
    rw [← h']
    exact (r.app _ x).property
  rw [Subfunctor.iSup_obj, Set.mem_iUnion] at hx
  exact hx

/-- The staircase has a small set of simplices. -/
instance small_sigma : Small.{w} (Σ m : ℕ, staircase.{u} _⦋m⦌) := by
  have := small_sigma_stdSimplex.{w, u} 1
  have := small_sigma_tensorObj.{w} (X := (Δ[1] : SSet.{u})) (Y := Δ[1])
  let f (x : ℕ × Σ m : ℕ, (Δ[1] ⊗ Δ[1] : SSet.{u}) _⦋m⦌) : Σ m : ℕ, staircase.{u} _⦋m⦌ :=
    ⟨x.2.1, (square x.1).app _ x.2.2⟩
  refine small_of_surjective (f := f) ?_
  rintro ⟨m, x⟩
  obtain ⟨n, y, rfl⟩ := exists_square_app_eq x
  exact ⟨⟨n, m, y⟩, rfl⟩

/-- Families of diagrams on the staircase are equal when they agree on all squares. -/
lemma ihom_hom_ext {f g : Z ⟶ (ihom staircase.{u}).obj C}
    (h : ∀ n, f ≫ (pre (square n)).app C = g ≫ (pre (square n)).app C) : f = g := by
  apply (ihomSwapEquiv _ _ _).injective
  refine hom_ext fun n ↦ ?_
  rw [← ihomSwapEquiv_comp_pre_app, ← ihomSwapEquiv_comp_pre_app, h]

/-- The family of diagrams on the staircase given by a sequence of families of squares of which
each ends where the next one begins. -/
noncomputable def lift (f : ℕ → (Z ⟶ (ihom (Δ[1] ⊗ Δ[1])).obj C))
    (h : ∀ n, f n ≫ evalAt (square.pt 1 1) C = f (n + 1) ≫ evalAt (square.pt 0 0) C) :
    Z ⟶ (ihom staircase.{u}).obj C :=
  ihomSwapEquiv _ _ _ (desc (fun n ↦ ihomSwapEquiv _ _ _ (f n)) fun n ↦ by
    apply (ihomObj₀Equiv _ _).injective
    rw [ihomObj₀Equiv_ihomSwapEquiv_app, ihomObj₀Equiv_ihomSwapEquiv_app, h])

@[reassoc (attr := simp)]
lemma lift_pre (f : ℕ → (Z ⟶ (ihom (Δ[1] ⊗ Δ[1])).obj C))
    (h : ∀ n, f n ≫ evalAt (square.pt 1 1) C = f (n + 1) ≫ evalAt (square.pt 0 0) C) (n : ℕ) :
    lift f h ≫ (pre (square n)).app C = f n := by
  apply (ihomSwapEquiv _ _ _).injective
  rw [ihomSwapEquiv_comp_pre_app, lift, ← ihomSwapEquiv_symm, Equiv.symm_apply_apply, square_desc]

/-- The self-map of the staircase which sends the square `n` to the transpose of the square
`n + 1`. -/
noncomputable def shift : staircase.{u} ⟶ staircase.{u} :=
  desc (fun n ↦ (β_ _ _).hom ≫ square (n + 1)) fun n ↦ square_app_one_one (n + 1)

@[reassoc (attr := simp)]
lemma square_shift (n : ℕ) : square.{u} n ≫ shift = (β_ _ _).hom ≫ square (n + 1) :=
  square_desc _ _ _

end staircase

end SSet
