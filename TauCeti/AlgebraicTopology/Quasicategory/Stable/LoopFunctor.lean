/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Stable.FiberFamily
public import TauCeti.AlgebraicTopology.Quasicategory.CategoricalEquivalence.Postcomposition
public import TauCeti.AlgebraicTopology.SimplicialSet.InternalHom.Exchange

/-!
# Loop squares in functor quasicategories

Fibre squares and loop squares in a functor quasicategory `Fun(K, C)` are detected pointwise. Hence
a family of loop squares in `C` parametrized by `K` is a loop square in `Fun(K, C)`, and if looping
is an equivalence of `C`, then it is an equivalence of `Fun(K, C)`.

## Main definitions

* `SSet.IsCatEquiv`: categorical equivalences of quasicategories, for maps of simplicial sets.
* `SSet.loopSquares.ofIhom`: the functor from families of loop squares to loop squares of families.

## Main results

* `SSet.IsFiberSq.of_forall_evalAt`, `SSet.IsLoopSq.of_forall_evalAt`: pointwise detection.
* `SSet.loopSquares.isCatEquiv_loop_ihom`: looping is an equivalence of `Fun(K, C)` if it is one
  of `C`.
-/

public section

universe u

open CategoryTheory Limits Simplicial MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open Opposite MorphismProperty

namespace SSet

variable {K C D : SSet.{u}}

/-- A map between quasicategories is a *categorical equivalence* if it underlies an equivalence in
the bicategory of quasicategories. This is `SSet.QCat.IsCategoricalEquivalence` for a map of
simplicial sets. -/
abbrev IsCatEquiv [Quasicategory C] [Quasicategory D] (f : C ⟶ D) : Prop :=
  QCat.IsCategoricalEquivalence (X := ⟨C, inferInstance⟩) (Y := ⟨D, inferInstance⟩)
    (ObjectProperty.homMk f)

namespace IsCatEquiv

variable {E : SSet.{u}} [Quasicategory C] [Quasicategory D] [Quasicategory E] {f : C ⟶ D}
  {g : D ⟶ E}

/-- Trivial fibrations are categorical equivalences. -/
lemma of_rlp (hf : (monomorphisms SSet.{u}).rlp f) : IsCatEquiv f :=
  QCat.IsCategoricalEquivalence.of_rlp_monomorphisms (X := ⟨C, inferInstance⟩)
    (Y := ⟨D, inferInstance⟩) (p := ObjectProperty.homMk f) hf

/-- Categorical equivalences compose. -/
lemma comp (hf : IsCatEquiv f) (hg : IsCatEquiv g) : IsCatEquiv (f ≫ g) :=
  QCat.IsCategoricalEquivalence.comp hf hg

/-- If `f` and `f ≫ g` are categorical equivalences, then so is `g`. -/
lemma of_comp_left (hf : IsCatEquiv f) (hfg : IsCatEquiv (f ≫ g)) : IsCatEquiv g :=
  QCat.IsCategoricalEquivalence.of_comp_left (X := ⟨C, inferInstance⟩) (Y := ⟨D, inferInstance⟩)
    (Z := ⟨E, inferInstance⟩) (f := ObjectProperty.homMk f)
    (g := ObjectProperty.homMk g) hf hfg

/-- If `g` and `f ≫ g` are categorical equivalences, then so is `f`. -/
lemma of_comp_right (hg : IsCatEquiv g) (hfg : IsCatEquiv (f ≫ g)) : IsCatEquiv f :=
  QCat.IsCategoricalEquivalence.of_comp_right (X := ⟨C, inferInstance⟩) (Y := ⟨D, inferInstance⟩)
    (Z := ⟨E, inferInstance⟩) (f := ObjectProperty.homMk f)
    (g := ObjectProperty.homMk g) hg hfg

/-- Postcomposition with a categorical equivalence is one of functor quasicategories. -/
lemma ihom_map (hf : IsCatEquiv f) (K : SSet.{u}) : IsCatEquiv ((ihom K).map f) :=
  QCat.IsCategoricalEquivalence.ihom_map hf K

omit [Quasicategory D] [Quasicategory E] in
variable (C) in
lemma id : IsCatEquiv (𝟙 C) :=
  QCat.IsCategoricalEquivalence.id ⟨C, inferInstance⟩

/-- Categorical equivalences have the two-out-of-six property. -/
lemma of_comp_of_comp {F : SSet.{u}} [Quasicategory F] {h : E ⟶ F}
    (hfg : IsCatEquiv (f ≫ g)) (hgh : IsCatEquiv (g ≫ h)) : IsCatEquiv g :=
  QCat.IsCategoricalEquivalence.of_comp_of_comp (W := ⟨C, inferInstance⟩) (X := ⟨D, inferInstance⟩)
    (Y := ⟨E, inferInstance⟩) (Z := ⟨F, inferInstance⟩) (f := ObjectProperty.homMk f)
    (g := ObjectProperty.homMk g) (h := ObjectProperty.homMk h) hfg hgh

end IsCatEquiv

/-- The vertices of the image of a square. -/
@[simp]
lemma square.vertex_comp (τ : Δ[1] ⊗ Δ[1] ⟶ C) (f : C ⟶ D) (a b : Fin 2) :
    square.vertex (τ ≫ f) a b = f.app _ (square.vertex τ a b) := by
  rw [square.vertex_def, square.vertex_def, ← Category.assoc, yonedaEquiv_comp]

variable [Quasicategory C]

/-- Fibre squares in functor quasicategories are detected pointwise. -/
lemma IsFiberSq.of_forall_evalAt {τ : Δ[1] ⊗ Δ[1] ⟶ (ihom K).obj C}
    (h : ∀ k : K _⦋0⦌, IsFiberSq (τ ≫ evalAt k C)) : IsFiberSq τ where
  isZeroVertex := isZeroVertex_of_forall_evalAt fun k ↦ by
    simpa using (h k).isZeroVertex
  isPullbackSquare := (isPullbackSquare_iff _).2 (slice.isLimit_of_forall_evalAt _ fun k ↦
    (isPullbackSquare_comp_iff_isLimit _ _).1 (h k).isPullbackSquare)

/-- Loop squares in functor quasicategories are detected pointwise. -/
lemma IsLoopSq.of_forall_evalAt {τ : Δ[1] ⊗ Δ[1] ⟶ (ihom K).obj C}
    (h : ∀ k : K _⦋0⦌, IsLoopSq (τ ≫ evalAt k C)) : IsLoopSq τ where
  toIsFiberSq := .of_forall_evalAt fun k ↦ (h k).toIsFiberSq
  isZeroVertex' := isZeroVertex_of_forall_evalAt fun k ↦ by
    simpa using (h k).isZeroVertex'

omit [Quasicategory C] in
/-- Exchanging the variables and evaluating at `x` is postcomposition with evaluation at `x`. -/
@[reassoc]
lemma ihomCompIhomIso_hom_app_evalAt {L : SSet.{u}} (x : L _⦋0⦌) :
    dsimp% (ihomCompIhomIso L K).hom.app C ≫ evalAt x ((ihom K).obj C) =
      (ihom K).map (evalAt x C) := by
  rw [ihomCompIhomIso_hom_app]
  refine (curry_evalAt x _).trans ?_
  rw [← curry_natural_left, ← curry_uncurry ((ihom K).map (evalAt x C)), uncurry_eq,
    ihom.ev_naturality]
  have h : K ◁ lift (const x) (𝟙 ((ihom K).obj ((ihom L).obj C))) ≫
      (α_ K L _).inv ≫ (β_ K L).hom ▷ _ ≫ (α_ L K _).hom =
        lift (const x) (𝟙 _) := by
    ext : 1 <;> [skip; ext : 1] <;> simp
  congr 1
  rw [reassoc_of% h]
  refine (lift_whiskerLeft_assoc _ _ _ _).trans ?_
  rw [evalAt_eq x, comp_lift_assoc, comp_const]
  exact congrArg (· ≫ _) (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp))

namespace loopSquares

variable (K C) in
/-- A family of loop squares, as a loop square of families. -/
noncomputable def ofIhom : (ihom K).obj (loopSquares C : SSet) ⟶
    (loopSquares ((ihom K).obj C) : SSet) :=
  lift ((ihom K).map (loopSquares C).ι ≫ (ihomCompIhomIso (Δ[1] ⊗ Δ[1]) K).hom.app C) fun z ↦ by
    obtain ⟨g, rfl⟩ := (ihomObj₀Equiv _ _).symm.surjective z
    refine .of_forall_evalAt fun k ↦ ?_
    have h : ((ihom K).map (loopSquares C).ι).app _ ((ihomObj₀Equiv _ _).symm g) =
        (ihomObj₀Equiv _ _).symm (g ≫ (loopSquares C).ι) :=
      (ihomObj₀Equiv _ _).injective (by
        rw [ihomObj₀Equiv_ihom_map_app, Equiv.apply_symm_apply, Equiv.apply_symm_apply])
    rw [NatTrans.comp_app_apply, h, ihomCompIhomIso_hom_app_ihomObj₀Equiv_symm,
      Equiv.apply_symm_apply, ihomSwapEquiv_evalAt]
    exact (mem_iff _).1 (g.app _ k).property

/-- The pointwise loop square of a family of vertices has this family as its vertex `(1, 1)`. -/
lemma ofIhom_base : ofIhom K C ≫ base ((ihom K).obj C) = (ihom K).map (base C) := by
  rw [ofIhom, base_def, lift_ι_assoc, Category.assoc]
  refine (congrArg (_ ≫ ·) (ihomCompIhomIso_hom_app_evalAt _)).trans ?_
  rw [← Functor.map_comp, base_def]

/-- The loop object of a family of vertices is formed pointwise. -/
lemma ofIhom_loop : ofIhom K C ≫ loop ((ihom K).obj C) = (ihom K).map (loop C) := by
  rw [ofIhom, loop_def, lift_ι_assoc, Category.assoc]
  refine (congrArg (_ ≫ ·) (ihomCompIhomIso_hom_app_evalAt _)).trans ?_
  rw [← Functor.map_comp, loop_def]

/-- **Loops in functor quasicategories.** If looping is an equivalence in `C`, then it is an
equivalence in `Fun(K, C)`. -/
theorem isCatEquiv_loop_ihom (h₀ : C.HasZeroVertex)
    (hC : ∀ q : (Λ[2, 2] : SSet.{u}) ⟶ C, ∃ c, slice.IsLimit q c)
    (hb : (monomorphisms SSet.{u}).rlp (base ((ihom K).obj C)))
    (h : IsCatEquiv (loop C)) : IsCatEquiv (loop ((ihom K).obj C)) := by
  have h₁ : IsCatEquiv (ofIhom K C ≫ base ((ihom K).obj C)) := by
    rw [ofIhom_base]
    exact (IsCatEquiv.of_rlp (rlp_base h₀ hC)).ihom_map K
  have h₂ : IsCatEquiv (ofIhom K C) := (IsCatEquiv.of_rlp hb).of_comp_right h₁
  have h₃ : IsCatEquiv (ofIhom K C ≫ loop ((ihom K).obj C)) := by
    rw [ofIhom_loop]
    exact h.ihom_map K
  exact h₂.of_comp_left h₃

end loopSquares

end SSet
