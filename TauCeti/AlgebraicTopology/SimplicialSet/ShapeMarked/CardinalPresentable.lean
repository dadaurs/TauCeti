/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.CardinalPresentable
public import TauCeti.AlgebraicTopology.SimplicialSet.ShapeMarked.Basic
import Mathlib.CategoryTheory.Presentable.Adjunction
import Mathlib.CategoryTheory.Presentable.Comma
import Mathlib.CategoryTheory.Presentable.Presheaf
import Mathlib.CategoryTheory.Presentable.Type

/-!
# Presentable simplicial sets with marked maps

Let `κ` be a regular cardinal and `T i` a small family of `κ`-presentable simplicial sets. The
category `SSet.ShapeMarked T` of simplicial sets with marked maps out of the shapes `T i` is
`κ`-accessible. If `κ` is uncountable, then a simplicial set with fewer than `κ` nondegenerate
simplices and fewer than `κ` marked maps is a `κ`-presentable object of it.
-/

public section

open CategoryTheory Limits Simplicial

universe w

namespace SSet.ShapeMarked

variable {κ : Cardinal.{w}} [Fact κ.IsRegular] {ι : Type w} {T : ι → SSet.{w}}
  [∀ i, IsCardinalPresentable (T i) κ]

instance isCardinalLocallyPresentable (κ : Cardinal.{w}) [Fact κ.IsRegular] :
    IsCardinalLocallyPresentable SSet.{w} κ :=
  inferInstanceAs (IsCardinalLocallyPresentable (SimplexCategoryᵒᵖ ⥤ Type w) κ)

variable (T κ) in
/-- For `κ`-presentable shapes, the category of simplicial sets with marked maps is
`κ`-accessible. -/
theorem isCardinalAccessibleCategory : IsCardinalAccessibleCategory (ShapeMarked T) κ :=
  Comma.isCardinalAccessibleCategory _ _ _

/-- A family of sets with fewer than `κ` elements in total is presentable. -/
private lemma isCardinalPresentable_of_hasCardinalLT_sigma (M : Discrete ι ⥤ Type w)
    (hM : HasCardinalLT (Σ i, M.obj ⟨i⟩) κ) : IsCardinalPresentable M κ := by
  refine .mk fun J _ _ F c hc ↦ ?_
  have := isFiltered_of_isCardinalFiltered J κ
  have hc' (i : ι) := isColimitOfPreserves ((evaluation _ _).obj ⟨i⟩) hc
  refine ⟨fun g ↦ ?_, fun j f g hfg ↦ ?_⟩
  · choose j y hy using fun x : Σ i, M.obj ⟨i⟩ ↦
      Types.jointly_surjective_of_isColimit (hc' x.1) (g.app ⟨x.1⟩ x.2)
    refine ⟨IsCardinalFiltered.max j hM, Discrete.natTrans fun ⟨i⟩ ↦ TypeCat.ofHom fun m ↦
      (F.map (IsCardinalFiltered.toMax j hM ⟨i, m⟩)).app ⟨i⟩ (y ⟨i, m⟩), ?_⟩
    ext ⟨i⟩ m
    refine Eq.trans ?_ (hy ⟨i, m⟩)
    exact ConcreteCategory.congr_hom
      (NatTrans.congr_app (c.w (IsCardinalFiltered.toMax j hM ⟨i, m⟩)) ⟨i⟩) (y ⟨i, m⟩)
  · choose k a ha using fun x : Σ i, M.obj ⟨i⟩ ↦
      (Types.FilteredColimit.isColimit_eq_iff' (hc' x.1) (f.app ⟨x.1⟩ x.2) (g.app ⟨x.1⟩ x.2)).1
        (ConcreteCategory.congr_hom (NatTrans.congr_app hfg ⟨x.1⟩) x.2)
    obtain ⟨l, b, d, hd⟩ := IsCardinalFiltered.wideSpan a hM
    refine ⟨l, d, ?_⟩
    ext ⟨i⟩ m
    have h := congrArg ((F.map (b ⟨i, m⟩)).app ⟨i⟩) (ha ⟨i, m⟩)
    have h' (m' : (F.obj j).obj ⟨i⟩) : (F.map (b ⟨i, m⟩)).app ⟨i⟩ ((F.map (a ⟨i, m⟩)).app ⟨i⟩ m') =
        (F.map d).app ⟨i⟩ m' := by
      rw [← hd ⟨i, m⟩, F.map_comp]
      rfl
    exact (h' _).symm.trans (h.trans (h' _))

/-- Let `κ` be an uncountable regular cardinal. A simplicial set with fewer than `κ` nondegenerate
simplices and fewer than `κ` marked maps is a `κ`-presentable object. -/
theorem isCardinalPresentable_of_hasCardinalLT (hκ : Cardinal.aleph0 < κ) (A : ShapeMarked T)
    (h : HasCardinalLT A.right.N κ) (h' : HasCardinalLT (Σ i, A.Label i) κ) :
    IsCardinalPresentable A κ :=
  have := SSet.isCardinalPresentable_of_hasCardinalLT hκ _ h
  have := isCardinalPresentable_of_hasCardinalLT_sigma _ h'
  Comma.isCardinalPresentable_mk A.hom

/-- A presentable family of sets has fewer than `κ` elements in total. -/
private lemma hasCardinalLT_sigma_of_isCardinalPresentable (M : Discrete ι ⥤ Type w)
    [IsCardinalPresentable M κ] : HasCardinalLT (Σ i, M.obj ⟨i⟩) κ := by
  have : (Functor.const (Discrete ι) : Type w ⥤ _).IsCardinalAccessible κ := inferInstance
  have := (colimConstAdj (J := Discrete ι) (C := Type w)).isCardinalPresentable_leftAdjoint_obj κ M
  have := (CategoryTheory.Types.isCardinalPresentable_iff κ).1 this
  let c : Cocone M :=
    { pt := Σ i, M.obj ⟨i⟩
      ι := Discrete.natTrans fun i ↦ TypeCat.ofHom fun m ↦ ⟨i.as, m⟩ }
  let f : colimit M ⟶ (Σ i, M.obj ⟨i⟩) := colimit.desc M c
  refine HasCardinalLT.of_surjective this f ?_
  rintro ⟨i, m⟩
  exact ⟨colimit.ι M ⟨i⟩ m, ConcreteCategory.congr_hom (colimit.ι_desc c ⟨i⟩) m⟩

/-- Let `κ` be an uncountable regular cardinal. A simplicial set with marked maps is a
`κ`-presentable object if and only if it has fewer than `κ` nondegenerate simplices and fewer than
`κ` marked maps. -/
theorem isCardinalPresentable_iff (hκ : Cardinal.aleph0 < κ) (A : ShapeMarked T) :
    IsCardinalPresentable A κ ↔
      HasCardinalLT A.right.N κ ∧ HasCardinalLT (Σ i, A.Label i) κ := by
  refine ⟨fun h ↦ ?_, fun h ↦ isCardinalPresentable_of_hasCardinalLT hκ A h.1 h.2⟩
  obtain ⟨h₁, h₂⟩ := (Comma.isCardinalPresentable_iff _ A).1 h
  exact ⟨(SSet.isCardinalPresentable_iff hκ _).1 h₂,
    hasCardinalLT_sigma_of_isCardinalPresentable A.left⟩

end SSet.ShapeMarked
