/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.HasLimits
public import TauCeti.AlgebraicTopology.Quasicategory.Isom
public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexReplacementFunctor
public import TauCeti.AlgebraicTopology.SimplicialSet.ShapeMarked.Cells
import TauCeti.AlgebraicTopology.Quasicategory.Arrow.Equivalences
import TauCeti.AlgebraicTopology.Quasicategory.EssentiallySmallColimit
import TauCeti.AlgebraicTopology.Quasicategory.IdempotentComplete.Completeness
import TauCeti.AlgebraicTopology.Quasicategory.LeftKanExtension.Comparison
import TauCeti.AlgebraicTopology.Quasicategory.LocallySmall.EssentiallySmall
import TauCeti.AlgebraicTopology.Quasicategory.SmallClosure
import TauCeti.AlgebraicTopology.Quasicategory.SmallColimit

/-!
# Functors on simplicial sets with marked maps that preserve cell attachments

A functor from the category of simplicial sets with marked maps to a quasicategory `D` preserves
cell attachments if it sends pushouts along monomorphisms and coproducts to colimits in `D`. A
natural transformation between two such functors is an equivalence at every object of finite
dimension if it is an equivalence at the cells, that is at the simplices without marked maps and at
the shapes with their universal marked map.

A functor that is a left Kan extension of its restriction to the cells preserves cell attachments,
and also directed colimits.

## Main definitions

* `SSet.ShapeMarked.PreservesCellAttachments`: the functors that preserve cell attachments.

## Main results

* `SSet.ShapeMarked.PreservesCellAttachments.mem_isom_of_hasDimensionLT`: the comparison of two
  functors that preserve cell attachments.
* `SSet.ShapeMarked.preservesCellAttachments_of_isColimit_pointwiseCocone`,
  `SSet.ShapeMarked.isColimitCocone_smallCocone_comp_of_isDirected`: left Kan extensions from the
  cells.
-/

public section

open CategoryTheory Limits Simplicial Opposite SSet CategoryTheory.nerve

universe w

attribute [local instance] uliftCategory

namespace CategoryTheory.nerve

variable {C : Type (w + 1)} [Category.{w} C] {W : Type w} [SmallCategory W]

lemma inl_smallCocone (H : WithTerminal W ⥤ C) : join.inl _ _ ≫ smallCocone H =
    nerveMap (ULift.downFunctor.{w, w, w + 1} ⋙ WithTerminal.incl ⋙ H) := by
  rw [smallCocone_eq, cocone_eq, inl_joinWithTerminal_assoc]
  rfl

lemma inr_smallCocone (H : WithTerminal W ⥤ C) :
    join.inr _ _ ≫ smallCocone H = const (nerveEquiv.symm (H.obj .star)) := by
  rw [smallCocone_eq, cocone_eq, inr_joinWithTerminal_assoc]
  exact (const_comp _ _).trans (congrArg const (nerveMap_app_nerveEquiv_symm _ _))

end CategoryTheory.nerve

namespace SSet.ShapeMarked

variable {ι : Type w} {T : ι → SSet.{w}} {D : SSet.{w + 1}}

/-- A functor from simplicial sets with marked maps to a quasicategory preserves cell attachments if
it sends pushouts along monomorphisms and coproducts to colimits. -/
structure PreservesCellAttachments (Φ : nerve (ShapeMarked T) ⟶ D) : Prop where
  /-- Pushouts along monomorphisms are sent to pushouts. -/
  span {H : WithTerminal SpanShape.{w} ⥤ ShapeMarked T} (hH : IsColimit (WithTerminal.toCocone H))
    (hm : IsMono (H.map (WithTerminal.incl.map (spanInit true)))) :
    IsColimitCocone (smallCocone H ≫ Φ)
  /-- Coproducts are sent to coproducts. -/
  sigma {I : Type w} {H : WithTerminal (Discrete I) ⥤ ShapeMarked T}
    (hH : IsColimit (WithTerminal.toCocone H)) : IsColimitCocone (smallCocone H ≫ Φ)

section Comparison

variable [Quasicategory D] {Θ : nerve (ShapeMarked T) ⟶ (ihom Δ[1]).obj D}

private lemma mem_isom_star {W : Type w} [SmallCategory W] (H : WithTerminal W ⥤ ShapeMarked T)
    (h : ∀ i : Δ[1] _⦋0⦌, IsColimitCocone (smallCocone H ≫ Θ ≫ evalAt i D))
    (hW : ∀ x, Θ.app (op ⦋0⦌) (nerveEquiv.symm (H.obj (.of x))) ∈ (isom D).obj (op ⦋0⦌)) :
    Θ.app (op ⦋0⦌) (nerveEquiv.symm (H.obj .star)) ∈ (isom D).obj (op ⦋0⦌) := by
  let c : (coslice (join.inl _ _ ≫ smallCocone H ≫ Θ)) _⦋0⦌ :=
    coslice.objEquiv.symm ⟨smallCocone H ≫ Θ, rfl⟩
  have hc₀ : (coslice.objEquiv c).val = smallCocone H ≫ Θ :=
    congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hc := mem_isom_of_forall_isColimit c (fun i ↦ ?_) fun k ↦ ?_
  · rw [coslice.π_app, hc₀, reassoc_of% inr_smallCocone] at hc
    exact ((congrArg SSet.yonedaEquiv (const_comp _ _)).trans (yonedaEquiv_const _)) ▸ hc
  · rw [← isColimitCocone_comp_iff, hc₀, Category.assoc]
    exact h i
  · obtain ⟨⟨x⟩, rfl⟩ := nerveEquiv.symm.surjective k
    rw [reassoc_of% inl_smallCocone]
    have hx := nerveMap_app_nerveEquiv_symm
      (ULift.downFunctor.{w, w, w + 1} ⋙ WithTerminal.incl ⋙ H) (ULift.up x)
    exact (congrArg (Θ.app (op ⦋0⦌)) hx) ▸ hW x

/-- **Comparison of functors that preserve cell attachments.** A natural transformation between
functors that preserve cell attachments is an equivalence at the objects of finite dimension if it
is an equivalence at the cells. -/
theorem PreservesCellAttachments.mem_isom_of_hasDimensionLT
    (h : ∀ i, PreservesCellAttachments (Θ ≫ evalAt (stdSimplex.obj₀Equiv.symm i) D))
    (hΘ : ∀ a, cells T a → Θ.app (op ⦋0⦌) (nerveEquiv.symm a) ∈ (isom D).obj (op ⦋0⦌))
    (M : ShapeMarked T) (n : ℕ) [M.right.HasDimensionLT n] (hT : ∀ i, (T i).HasDimensionLT n) :
    Θ.app (op ⦋0⦌) (nerveEquiv.symm M) ∈ (isom D).obj (op ⦋0⦌) := by
  have h' (i : Δ[1] _⦋0⦌) : PreservesCellAttachments (Θ ≫ evalAt i D) := by
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective i
    exact h i
  have hσ {I : Type w} {F : I → ShapeMarked T} (c : Cofan F)
      (hc : IsColimit c)
      (hF : ∀ i, Θ.app (op ⦋0⦌) (nerveEquiv.symm (F i)) ∈ (isom D).obj (op ⦋0⦌)) :
      Θ.app (op ⦋0⦌) (nerveEquiv.symm c.pt) ∈ (isom D).obj (op ⦋0⦌) :=
    mem_isom_star (WithTerminal.ofCocone c)
      (fun i ↦ (h' i).sigma (WithTerminal.isColimitToCoconeOfCocone hc)) fun i ↦ hF i.as
  have hX : IsCellClosed (T := T) fun M ↦
      Θ.app (op ⦋0⦌) (nerveEquiv.symm M) ∈ (isom D).obj (op ⦋0⦌) :=
    { isClosedUnderIsomorphisms := ⟨fun {M N} e hM ↦
        hσ (I := PUnit) (F := fun _ ↦ M) (Cofan.mk N fun _ ↦ e.hom)
          { desc s := e.inv ≫ s.ι.app ⟨⟨⟩⟩
            fac _ _ := e.hom_inv_id_assoc _
            uniq s m hm := (Iso.eq_inv_comp e).2 (hm ⟨⟨⟩⟩) } fun _ ↦ hM⟩
      stdSimplex n := hΘ _ (.stdSimplex n)
      shape i := hΘ _ (.shape i)
      sigma F hF := hσ _ (coproductIsCoproduct F) hF
      pushout {A B C P t l r b} hp hl hA hB hC := by
        refine mem_isom_star (WithTerminal.ofIsPushout.{w} hp.flip) (fun i ↦ (h' i).span
          (WithTerminal.isColimitToCoconeOfIsPushout hp.flip) hl) fun x ↦ ?_
        rcases x with _ | ⟨_ | _⟩
        exacts [hA, hC, hB] }
  exact hX.of_hasDimensionLT hT M

end Comparison

section LeftKanExtension

variable [Quasicategory D] [HasColimitsOfSize.{w, w + 1} D] {Φ : nerve (ShapeMarked T) ⟶ D}
  (hΦ : ∀ b, coslice.IsColimit _ (leftComma.pointwiseCocone
    ((nerve (ShapeMarked T)).fullEnhancedSubcategory fun M ↦ cells T (nerveEquiv M)).ι b Φ))

omit [Quasicategory D] in
private lemma exists_isColimit_nerveMap_comp {W : Type w} [SmallCategory W]
    (H : ULift.{w + 1} W ⥤ ShapeMarked T) : ∃ c, coslice.IsColimit (nerveMap H ≫ Φ) c := by
  have : Small.{w} (Σ n : ℕ, (nerve (ULift.{w + 1} W)) _⦋n⦌) := by
    have (n : ℕ) : Small.{w} ((nerve (ULift.{w + 1} W)) _⦋n⦌) :=
      ⟨Fin (n + 1) ⥤ W, ⟨
        { toFun G := (show Fin (n + 1) ⥤ ULift.{w + 1} W from G) ⋙ ULift.downFunctor.{w, w, w + 1}
          invFun G := show Fin (n + 1) ⥤ ULift.{w + 1} W from G ⋙ ULift.upFunctor.{w, w, w + 1}
          left_inv _ := rfl
          right_inv _ := rfl }⟩⟩
    infer_instance
  exact HasColimitsOfSize.exists_isColimit_of_small.{w, w + 1} _

include hΦ

/-- **Left Kan extensions from the cells preserve cell attachments.** -/
theorem preservesCellAttachments_of_isColimit_pointwiseCocone : PreservesCellAttachments Φ where
  span {H} hH hm := by
    have hs := WithTerminal.isPushout_of_isColimit_toCocone hH
    have hP (a) (ha : cells T a) := by
      have := ha.preservesColimitsOfSize
      exact hs.map (coyoneda.obj (op a))
    have (a b : ULift.{w + 1} SpanShape.{w}) : Subsingleton (a ⟶ b) :=
      inferInstanceAs (Subsingleton (a.down ⟶ b.down))
    rw [smallCocone_eq]
    refine isColimitCocone_cocone_comp_of_isPushout (n := ⟨spanNone⟩) (b := ⟨spanSome true⟩)
      (d := ⟨spanSome false⟩) hΦ _ (exists_isColimit_nerveMap_comp _) (spanInit true)
      (spanInit false) ?_ ?_ ?_ ?_ ?_ (fun a ha ↦ ha.injective_of_isMono _ hm) hP
    · rintro ⟨_ | ⟨_ | _⟩⟩
      exacts [.inl rfl, .inr (.inr rfl), .inr (.inl rfl)]
    all_goals
      refine ⟨fun f ↦ ?_⟩
      have f' : WidePushoutShape.Hom _ _ := f
      cases f'
  sigma {I H} hH := by
    have : IsDiscrete (ULift.{w + 1} (Discrete I)) :=
      { subsingleton _ _ := ⟨fun _ _ ↦ Subsingleton.elim (α := (_ : Discrete I) ⟶ _) _ _⟩
        eq_of_hom f := ULift.down_injective (Discrete.ext (Discrete.eq_of_hom f)) }
    rw [smallCocone_eq]
    refine isColimitCocone_cocone_comp_of_existsUnique hΦ _ (exists_isColimit_nerveMap_comp _)
      fun {a} y ha ↦ ?_
    have := ha.preservesColimitsOfSize
    let hc := (IsColimit.precomposeInvEquiv Discrete.natIsoFunctor
      ((coyoneda.obj (op a)).mapCocone (WithTerminal.toCocone H))).symm
        (isColimitOfPreserves (coyoneda.obj (op a)) hH)
    obtain ⟨i, z, hz⟩ := Cofan.inj_jointly_surjective_of_isColimit hc y
    refine ⟨⟨⟨⟨i⟩⟩, z⟩, ?_, ?_⟩
    · exact hz
    · rintro ⟨⟨⟨j⟩⟩, z'⟩ hz'
      obtain rfl := Cofan.eq_of_inj_apply_eq_of_isColimit hc z' z (hz'.trans hz.symm)
      exact congrArg _ (Cofan.inj_injective_of_isColimit hc _ (hz'.trans hz.symm))

/-- **Left Kan extensions from the cells preserve directed colimits.** -/
theorem isColimitCocone_smallCocone_comp_of_isDirected {J : Type w} [Preorder J]
    [IsDirectedOrder J] [Nonempty J] {H : WithTerminal J ⥤ ShapeMarked T}
    (hH : IsColimit (WithTerminal.toCocone H)) : IsColimitCocone (smallCocone H ≫ Φ) := by
  let e := ULift.equivalence.{w, w, w + 1} (C := J)
  have (a b : ULift.{w + 1} J) : Subsingleton (a ⟶ b) :=
    inferInstanceAs (Subsingleton (a.down ⟶ b.down))
  have : IsFiltered (ULift.{w + 1} J) := .of_equivalence e
  rw [smallCocone_eq]
  refine isColimitCocone_cocone_comp_of_isFiltered hΦ _ (exists_isColimit_nerveMap_comp _)
    fun a ha ↦ ?_
  have := ha.preservesColimitsOfSize
  exact ⟨(isColimitOfPreserves (coyoneda.obj (op a)) hH).whiskerEquivalence e.symm⟩

omit hΦ

/-- The comma quasicategories of the full subcategory of cells have colimits. -/
theorem exists_isColimit_leftComma_cells (F : ((nerve (ShapeMarked T)).fullEnhancedSubcategory
      fun M ↦ cells T (nerveEquiv M) : SSet) ⟶ D) (M : (nerve (ShapeMarked T)) _⦋0⦌) :
    ∃ c, coslice.IsColimit (leftComma.π ((nerve (ShapeMarked T)).fullEnhancedSubcategory
      fun M ↦ cells T (nerveEquiv M)).ι M ≫ F) c := by
  let S : Set ((nerve (ShapeMarked T)) _⦋0⦌) := {M | cells T (nerveEquiv M)}
  have : Small.{w} S := small_of_injective (β := Subtype (cells T))
    (f := fun M ↦ ⟨nerveEquiv M.val, M.property⟩) fun M N h ↦
      Subtype.ext (nerveEquiv.injective (congrArg Subtype.val h))
  have := isLocallySmall_fullEnhancedSubcategory.{w} (nerve (ShapeMarked T)) (· ∈ S)
  have := essentiallySmall_homotopyCategory_fullEnhancedSubcategory.{w, w + 1} S
  exact HasColimitsOfSize.exists_isColimit_of_essentiallySmall.{w, w + 1}
    (leftComma.π ((nerve (ShapeMarked T)).fullEnhancedSubcategory (· ∈ S)).ι M ≫ F)

/-- **The comparison with the left Kan extension from the cells.** Let `Γ` be a functor from the
simplicial sets with marked maps to a cocomplete quasicategory. There is a natural transformation to
`Γ` from a left Kan extension of the restriction of `Γ` to the cells. If `Γ` preserves cell
attachments, then this transformation is an equivalence at every object of finite dimension. -/
theorem exists_arrow_leftKanExtension_cells (Γ : nerve (ShapeMarked T) ⟶ D) :
    ∃ Θ : nerve (ShapeMarked T) ⟶ (ihom Δ[1]).obj D,
      Θ ≫ evalAt (stdSimplex.obj₀Equiv.symm 1) D = Γ ∧
      (∀ b, coslice.IsColimit _ (leftComma.pointwiseCocone
        ((nerve (ShapeMarked T)).fullEnhancedSubcategory
        fun M ↦ cells T (nerveEquiv M)).ι b (Θ ≫ evalAt (stdSimplex.obj₀Equiv.symm 0) D))) ∧
      (∀ a, cells T a → Θ.app (op ⦋0⦌) (nerveEquiv.symm a) ∈ (isom D).obj (op ⦋0⦌)) ∧
      (PreservesCellAttachments Γ → ∀ (n : ℕ) (M : ShapeMarked T) [M.right.HasDimensionLT n],
        (∀ i, (T i).HasDimensionLT n) →
          Θ.app (op ⦋0⦌) (nerveEquiv.symm M) ∈ (isom D).obj (op ⦋0⦌)) := by
  obtain ⟨Θ, h₁, h₂, h₃⟩ := exists_arrow_leftKanExtension
    (fun M : (nerve (ShapeMarked T)) _⦋0⦌ ↦ cells T (nerveEquiv M)) Γ
      fun b _ ↦ exists_isColimit_leftComma_cells _ b
  refine ⟨Θ, h₁, h₃, fun a ha ↦ h₂ _ ha, fun hΓ n M _ hT ↦
    PreservesCellAttachments.mem_isom_of_hasDimensionLT (fun i ↦ ?_) (fun a ha ↦ h₂ _ ha) M n hT⟩
  fin_cases i
  · exact preservesCellAttachments_of_isColimit_pointwiseCocone h₃
  · exact h₁.symm ▸ hΓ

end LeftKanExtension

end SSet.ShapeMarked
