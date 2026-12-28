/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.EquivalentFunctors
public import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.SmallColimit
public import TauCeti.AlgebraicTopology.Quasicategory.LeftKanExtension.ShapeMarked
import TauCeti.AlgebraicTopology.Quasicategory.LeftKanExtension.Restriction
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.CompactExtension
import TauCeti.AlgebraicTopology.Quasicategory.SmallColimit
import TauCeti.AlgebraicTopology.SimplicialSet.CardinalPresentable
import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.SliceIso
import TauCeti.AlgebraicTopology.SimplicialSet.ShapeMarked.CellsCardinality

/-!
# Left Kan extensions from the cells and compact objects

Let `T` be a family of fewer than `κ` simplicial sets which are `κ`-presentable, for an uncountable
regular cardinal `κ`. A left Kan extension from the cells of the simplicial sets with marked maps
sends the `κ`-presentable objects to `κ`-compact objects, if it sends the cells to `κ`-compact
objects.

## Main results

* `SSet.ShapeMarked.isCardinalCompact_app_of_cells`: compact values.
* `SSet.ShapeMarked.exists_leftKanExtension_cells`, `SSet.ShapeMarked.equivalentFunctors_of_cells`,
  `SSet.ShapeMarked.isColimit_pointwiseCocone_cells_comp`: existence, uniqueness and stability of
  left Kan extensions from the cells.

-/

public section

open CategoryTheory Limits Simplicial Opposite CategoryTheory.nerve

universe w

namespace SSet.ShapeMarked

variable {ι : Type w} {T : ι → SSet.{w}}

variable (T) in
/-- The full subcategory of the cells in the nerve of the simplicial sets with marked maps. -/
abbrev cellsNerve : (nerve (ShapeMarked T)).Subcomplex :=
  (nerve (ShapeMarked T)).fullEnhancedSubcategory fun M ↦ cells T (nerveEquiv M)

private lemma cells_obj_of_mem {n : ℕ} {x : (nerve (ShapeMarked T)) _⦋n⦌}
    (hx : x ∈ (cellsNerve T).obj (op ⦋n⦌)) (i : Fin (n + 1)) :
    cells T ((x : ComposableArrows (ShapeMarked T) n).obj i) :=
  (mem_fullEnhancedSubcategory_obj_iff_forall_fin _ _).1 hx i

/-- The simplices of the comma simplicial set of the cells over an object are chains of cells over
this object. -/
private lemma exists_injective_leftComma (M : ShapeMarked T) (n : ℕ) :
    ∃ f : (leftComma (cellsNerve T).ι (nerveEquiv.symm M)) _⦋n⦌ →
      {F : ComposableArrows (Over M) n // ∀ i, cells T (F.obj i).left}, Function.Injective f := by
  let j := leftComma.toSlice (cellsNerve T).ι (nerveEquiv.symm M) ≫ (sliceIso.{w, w + 1} M).inv
  have hj : j ≫ nerveMap (Over.forget M) = leftComma.π _ _ ≫ (cellsNerve T).ι := by
    rw [← sliceIso_hom_comp_π.{w, w + 1}, Category.assoc, Iso.inv_hom_id_assoc]
    exact (leftComma.isPullback _ _).w.symm
  have : Mono (leftComma.toSlice (cellsNerve T).ι (nerveEquiv.symm M)) :=
    (MorphismProperty.monomorphisms SSet).of_isPullback (leftComma.isPullback _ _)
      (MorphismProperty.monomorphisms.infer_property _)
  have : Mono j := mono_comp _ _
  refine ⟨fun x ↦ ⟨j.app _ x, fun i ↦ ?_⟩, fun x y h ↦ ?_⟩
  · have h := congr(($hj).app _ x)
    have h' : ((j.app _ x : ComposableArrows (Over M) n).obj i).left =
      (((leftComma.π (cellsNerve T).ι (nerveEquiv.symm M)).app _ x).val :
        ComposableArrows (ShapeMarked T) n).obj i :=
      congrArg (fun G : ComposableArrows (ShapeMarked T) n ↦ G.obj i) h
    rw [h']
    exact cells_obj_of_mem ((leftComma.π (cellsNerve T).ι _).app _ x).property i
  · exact (mono_iff_injective (j.app (op ⦋n⦌))).1 inferInstance (congrArg Subtype.val h)

variable {κ : Cardinal.{w}} [Fact κ.IsRegular] (hκ : Cardinal.aleph0 < κ) (hι : HasCardinalLT ι κ)
  [∀ i, IsCardinalPresentable (T i) κ]

include hκ in
omit [∀ i, IsCardinalPresentable (T i) κ] in
private lemma hasCardinalLT_sigma_nat {X : ℕ → Type (w + 1)} (hX : ∀ n, HasCardinalLT (X n) κ) :
    HasCardinalLT (Σ n, X n) κ := by
  refine hasCardinalLT_sigma _ κ ?_ hX
  rw [HasCardinalLT, Cardinal.mk_nat, Cardinal.lift_aleph0, ← Cardinal.lift_aleph0.{0, w},
    Cardinal.lift_lt]
  exact hκ

omit [∀ i, IsCardinalPresentable (T i) κ] in
/-- The cells are presentable. -/
lemma cells.isCardinalPresentable {a : ShapeMarked T} (ha : cells T a) :
    IsCardinalPresentable a κ :=
  have := ha.preservesColimitsOfSize
  ⟨fun _ _ _ ↦ inferInstance⟩

include hκ hι

/-- There are fewer than `κ` simplices in the nerve of the category of cells. -/
theorem hasCardinalLT_N_cellsNerve : HasCardinalLT (cellsNerve T : SSet).N κ := by
  refine (hasCardinalLT_N_iff hκ _).2 (hasCardinalLT_sigma_nat hκ fun n ↦ ?_)
  refine (nerve.hasCardinalLT_simplices (cells T) (hasCardinalLT_cells hκ hι) (fun a b ha hb ↦
    have := hb.isCardinalPresentable (κ := κ)
    ha.hasCardinalLT_hom hκ b) n).of_injective 
      (fun x ↦ ⟨x.val, cells_obj_of_mem x.property⟩) fun x y h ↦ ?_
  have h' := congrArg Subtype.val h
  exact Subtype.ext h'

/-- The comma simplicial set of the cells over a `κ`-presentable object has fewer than `κ`
simplices. -/
theorem hasCardinalLT_N_leftComma_cellsNerve (M : ShapeMarked T) [IsCardinalPresentable M κ] :
    HasCardinalLT (leftComma (cellsNerve T).ι (nerveEquiv.symm M)).N κ := by
  refine (hasCardinalLT_N_iff hκ _).2 (hasCardinalLT_sigma_nat hκ fun n ↦ ?_)
  obtain ⟨f, hf⟩ := exists_injective_leftComma M n
  refine (nerve.hasCardinalLT_simplices (fun y : Over M ↦ cells T y.left) ?_ (fun y z hy hz ↦
    have := hz.isCardinalPresentable (κ := κ)
    (hy.hasCardinalLT_hom hκ z.left).of_injective (fun f : y ⟶ z ↦ f.left) fun _ _ h ↦
      Over.OverMorphism.ext h) n).of_injective f hf
  exact (hasCardinalLT_sigma (fun a : {a // cells T a} ↦ a.val ⟶ M) κ
    (hasCardinalLT_cells hκ hι) fun a ↦ a.property.hasCardinalLT_hom hκ M).of_surjective
      (fun x ↦ ⟨Over.mk x.2, x.1.property⟩) fun y ↦ ⟨⟨⟨_, y.property⟩, y.val.hom⟩, rfl⟩

/-- **Compact values of left Kan extensions from the cells.** A left Kan extension from the cells
with `κ`-compact values at the cells has `κ`-compact values at all `κ`-presentable objects. -/
theorem isCardinalCompact_app_of_cells {D : SSet.{w + 1}} [Quasicategory D]
    [D.HasCardinalFilteredColimits κ] {Φ : nerve (ShapeMarked T) ⟶ D}
    (hΦ : ∀ b, coslice.IsColimit _ (leftComma.pointwiseCocone (cellsNerve T).ι b Φ))
    (hc : ∀ a, cells T a → IsCardinalCompact (Φ.app _ (nerveEquiv.symm a)) κ)
    (M : ShapeMarked T) [IsCardinalPresentable M κ] :
    IsCardinalCompact (Φ.app _ (nerveEquiv.symm M)) κ := by
  refine (congrArg (IsCardinalCompact · κ) (leftComma.π_pointwiseCocone (cellsNerve T).ι
    (nerveEquiv.symm M) Φ)).mp ?_
  refine IsCardinalCompact.of_isColimit (hasCardinalLT_N_leftComma_cellsNerve hκ hι M)
    (fun y ↦ ?_) (hΦ _)
  let z := (leftComma.π (cellsNerve T).ι (nerveEquiv.symm M)).app _ y
  exact (congrArg (fun a ↦ IsCardinalCompact (Φ.app (op ⦋0⦌) a) κ)
    (nerveEquiv.symm_apply_apply z.val)).mp
      (hc _ ((mem_fullEnhancedSubcategory_obj_zero_iff _ _).1 z.property))

/-- The nerve of the category of cells is the universe lift of a small simplicial set. -/
theorem exists_iso_cellsNerve : ∃ N : SSet.{w}, HasCardinalLT N.N κ ∧
    Nonempty (SSet.uliftFunctor.{w + 1}.obj N ≅ (cellsNerve T : SSet)) := by
  have h := hasCardinalLT_N_cellsNerve (T := T) hκ hι
  have : Small.{w} (Σ n : ℕ, (cellsNerve T : SSet) _⦋n⦌) := ((hasCardinalLT_N_iff hκ _).1 h).small
  obtain ⟨N, ⟨a⟩⟩ := SSet.exists_iso_uliftFunctor_obj.{w, w + 1} (cellsNerve T : SSet)
  exact ⟨N, (hasCardinalLT_N_uliftFunctor_iff.{w, w, w + 1} hκ N).1
    ((hasCardinalLT_N_iff_of_iso a).2 h), ⟨a⟩⟩

omit hκ hι

section Colimits

variable {D E : SSet.{w + 1}} [Quasicategory D] [Quasicategory E]

omit [Quasicategory D] [Quasicategory E] in
/-- Left Kan extensions from the cells are stable under functors that preserve small colimits. -/
theorem isColimit_pointwiseCocone_cells_comp {Φ : nerve (ShapeMarked T) ⟶ D}
    (hΦ : ∀ b, coslice.IsColimit _ (leftComma.pointwiseCocone (cellsNerve T).ι b Φ)) (ψ : D ⟶ E)
    [PreservesColimitsOfSize.{w, w + 1} ψ] (b) :
    coslice.IsColimit _ (leftComma.pointwiseCocone (cellsNerve T).ι b (Φ ≫ ψ)) := by
  have (n : ℕ) : Small.{w} ((leftComma (cellsNerve T).ι b) _⦋n⦌) := by
    obtain ⟨M, rfl⟩ := nerveEquiv.symm.surjective b
    obtain ⟨f, hf⟩ := exists_injective_leftComma M n
    have : Small.{w} {y : Over M // cells T y.left} :=
      small_of_surjective (α := Σ a : {a // cells T a}, (a.val ⟶ M))
        (f := fun x ↦ ⟨Over.mk x.2, x.1.property⟩) fun y ↦ ⟨⟨⟨_, y.property⟩, y.val.hom⟩, rfl⟩
    have := nerve.small_simplices (fun y : Over M ↦ cells T y.left) (fun y z _ _ ↦
      small_of_injective (f := fun f : y ⟶ z ↦ f.left) fun _ _ h ↦ Over.OverMorphism.ext h) n
    exact small_of_injective hf
  refine (PreservesColimitsOfSize.isColimit_map_of_small.{w, w + 1} ψ (Category.id_comp _)
    (hΦ b)).of_val_eq ?_
  rw [coslice.objEquiv_map_app_coe, leftComma.objEquiv_pointwiseCocone_coe,
    leftComma.objEquiv_pointwiseCocone_coe, join.map_id, Category.id_comp, Category.assoc]

/-- Left Kan extensions from the cells are determined by their restrictions to the cells. -/
theorem equivalentFunctors_of_cells {Φ Φ' : nerve (ShapeMarked T) ⟶ D}
    (hΦ : ∀ b, coslice.IsColimit _ (leftComma.pointwiseCocone (cellsNerve T).ι b Φ))
    (hΦ' : ∀ b, coslice.IsColimit _ (leftComma.pointwiseCocone (cellsNerve T).ι b Φ'))
    (h : EquivalentFunctors ((cellsNerve T).ι ≫ Φ) ((cellsNerve T).ι ≫ Φ')) :
    EquivalentFunctors Φ Φ' := by
  have hv (Φ : nerve (ShapeMarked T) ⟶ D)
      (hΦ : ∀ b, coslice.IsColimit _ (leftComma.pointwiseCocone (cellsNerve T).ι b Φ)) :
      ∃ v : (leftKanExtensions D (cellsNerve T).ι : SSet) _⦋0⦌,
        (leftKanExtensions D (cellsNerve T).ι).ι.app _ v = (ihomObj₀Equiv _ _).symm Φ ∧
        (leftKanExtendable D (cellsNerve T).ι).ι.app _
          ((leftKanExtensions.restriction D (cellsNerve T).ι).app _ v) =
            (ihomObj₀Equiv _ _).symm ((cellsNerve T).ι ≫ Φ) := by
    refine ⟨⟨_, mem_leftKanExtensions_iff.2 hΦ⟩, rfl, ?_⟩
    rw [← NatTrans.comp_app_apply, leftKanExtensions.restriction_ι, NatTrans.comp_app_apply]
    exact pre_app_app_ihomObj₀Equiv_symm (cellsNerve T).ι Φ
  obtain ⟨v, hv₁, hv₂⟩ := hv Φ hΦ
  obtain ⟨v', hv₁', hv₂'⟩ := hv Φ' hΦ'
  rw [EquivalentFunctors, ← hv₂, ← hv₂'] at h
  have : IsFullyFaithful (leftKanExtendable D (cellsNerve T).ι).ι := by
    rw [leftKanExtendable_def]
    infer_instance
  have hj := QCat.nonempty_iso_mk_of_rlp
    (leftKanExtensions.rlp_restriction D fun M : (nerve (ShapeMarked T)) _⦋0⦌ ↦
      cells T (nerveEquiv M))
        ⟨(mapHomotopyCategory (leftKanExtendable D (cellsNerve T).ι).ι).preimageIso
        (X := HomotopyCategory.mk _) (Y := HomotopyCategory.mk _) h.some⟩
  have k := (mapHomotopyCategory (leftKanExtensions D (cellsNerve T).ι).ι).mapIso hj.some
  rw [EquivalentFunctors, ← hv₁, ← hv₁']
  exact ⟨k⟩

/-- Functors on the cells with values in a cocomplete quasicategory have left Kan extensions. -/
theorem exists_leftKanExtension_cells [HasColimitsOfSize.{w, w + 1} D]
    (F : (cellsNerve T : SSet) ⟶ D) : ∃ Φ : nerve (ShapeMarked T) ⟶ D,
      (cellsNerve T).ι ≫ Φ = F ∧
        ∀ b, coslice.IsColimit _ (leftComma.pointwiseCocone (cellsNerve T).ι b Φ) := by
  obtain ⟨⟨Φ, hΦ⟩, h⟩ := app_surjective_of_rlp_monomorphisms
    (leftKanExtensions.rlp_restriction D fun M : (nerve (ShapeMarked T)) _⦋0⦌ ↦
      cells T (nerveEquiv M)) _
      ⟨_, mem_leftKanExtendable_iff.2 (exists_isColimit_leftComma_cells F)⟩
  obtain ⟨Φ, rfl⟩ := (ihomObj₀Equiv _ D).symm.surjective Φ
  refine ⟨Φ, (ihomObj₀Equiv _ D).symm.injective ?_, mem_leftKanExtensions_iff.1 hΦ⟩
  refine (pre_app_app_ihomObj₀Equiv_symm _ Φ).symm.trans (Eq.trans ?_ (congrArg Subtype.val h))
  exact congr(($(leftKanExtensions.restriction_ι D _)).app _ ⟨_, hΦ⟩).symm

end Colimits

end SSet.ShapeMarked
