/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexAccessible
import TauCeti.AlgebraicTopology.Quasicategory.CatInfty.Equivalence
import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.Retract
import TauCeti.AlgebraicTopology.Quasicategory.Limit.SplitCoequalizer
import TauCeti.AlgebraicTopology.Quasicategory.Limit.SuccShapes
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.CellsCompact
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.CompactExtension
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.CompactStages
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.GabrielUlmer
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexColimit
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexCompactObjects
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexExtensionRetract
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexRelations
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexSmallRelations
import TauCeti.AlgebraicTopology.SimplicialNerve.Homotopy
import TauCeti.AlgebraicTopology.SimplicialSet.Join.Dimension

/-!
# Self-compactness of `Rex_κ` for successor cardinals

Let `κ` be the successor of an infinite cardinal `ν`. We show that the quasicategory `Rex_κ` of small
idempotent complete quasicategories with `κ`-small colimits, which is equivalent to `Pr^L_κ` by
Gabriel–Ulmer duality, is a `κ`-compact object of `Pr^L_κ`.

By `SSet.exists_compactStages`, the quasicategory `Rex_κ` is approximated by `κ`-presentable
quasicategories `E d` whose compact objects form a `κ`-compact object of `Rex_κ`. The cells of the
simplicial sets with marked cocones form a `κ`-small category, so the restriction of the canonical
functor to the cells comes from a functor with values in some `E d`. Its left Kan extension inverts
the relations of `Rex_κ` after passing to a later stage, since fewer than `κ` relations suffice. The
extension theorem yields a functor `Rex_κ ⟶ E d'`, which exhibits `Rex_κ` as a retract of `E d'`.

The hypothesis that `κ` is a successor cardinal is used to generate the `κ`-small colimits by the
colimits of fewer than `κ` shapes (`SSet.exists_isCardinalShapeFamily_succ`).

## Main results

* `SSet.isCardinalCompact_vertex_rexCardinal`: `Rex_κ` is a `κ`-compact object of `Pr^L_κ`.
* `SSet.isCardinalCompact_vertex_compactPart_rexCardinal`: the quasicategory of `κ`-compact objects
  of `Rex_κ` is a `κ`-compact object of `Rex_κ`.

## References

* P. Scholze, *Geometry and Higher Category Theory*, Proposition 2.11 and Corollary 2.12.
-/

public section

open CategoryTheory MonoidalClosed Limits Simplicial Opposite SimplicialCategory SimplicialNerve
  CategoryTheory.nerve

universe w

attribute [local instance] uliftCategory

namespace SSet

open CatInftyΔ QCat HomotopyCategory ShapeMarked

/-- If a transformation of functors is an equivalence at the source and the target of a morphism,
then one of the functors inverts the morphism if the other one does. -/
private lemma nerveInverted_of_mem_isom {C : Type (w + 1)} [Category.{w} C] {D : SSet.{w + 1}}
    [Quasicategory D] (Θ : nerve C ⟶ (ihom Δ[1]).obj D) {x y : C} (f : x ⟶ y)
    (hx : Θ.app (op ⦋0⦌) (nerveEquiv.symm x) ∈ (isom D).obj (op ⦋0⦌))
    (hy : Θ.app (op ⦋0⦌) (nerveEquiv.symm y) ∈ (isom D).obj (op ⦋0⦌))
    (h : nerveInverted (Θ ≫ evalAt (stdSimplex.obj₀Equiv.symm 1) D) f) :
    nerveInverted (Θ ≫ evalAt (stdSimplex.obj₀Equiv.symm 0) D) f := by
  let g : Δ[1] ⟶ nerve C := yonedaEquiv.symm (nerve.edgeMk f).edge
  let a : Edge (X := (Δ[1] : SSet.{w + 1})) _ _ :=
    Edge.mk' (stdSimplex.edge 1 0 1 (Fin.zero_le _))
  have hg : EquivalentFunctors (g ≫ Θ ≫ evalAt (stdSimplex.obj₀Equiv.symm 0) D)
      (g ≫ Θ ≫ evalAt (stdSimplex.obj₀Equiv.symm 1) D) := by
    have := equivalentFunctors_evalAt_of_forall_mem_isom (g ≫ Θ) fun s ↦ ?_
    · simpa only [Category.assoc] using this
    obtain ⟨s, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective s
    fin_cases s
    · refine (congrArg (fun z ↦ Θ.app _ z ∈ (isom D).obj (op ⦋0⦌)) ?_).mpr hx
      exact (nerve.edgeMk f).yonedaEquiv_symm_edge_app_zero
    · refine (congrArg (fun z ↦ Θ.app _ z ∈ (isom D).obj (op ⦋0⦌)) ?_).mpr hy
      exact (nerve.edgeMk f).yonedaEquiv_symm_edge_app_one
  have key (Ψ : nerve C ⟶ D) : (a.map (g ≫ Ψ)).IsEquivalence ↔ nerveInverted Ψ f := by
    refine Edge.isEquivalence_iff_of_edge_eq ?_
    have h : g.app _ (stdSimplex.edge 1 0 1 (Fin.zero_le _)) = (nerve.edgeMk f).edge := by
      refine Eq.trans (congrArg (g.app _) (a₂ := yonedaEquiv (𝟙 _)) ?_)
        ((congrArg yonedaEquiv (Category.id_comp g)).trans (yonedaEquiv.apply_symm_apply _))
      apply stdSimplex.objEquiv.injective
      ext i
      fin_cases i <;> rfl
    exact congrArg (Ψ.app _) h
  exact (key _).1 ((EquivalentFunctors.isEquivalence_map_iff hg a).2 ((key _).2 h))

variable {κ : Cardinal.{w}} [Fact κ.IsRegular] {ι : Type w} {K : ι → SSet.{w}}

/-- **`Rex_κ` is a retract of a compact stage.** -/
private theorem exists_retract_stage (hκ : Cardinal.aleph0 < κ) (hK : IsCardinalShapeFamily κ K)
    (hι : HasCardinalLT ι κ) {d : ℕ} (hd : ∀ i, (K i).HasDimensionLT d) {i₀ : ι}
    (k : K i₀ ≅ Δ[0]) :
    ∃ (E : QCat.{w + 1}) (hE : cardinalPresentableObjects.{w, w + 1} κ E)
      (R : ⟨RexCardinal.{w, w} κ, inferInstance⟩ ⟶ E)
      (ψ : E ⟶ ⟨RexCardinal.{w, w} κ, inferInstance⟩),
      IsCardinalCompact (CatInftyΔ.vertex _
        (QCat.preservesCardinalSmallColimits κ) _ hE.isRexObject_compactPart) κ ∧
      preservesColimitsAndCompactObjects.{w} κ R ∧ preservesColimitsAndCompactObjects.{w} κ ψ ∧
      IsCategoricalEquivalence (R ≫ ψ) := by
  obtain ⟨T, e, P, η, hP, hη, hP'⟩ := exists_rexPresentationData.{w, w} hκ hK
  let e₀ : T i₀ ≅ Δ[1] := (e i₀ ≪≫ uliftFunctorTrivial.{w, w}.app (T i₀)).symm ≪≫
    ⟨join.map k.hom (𝟙 _), join.map k.inv (𝟙 _), by simp [← join.map_comp], by simp [← join.map_comp]⟩ ≪≫ join.stdSimplexIso 0 0
  have hT (i) : IsCardinalPresentable (T i) κ := isCardinalPresentable_shape e hκ hK i
  have hTd (i) : (T i).HasDimensionLT (d + 1) :=
    (hasDimensionLT_iff_of_iso (e i ≪≫ uliftFunctorTrivial.{w, w}.app (T i)) _).1
      (hasDimensionLT_join d 1)
  let Γ := replacementToRex e hκ hK ((saturated e).lift P fun A ↦ (hP A).saturated)
  have hΓ : InvertsRexRelations e e₀ Γ :=
    invertsRexRelations_replacementToRex e hκ hK
      (L := (saturated e).lift P fun A ↦ (hP A).saturated) η hη k e₀
  obtain ⟨hS₁, hS₂, -⟩ := isCardinalAccessible_rexCardinal_and.{w, w} e hκ hK η hP hη hP'
  have hcol := hasColimitsOfSize_rexCardinal.{w, w} (κ := κ) hκ
  have hS : cardinalPresentableObjects.{w, w + 1} κ ⟨RexCardinal.{w, w} κ, inferInstance⟩ :=
    ⟨hS₁, hcol⟩
  have hΓv (M : ShapeMarked T) : Γ.app (op ⦋0⦌) (nerveEquiv.symm M) =
      saturatedVertex e hκ hK ⟨P.obj M, (hP M).saturated⟩ := by
    refine (congr(($(replacementToRex_eq e hκ hK _)).app _ _)).trans ?_
    exact (congrArg ((fromNerve _).app _) (nerveMap_app_nerveEquiv_symm
      ((saturated e).lift P (fun A ↦ (hP A).saturated) ⋙ saturatedToRex e hκ hK) _)).trans
        (vertexEquiv_symm_apply _ _).symm
  obtain ⟨N, hN, ⟨a⟩⟩ := exists_iso_cellsNerve (T := T) (κ := κ) hκ hι
  obtain ⟨D, E, hE, ψ, hEc, hψ, hstage, hinv⟩ := exists_compactStages hκ hS
  obtain ⟨c, Γ', hΓ'c, hΓ'⟩ := hstage N hN (a.hom ≫ (cellsNerve T).ι ≫ Γ) fun x ↦ by
    have hz := (a.hom.app _ x).property
    have := cells.isCardinalPresentable (κ := κ)
      ((mem_fullEnhancedSubcategory_obj_zero_iff _ _).1 hz)
    refine (congrArg (IsCardinalCompact · κ) ?_).mp (hS₂ (nerveEquiv (a.hom.app _ x).val))
    exact (hΓv _).symm.trans (congrArg (Γ.app (op ⦋0⦌)) (nerveEquiv.symm_apply_apply _))
  obtain ⟨_, _⟩ := id (hE c)
  -- The left Kan extension with values in the stage.
  obtain ⟨Φ, hΦ, hΦk⟩ := exists_leftKanExtension_cells (T := T) (a.inv ≫ Γ')
  obtain ⟨Θ, hΘ₁, hΘ₀, hΘc, hΘ⟩ := exists_arrow_leftKanExtension_cells (T := T) Γ
  have hψc : PreservesColimitsOfSize.{w, w + 1} (ψ c).hom :=
    (preservesSmallColimits_iff.{w, w + 1} _).1 (hψ c).1
  have hΦψ : EquivalentFunctors (Φ ≫ (ψ c).hom)
      (Θ ≫ evalAt (stdSimplex.obj₀Equiv.symm 0) _) := by
    refine equivalentFunctors_of_cells (isColimit_pointwiseCocone_cells_comp hΦk _) hΘ₀ ?_
    refine (EquivalentFunctors.of_eq ?_).trans ((hΓ'.comp_left a.inv).trans
      ((EquivalentFunctors.of_eq ?_).trans (equivalentFunctors_evalAt_of_forall_mem_isom
        ((cellsNerve T).ι ≫ Θ) fun x ↦ ?_).symm))
    · rw [← Category.assoc, hΦ, Category.assoc]
    · rw [Iso.inv_hom_id_assoc, Category.assoc, hΘ₁]
    · refine (congrArg (fun z ↦ Θ.app _ z ∈ (isom _).obj (op ⦋0⦌))
        (nerveEquiv.symm_apply_apply x.val)).mp (hΘc _ ?_)
      exact (mem_fullEnhancedSubcategory_obj_zero_iff _ _).1 x.property
  have hΦc (M : ShapeMarked T) [IsCardinalPresentable M κ] :
      IsCardinalCompact (Φ.app _ (nerveEquiv.symm M)) κ := by
    have := IsCardinalAccessible.hasCardinalFilteredColimits (C := (E c).obj) (κ := κ)
    refine isCardinalCompact_app_of_cells hκ hι hΦk (fun b hb ↦ ?_) M
    have hb' : nerveEquiv.symm b ∈ (cellsNerve T).obj (op ⦋0⦌) :=
      (mem_fullEnhancedSubcategory_obj_zero_iff _ _).2
        ((congrArg (cells T) (nerveEquiv.apply_symm_apply b)).mpr hb)
    exact (congrArg (IsCardinalCompact · κ) (congr(($hΦ).app _ ⟨_, hb'⟩))).mpr (hΓ'c _)
  -- The relations hold at a later stage.
  obtain ⟨Z, X, Y, g, hZ, hXY, hrel⟩ := exists_small_rexRelations e e₀ hκ hK hι hd
  have hg (z : Z) : nerveInverted (Φ ≫ (ψ c).hom) (g z) := by
    obtain ⟨-, -, n, hX, hY⟩ := hXY z
    have hmem (M : ShapeMarked T) (hM : M.right.HasDimensionLT n) :
        Θ.app (op ⦋0⦌) (nerveEquiv.symm M) ∈ (isom _).obj (op ⦋0⦌) :=
      have : M.right.HasDimensionLT (max n (d + 1)) :=
        hasDimensionLT_of_le _ n _ (le_max_left _ _)
      hΘ hΓ.preservesCellAttachments (max n (d + 1)) M fun i ↦
        have := hTd i
        hasDimensionLT_of_le _ (d + 1) _ (le_max_right _ _)
    refine (hΦψ.nerveInverted_iff _).2 (nerveInverted_of_mem_isom Θ (g z) (hmem _ hX) (hmem _ hY) ?_)
    rw [hΘ₁]
    exact (hrel (Φ := Γ)).1 hΓ z
  obtain ⟨c', H, hH, hHψ, hHg⟩ := hinv c Z hZ _ _ (fun z ↦ (nerve.edgeMk (g z)).map Φ)
    (fun z ↦ have := (hXY z).1; hΦc (X z)) (fun z ↦ have := (hXY z).2.1; hΦc (Y z)) fun z ↦
      (Edge.isEquivalence_iff_of_edge_eq rfl).1 (hg z)
  obtain ⟨_, _⟩ := id (hE c')
  have hHc : PreservesColimitsOfSize.{w, w + 1} H.hom :=
    (preservesSmallColimits_iff.{w, w + 1} _).1 hH.1
  have hψc' : PreservesColimitsOfSize.{w, w + 1} (ψ c').hom :=
    (preservesSmallColimits_iff.{w, w + 1} _).1 (hψ c').1
  have hΦ'k := isColimit_pointwiseCocone_cells_comp hΦk H.hom
  have hΦ' : InvertsRexRelations e e₀ (Φ ≫ H.hom) :=
    hrel.2 (preservesCellAttachments_of_isColimit_pointwiseCocone hΦ'k)
      (fun hc ↦ isColimitCocone_smallCocone_comp_of_isDirected hΦ'k
        (WithTerminal.isColimitToCoconeOfCocone hc)) fun z ↦
          (Edge.isEquivalence_iff_of_edge_eq rfl).1 (hHg z)
  obtain ⟨R, hR, hR', hRc⟩ := hΦ'.exists_extension hκ hK k
  refine ⟨E c', hE c', ObjectProperty.homMk R, ψ c', hEc c', ⟨(preservesSmallColimits_iff.{w, w + 1} _).2 hRc, fun x hx ↦ ?_⟩, hψ c', ?_⟩
  · obtain ⟨M, hM, -, ⟨r⟩⟩ := IsCardinalCompact.exists_retract_saturatedVertex e hκ hK η hP hη hP' x
    rw [← hΓv] at r
    have hc : IsCardinalCompact ((Φ ≫ H.hom).app _ (nerveEquiv.symm M)) κ := hH.2 _ (hΦc M)
    have i := (hΦ'.equivalentFunctors_replacementToRex_comp hκ hK k hR
      (L := (saturated e).lift P fun A ↦ (hP A).saturated) η hη).nonempty_iso_app
        (nerveEquiv.symm M)
    exact .of_retract ((r.map (mapHomotopyCategory R)).trans (.ofIso i.some))
  · refine InvertsRexRelations.isCategoricalEquivalence_comp hκ hK η hP hη hP' hΓ k hΦ' hR' Θ
      ?_ hΘ₁ fun A _ ↦ ?_
    · refine (EquivalentFunctors.of_eq (Category.assoc _ _ _)).trans
        ((hHψ.comp_left Φ).trans hΦψ)
    · obtain ⟨n, hn⟩ : ∃ n, A.HasDimensionLT n := hasDimensionLT_of_finite A
      have : (unmarked T A).right.HasDimensionLT (max n (d + 1)) :=
        hasDimensionLT_of_le A n _ (le_max_left _ _)
      exact hΘ hΓ.preservesCellAttachments (max n (d + 1)) _ fun i ↦
        have := hTd i
        hasDimensionLT_of_le _ (d + 1) _ (le_max_right _ _)

/-- A `κ`-presentable quasicategory is a `κ`-compact object of `PrLCardinal κ` if it is a retract of
a `κ`-presentable quasicategory whose `κ`-compact objects form a `κ`-compact object of
`RexCardinal κ`. -/
private theorem isCardinalCompact_vertex_of_retract {S E : QCat.{w + 1}}
    (hS : cardinalPresentableObjects.{w, w + 1} κ S)
    (hE : cardinalPresentableObjects.{w, w + 1} κ E) {R : S ⟶ E} {ψ : E ⟶ S}
    (hEc : IsCardinalCompact (CatInftyΔ.vertex _
      (QCat.preservesCardinalSmallColimits κ) _ hE.isRexObject_compactPart) κ)
    (hR : preservesColimitsAndCompactObjects.{w} κ R)
    (hψ : preservesColimitsAndCompactObjects.{w} κ ψ) (h : IsCategoricalEquivalence (R ≫ ψ)) :
    IsCardinalCompact (CatInftyΔ.vertex _ _ S hS : PrLCardinal.{w, w + 1} κ _⦋0⦌) κ := by
  have hE' : IsCardinalCompact (CatInftyΔ.vertex _ _ E hE : PrLCardinal.{w, w + 1} κ _⦋0⦌) κ := by
    rw [← compactObjectsFunctor_app_vertex κ hE] at hEc
    exact ((isCategoricalEquivalence_compactObjectsFunctor
      (Fact.out : κ.IsRegular)).isCardinalCompact_iff _ κ).1 hEc
  let P := cardinalPresentableObjects.{w, w + 1} κ
  let W := preservesColimitsAndCompactObjects.{w, w + 1} κ
  let r := CatInftyΔ.homMk P W hS hE R hR
  let p := CatInftyΔ.homMk P W hE hS ψ hψ
  have hrp : (SimplicialNerve.edgeMk (r ≫ p)).IsEquivalence := by
    have he : SimplicialNerve.edgeMk (r ≫ p) = (edgeEquiv P W hS hS).symm ⟨R ≫ ψ, W.comp_mem _ _ hR hψ⟩ :=
      (Equiv.eq_symm_apply _).2 (edgeEquiv_edgeMk P W hS hS (r ≫ p))
    rw [he]
    refine isEquivalence_edgeEquiv_symm P W hS hS h _ fun G hG ↦ ?_
    obtain ⟨_, _, ⟨a⟩, _⟩ := hG.exists_mutual_adjunction
    exact ⟨preservesSmallColimits_of_adjunction.{w, w + 1} a, fun x hx ↦ hG.isCardinalCompact_obj x κ⟩
  have : IsIso (HomotopyCategory.homMk (SimplicialNerve.edgeMk r) ≫ HomotopyCategory.homMk (SimplicialNerve.edgeMk p)) := by
    rw [homMk_edgeMk_comp]
    exact (Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk _).1 hrp
  exact .of_retract
    { i := HomotopyCategory.homMk (SimplicialNerve.edgeMk r)
      r := HomotopyCategory.homMk (SimplicialNerve.edgeMk p) ≫ inv (HomotopyCategory.homMk (SimplicialNerve.edgeMk r) ≫ HomotopyCategory.homMk (SimplicialNerve.edgeMk p))
      retract := by rw [← Category.assoc, IsIso.hom_inv_id] }

omit [Fact κ.IsRegular] in
/-- **Self-compactness of `Rex_κ`.** Let `κ` be the successor of an infinite cardinal. The
quasicategory of small idempotent complete quasicategories with `κ`-small colimits, and functors
that preserve `κ`-small colimits, is a `κ`-compact object of the quasicategory `PrLCardinal κ` of
`κ`-presentable quasicategories. -/
theorem isCardinalCompact_vertex_rexCardinal {ν : Cardinal.{w}} (hν : Cardinal.aleph0 ≤ ν)
    (hκ : κ = Order.succ ν)
    (h : cardinalPresentableObjects.{w, w + 1} κ ⟨RexCardinal.{w, w} κ, inferInstance⟩) :
    IsCardinalCompact (CatInftyΔ.vertex _ _ ⟨RexCardinal.{w, w} κ, inferInstance⟩ h :
      PrLCardinal.{w, w + 1} κ _⦋0⦌) κ := by
  subst hκ
  have : Fact (Order.succ ν).IsRegular := ⟨Cardinal.isRegular_succ hν⟩
  obtain ⟨ι, K, hK, hι, hd, i₀, ⟨k⟩⟩ := exists_isCardinalShapeFamily_succ hν
  obtain ⟨E, hE, R, ψ, hEc, hR, hψ, hRψ⟩ :=
    exists_retract_stage (Order.lt_succ_of_le hν) hK hι hd k
  exact isCardinalCompact_vertex_of_retract h hE hEc hR hψ hRψ

omit [Fact κ.IsRegular] in
/-- **The compact objects of `Rex_κ` form a compact object of `Rex_κ`.** Let `κ` be the successor of
an infinite cardinal. The quasicategory of `κ`-compact objects of `RexCardinal κ` is a `κ`-compact
object of `RexCardinal κ`. -/
theorem isCardinalCompact_vertex_compactPart_rexCardinal {ν : Cardinal.{w}}
    (hν : Cardinal.aleph0 ≤ ν) (hκ : κ = Order.succ ν)
    (h : cardinalPresentableObjects.{w, w + 1} κ ⟨RexCardinal.{w, w} κ, inferInstance⟩) :
    IsCardinalCompact (CatInftyΔ.vertex _ _ (compactPart ⟨RexCardinal.{w, w} κ, inferInstance⟩ κ)
      h.isRexObject_compactPart : RexCardinal.{w, w + 1} κ _⦋0⦌) κ := by
  rw [← compactObjectsFunctor_app_vertex κ h]
  exact ((isCategoricalEquivalence_compactObjectsFunctor
    (hκ ▸ Cardinal.isRegular_succ hν)).isCardinalCompact_iff _ κ).2
      (isCardinalCompact_vertex_rexCardinal hν hκ h)

end SSet
