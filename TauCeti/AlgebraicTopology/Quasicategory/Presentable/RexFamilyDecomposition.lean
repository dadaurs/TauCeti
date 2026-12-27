/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexCompactGenerators
import Mathlib.CategoryTheory.Presentable.Comma
import TauCeti.AlgebraicTopology.Quasicategory.MappingSpace.TerminalVertex
import TauCeti.AlgebraicTopology.SimplicialSet.ShapeMarked.CardinalPresentable
import TauCeti.CategoryTheory.Presentable.DirectedFamily

/-!
# Coproducts in `RexCardinal κ` as `κ`-filtered colimits of coproducts of compact generators

A family of simplicial sets with marked cocones is a `κ`-directed colimit of families of
`κ`-presentable objects of which fewer than `κ` are not initial. The functorial saturated
replacement gives a decomposition of the coproducts in `RexCardinal κ` of the strict families.

## Main definitions

* `SSet.familyCellularDiagram`: the functorial strict coproduct cocones.

## Main results

* `SSet.exists_isColimitOfCocones_family`.

## References

* J. Lurie, *Higher Topos Theory*, §5.4.7.
-/

public section

open CategoryTheory Limits SimplicialCategory SimplicialNerve Simplicial Opposite MorphismProperty

universe w u v

namespace SSet

open HomotopyCategory

variable {κ : Cardinal.{w}} [Fact κ.IsRegular] {ι : Type w} {K : ι → SSet.{max w u}}
  {T : ι → SSet.{w}} (e : ∀ i, join (K i) Δ[0] ≅ uliftFunctor.{u}.obj (T i))
  (hκ : Cardinal.aleph0 < κ) (hK : IsCardinalShapeFamily κ K)
  {R : ShapeMarked T ⥤ ShapeMarked T} (η : 𝟭 _ ⟶ R)
  (hR : ∀ A, HasColimitExtensions e (R.obj A)) (hη : ∀ A, IsColimitCellular e (η.app A))
  {I₀ : Type w}

/-- The functorial strict coproduct cocones. -/
noncomputable abbrev familyCellularDiagram :
    (Discrete I₀ ⥤ ShapeMarked T) ⥤ WithTerminal (Discrete I₀) ⥤ (saturated e).FullSubcategory :=
  cellularDiagram e η hR
    ((evaluation (Discrete I₀) (ShapeMarked T)) ⋙ (Functor.whiskeringRight _ _ _).obj R)
    fun _ _ ↦ hR _

/-- Cellular morphisms are stable under composition. -/
lemma IsColimitCellular.comp {A B C : ShapeMarked T} {q : A ⟶ B} {q' : B ⟶ C}
    (hq : IsColimitCellular e q) (hq' : IsColimitCellular e q') :
    IsColimitCellular e (q ≫ q') := fun _ _ p hp ↦ by
  have := hq p hp
  have := hq' p hp
  rw [Functor.map_comp]
  infer_instance

/-- Cellular morphisms are stable under coproducts. -/
lemma IsColimitCellular.of_isColimit {X X' : Discrete I₀ ⥤ ShapeMarked T} {c : Cocone X}
    {c' : Cocone X'} (hc : IsColimit c) (hc' : IsColimit c') (f : X ⟶ X')
    (hf : ∀ i, IsColimitCellular e (f.app i)) {q : c.pt ⟶ c'.pt}
    (hq : ∀ i, c.ι.app i ≫ q = f.app i ≫ c'.ι.app i) : IsColimitCellular e q := fun _ _ p hp ↦ by
  let U := ShapeMarked.uliftFunctor.{w, u} e
  have : PreservesColimitsOfShape (Discrete I₀) U :=
    ShapeMarked.preservesColimitsOfShape_uliftFunctor e _
  let W : MorphismProperty (ShapeMarked fun i ↦ join (K i) Δ[0]) := MorphismProperty.ofHoms
    fun _ : PUnit.{1} ↦ p
  have h : W.llp (U.map q) := IsStableUnderColimitsOfShape.condition (W := W.llp) (J := Discrete I₀)
    _ _ _ _ (isColimitOfPreserves U hc) (isColimitOfPreserves U hc') (Functor.whiskerRight f U)
    (fun i _ _ _ h ↦ by
      obtain ⟨⟩ := h
      exact hf i p hp) _ fun i ↦ by
      dsimp
      rw [← U.map_comp, ← U.map_comp, hq]
  exact h _ ⟨⟨⟩⟩

omit [Fact κ.IsRegular] in
include hη in
/-- The cone point of the strict coproduct cocone of a family is a cellular replacement of the
coproduct of the family. -/
lemma exists_isColimitCellular_familyCellularDiagram (X : Discrete I₀ ⥤ ShapeMarked T) :
    ∃ q : colimit X ⟶ (((familyCellularDiagram e η hR).obj X).obj .star).obj,
      IsColimitCellular e q := by
  have hc := isColimitColimitCoconeAt e η hR ((evaluation (Discrete I₀) (ShapeMarked T)) ⋙
    (Functor.whiskeringRight _ _ _).obj R) (fun _ _ ↦ hR _) X
  let f : X ⟶ (WithTerminal.incl ⋙ (familyCellularDiagram e η hR).obj X) ⋙ (saturated e).ι :=
    Discrete.natTrans fun i ↦ η.app (X.obj i)
  let q := (colimit.isColimit X).map (colimitCoconeAt e η hR _ _ X) f
  exact ⟨q ≫ η.app _, (IsColimitCellular.of_isColimit e (colimit.isColimit X) hc f
    (fun i ↦ hη _) fun i ↦ (colimit.isColimit X).ι_map _ _ i).comp e (hη _)⟩

variable {I : Type (max w u + 1)} (b : I ≃ I₀)
  {ρ : (∐ fun _ : I ↦ (Δ[0] : SSet.{max w u + 1})) ⟶ nerve (AsSmall.{max w u + 1} (Discrete I₀))}
  (hρ : ∀ i, Sigma.ι _ i ≫ ρ = const (nerveEquiv.symm (AsSmall.up.obj ⟨b i⟩)))

omit [Fact κ.IsRegular] in
include hη hρ in
/-- The functorial strict cocones are coproduct cocones in `RexCardinal κ`. -/
theorem isColimitCocone_familyCellularDiagram (X : Discrete I₀ ⥤ ShapeMarked T) :
    IsColimitCocone (strictCocone ρ
      (liftDiagram e hκ hK ((familyCellularDiagram e η hR).obj X))) :=
  isColimitCocone_strictCocone_sigma e hκ hK
    (isColimitColimitCoconeAt e η hR _ _ X) (η.app _) (hη _)
    (cellularDiagram_map_homFrom e η hR _ _ X) b hρ

include hη in
/-- The replacement of an initial simplicial set with marked cocones is an initial object of
`RexCardinal κ`. -/
theorem isInitialVertex_saturatedVertex [∀ i, IsCardinalPresentable (T i) κ] {A : ShapeMarked T}
    (hA : IsInitial A) : (RexCardinal.{w, max w u} κ : SSet).IsInitialVertex
      (saturatedVertex e hκ hK ⟨R.obj A, (hR A).saturated⟩) := by
  let X : Discrete PEmpty.{w + 1} ⥤ ShapeMarked T := Functor.empty _
  let ρ : (∐ fun _ : PEmpty.{max w u + 2} ↦ (Δ[0] : SSet.{max w u + 1})) ⟶
    nerve (AsSmall.{max w u + 1} (Discrete PEmpty.{w + 1})) := Sigma.desc fun i ↦ i.elim
  have hc := isColimitCocone_familyCellularDiagram e hκ hK η hR hη (Equiv.equivPEmpty _)
    (ρ := ρ) (fun i ↦ i.elim) X
  have hn : ¬ (∐ fun _ : PEmpty.{max w u + 2} ↦ (Δ[0] : SSet.{max w u + 1})).Nonempty :=
    fun ⟨x⟩ ↦ (AsSmall.down.obj (nerveEquiv (ρ.app _ x))).as.elim
  have hv := (coslice.isColimit_iff_isInitialVertex_π _ hn _).1
    ((isColimitCocone_iff_of_eq rfl).1 hc)
  obtain ⟨q, hq⟩ := exists_isColimitCellular_familyCellularDiagram e η hR hη X
  have hX : IsInitial (colimit X) := IsInitial.ofUniqueHom
    (fun Y ↦ colimit.desc X { pt := Y, ι := Discrete.natTrans fun i ↦ i.as.elim })
    fun _ _ ↦ colimit.hom_ext fun i ↦ i.as.elim
  have hq' : IsColimitCellular e ((hA.uniqueUpToIso hX).hom ≫ q) :=
    IsColimitCellular.comp e (fun _ _ _ _ ↦ inferInstance) hq
  obtain ⟨a, ha⟩ := nonempty_iso_mk_iff.1
    (nonempty_iso_saturatedVertex_of_cellular e hκ hK (M := ⟨R.obj A, (hR A).saturated⟩)
      (hη A) hq')
  refine (isInitialVertex_iff_of_isEquivalence a ha).2 ?_
  rw [coslice.π_app, Equiv.apply_symm_apply] at hv
  exact (congrArg (RexCardinal.{w, max w u} κ : SSet).IsInitialVertex
    (yonedaEquiv_inr_comp_strictCocone ρ (liftDiagram e hκ hK
      ((familyCellularDiagram e η hR).obj X)))).mp hv

include hη hρ in
/-- **Decomposition of coproducts.** Every coproduct cocone which is equivalent to a strict one is a
colimit of coproducts of compact generators, of which fewer than `κ` are not initial. -/
theorem exists_isColimitOfCocones_family
    (hR' : ∀ (J : Type w) [SmallCategory J] [CategoryTheory.IsCardinalFiltered J κ],
      PreservesColimitsOfShape J R)
    {P : RexCardinal.{w, max w u} κ _⦋0⦌ → Prop}
    (hPiso : ∀ x y, Nonempty (mk x ≅ mk y) → P y → P x)
    (hP : ∀ (A : ShapeMarked T) [IsCardinalPresentable A κ],
        P (saturatedVertex e hκ hK ⟨R.obj A, (hR A).saturated⟩))
    (hP' : ∀ x, P x → IsExactAt e hκ hK x) (X : Discrete I₀ ⥤ ShapeMarked T)
    {r : join (∐ fun _ : I ↦ (Δ[0] : SSet.{max w u + 1})) Δ[0] ⟶ RexCardinal.{w, max w u} κ}
    (hr : ∃ a : Edge ((ihomObj₀Equiv _ _).symm (strictCocone ρ
        (liftDiagram e hκ hK ((familyCellularDiagram e η hR).obj X))))
      ((ihomObj₀Equiv _ _).symm r), a.IsEquivalence) :
    ∃ (Y : SSet.{max w u + 1}) (G : join Y Δ[0] ⟶ _), IsColimitOfCocones P G r ∧
      ∀ k : Y _⦋0⦌, HasCardinalLT {i : I // ¬ (RexCardinal.{w, max w u} κ : SSet).IsInitialVertex
        (yonedaEquiv (Sigma.ι (fun _ : I ↦ (Δ[0] : SSet.{max w u + 1})) i ≫ join.inl _ _ ≫
          ihomObj₀Equiv _ _ ((join.inl _ _ ≫ G).app _ k)))} κ := by
  have := isCardinalPresentable_shape e hκ hK
  have := ShapeMarked.isCardinalAccessibleCategory κ T
  obtain ⟨D, _, _, Φ, c, ⟨hc⟩, hΦ, hΦ', rfl⟩ := exists_isColimit_of_partialOrder_family κ X
  have (x : Discrete I₀) : PreservesColimitsOfShape D
      (((evaluation (Discrete I₀) (ShapeMarked T)) ⋙
        (Functor.whiskeringRight _ _ _).obj R).obj x) :=
    inferInstanceAs (PreservesColimitsOfShape D
      ((evaluation (Discrete I₀) (ShapeMarked T)).obj x ⋙ R))
  refine ⟨_, _, isColimitOfCocones_cellularDiagram e η hR _ _ hκ hK hc hP' ρ hr
    (fun d ↦ isColimitCocone_familyCellularDiagram e hκ hK η hR hη b hρ _) ?_, fun k ↦ ?_⟩
  · intro d x
    match x with
    | .of i =>
      exact @hP _ (hΦ d i)
    | .star =>
      obtain ⟨q, hq⟩ := exists_isColimitCellular_familyCellularDiagram e η hR hη (Φ.obj d)
      have := isCardinalPresentable_of_isColimit_family (colimit.isColimit (Φ.obj d)) (hΦ d) (hΦ' d)
      exact hPiso _ _ (nonempty_iso_saturatedVertex_of_cellular e hκ hK hq (hη _)) (hP _)
  · obtain ⟨d, rfl⟩ := nerveEquiv.symm.surjective k
    refine (hΦ' (AsSmall.down.obj d)).of_injective
      (fun i ↦ ⟨b i.val, ⟨fun hi ↦ i.property ?_⟩⟩) fun i j h ↦ Subtype.ext (b.injective
        (congrArg Subtype.val h))
    exact (congrArg _ (yonedaEquiv_comp_inl_comp_ihomObj₀Equiv_strictFamily ρ _ d (hρ _))).mpr
      (isInitialVertex_saturatedVertex e hκ hK η hR hη hi)

end SSet
