/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexCompactGenerators
import Mathlib.CategoryTheory.Presentable.Comma
import Mathlib.CategoryTheory.Presentable.Dense
import Mathlib.CategoryTheory.Presentable.Directed
import TauCeti.AlgebraicTopology.SimplicialSet.ShapeMarked.CardinalPresentable

/-!
# Pushouts in `RexCardinal κ` as `κ`-filtered colimits of pushouts of compact generators

Every span of simplicial sets with marked cocones has a functorial replacement by monomorphisms of
saturated objects. The replacement is compatible with `κ`-filtered colimits, and a span is a
`κ`-directed colimit of spans of `κ`-presentable objects. This gives a decomposition of the pushouts
in `RexCardinal κ` of the strict spans.

## Main definitions

* `SSet.ShapeMarkedSpan T`: the category of spans.
* `SSet.spanCellularDiagram`: the functorial strict pushout squares.

## Main results

* `SSet.exists_isColimitOfCocones_span`.

## References

* J. Lurie, *Higher Topos Theory*, §5.4.7.
-/

public section

open CategoryTheory Limits SimplicialCategory SimplicialNerve Simplicial Opposite MorphismProperty

universe w u v

namespace CategoryTheory

/-- An object of a `κ`-accessible category is a colimit of `κ`-presentable objects over a
`κ`-directed partially ordered set. -/
lemma exists_isColimit_of_partialOrder {C : Type*} [Category* C] (κ : Cardinal.{w})
    [Fact κ.IsRegular] [IsCardinalAccessibleCategory.{w} C κ] (X : C) :
    ∃ (D : Type w) (_ : PartialOrder D) (_ : IsCardinalFiltered D κ) (Φ : D ⥤ C) (c : Cocone Φ),
      Nonempty (IsColimit c) ∧ (∀ d, IsCardinalPresentable (Φ.obj d) κ) ∧ c.pt = X := by
  have hP := isCardinalFilteredGenerator_isCardinalPresentable C κ
  obtain ⟨J₀, _, _, ⟨p₀⟩⟩ := hP.exists_colimitsOfShape X
  obtain ⟨J, _, _, F, _⟩ := IsCardinalFiltered.exists_cardinal_directed J₀ κ
  exact ⟨J, _, inferInstance, _, .mk _ (p₀.reindex F).ι, ⟨(p₀.reindex F).isColimit⟩,
    fun d ↦ hP.le_isCardinalPresentable _ ((p₀.reindex F).prop_diag_obj d), rfl⟩

end CategoryTheory

namespace SSet

open HomotopyCategory

/-- The map from `Λ[2, 0]` given by the two morphisms from the initial object of the shape of
spans. -/
lemma exists_horn₂₀_span : ∃ ρ : (Λ[2, 0] : SSet.{max w u + 1}) ⟶
    nerve (AsSmall.{max w u + 1} SpanShape.{w}),
    horn₂₀.ι₀₁ ≫ ρ = SSet.yonedaEquiv.symm
      (ComposableArrows.mk₁ (isInitialSpan.{w, u}.to (AsSmall.up.obj (spanSome true)))) ∧
    horn₂₀.ι₀₂ ≫ ρ = SSet.yonedaEquiv.symm
      (ComposableArrows.mk₁ (isInitialSpan.{w, u}.to (AsSmall.up.obj (spanSome false)))) := by
  refine ⟨horn₂₀.isPushout.desc
    (SSet.yonedaEquiv.symm (nerve.edgeMk (isInitialSpan.{w, u}.to _)).edge)
    (SSet.yonedaEquiv.symm (nerve.edgeMk (isInitialSpan.{w, u}.to _)).edge) ?_,
    horn₂₀.isPushout.inl_desc _ _ _,
    horn₂₀.isPushout.inr_desc _ _ _⟩
  rw [stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm]
  exact congrArg _ ((Edge.src_eq _).trans (Edge.src_eq (X := nerve _) _).symm)

variable {κ : Cardinal.{w}} [Fact κ.IsRegular] {ι : Type w} {K : ι → SSet.{max w u}}
  {T : ι → SSet.{w}} (e : ∀ i, join (K i) Δ[0] ≅ uliftFunctor.{u}.obj (T i))
  (hκ : Cardinal.aleph0 < κ) (hK : IsCardinalShapeFamily κ K)

variable (T) in
/-- The category of spans of simplicial sets with marked cocones. -/
abbrev ShapeMarkedSpan := Comma (Arrow.leftFunc : Arrow (ShapeMarked T) ⥤ _) (𝟭 (ShapeMarked T))

/-- The second leg of a span, as a functor to the category of arrows. -/
@[expose]
def ShapeMarkedSpan.snd : ShapeMarkedSpan T ⥤ Arrow (ShapeMarked T) where
  obj s := Arrow.mk (Y := s.right) s.hom
  map {s t} f := Arrow.homMk (f := Arrow.mk (Y := s.right) s.hom)
    (g := Arrow.mk (Y := t.right) t.hom) f.left.left f.right f.w

section Diagram

variable (R : ShapeMarked T ⥤ ShapeMarked T) {F : Arrow (ShapeMarked T) ⥤ ShapeMarked T}
  (i : Arrow.leftFunc ⟶ F)

/-- The functorial replacement of spans by spans of monomorphisms of saturated objects. -/
@[expose]
def spanDiagram : SpanShape.{w} ⥤ ShapeMarkedSpan T ⥤ ShapeMarked T :=
  WidePushoutShape.wideSpan (Comma.fst _ _ ⋙ Arrow.leftFunc ⋙ R)
    (fun j ↦ match j with
      | ⟨true⟩ => (Comma.fst _ _ ⋙ R.mapArrow) ⋙ F
      | ⟨false⟩ => (ShapeMarkedSpan.snd ⋙ R.mapArrow) ⋙ F)
    fun j ↦ match j with
      | ⟨true⟩ => Functor.whiskerLeft (Comma.fst _ _ ⋙ R.mapArrow) i
      | ⟨false⟩ => Functor.whiskerLeft (ShapeMarkedSpan.snd ⋙ R.mapArrow) i

variable {R} in
include e in
lemma hasColimitExtensions_spanDiagram (hR : ∀ A, HasColimitExtensions e (R.obj A))
    (hF : ∀ φ, HasColimitExtensions e φ.right → HasColimitExtensions e (F.obj φ))
    (x : SpanShape.{w}) (s : ShapeMarkedSpan T) :
    HasColimitExtensions e (((spanDiagram R i).obj x).obj s) :=
  match x with
  | Option.none => hR _
  | Option.some ⟨true⟩ => hF _ (hR _)
  | Option.some ⟨false⟩ => hF _ (hR _)

variable {D : Type w} [SmallCategory D]

/-- The replacement of arrows preserves colimits. -/
lemma preservesColimitsOfShape_mapArrow [PreservesColimitsOfShape D R] :
    PreservesColimitsOfShape D R.mapArrow where
  preservesColimit := ⟨fun hc ↦ ⟨Comma.fstSndJointlyReflectColimit
    (isColimitOfPreserves (Arrow.leftFunc ⋙ R) hc)
    (isColimitOfPreserves (Arrow.rightFunc ⋙ R) hc)⟩⟩

lemma preservesColimitsOfShape_snd :
    PreservesColimitsOfShape D (ShapeMarkedSpan.snd (T := T)) where
  preservesColimit {_} := ⟨fun {c} hc ↦
    have h : IsColimit ((Comma.snd Arrow.leftFunc (𝟭 (ShapeMarked T))).mapCocone c) :=
      isColimitOfPreserves _ hc
    ⟨Comma.fstSndJointlyReflectColimit
      (isColimitOfPreserves (Comma.fst _ _ ⋙ Arrow.leftFunc) hc) h⟩⟩

lemma preservesColimitsOfShape_spanDiagram [PreservesColimitsOfShape D R]
    [PreservesColimitsOfShape D F] (x : SpanShape.{w}) :
    PreservesColimitsOfShape D ((spanDiagram R i).obj x) := by
  have := preservesColimitsOfShape_mapArrow (D := D) R
  have := preservesColimitsOfShape_snd (T := T) (D := D)
  exact match x with
  | Option.none => inferInstanceAs
      (PreservesColimitsOfShape D (Comma.fst _ _ ⋙ Arrow.leftFunc ⋙ R))
  | Option.some ⟨true⟩ => inferInstanceAs
      (PreservesColimitsOfShape D ((Comma.fst _ _ ⋙ R.mapArrow) ⋙ F))
  | Option.some ⟨false⟩ => inferInstanceAs
      (PreservesColimitsOfShape D ((ShapeMarkedSpan.snd ⋙ R.mapArrow) ⋙ F))

end Diagram

section Decomposition

variable {R : ShapeMarked T ⥤ ShapeMarked T} (η : 𝟭 _ ⟶ R)
  (hR : ∀ A, HasColimitExtensions e (R.obj A)) (hη : ∀ A, IsColimitCellular e (η.app A))
  {F : Arrow (ShapeMarked T) ⥤ ShapeMarked T} (i : Arrow.leftFunc ⟶ F) (p : F ⟶ Arrow.rightFunc)
  (hF : ∀ φ, HasColimitExtensions e φ.right → HasColimitExtensions e (F.obj φ))
  (hp : ∀ φ, (monomorphisms SSet).rlp (uliftFunctor.{u}.map (p.app φ).right))
  (hi : ∀ φ, Mono (uliftFunctor.{u}.map (i.app φ).right))
  {ρ : (Λ[2, 0] : SSet.{max w u + 1}) ⟶ nerve (AsSmall.{max w u + 1} SpanShape.{w})}
  (hρ₁ : horn₂₀.ι₀₁ ≫ ρ = SSet.yonedaEquiv.symm
    (ComposableArrows.mk₁ (isInitialSpan.{w, u}.to (AsSmall.up.obj (spanSome true)))))
  (hρ₂ : horn₂₀.ι₀₂ ≫ ρ = SSet.yonedaEquiv.symm
    (ComposableArrows.mk₁ (isInitialSpan.{w, u}.to (AsSmall.up.obj (spanSome false)))))

/-- The functorial strict pushout squares. -/
noncomputable abbrev spanCellularDiagram :
    ShapeMarkedSpan T ⥤ WithTerminal SpanShape.{w} ⥤ (saturated e).FullSubcategory :=
  cellularDiagram e η hR (spanDiagram R i) (hasColimitExtensions_spanDiagram e i hR hF)

omit [Fact κ.IsRegular] in
include hη hi hρ₁ hρ₂ in
/-- The functorial strict squares are pushouts in `RexCardinal κ`. -/
theorem isColimitCocone_spanCellularDiagram (s : ShapeMarkedSpan T) :
    IsColimitCocone (strictCocone ρ
      (liftDiagram e hκ hK ((spanCellularDiagram e η hR i hF).obj s))) :=
  isColimitCocone_strictCocone_span e hκ hK
    (isColimitColimitCoconeAt e η hR (spanDiagram R i)
      (hasColimitExtensions_spanDiagram e i hR hF) s)
    (η.app _) (hη _) (cellularDiagram_map_homFrom e η hR _ _ s)
    (fun j ↦ match j with
      | true => hi (Arrow.mk (R.map s.left.hom))
      | false => hi (Arrow.mk (R.map s.hom))) hρ₁ hρ₂

include hη hi hp hρ₁ hρ₂ in
/-- **Decomposition of pushouts.** Every pushout cocone which is equivalent to a strict one is a
colimit of pushouts of compact generators. -/
theorem exists_isColimitOfCocones_span
    [∀ (J : Type w) [SmallCategory J] [CategoryTheory.IsCardinalFiltered J κ],
      PreservesColimitsOfShape J R]
    [∀ (J : Type w) [SmallCategory J] [CategoryTheory.IsCardinalFiltered J κ],
      PreservesColimitsOfShape J F]
    {P : RexCardinal.{w, max w u} κ _⦋0⦌ → Prop}
    (hPiso : ∀ x y, Nonempty (mk x ≅ mk y) → P y → P x)
    (hPcolim : ∀ ⦃Y : SSet.{max w u + 1}⦄, HasCardinalLT Y.N κ →
        ∀ φ : join Y Δ[0] ⟶ RexCardinal.{w, max w u} κ, IsColimitCocone φ →
          (∀ k : Y _⦋0⦌, P ((join.inl Y Δ[0] ≫ φ).app _ k)) →
            P (yonedaEquiv (join.inr Y Δ[0] ≫ φ)))
    (hP : ∀ (A : ShapeMarked T) [IsCardinalPresentable A κ],
        P (saturatedVertex e hκ hK ⟨R.obj A, (hR A).saturated⟩))
    (hP' : ∀ x, P x → IsExactAt e hκ hK x) (s : ShapeMarkedSpan T)
    {r : join Λ[2, 0] Δ[0] ⟶ RexCardinal.{w, max w u} κ}
    (hr : ∃ a : Edge ((ihomObj₀Equiv _ _).symm (strictCocone ρ
        (liftDiagram e hκ hK ((spanCellularDiagram e η hR i hF).obj s))))
      ((ihomObj₀Equiv _ _).symm r), a.IsEquivalence) :
    ∃ (Y : SSet.{max w u + 1}) (G : join Y Δ[0] ⟶ _), IsColimitOfCocones P G r := by
  have := isCardinalPresentable_shape e hκ hK
  have := ShapeMarked.isCardinalAccessibleCategory κ T
  have : IsCardinalAccessibleCategory (ShapeMarkedSpan T) κ :=
    inferInstance
  obtain ⟨D, _, _, Φ, c, ⟨hc⟩, hΦ, rfl⟩ := exists_isColimit_of_partialOrder κ s
  have := preservesColimitsOfShape_spanDiagram (D := D) R i
  refine ⟨_, _, isColimitOfCocones_cellularDiagram e η hR _ _ hκ hK hc hP' ρ hr
    (fun d ↦ isColimitCocone_spanCellularDiagram e hκ hK η hR hη i hF hi hρ₁ hρ₂ _) ?_⟩
  -- The values of the squares are compact generators.
  intro d x
  have hd := hΦ d
  generalize Φ.obj d = s at hd ⊢
  obtain ⟨h₁, h₂⟩ := (Comma.isCardinalPresentable_iff _ s).1 hd
  obtain ⟨_, _⟩ := (Comma.isCardinalPresentable_iff _ s.left).1 h₁
  have hF' (φ : Arrow (ShapeMarked T)) (hφ : HasColimitExtensions e φ.right)
      (h : P (saturatedVertex e hκ hK ⟨φ.right, hφ.saturated⟩)) :
      P (saturatedVertex e hκ hK ⟨F.obj φ, (hF φ hφ).saturated⟩) := by
    let q : (⟨F.obj φ, (hF φ hφ).saturated⟩ : (saturated e).FullSubcategory) ⟶
      ⟨φ.right, hφ.saturated⟩ := ObjectProperty.homMk (p.app φ)
    exact hPiso _ _ (nonempty_iso_saturatedVertex e hκ hK q (.of_rlp_monomorphisms (hp φ))) h
  have hV (x : SpanShape.{w}) : P (saturatedVertex e hκ hK
      (((spanCellularDiagram e η hR i hF).obj s).obj (.of x))) :=
    match x with
    | Option.none => hP _
    | Option.some ⟨true⟩ => hF' (Arrow.mk (R.map s.left.hom)) (hR _) (hP _)
    | Option.some ⟨false⟩ => hF' (Arrow.mk (R.map s.hom)) (hR _) (hP _)
  match x with
  | .of x => exact hV x
  | .star =>
    have h := hPcolim (hasCardinalLT_of_finite _ κ hκ.le) _
      (isColimitCocone_spanCellularDiagram e hκ hK η hR hη i hF hi hρ₁ hρ₂ s) fun k ↦ by
        rw [inl_comp_strictCocone_app_vertex]
        exact hV _
    rw [yonedaEquiv_inr_comp_strictCocone] at h
    exact h

end Decomposition

end SSet
