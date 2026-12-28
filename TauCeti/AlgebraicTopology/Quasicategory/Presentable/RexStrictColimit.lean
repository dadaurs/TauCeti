/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexGeneratorsColimit
public import TauCeti.AlgebraicTopology.Quasicategory.Limit.Presentation
public import TauCeti.AlgebraicTopology.SimplicialNerve.Colimit
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexCoproduct
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexFibration

/-!
# Strict homotopy colimits of quasicategories with small colimits

Consider a diagram of saturated simplicial sets with marked cocones (`SSet.saturated`), its colimit
`P` in the category of simplicial sets with marked cocones, and a saturated replacement `P ⟶ S`. The
object `S` has the universal property of a homotopy colimit: families of maps out of the diagram
extend to `S`, uniquely up to a contractible choice
(`SSet.exists_comp_eHomWhiskerRight_saturatedToRex_eq`). For spans of monomorphisms and for
discrete diagrams, we deduce that the strict cocone with vertex `S` gives a colimit cocone in the
quasicategory `SSet.RexCardinal κ`. In contrast to the existence theorems for pushouts and
coproducts, these cocones depend functorially on the diagram.

## Main definitions

* `SSet.IsColimitCellular`: morphisms that lift against the maps against which the colimit cells
  lift.
* `SSet.liftDiagram`: the strict diagram in the simplicial category given by a diagram of saturated
  objects.

## Main results

* `SSet.isColimitCocone_strictCocone_span`: pushouts.
* `SSet.isColimitCocone_strictCocone_sigma`: coproducts.

## References

* J. Lurie, *Higher Topos Theory*, Theorem 4.2.4.1 and §5.3.6.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  SimplicialCategory SimplicialNerve Simplicial Opposite
  EnrichedCategory HomotopicalAlgebra SSet.modelCategoryQuillen

universe w u

namespace SSet

variable {κ : Cardinal.{w}} {ι : Type w} {K : ι → SSet.{max w u}}
  {T : ι → SSet.{w}} (e : ∀ i, join (K i) Δ[0] ≅ uliftFunctor.{u}.obj (T i))
  (hκ : Cardinal.aleph0 < κ) (hK : IsCardinalShapeFamily κ K)

/-- A morphism of simplicial sets with marked cocones is *cellular* if it lifts against the
morphisms against which the colimit cells lift. -/
@[expose]
def IsColimitCellular {A B : ShapeMarked T} (q : A ⟶ B) : Prop :=
  ∀ ⦃M N : ShapeMarked fun i ↦ join (K i) Δ[0]⦄ (p : M ⟶ N),
    (∀ z, HasLiftingProperty (colimitCellMap K z) p) →
      HasLiftingProperty ((ShapeMarked.uliftFunctor.{w, u} e).map q) p

section Lift

variable {W : Type w} [SmallCategory W] (V : W ⥤ (saturated e).FullSubcategory)
  {c₀ : Cocone (V ⋙ (saturated e).ι)} (hc₀ : IsColimit c₀) {S : (saturated e).FullSubcategory}
  (q : c₀.pt ⟶ S.obj) (hq : IsColimitCellular e q) (f : ∀ i, V.obj i ⟶ S)
  (hf : ∀ i, (f i).hom = c₀.ι.app i ≫ q)

include hc₀ hq hf in
/-- **The universal property of strict homotopy colimits.** Let `V` be a diagram of saturated
simplicial sets with marked cocones, `c₀` its colimit, and `q : c₀.pt ⟶ S` a cellular morphism to a
saturated object. A compatible family `v` of maps `Z ⟶ Hom(V j, Y)` extends to `Z ⟶ Hom(S, Y)`,
relative to a given extension over a simplicial subset of `Z`. -/
theorem exists_comp_eHomWhiskerRight_saturatedToRex_eq (Y : RexSimplicial.{w, max w u} κ)
    {X Z : SSet.{max w u}} (i : X ⟶ Z) [Mono i]
    (v : ∀ j, Z ⟶ sHom ((saturatedToRex e hκ hK).obj (V.obj j)) Y)
    (hv : ∀ ⦃j j' : W⦄ (g : j ⟶ j'),
      v j' ≫ eHomWhiskerRight SSet ((saturatedToRex e hκ hK).map (V.map g)) Y = v j)
    (t : X ⟶ sHom ((saturatedToRex e hκ hK).obj S) Y)
    (ht : ∀ j, i ≫ v j = t ≫ eHomWhiskerRight SSet ((saturatedToRex e hκ hK).map (f j)) Y) :
    ∃ l : Z ⟶ sHom ((saturatedToRex e hκ hK).obj S) Y, i ≫ l = t ∧
      ∀ j, l ≫ eHomWhiskerRight SSet ((saturatedToRex e hκ hK).map (f j)) Y = v j := by
  let U := ShapeMarked.uliftFunctor.{w, u} e
  have hk := IsSaturated.isColimitPresentation (B := U.obj S.obj) S.property (U.map q) hq
  let a (j : W) : (saturatedQCat e (V.obj j)).obj ⟶ uliftFunctor.{u}.obj c₀.pt.right :=
    uliftFunctor.{u}.map (c₀.ι.app j).right
  have hc₁ : IsColimit ((Comma.snd _ _ ⋙ uliftFunctor.{u}).mapCocone c₀) :=
    isColimitOfPreserves _ hc₀
  obtain ⟨Y, hY, rfl⟩ : ∃ (Y' : QCat.{max w u}) (hY : IsRexObject κ Y'), Y = rexMk Y' hY :=
    ⟨_, Y.property, rfl⟩
  have hX (j : W) := isRexObject_saturatedQCat hκ hK (V.obj j)
  have hS := isRexObject_saturatedQCat hκ hK S
  have hpre {M N : (saturated e).FullSubcategory} (g : M ⟶ N) {Z' : SSet.{max w u}}
      (z : Z' ⟶ sHom ((saturatedToRex e hκ hK).obj N) (rexMk Y hY)) :
      (z ≫ eHomWhiskerRight SSet ((saturatedToRex e hκ hK).map g) (rexMk Y hY)) ≫
        rexι (isRexObject_saturatedQCat hκ hK M) hY =
        (z ≫ rexι (isRexObject_saturatedQCat hκ hK N) hY) ≫
          (pre (uliftFunctor.{u}.map g.hom.right)).app Y.obj :=
    (Category.assoc _ _ _).trans ((congrArg (z ≫ ·) (eHomWhiskerRight_rexHom_rexι
      (isRexObject_saturatedQCat hκ hK M) (isRexObject_saturatedQCat hκ hK N) hY
      (saturatedQCatMap e g) _)).trans (Category.assoc _ _ _).symm)
  -- The family of maps on the colimit.
  let s : uliftFunctor.{u}.obj c₀.pt.right ⟶ (ihom Z).obj Y.obj := hc₁.desc
    { pt := (ihom Z).obj Y.obj
      ι :=
        { app j := ihomSwapEquiv _ Z Y.obj (v j ≫ rexι (hX j) hY)
          naturality j j' g := by
            refine (ihomSwapEquiv_comp_pre_app _ _).symm.trans ?_
            refine (congrArg _ ((hpre (V.map g) (v j')).symm.trans
              (congrArg (· ≫ rexι (hX j) hY) (hv g)))).trans ?_
            exact (Category.comp_id _).symm } }
  have hs (j : W) : a j ≫ s = ihomSwapEquiv _ Z Y.obj (v j ≫ rexι (hX j) hY) := hc₁.fac _ j
  obtain ⟨u', hu'⟩ := (ihomSwapEquiv _ Z Y.obj).surjective s
  have hu (j : W) : v j ≫ rexι (hX j) hY = u' ≫ (pre (a j)).app Y.obj :=
    (ihomSwapEquiv _ Z Y.obj).injective ((hs j).symm.trans
      ((congrArg (a j ≫ ·) hu'.symm).trans (ihomSwapEquiv_comp_pre_app _ _).symm))
  have hfa (j : W) : uliftFunctor.{u}.map (f j).hom.right =
      a j ≫ uliftFunctor.{u}.map q.right := by
    rw [hf]
    exact uliftFunctor.{u}.map_comp _ _
  refine hk.exists_comp_eHomWhiskerRight_eq (B := saturatedQCat e S) hK hS hX a (fun x ↦ ?_)
    (fun i φ hφ ↦ ?_) (fun j ↦ saturatedQCatMap e (f j))
    (fun j ↦ preservesCardinalSmallColimits_saturatedQCatMap hK (f j)) hfa hY i v u' t hu ?_
  · exact Types.jointly_surjective_of_isColimit
      (isColimitOfPreserves ((CategoryTheory.evaluation _ _).obj (op ⦋0⦌)) hc₁) x
  · obtain ⟨m, rfl⟩ := hφ
    obtain ⟨j, m', hm'⟩ := Types.jointly_surjective_of_isColimit
      (isColimitOfPreserves (Comma.fst (𝟭 (Discrete ι ⥤ Type w)) (shapeHom T) ⋙
        (CategoryTheory.evaluation (Discrete ι) (Type w)).obj ⟨i⟩) hc₀)
      ((ShapeMarked.uliftLabelEquiv e c₀.pt i) m)
    refine ⟨j, (U.obj (V.obj j).obj).marked (i := i) ⟨m'⟩, (V.obj j).property.isColimitCocone _, ?_⟩
    refine (ShapeMarked.marked_comp (U.map (c₀.ι.app j)) ⟨m'⟩).trans ?_
    exact congrArg (U.obj c₀.pt).marked (ULift.ext hm')
  · refine (ihomSwapEquiv _ X Y.obj).injective (hc₁.hom_ext fun j ↦ ?_)
    let r : X ⟶ (ihom (uliftFunctor.{u}.obj c₀.pt.right)).obj Y.obj :=
      t ≫ rexι hS hY ≫ (pre (uliftFunctor.{u}.map q.right)).app Y.obj
    have h : (i ≫ u') ≫ (pre (a j)).app Y.obj = r ≫ (pre (a j)).app Y.obj := by
      rw [Category.assoc, ← hu j]
      refine (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ rexι (hX j) hY) (ht j)).trans ((hpre (f j) t).trans ?_))
      rw [hfa]
      exact (Category.assoc _ _ _).trans ((congrArg (t ≫ ·) ((congrArg (rexι hS hY ≫ ·)
        (NatTrans.congr_app (pre_map (a j) (uliftFunctor.{u}.map q.right)) Y.obj)).trans
          (Category.assoc _ _ _).symm)).trans (Category.assoc _ _ _).symm)
    exact (ihomSwapEquiv_comp_pre_app _ _).symm.trans
      ((congrArg (ihomSwapEquiv _ X Y.obj) h).trans (ihomSwapEquiv_comp_pre_app _ _))

end Lift

/-- The strict diagram of quasicategories with `κ`-small colimits given by a diagram of saturated
simplicial sets with marked cocones, on a small model of the index category in the larger
universe. -/
@[expose]
noncomputable def liftDiagram {D : Type w} [SmallCategory D]
    (G : WithTerminal D ⥤ (saturated e).FullSubcategory) :
    WithTerminal (AsSmall.{max w u + 1} D) ⥤ RexSimplicial.{w, max w u} κ :=
  WithTerminal.map AsSmall.down ⋙ G ⋙ saturatedToRex e hκ hK

/-- The shape of spans. -/
abbrev SpanShape : Type w := WidePushoutShape (ULift.{w} Bool)

/-- The source of a span. -/
abbrev spanNone : SpanShape.{w} := none

/-- The targets of a span. -/
abbrev spanSome (j : Bool) : SpanShape.{w} := some ⟨j⟩

/-- The legs of a span. -/
abbrev spanInit (j : Bool) : spanNone.{w} ⟶ spanSome.{w} j := .init _

/-- The morphisms from the initial object of the shape of spans. -/
def SpanShape.fromNone (x : SpanShape.{w}) : spanNone ⟶ x :=
  match x with
  | Option.none => 𝟙 _
  | Option.some j => .init j

/-- The initial object of the shape of spans. -/
def isInitialSpan :
    IsInitial ((AsSmall.up : SpanShape.{w} ⥤ AsSmall.{max w u + 1} SpanShape.{w}).obj none) :=
  .ofUniqueHom (fun x ↦ AsSmall.up.map (SpanShape.fromNone (AsSmall.down.obj x)))
    fun _ _ ↦ congrArg AsSmall.up.map (Subsingleton.elim _ _)

section Strict

/-- Restriction along a monomorphism of saturated objects is a Kan fibration. -/
lemma fibration_eHomWhiskerRight_saturatedToRex {M N : (saturated e).FullSubcategory} (f : M ⟶ N)
    (hf : Mono (uliftFunctor.{u}.map f.hom.right)) (Y : RexSimplicial.{w, max w u} κ) :
    Fibration (eHomWhiskerRight SSet ((saturatedToRex e hκ hK).map f) Y) :=
  have : Mono (saturatedQCatMap e f).hom := hf
  fibration_eHomWhiskerRight_rexHom _ _ Y.property _ _

section Span

variable {H : WithTerminal SpanShape.{w} ⥤ (saturated e).FullSubcategory}
  {c₀ : Cocone ((WithTerminal.incl ⋙ H) ⋙ (saturated e).ι)} (hc₀ : IsColimit c₀)
  (q : c₀.pt ⟶ (H.obj .star).obj) (hq : IsColimitCellular e q)
  (hf : ∀ i, (H.map (WithTerminal.homFrom i)).hom = c₀.ι.app i ≫ q)

/-- The morphism of the diagram given by a leg of the span. -/
abbrev spanLeg (H : WithTerminal SpanShape.{w} ⥤ (saturated e).FullSubcategory) (j : Bool) :
    H.obj (.of spanNone) ⟶ H.obj (.of (spanSome j)) :=
  H.map (WithTerminal.incl.map (spanInit j))

/-- The morphism from a leg of the span to the cone point. -/
abbrev spanCocone (H : WithTerminal SpanShape.{w} ⥤ (saturated e).FullSubcategory) (j : Bool) :
    H.obj (.of (spanSome j)) ⟶ H.obj .star :=
  H.map (WithTerminal.homFrom _)

/-- The two composites from the source of the span to the cone point. -/
lemma spanLeg_comp_spanCocone (j : Bool) :
    spanLeg e H j ≫ spanCocone e H j = H.map (WithTerminal.homFrom spanNone) :=
  (H.map_comp _ _).symm.trans (H.congr_map (WithTerminal.starTerminal.hom_ext _ _))

include hc₀ hq hf in
/-- The pushout case of `exists_comp_eHomWhiskerRight_saturatedToRex_eq`, as a lifting property. -/
theorem hasLiftingProperty_pullbackLift_span (Y : RexSimplicial.{w, max w u} κ)
    (h : eHomWhiskerRight SSet ((saturatedToRex e hκ hK).map (spanCocone e H true)) Y ≫
        eHomWhiskerRight SSet ((saturatedToRex e hκ hK).map (spanLeg e H true)) Y =
      eHomWhiskerRight SSet ((saturatedToRex e hκ hK).map (spanCocone e H false)) Y ≫
        eHomWhiskerRight SSet ((saturatedToRex e hκ hK).map (spanLeg e H false)) Y)
    {X Z : SSet.{max w u}} (i : X ⟶ Z) [Mono i] :
    HasLiftingProperty i (pullback.lift _ _ h) := by
  refine ⟨fun {t b} sq ↦ ?_⟩
  let R := saturatedToRex e hκ hK
  let b₁ := b ≫ pullback.fst _ _
  let b₂ := b ≫ pullback.snd _ _
  let v : ∀ j : SpanShape.{w}, Z ⟶ sHom (R.obj (H.obj (WithTerminal.incl.obj j))) Y := fun j ↦
    match j with
    | Option.none => b₁ ≫ eHomWhiskerRight SSet (R.map (spanLeg e H true)) Y
    | Option.some ⟨true⟩ => b₁
    | Option.some ⟨false⟩ => b₂
  obtain ⟨l, hl, hl'⟩ := exists_comp_eHomWhiskerRight_saturatedToRex_eq e hκ hK
    (WithTerminal.incl ⋙ H) hc₀ q hq (fun j ↦ H.map (WithTerminal.homFrom j)) hf Y i v (by
      rintro _ _ (_ | ⟨⟨_ | _⟩⟩)
      · refine (congrArg (_ ≫ ·) ((congrArg (fun g ↦ eHomWhiskerRight SSet (R.map g) Y)
          ((WithTerminal.incl ⋙ H).map_id _)).trans ?_)).trans (Category.comp_id _)
        exact (congrArg (eHomWhiskerRight SSet · Y) (R.map_id _)).trans (eHomWhiskerRight_id _ _ _)
      · refine (Category.assoc _ _ _).trans ((congrArg (b ≫ ·) pullback.condition.symm).trans ?_)
        exact (Category.assoc _ _ _).symm
      · rfl) t (by
      have h₁ : i ≫ b₁ = t ≫ eHomWhiskerRight SSet (R.map (spanCocone e H true)) Y := by
        rw [← Category.assoc, ← sq.w, Category.assoc, pullback.lift_fst]
      have h₂ : i ≫ b₂ = t ≫ eHomWhiskerRight SSet (R.map (spanCocone e H false)) Y := by
        rw [← Category.assoc, ← sq.w, Category.assoc, pullback.lift_snd]
      rintro (_ | ⟨_ | _⟩)
      · refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans
          ((Category.assoc _ _ _).trans (congrArg (t ≫ ·) ?_)))
        refine (eHomWhiskerRight_comp _ _ _ _).symm.trans
          (congrArg (eHomWhiskerRight SSet · Y) ?_)
        exact (R.map_comp _ _).symm.trans (congrArg R.map (spanLeg_comp_spanCocone e true))
      · exact h₂
      · exact h₁)
  exact ⟨⟨l, hl, pullback.hom_ext (by
    rw [Category.assoc, pullback.lift_fst]
    exact hl' (spanSome true)) (by
    rw [Category.assoc, pullback.lift_snd]
    exact hl' (spanSome false))⟩⟩

include hc₀ hq hf in
/-- **Strict homotopy pushouts are pushouts.** Let `H` be a cocone on a span of
saturated simplicial sets with marked cocones, one leg of which is a monomorphism, and whose cone
point is a cellular saturated replacement of the pushout. Then `H` gives a colimit cocone in
`RexCardinal κ`. -/
theorem isColimitCocone_strictCocone_span
    (hH : Mono (uliftFunctor.{u}.map (spanLeg e H true).hom.right))
    {ρ : (Λ[2, 0] : SSet.{max w u + 1}) ⟶ nerve (AsSmall.{max w u + 1} SpanShape.{w})}
    (hρ₁ : horn₂₀.ι₀₁ ≫ ρ = SSet.yonedaEquiv.symm
      (ComposableArrows.mk₁ (isInitialSpan.{w, u}.to (AsSmall.up.obj (spanSome true)))))
    (hρ₂ : horn₂₀.ι₀₂ ≫ ρ = SSet.yonedaEquiv.symm
      (ComposableArrows.mk₁ (isInitialSpan.{w, u}.to (AsSmall.up.obj (spanSome false))))) :
    IsColimitCocone (strictCocone ρ (liftDiagram e hκ hK H)) := by
  refine isColimitCocone_horn₂₀ _ isInitialSpan hρ₁ hρ₂
    (fibration_eHomWhiskerRight_saturatedToRex e hκ hK _ hH) fun Y X Z i hi ↦ ?_
  have : Mono i := hi
  exact hasLiftingProperty_pullbackLift_span e hκ hK hc₀ q hq hf Y _ i

end Span

section Coproduct

variable {I₀ : Type w} {H : WithTerminal (Discrete I₀) ⥤ (saturated e).FullSubcategory}
  {c₀ : Cocone ((WithTerminal.incl ⋙ H) ⋙ (saturated e).ι)} (hc₀ : IsColimit c₀)
  (q : c₀.pt ⟶ (H.obj .star).obj) (hq : IsColimitCellular e q)
  (hf : ∀ i, (H.map (WithTerminal.homFrom i)).hom = c₀.ι.app i ≫ q)

/-- Families indexed by the target of an equivalence are determined by a family indexed by its
source. -/
lemma exists_forall_apply_eq {I : Type*} {J : Type*} (b : I ≃ J) {P : J → Type*}
    (f : ∀ i, P (b i)) : ∃ g : ∀ j : Discrete J, P j.as, ∀ i, g ⟨b i⟩ = f i :=
  ⟨fun j ↦ b.piCongrLeft P f j.as, b.piCongrLeft_apply_apply P f⟩

include hc₀ hq hf in
/-- The coproduct case of `exists_comp_eHomWhiskerRight_saturatedToRex_eq`, as a lifting
property. -/
theorem hasLiftingProperty_widePullbackLift {I : Type (max w u + 1)} (b : I ≃ I₀)
    [HasLimitsOfShape (WidePullbackShape I) SSet.{max w u}] (Y : RexSimplicial.{w, max w u} κ)
    {X Z : SSet.{max w u}} (i : X ⟶ Z) [Mono i] :
    HasLiftingProperty i (WidePullback.lift (toUnit _)
      (fun i ↦ eHomWhiskerRight SSet
        ((saturatedToRex e hκ hK).map (H.map (WithTerminal.homFrom (Discrete.mk (b i))))) Y)
      (fun _ ↦ toUnit_unique _ _) :
        ((saturatedToRex e hκ hK).obj (H.obj .star) ⟶[SSet] Y) ⟶
          widePullback (𝟙_ SSet)
            (fun i ↦ ((saturatedToRex e hκ hK).obj (H.obj (.of (Discrete.mk (b i)))) ⟶[SSet] Y))
            fun _ ↦ toUnit _) := by
  refine ⟨fun {t s} sq ↦ ?_⟩
  let R := saturatedToRex e hκ hK
  obtain ⟨v, hv⟩ : ∃ v : ∀ j : Discrete I₀, Z ⟶ sHom (R.obj (H.obj (WithTerminal.incl.obj j))) Y,
      ∀ i, v ⟨b i⟩ = s ≫ WidePullback.π _ i :=
    exists_forall_apply_eq b (P := fun j ↦ Z ⟶ sHom (R.obj (H.obj (WithTerminal.incl.obj ⟨j⟩))) Y)
      fun i ↦ s ≫ WidePullback.π _ i
  obtain ⟨l, hl, hl'⟩ := exists_comp_eHomWhiskerRight_saturatedToRex_eq e hκ hK
    (WithTerminal.incl ⋙ H) hc₀ q hq (fun j ↦ H.map (WithTerminal.homFrom j)) hf Y i v (by
      rintro j j' g
      obtain rfl : j = j' := Discrete.ext (Discrete.eq_of_hom g)
      obtain rfl : g = 𝟙 _ := Subsingleton.elim _ _
      refine (congrArg (_ ≫ ·) ((congrArg (fun g ↦ eHomWhiskerRight SSet (R.map g) Y)
        ((WithTerminal.incl ⋙ H).map_id _)).trans ?_)).trans (Category.comp_id _)
      exact (congrArg (eHomWhiskerRight SSet · Y) (R.map_id _)).trans (eHomWhiskerRight_id _ _ _))
    t (by
      rintro ⟨j⟩
      obtain ⟨i', rfl⟩ := b.surjective j
      rw [hv, ← Category.assoc, ← sq.w, Category.assoc, WidePullback.lift_π])
  exact ⟨⟨l, hl, WidePullback.hom_ext _ _ _ (fun i' ↦ by
    rw [Category.assoc, WidePullback.lift_π]
    exact (hl' ⟨b i'⟩).trans (hv i')) (toUnit_unique _ _)⟩⟩

include hc₀ hq hf in
/-- **Strict homotopy coproducts are coproducts.** Let `H` be a cocone on a family of saturated
simplicial sets with marked cocones, whose cone point is a cellular saturated replacement of the
coproduct. Then `H` gives a colimit cocone in `RexCardinal κ`. -/
theorem isColimitCocone_strictCocone_sigma {I : Type (max w u + 1)} (b : I ≃ I₀)
    {ρ : (∐ fun _ : I ↦ (Δ[0] : SSet.{max w u + 1})) ⟶
      nerve (AsSmall.{max w u + 1} (Discrete I₀))}
    (hρ : ∀ i, Sigma.ι _ i ≫ ρ = const (nerveEquiv.symm (AsSmall.up.obj ⟨b i⟩))) :
    IsColimitCocone (strictCocone ρ (liftDiagram e hκ hK H)) := by
  have : Small.{w} I := ⟨_, ⟨b⟩⟩
  have : Small.{max w u} I := small_lift.{_, max w u, w} I
  have := hasLimitsOfShape_widePullbackShape.{max w u} I
  refine isColimitCocone_sigma _ (b := fun i ↦ AsSmall.up.obj ⟨b i⟩) hρ fun Y X Z i hi ↦ ?_
  have : Mono i := hi
  exact hasLiftingProperty_widePullbackLift e hκ hK hc₀ q hq hf b Y i

end Coproduct

end Strict

end SSet
