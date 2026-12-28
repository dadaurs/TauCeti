/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexPresentation
public import TauCeti.AlgebraicTopology.SimplicialCategory.SubcomplexCopresheaf
public import TauCeti.AlgebraicTopology.SimplicialNerve.ElementsTransport
import TauCeti.AlgebraicTopology.Quasicategory.InitialVertex

/-!
# The copresheaf corepresented by generators and relations

Let `A` be a simplicial set and `R` a class of cocones `K i ⋆ Δ[0] ⟶ A`. The simplicial copresheaf
`SSet.relationMaps` on the simplicial category of quasicategories with `κ`-small colimits sends `Y`
to the simplicial set of the maps `A ⟶ Y` that send the cocones in `R` to colimit cocones, with
equivalences as edges. If `k : A ⟶ B` presents the object `B` by the generators `A` and the
relations `R`, then restriction along `k` is a pointwise trivial fibration from the copresheaf
corepresented by `B`. So the elements of `SSet.relationMaps` have an initial vertex over `B`.

The copresheaf is given by an explicit formula. In contrast to the corepresentable one, it commutes
with filtered colimits if the generators and relations are small.

## Main definitions

* `SSet.relationMaps K R`: the copresheaf.

## Main results

* `SSet.IsColimitPresentation.rlp_toRelationMaps_app`: restriction to the generators.
* `SSet.IsColimitPresentation.exists_isInitialVertex_elements`: the initial vertex.
-/

public section

open CategoryTheory SimplicialCategory SimplicialNerve MonoidalClosed MonoidalCategory
  EnrichedCategory MorphismProperty Simplicial Opposite

universe w u w'

namespace SSet

open HomotopicalAlgebra modelCategoryQuillen in
/-- The target of a trivial fibration from a Kan complex is a Kan complex. -/
private lemma KanComplex.of_rlp {X Y : SSet.{u}} {p : X ⟶ Y} (hp : (monomorphisms SSet).rlp p)
    [KanComplex X] : KanComplex Y := by
  have := isSplitEpi_of_rlp_monomorphisms hp
  refine (isFibrant_iff Y).2 ((modelCategoryQuillen.fibration_iff _).2 fun S T i hi ↦
    ⟨fun {t b} sq ↦ ?_⟩)
  have := (modelCategoryQuillen.fibration_iff _).1 ((isFibrant_iff X).1 ‹_›) i hi
  have sq' : CommSq (t ≫ section_ p) i (Limits.terminal.from X) (Limits.terminal.from T) :=
    ⟨Subsingleton.elim _ _⟩
  exact ⟨⟨sq'.lift ≫ p, by simp, Subsingleton.elim _ _⟩⟩

open CatInftyΔ QCat

variable {κ : Cardinal.{w}} {ι : Type w'} (K : ι → SSet.{u}) {A : SSet.{u}}
  (R : ∀ i, (join (K i) Δ[0] ⟶ A) → Prop)

/-- The simplicial set of the maps `A ⟶ Y` that send the cocones in `R` to colimit cocones, with
equivalences as edges. -/
@[expose]
def relationSubcomplex (Y : SSet.{u}) : ((ihom A).obj Y).Subcomplex :=
  ((ihom A).obj Y).fullEnhancedSubcategory (fun F ↦ ∀ i φ, R i φ →
    IsColimitCocone (φ ≫ ihomObj₀Equiv A Y F)) ⊓ ((ihom A).obj Y).core

variable {K R} in
lemma range_le_relationSubcomplex_iff {T Y : SSet.{u}} (f : T ⟶ (ihom A).obj Y) :
    Subcomplex.range f ≤ relationSubcomplex K R Y ↔
      (∀ x i φ, R i φ → IsColimitCocone (φ ≫ ihomObj₀Equiv A Y (f.app _ x))) ∧
        ∀ x, (Edge.mk' (f.app _ x)).IsEquivalence := by
  rw [relationSubcomplex, le_inf_iff, range_le_fullEnhancedSubcategory_iff, range_le_core_iff]

private lemma ihomObj₀Equiv_sHomComp_app {Y Z : SSet.{u}} (F : ((ihom A).obj Y) _⦋0⦌)
    (G : ((ihom Y).obj Z) _⦋0⦌) :
    let H : ((ihom A).obj Z) _⦋0⦌ := (sHomComp A Y Z).app _ (F, G)
    ihomObj₀Equiv A Z H = ihomObj₀Equiv A Y F ≫ ihomObj₀Equiv Y Z G := by
  intro H
  rw [ihomObj₀Equiv_apply, ihomObj₀Equiv_apply, ihomObj₀Equiv_apply]
  ext n x
  rfl

/-- The simplicial sets `relationSubcomplex K R Y` are stable under composition with functors that
preserve `κ`-small colimits. -/
lemma range_relationSubcomplex_le (hK : IsCardinalShapeFamily κ K) (Y Z : RexSimplicial.{w, u} κ) :
    Subcomplex.range (((relationSubcomplex K R (toQCat.obj Y.obj.obj).obj).ι ⊗ₘ
        (toSSet (IsRexObject.{w, u} κ) (preservesCardinalSmallColimits κ)).map Y Z) ≫
      sHomComp A (toQCat.obj Y.obj.obj).obj (toQCat.obj Z.obj.obj).obj) ≤
        relationSubcomplex K R (toQCat.obj Z.obj.obj).obj := by
  refine le_inf ((range_le_fullEnhancedSubcategory_iff _ _).2 fun x i φ hφ ↦ ?_) ?_
  · obtain ⟨⟨F, hF⟩, G⟩ := x
    have hG := (hK.preservesColimitsOfShapes_iff _).2
      (preservesCardinalSmallColimits_rexι Y.property Z.property G)
    have h := hG i _ (((mem_fullEnhancedSubcategory_obj_zero_iff _ _).1 hF.1) i φ hφ)
    rw [Category.assoc] at h
    exact (congrArg (fun f ↦ IsColimitCocone (φ ≫ f)) (ihomObj₀Equiv_sHomComp_app F
      ((rexι Y.property Z.property).app _ G))).mpr h
  · refine le_trans ?_ (range_sHomComp_le_core A (toQCat.obj Y.obj.obj).obj
      (toQCat.obj Z.obj.obj).obj)
    rintro n _ ⟨⟨F, G⟩, rfl⟩
    exact ⟨⟨⟨F.val, F.property.2⟩, ((inclusion (fun X ↦ IsRexObject.{w, u} κ (toQCat.obj X))
      ((preservesCardinalSmallColimits κ).inverseImage toQCat)).map Y Z).app n G⟩, rfl⟩

/-- The simplicial copresheaf on the simplicial category of quasicategories with `κ`-small colimits
that sends `Y` to the simplicial set of the maps `A ⟶ Y` that send the cocones in `R` to colimit
cocones, with equivalences as edges. -/
@[expose]
noncomputable def relationMaps (hK : IsCardinalShapeFamily κ K) :
    SimplicialCopresheaf (RexSimplicial.{w, u} κ) :=
  .ofSubcomplex (toSSet (IsRexObject.{w, u} κ) (preservesCardinalSmallColimits κ)) A
    (fun Y ↦ relationSubcomplex K R (toQCat.obj Y.obj.obj).obj) (range_relationSubcomplex_le K R hK)

variable {K R}

/-- The values of `relationMaps` are the subcomplexes `relationSubcomplex`. -/
noncomputable abbrev relationMapsι (hK : IsCardinalShapeFamily κ K) {Y : QCat.{u}}
    (hY : IsRexObject.{w, u} κ Y) :
    (relationMaps K R hK).obj (rexMk Y hY) ⟶ (ihom A).obj Y.obj :=
  (relationSubcomplex K R Y.obj).ι

lemma toFunctor_relationMaps_map_ι (hK : IsCardinalShapeFamily κ K) {Y Z : QCat.{u}}
    (hY : IsRexObject.{w, u} κ Y) (hZ : IsRexObject.{w, u} κ Z) (F : Y ⟶ Z)
    (hF : PreservesCardinalSmallColimits F.hom κ) :
    (relationMaps K R hK).toFunctor.map (rexHom hY hZ F hF) ≫ relationMapsι hK hZ =
      relationMapsι hK hY ≫ (ihom A).map F.hom := by
  have h := SimplicialCopresheaf.toFunctor_ofSubcomplex_map_ι
    (toSSet (IsRexObject.{w, u} κ) (preservesCardinalSmallColimits κ)) A
    (fun Y ↦ relationSubcomplex K R (toQCat.obj Y.obj.obj).obj)
    (range_relationSubcomplex_le K R hK) (rexHom hY hZ F hF) F.hom
    (eHomEquiv_homMk_toSSet_map _ _ hY hZ F hF)
  exact h.trans (congrArg ((relationSubcomplex K R Y.obj).ι ≫ ·) (eHomWhiskerLeft_eq A F.hom))

section Corepresentable

variable (hK : IsCardinalShapeFamily κ K) {B : QCat.{u}} {k : A ⟶ B.obj}
  (hB : IsRexObject.{w, u} κ B)

private lemma ihomObj₀Equiv_rexι_pre_app {Y : QCat.{u}} (hY : IsRexObject.{w, u} κ Y)
    (k : A ⟶ B.obj)
    (x : (sHom (rexMk B hB) (rexMk Y hY)) _⦋0⦌) :
    ihomObj₀Equiv A Y.obj ((rexι hB hY ≫ (pre k).app Y.obj).app _ x) =
      k ≫ ihomObj₀Equiv B.obj Y.obj ((rexι hB hY).app _ x) := by
  obtain ⟨g, hg⟩ := (ihomObj₀Equiv B.obj Y.obj).symm.surjective ((rexι hB hY).app _ x)
  rw [NatTrans.comp_app_apply, ← hg, pre_app_app_ihomObj₀Equiv_symm, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply]

include hK in
private lemma range_rexι_pre_le (hk : ∀ i φ, R i φ → IsColimitCocone (φ ≫ k)) {Y : QCat.{u}}
    (hY : IsRexObject.{w, u} κ Y) :
    Subcomplex.range (rexι hB hY ≫ (pre k).app Y.obj) ≤ relationSubcomplex K R Y.obj :=
  (range_le_relationSubcomplex_iff _).2 ⟨fun x i φ hφ ↦ by
    have h := (hK.preservesColimitsOfShapes_iff _).2
      (preservesCardinalSmallColimits_rexι hB hY x) i _ (hk i φ hφ)
    rw [Category.assoc] at h
    exact (congrArg (fun f ↦ IsColimitCocone (φ ≫ f))
      (ihomObj₀Equiv_rexι_pre_app hB hY k x)).mpr h, fun x ↦
    (Edge.isEquivalence_iff_of_edge_eq (e := (Edge.mk' ((rexι hB hY).app _ x)).map
      ((pre k).app Y.obj)) rfl).1 ((isEquivalence_rexι hB hY x).map _)⟩

/-- Let `k : A ⟶ B` be a map to an object of `RexCardinal κ` that sends the cocones in `R` to
colimit cocones. Restriction along `k` maps the simplicial copresheaf corepresented by `B` to the
copresheaf `relationMaps K R` of the maps out of `A`. -/
noncomputable def corepresentableToRelationMaps (hk : ∀ i φ, R i φ → IsColimitCocone (φ ≫ k)) :
    SimplicialCopresheaf.Hom (.corepresentable (rexMk B hB)) (relationMaps K R hK) where
  app Y := Subcomplex.lift (rexι hB Y.property ≫ (pre k).app (toQCat.obj Y.obj.obj).obj)
    (range_rexι_pre_le hK hB hk Y.property)
  naturality Y Z := by
    let Φ := toSSet (IsRexObject.{w, u} κ) (preservesCardinalSmallColimits κ)
    refine (cancel_mono (relationSubcomplex K R (toQCat.obj Z.obj.obj).obj).ι).1 ?_
    have h₁ : eComp SSet (rexMk B hB) Y Z ≫ Φ.map (rexMk B hB) Z =
      (Φ.map (rexMk B hB) Y ⊗ₘ Φ.map Y Z) ≫ eComp SSet _ _ _ := Φ.map_comp _ _ _
    have h₂ := eComp_eHomWhiskerRight SSet k (toQCat.obj Y.obj.obj).obj (toQCat.obj Z.obj.obj).obj
    refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Subcomplex.lift_ι _ _))).trans ?_
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (Subcomplex.lift_ι _ (range_relationSubcomplex_le K R hK Y Z)))).symm
    rw [eHomWhiskerRight_eq, eHomWhiskerRight_eq] at h₂
    refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h₁)).trans ?_
    refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) h₂)).trans ?_
    ext n x
    rfl

@[reassoc]
lemma corepresentableToRelationMaps_app_ι (hk : ∀ i φ, R i φ → IsColimitCocone (φ ≫ k))
    {Y : QCat.{u}} (hY : IsRexObject.{w, u} κ Y) :
    (corepresentableToRelationMaps hK hB hk).app (rexMk Y hY) ≫ relationMapsι hK hY =
      rexι hB hY ≫ (pre k).app Y.obj :=
  Subcomplex.lift_ι _ (range_rexι_pre_le hK hB hk hY)

end Corepresentable

namespace IsColimitPresentation

variable (hK : IsCardinalShapeFamily κ K) {B : QCat.{u}} {k : A ⟶ B.obj}
  (hB : IsRexObject.{w, u} κ B)

/-- The simplicial copresheaf corepresented by an object that is presented by generators and
relations maps to the copresheaf of the maps out of the generators. -/
noncomputable abbrev toRelationMaps (hk : IsColimitPresentation K R k) :
    SimplicialCopresheaf.Hom (.corepresentable (rexMk B hB)) (relationMaps K R hK) :=
  corepresentableToRelationMaps hK hB fun _ φ ↦ hk.isColimitCocone φ

theorem rlp_toRelationMaps_app (hk : IsColimitPresentation K R k) (Y : RexSimplicial.{w, u} κ) :
    (monomorphisms SSet).rlp ((hk.toRelationMaps hK hB).app Y) := by
  intro S T i hi
  have : Mono i := hi
  have hr := range_rexι_pre_le hK hB (fun _ φ ↦ hk.isColimitCocone φ) Y.property
  refine ⟨fun {v s} sq ↦ ?_⟩
  obtain ⟨h₁, h₂⟩ := (range_le_relationSubcomplex_iff (s ≫ Subcomplex.ι _)).1 (by
    rintro n _ ⟨x, rfl⟩
    exact (s.app n x).property)
  obtain ⟨l, hl₁, hl₂⟩ := hk.exists_comp_rexι_comp_pre_eq hK hB Y.property i
    (s ≫ Subcomplex.ι _) v ((sq.w_assoc _).symm.trans
      ((Category.assoc _ _ _).trans (congrArg (v ≫ ·)
        (Subcomplex.lift_ι _ hr)))) h₁ h₂
  exact ⟨⟨l, hl₁, (cancel_mono (relationSubcomplex K R (toQCat.obj Y.obj.obj).obj).ι).1
    (((Category.assoc _ _ _).trans
    (congrArg (l ≫ ·) (Subcomplex.lift_ι _ hr))).trans hl₂)⟩⟩

include hB in
/-- The values of `relationMaps` are Kan complexes, if the generators and relations present an
object of `RexCardinal κ`. -/
theorem kanComplex_relationMaps_obj (hk : IsColimitPresentation K R k)
    (Y : RexSimplicial.{w, u} κ) : KanComplex ((relationMaps K R hK).obj Y) := by
  have hp := hk.rlp_toRelationMaps_app hK hB Y
  have : KanComplex ((SimplicialCopresheaf.corepresentable (rexMk B hB)).obj Y) :=
    inferInstanceAs (KanComplex (rexMk B hB ⟶[SSet] Y))
  exact .of_rlp hp

include hB in
/-- The elements of `relationMaps` form a left fibration, if the generators and relations present an
object of `RexCardinal κ`. -/
theorem leftFibration_elementsπ_relationMaps (hk : IsColimitPresentation K R k) :
    LeftFibration (relationMaps K R hK).elementsπ :=
  SimplicialCopresheaf.leftFibration_elementsπ _ fun Y ↦
    kanComplex_relationMaps_obj hK hB hk Y

/-- **The object presented by generators and relations corepresents `relationMaps`.** The elements
of the copresheaf have an initial vertex over the presented object. -/
theorem exists_isInitialVertex_elements_relationMaps (hk : IsColimitPresentation K R k) :
    ∃ e : (relationMaps K R hK).elements _⦋0⦌, (relationMaps K R hK).elements.IsInitialVertex e ∧
      (relationMaps K R hK).elementsπ.app _ e = (vertexEquiv _).symm (rexMk B hB) := by
  let φ := hk.toRelationMaps hK hB
  refine ⟨φ.elementsMap.app _ (SimplicialCopresheaf.elementsVertex
    (SimplicialCopresheaf.Collage.idHom (rexMk B hB))),
    (isInitialVertex_app_iff_of_rlp_monomorphisms (φ.rlp_elementsMap fun Y ↦
      hk.rlp_toRelationMaps_app hK hB Y) _).2
      (SimplicialCopresheaf.isInitialVertex_elementsVertex_idHom _), ?_⟩
  rw [← NatTrans.comp_app_apply, φ.elementsMap_π, SimplicialCopresheaf.elementsπ_app_elementsVertex]

end IsColimitPresentation

end SSet
