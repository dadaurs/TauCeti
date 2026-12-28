/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.Multilinear
public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.Uniqueness
public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.Universal
import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.Limit
import TauCeti.AlgebraicTopology.Quasicategory.CategoricalEquivalence.Presentable
import TauCeti.AlgebraicTopology.Quasicategory.Limit.ColimitCoconeEquivalence
import TauCeti.AlgebraicTopology.Quasicategory.RexFunctors.Equivalence

/-!
# Invariance of tensor products under equivalences

Let `A j` and `B j` be finitely many quasicategories with functors that preserve certain colimits.
If the `A j` are categorically equivalent to the `B j`, then the quasicategories that represent
functors out of `∏ A j` and out of `∏ B j` preserving colimits in each variable are categorically
equivalent.

## Main results

* `SSet.QCat.nonempty_iso_piObjLift`: maps to an elementwise product are naturally equivalent if
  their components are.
* `SSet.ColimitSketch.exists_isCategoricalEquivalence_of_pi`: the invariance.
* `SSet.ColimitSketch.IsUniversal.comp`: universal maps can be composed with categorical
  equivalences.

## References

* J. Lurie, *Higher Algebra*, §4.8.1.
-/

public section

universe w' u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite Simplicial

namespace SSet

variable {J : Type}

/-- An elementwise product of quasicategories is a quasicategory. -/
instance piObj.quasicategory (X : J → SSet.{u}) [∀ j, Quasicategory (X j)] :
    Quasicategory (piObj X) where
  hornFilling' _ _ σ₀ h0 hn := by
    choose σ hσ using fun j ↦ Quasicategory.hornFilling' (σ₀ ≫ proj X j) h0 hn
    exact ⟨lift σ, piObj.hom_ext fun j ↦ by rw [Category.assoc, lift_proj, hσ j]⟩

/-- The map from a product of function complexes to the function complex of the product. -/
@[expose]
def piObj.ihomLift (A : SSet.{u}) (Y : J → SSet.{u}) :
    (piObj fun j ↦ (ihom A).obj (Y j)) ⟶ (ihom A).obj (piObj Y) where
  app n := ↾fun x ↦ show Functor.HomObj _ _ _ from
    { app c a := ↾fun y j ↦ ((x j).app c a) y
      naturality f a := by
        ext y
        funext j
        exact ConcreteCategory.congr_hom ((x j).naturality f a) y }

lemma piObj.ihomLift_app_symm {A : SSet.{u}} {Y : J → SSet.{u}} (f : ∀ j, A ⟶ Y j) :
    (ihomLift A Y).app (op ⦋0⦌) (fun j ↦ (ihomObj₀Equiv _ _).symm (f j)) =
      (ihomObj₀Equiv _ _).symm (lift f) := by
  have h (x : (piObj fun j ↦ (ihom A).obj (Y j)) _⦋0⦌) : ihomObj₀Equiv _ _
      ((ihomLift A Y).app _ x) = lift fun j ↦ ihomObj₀Equiv _ _ (x j) := by
    refine (ihomObj₀Equiv_apply _).trans (piObj.hom_ext fun j ↦ ?_)
    rw [lift_proj, ihomObj₀Equiv_apply]
    rfl
  refine (Equiv.eq_symm_apply _).2 ((h _).trans ?_)
  exact piObj.hom_ext fun j ↦ Equiv.apply_symm_apply _ _

namespace QCat

/-- **Maps to an elementwise product.** They are naturally equivalent if their components are. -/
lemma nonempty_iso_piObjLift {A : QCat.{u}} {Y : J → SSet.{u}} [∀ j, Quasicategory (Y j)]
    {f g : ∀ j, A ⟶ (⟨Y j, inferInstance⟩ : QCat)} (h : ∀ j, Nonempty (f j ≅ g j)) :
    Nonempty ((ObjectProperty.homMk (piObj.lift fun j ↦ (f j).hom) :
      A ⟶ ⟨piObj Y, inferInstance⟩) ≅ ObjectProperty.homMk (piObj.lift fun j ↦ (g j).hom)) := by
  choose α hα using fun j ↦ exists_isEquivalence_of_iso (h j).some
  let e : Edge (X := piObj fun j ↦ (ihom A.obj).obj (Y j))
      (fun j ↦ (ihomObj₀Equiv _ _).symm (f j).hom) (fun j ↦ (ihomObj₀Equiv _ _).symm (g j).hom) :=
    .mk (fun j ↦ (α j).edge) (funext fun j ↦ (α j).src_eq) (funext fun j ↦ (α j).tgt_eq)
  have he : e.IsEquivalence := (Edge.isEquivalence_iff_of_edge_eq (e := .mk' _) (e' := e) rfl).1
    (piObj.isEquivalence_of_forall _ fun j ↦
      (Edge.isEquivalence_iff_of_edge_eq (e := α j) (e' := .mk' _) rfl).1 (hα j))
  exact nonempty_iso_of_isEquivalence (α := (e.map (piObj.ihomLift A.obj Y)).ofEq
    (piObj.ihomLift_app_symm _) (piObj.ihomLift_app_symm _))
      ((Edge.isEquivalence_ofEq_iff _ _).2 (he.map _))

/-- Categorical equivalences preserve colimits. -/
lemma IsCategoricalEquivalence.preservesColimitsOfShapes {ι : Type w'} (K : ι → SSet.{u})
    {X Y : QCat.{u}} {F : X ⟶ Y} (hF : IsCategoricalEquivalence F) :
    PreservesColimitsOfShapes K F.hom := fun i φ hφ ↦ by
  obtain ⟨_, _, ⟨a⟩, _⟩ := hF.exists_mutual_adjunction
  let c := coslice.objEquiv.symm ⟨φ, rfl⟩
  have hc : (coslice.objEquiv c).val = φ := congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  rw [← hc] at hφ ⊢
  exact (isColimitCocone_comp_iff c F.hom (Category.id_comp _)).2
    (a.leftAdjoint_isColimit_map ((isColimitCocone_iff c).1 hφ))

end QCat

namespace ColimitSketch

open QCat

variable {ι : Type w'} {K : ι → SSet.{u}}

/-- Continuous functors of several variables can be composed with colimit preserving functors in
each variable. -/
lemma isContinuous_piObjMap_comp {A B : J → SSet.{u}} {D : SSet.{u}} {f : ∀ j, A j ⟶ B j}
    (hf : ∀ j, PreservesColimitsOfShapes K (f j)) {g : piObj B ⟶ D}
    (hg : (ColimitSketch.pi fun j ↦ .ofSSet K (B j)).IsContinuous g) :
    (ColimitSketch.pi fun j ↦ .ofSSet K (A j)).IsContinuous (piObj.map f ≫ g) := by
  rintro i φ ⟨j, hj, hj'⟩
  refine (congrArg IsColimitCocone (Category.assoc φ (piObj.map f) g)).mp ?_
  refine hg i _ ⟨j, hf j i _ hj, fun j' h ↦ ?_⟩
  obtain ⟨x, hx⟩ := hj' j' h
  exact ⟨(f j').app _ x, (congrArg (· ≫ f j') hx).trans (const_comp _ _)⟩

/-- **Invariance of tensor products under equivalences.** Let `T` and `T'` represent functors out of
`∏ A j` and `∏ B j` that preserve colimits in each variable. If the `A j` are categorically
equivalent to the `B j`, then `T` and `T'` are categorically equivalent. -/
theorem exists_isCategoricalEquivalence_of_pi {A B : J → SSet.{u}} [∀ j, Quasicategory (A j)]
    [∀ j, Quasicategory (B j)] {f : ∀ j, (⟨A j, inferInstance⟩ : QCat) ⟶ ⟨B j, inferInstance⟩}
    (hf : ∀ j, IsCategoricalEquivalence (f j)) {T T' : QCat.{u}}
    (hT : HasColimitsOfShapes K T.obj) (hT' : HasColimitsOfShapes K T'.obj)
    {k : piObj A ⟶ T.obj} (hk : IsLocalEquivalence (X := .pi fun j ↦ .ofSSet K (A j))
      (Y := .ofSSet K T.obj) k)
    {k' : piObj B ⟶ T'.obj} (hk' : IsLocalEquivalence (X := .pi fun j ↦ .ofSSet K (B j))
      (Y := .ofSSet K T'.obj) k') :
    ∃ g : T ⟶ T', IsCategoricalEquivalence g ∧ PreservesColimitsOfShapes K g.hom ∧
      k ≫ g.hom = piObj.map (fun j ↦ (f j).hom) ≫ k' := by
  choose e he using fun j ↦ (isCategoricalEquivalence_iff_exists_equivalence _).mp (hf j)
  obtain rfl : (fun j ↦ (e j).hom) = f := funext he
  have he' (j) : IsCategoricalEquivalence (e j).inv :=
    (isCategoricalEquivalence_iff_exists_equivalence _).2 ⟨(e j).symm, rfl⟩
  have h₁ {S : QCat.{u}} {C : J → SSet.{u}} (hS : HasColimitsOfShapes K S.obj)
      {l : piObj C ⟶ S.obj} (hl : IsLocalEquivalence (X := .pi fun j ↦ .ofSSet K (C j))
        (Y := .ofSSet K S.obj) l) : (ColimitSketch.pi fun j ↦ .ofSSet K (C j)).IsContinuous l :=
    hl.isContinuous_comp hS (f := 𝟙 _) fun _ _ hφ ↦ hφ
  obtain ⟨a⟩ := nonempty_iso_piObjLift (A := ⟨piObj A, inferInstance⟩)
    fun j ↦ ⟨Bicategory.whiskerLeftIso (ObjectProperty.homMk (piObj.proj A j)) (e j).unit⟩
  obtain ⟨b⟩ := nonempty_iso_piObjLift (A := ⟨piObj B, inferInstance⟩)
    fun j ↦ ⟨Bicategory.whiskerLeftIso (ObjectProperty.homMk (piObj.proj B j)) (e j).counit⟩
  obtain ⟨g, hg, hg', h⟩ := IsLocalEquivalence.exists_isCategoricalEquivalence
    (X := .pi fun j ↦ .ofSSet K (A j)) (X' := .pi fun j ↦ .ofSSet K (B j))
    (hX := piObj.quasicategory A) (hX' := piObj.quasicategory B) hT hT'
    (k := ObjectProperty.homMk k) hk (k' := ObjectProperty.homMk k') hk'
    (ObjectProperty.homMk (piObj.map fun j ↦ (e j).hom.hom))
    (ObjectProperty.homMk (piObj.map fun j ↦ (e j).inv.hom))
    (isContinuous_piObjMap_comp (fun j ↦ (hf j).preservesColimitsOfShapes K) (h₁ hT' hk'))
    (isContinuous_piObjMap_comp (fun j ↦ (he' j).preservesColimitsOfShapes K) (h₁ hT hk))
    ⟨a⟩ ⟨b⟩
  exact ⟨g, hg, hg', congrArg (·.hom) h⟩

/-- Equivalent functors are simultaneously continuous. -/
lemma isContinuous_iff_of_isEquivalence {X : ColimitSketch K} {D : SSet.{u}} [D.Quasicategory]
    {f g : X.carrier ⟶ D} {e : Edge ((ihomObj₀Equiv _ D).symm f) ((ihomObj₀Equiv _ D).symm g)}
    (he : e.IsEquivalence) : X.IsContinuous f ↔ X.IsContinuous g :=
  forall_congr' fun _ ↦ forall_congr' fun φ ↦ forall_congr' fun _ ↦
    isColimitCocone_iff_of_isEquivalence (a := (e.map ((pre φ).app D)).ofEq
      (pre_app_app_ihomObj₀Equiv_symm _ _) (pre_app_app_ihomObj₀Equiv_symm _ _))
        ((Edge.isEquivalence_ofEq_iff _ _).2 (he.map _))

/-- A functor preserves colimits if and only if its restriction along a categorical equivalence
does. -/
lemma preservesColimitsOfShapes_comp_left_iff {B B' D : QCat.{u}} {e : B ⟶ B'}
    (he : IsCategoricalEquivalence e) {f : B' ⟶ D} :
    PreservesColimitsOfShapes K (e.hom ≫ f.hom) ↔ PreservesColimitsOfShapes K f.hom := by
  refine ⟨fun h ↦ ?_, (he.preservesColimitsOfShapes K).comp⟩
  obtain ⟨e, rfl⟩ := (isCategoricalEquivalence_iff_exists_equivalence _).1 he
  have h₁ : IsCategoricalEquivalence e.inv :=
    (isCategoricalEquivalence_iff_exists_equivalence _).2 ⟨e.symm, rfl⟩
  obtain ⟨α, hα⟩ := exists_isEquivalence_of_iso ((Bicategory.associator e.inv e.hom f).symm ≪≫
    Bicategory.whiskerRightIso e.counit f ≪≫ Bicategory.leftUnitor f)
  exact (isContinuous_iff_of_isEquivalence (X := ofSSet K B'.obj) hα).1
    ((h₁.preservesColimitsOfShapes K).comp h)

/-- Universal maps can be composed with categorical equivalences. -/
theorem IsUniversal.comp {X : ColimitSketch K} {P : ObjectProperty QCat.{u}} {B B' : QCat.{u}}
    {m : X.carrier ⟶ B.obj} (hm : IsUniversal P m) {e : B ⟶ B'} (he : IsCategoricalEquivalence e) :
    IsUniversal P (m ≫ e.hom) := by
  have hc : (ofSSet K B.obj).IsContinuous e.hom := he.preservesColimitsOfShapes K
  refine ⟨hm.isContinuous.comp hc, fun D hD ↦ ?_⟩
  have h₁ : IsCategoricalEquivalence
      (X := ⟨(ofSSet K B'.obj).functors D.obj, inferInstance⟩)
      (Y := ⟨(ofSSet K B.obj).functors D.obj, inferInstance⟩) (ObjectProperty.homMk
        (restrictFunctors (X := ofSSet K B.obj) (Y := ofSSet K B'.obj) e.hom fun _ ↦ hc.comp)) := by
    refine (he.pre_app D.obj).of_comp_fullEnhancedSubcategory_ι_eq (restrictFunctors_ι _ _)
      (fun x ↦ ?_) fun x y e he ↦
        (isContinuous_iff_of_isEquivalence (X := ofSSet K B.obj)
          (e := e.ofEq (Equiv.symm_apply_apply _ _).symm (Equiv.symm_apply_apply _ _).symm)
            ((Edge.isEquivalence_ofEq_iff _ _).2 he)).1
    obtain ⟨f, rfl⟩ := (ihomObj₀Equiv B'.obj D.obj).symm.surjective x
    rw [pre_app_app_ihomObj₀Equiv_symm]
    exact (Iff.of_eq (congrArg (ofSSet K B'.obj).IsContinuous
      (Equiv.apply_symm_apply (ihomObj₀Equiv B'.obj D.obj) _))).trans
        ((preservesColimitsOfShapes_comp_left_iff he
          (f := (ObjectProperty.homMk f : B' ⟶ D))).symm.trans
          (Iff.of_eq (congrArg (ofSSet K B.obj).IsContinuous
            (Equiv.apply_symm_apply (ihomObj₀Equiv B.obj D.obj) _)).symm))
  have h₂ := h₁.comp (hm.isCategoricalEquivalence D hD)
  refine (congrArg IsCategoricalEquivalence ?_).mp h₂
  exact ObjectProperty.hom_ext _ (restrictFunctors_comp (D := D.obj)
    (fun _ ↦ hm.isContinuous.comp) (fun _ ↦ hc.comp) rfl fun _ ↦ (hm.isContinuous.comp hc).comp)

end ColimitSketch

end SSet

end
