/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.Basic
public import Mathlib.CategoryTheory.Limits.Comma
public import Mathlib.CategoryTheory.Presentable.LocallyPresentable
public import Mathlib.CategoryTheory.SmallObject.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.Shrink
public import TauCeti.AlgebraicTopology.SimplicialSet.ULift
import Mathlib.CategoryTheory.Limits.Preserves.Ulift
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.CategoryTheory.Presentable.Comma
import Mathlib.CategoryTheory.Presentable.Presheaf
import Mathlib.CategoryTheory.Presentable.SharplyLT.Lemmas
import Mathlib.CategoryTheory.Presentable.Type
import TauCeti.CategoryTheory.SmallObject.LocallyPresentable

/-!
# Simplicial sets with marked maps out of given shapes

Let `T i` be a family of simplicial sets. We consider simplicial sets `X` together with sets `M i`
of labels and, for every label in `M i`, a map `T i ⟶ X`. We call these maps *marked*. A morphism
sends marked maps to marked maps, compatibly with the labels. These objects form a category
`SSet.ShapeMarked T`, a comma category.

When the shapes are the cones over given simplicial sets, a quasicategory with colimits of these
shapes is such an object, whose marked maps are the colimit cocones, and a presentation of a
quasicategory by generators and colimit relations is another one.

The category `SSet.ShapeMarked T` has colimits, computed on simplicial sets and labels, and it is
accessible. So every small class of morphisms permits the small object argument.

## Main definitions

* `SSet.ShapeMarked T`: the category.
* `SSet.ShapeMarked.mk`, `SSet.ShapeMarked.homMk`: constructors.
* `SSet.ShapeMarked.uliftFunctor`: universe lifts.

## Main results

* `SSet.ShapeMarked.exists_small_replacement`: the small object argument, for a family of morphisms
  between small objects of a larger universe.

## References

* J. Lurie, *Higher Topos Theory*, §§3.1 and 5.3.6.
-/

public section

open CategoryTheory Limits Simplicial

universe w u v w'

namespace SSet

variable {ι : Type w'}

/-- The functor that sends `X` to the family of the sets of maps `T i ⟶ X`. -/
@[expose, simps! obj map]
def shapeHom (T : ι → SSet.{u}) : SSet.{u} ⥤ (Discrete ι ⥤ Type u) where
  obj X := Discrete.functor fun i ↦ (T i ⟶ X)
  map f := Discrete.natTrans fun i ↦ TypeCat.ofHom fun g ↦ g ≫ f

/-- The functor `shapeHom T` preserves `κ`-filtered colimits when the shapes are `κ`-presentable. -/
instance isCardinalAccessible_shapeHom (T : ι → SSet.{u}) (κ : Cardinal.{u}) [Fact κ.IsRegular]
    [∀ i, IsCardinalPresentable (T i) κ] : (shapeHom T).IsCardinalAccessible κ where
  preservesColimitOfShape J _ _ :=
    preservesColimitsOfShape_of_evaluation _ _ fun i ↦ by
      have := preservesColimitsOfShape_of_isCardinalPresentable (T i.as) κ J
      exact inferInstanceAs (PreservesColimitsOfShape J (coyoneda.obj (.op (T i.as))))

instance isLocallyPresentable : IsLocallyPresentable.{u} SSet.{u} :=
  inferInstanceAs (IsLocallyPresentable.{u} (SimplexCategoryᵒᵖ ⥤ Type u))

instance isAccessible_shapeHom [Small.{u} ι] (T : ι → SSet.{u}) :
    Functor.IsAccessible.{u} (shapeHom T) := by
  have (i : ι) : IsPresentable.{u} (T i) := inferInstance
  choose κ hκ hT using fun i ↦ (this i).exists_cardinal
  obtain ⟨κ', hκ', h⟩ := Cardinal.SharplyLT.exists_of_small.{u} κ
  have (i : ι) : IsCardinalPresentable (T i) κ' := isCardinalPresentable_of_le _ (h i).le
  exact Functor.isAccessible_of_isCardinalAccessible _ κ'

/-- The category of simplicial sets with families of marked maps out of the shapes `T i`. -/
abbrev ShapeMarked (T : ι → SSet.{u}) :=
  Comma (𝟭 (Discrete ι ⥤ Type u)) (shapeHom T)

namespace ShapeMarked

variable {T : ι → SSet.{u}}

/-- The labels of the marked maps out of `T i`. -/
abbrev Label (A : ShapeMarked T) (i : ι) : Type u := A.left.obj ⟨i⟩

/-- The marked map with a given label. -/
@[expose]
def marked (A : ShapeMarked T) {i : ι} (m : A.Label i) : T i ⟶ A.right :=
  A.hom.app ⟨i⟩ m

/-- The simplicial set `X` with given marked maps. -/
@[expose, simps! right]
def mk (X : SSet.{u}) (M : ι → Type u) (c : ∀ i, M i → (T i ⟶ X)) : ShapeMarked T where
  left := Discrete.functor M
  right := X
  hom := Discrete.natTrans fun i ↦ TypeCat.ofHom (c i.as)

@[simp]
lemma marked_mk (X : SSet.{u}) (M : ι → Type u) (c : ∀ i, M i → (T i ⟶ X)) {i : ι}
    (m : (mk X M c).Label i) : (mk X M c).marked m = c i m := (rfl)

/-- Morphisms send marked maps to marked maps. -/
@[reassoc]
lemma marked_comp {A B : ShapeMarked T} (f : A ⟶ B) {i : ι} (m : A.Label i) :
    A.marked m ≫ f.right = B.marked (f.left.app ⟨i⟩ m) :=
  (congrArg (fun φ ↦ φ m) (NatTrans.congr_app f.w ⟨i⟩)).symm

/-- A morphism is a map of simplicial sets together with maps of labels that are compatible with the
marked maps. -/
@[expose]
def homMk {A B : ShapeMarked T} (f : A.right ⟶ B.right) (φ : ∀ i, A.Label i → B.Label i)
    (h : ∀ i m, A.marked m ≫ f = B.marked (φ i m)) : A ⟶ B where
  left := Discrete.natTrans fun ⟨i⟩ ↦ TypeCat.ofHom (φ i)
  right := f
  w := by
    ext ⟨i⟩ m
    exact (h i m).symm

@[simp]
lemma homMk_right {A B : ShapeMarked T} (f : A.right ⟶ B.right) (φ : ∀ i, A.Label i → B.Label i)
    (h : ∀ i m, A.marked m ≫ f = B.marked (φ i m)) : (homMk f φ h).right = f := (rfl)

@[simp]
lemma homMk_left_app {A B : ShapeMarked T} (f : A.right ⟶ B.right)
    (φ : ∀ i, A.Label i → B.Label i) (h : ∀ i m, A.marked m ≫ f = B.marked (φ i m)) (i : ι)
    (m : A.Label i) : (homMk f φ h).left.app ⟨i⟩ m = φ i m := (rfl)

lemma hom_ext {A B : ShapeMarked T} {f g : A ⟶ B} (h : f.right = g.right)
    (h' : ∀ i (m : A.Label i), f.left.app ⟨i⟩ m = g.left.app ⟨i⟩ m) : f = g :=
  CommaMorphism.ext (by ext ⟨i⟩ m; exact h' i m) h

/-! ### The small object argument -/

section

variable [Small.{u} ι]

instance : HasColimitsOfSize.{u, u} (ShapeMarked T) := inferInstance

instance : IsAccessibleCategory.{u} (ShapeMarked T) :=
  Comma.isAccessibleCategory _ _

instance (I : MorphismProperty (ShapeMarked T)) [MorphismProperty.IsSmall.{u} I] :
    MorphismProperty.HasSmallObjectArgument.{u} I :=
  MorphismProperty.hasSmallObjectArgument_of_isPresentable I fun _ _ _ _ ↦ inferInstance

end

/-! ### Universe lifts -/

section

variable {T : ι → SSet.{w}} {T' : ι → SSet.{max w u}}
  (e : ∀ i, T' i ≅ SSet.uliftFunctor.{u}.obj (T i))

/-- The universe lift of simplicial sets with marked maps. The shapes in the larger universe are
given up to isomorphism. -/
@[expose]
def uliftFunctor : ShapeMarked T ⥤ ShapeMarked T' :=
  Comma.map (F₁ := (Functor.whiskeringRight (Discrete ι) _ _).obj CategoryTheory.uliftFunctor.{u})
    (F₂ := SSet.uliftFunctor.{u})
    (F := (Functor.whiskeringRight (Discrete ι) _ _).obj CategoryTheory.uliftFunctor.{u})
    (𝟙 _)
    { app X := Discrete.natTrans fun i ↦
        TypeCat.ofHom fun f ↦ (e i.as).hom ≫ SSet.uliftFunctor.{u}.map f.down
      naturality X Y f := by
        ext i g
        exact (congrArg ((e i.as).hom ≫ ·) (SSet.uliftFunctor.{u}.map_comp _ _)).trans
          (Category.assoc _ _ _).symm }

@[simp]
lemma uliftFunctor_obj_right (A : ShapeMarked T) :
    ((uliftFunctor.{w, u} e).obj A).right = SSet.uliftFunctor.{u}.obj A.right := (rfl)

@[simp]
lemma uliftFunctor_map_right {A B : ShapeMarked T} (f : A ⟶ B) :
    ((uliftFunctor.{w, u} e).map f).right = SSet.uliftFunctor.{u}.map f.right := (rfl)

/-- The labels of the universe lift are the universe lifts of the labels. -/
@[expose]
def uliftLabelEquiv (A : ShapeMarked T) (i : ι) :
    ((uliftFunctor.{w, u} e).obj A).Label i ≃ A.Label i := Equiv.ulift

lemma marked_uliftFunctor (A : ShapeMarked T) {i : ι}
    (m : ((uliftFunctor.{w, u} e).obj A).Label i) :
    ((uliftFunctor.{w, u} e).obj A).marked m =
      (e i).hom ≫ SSet.uliftFunctor.{u}.map (A.marked (uliftLabelEquiv e A i m)) := (rfl)

lemma uliftLabelEquiv_map {A B : ShapeMarked T} (f : A ⟶ B) {i : ι}
    (m : ((uliftFunctor.{w, u} e).obj A).Label i) :
    uliftLabelEquiv e B i (((uliftFunctor.{w, u} e).map f).left.app ⟨i⟩ m) =
      f.left.app ⟨i⟩ (uliftLabelEquiv e A i m) := (rfl)

/-- Morphisms between universe lifts come from the smaller universe. -/
instance : (uliftFunctor.{w, u} e).Full where
  map_surjective {A B} f := by
    refine ⟨homMk (SSet.uliftFunctor.{u}.preimage f.right)
      (fun i m ↦ uliftLabelEquiv e B i (f.left.app ⟨i⟩ ((uliftLabelEquiv e A i).symm m)))
      fun i m ↦ ?_, ?_⟩
    · let r : SSet.uliftFunctor.{u}.obj A.right ⟶ SSet.uliftFunctor.{u}.obj B.right := f.right
      have h : ((e i).hom ≫ SSet.uliftFunctor.{u}.map (A.marked m)) ≫ r =
          (e i).hom ≫ SSet.uliftFunctor.{u}.map
            (B.marked (uliftLabelEquiv e B i (f.left.app ⟨i⟩ ((uliftLabelEquiv e A i).symm m)))) :=
        marked_comp f ((uliftLabelEquiv e A i).symm m)
      rw [Category.assoc, cancel_epi] at h
      apply SSet.uliftFunctor.{u}.map_injective
      rw [← h, Functor.map_comp]
      exact congrArg (_ ≫ ·) (SSet.uliftFunctor.{u}.map_preimage r)
    · refine hom_ext (SSet.uliftFunctor.{u}.map_preimage f.right) fun i m ↦ ?_
      apply (uliftLabelEquiv e B i).injective
      rw [uliftLabelEquiv_map, homMk_left_app, Equiv.symm_apply_apply]

instance : (uliftFunctor.{w, u} e).Faithful where
  map_injective {A B} f g h := by
    refine hom_ext (SSet.uliftFunctor.{u}.map_injective (congrArg (·.right) h)) fun i m ↦ ?_
    have h' := uliftLabelEquiv_map e f ((uliftLabelEquiv e A i).symm m)
    rw [h, uliftLabelEquiv_map, Equiv.apply_symm_apply] at h'
    exact h'.symm

/-- Every object of the larger universe with small sets of simplices and labels is a universe
lift. -/
theorem exists_iso_uliftFunctor_obj (B : ShapeMarked T') [Small.{w} (Σ n : ℕ, B.right _⦋n⦌)]
    [∀ i, Small.{w} (B.Label i)] :
    ∃ A : ShapeMarked T, Nonempty ((uliftFunctor.{w, u} e).obj A ≅ B) := by
  obtain ⟨X, ⟨a⟩⟩ := SSet.exists_iso_uliftFunctor_obj.{w, u} B.right
  let A : ShapeMarked T := mk X (fun i ↦ Shrink.{w} (B.Label i)) fun i m ↦
    SSet.uliftFunctor.{u}.preimage ((e i).inv ≫ B.marked ((equivShrink _).symm m) ≫ a.inv)
  have hA (i) (m : Shrink.{w} (B.Label i)) :
      (e i).hom ≫ SSet.uliftFunctor.{u}.map (SSet.uliftFunctor.{u}.preimage
        ((e i).inv ≫ B.marked ((equivShrink _).symm m) ≫ a.inv)) =
          B.marked ((equivShrink _).symm m) ≫ a.inv := by
    rw [Functor.map_preimage, Iso.hom_inv_id_assoc]
  let f : (uliftFunctor.{w, u} e).obj A ⟶ B :=
    homMk a.hom (fun i m ↦ (equivShrink _).symm (uliftLabelEquiv e A i m)) fun i m ↦
      (congrArg (· ≫ a.hom) (hA i (uliftLabelEquiv e A i m))).trans (by simp)
  let g : B ⟶ (uliftFunctor.{w, u} e).obj A :=
    homMk a.inv (fun i m ↦ (uliftLabelEquiv e A i).symm (equivShrink _ m)) fun i m ↦
      .symm ((hA i (equivShrink _ m)).trans (by rw [Equiv.symm_apply_apply]; rfl))
  refine ⟨A, ⟨⟨f, g, hom_ext a.hom_inv_id fun i m ↦ ?_, hom_ext a.inv_hom_id fun i m ↦ ?_⟩⟩⟩
  · exact (congrArg (uliftLabelEquiv e A i).symm (Equiv.apply_symm_apply _ _)).trans
      (Equiv.symm_apply_apply _ _)
  · exact (congrArg (equivShrink _).symm (Equiv.apply_symm_apply _ _)).trans
      (Equiv.symm_apply_apply _ _)

/-- Universe lifts preserve colimits. -/
theorem preservesColimitsOfShape_uliftFunctor (J : Type*) [Category* J]
    [HasColimitsOfShape J (Type w)] : PreservesColimitsOfShape J (uliftFunctor.{w, u} e) where
  preservesColimit {F} := by
    refine preservesColimit_of_preserves_colimit_cocone
      (Comma.coconeOfPreservesIsColimit F (colimit.isColimit _) (colimit.isColimit _)) ?_
    have : PreservesColimitsOfShape J SSet.uliftFunctor.{u, w} :=
      inferInstanceAs (PreservesColimitsOfShape J
        ((Functor.whiskeringRight SimplexCategoryᵒᵖ (Type w) (Type max w u)).obj
          CategoryTheory.uliftFunctor.{u, w}))
    refine Comma.fstSndJointlyReflectColimit ?_ ?_
    · exact isColimitOfPreserves ((Functor.whiskeringRight (Discrete ι) _ _).obj
        CategoryTheory.uliftFunctor.{u, w}) (colimit.isColimit (F ⋙ Comma.fst _ _))
    · exact isColimitOfPreserves SSet.uliftFunctor.{u, w} (colimit.isColimit (F ⋙ Comma.snd _ _))

open MorphismProperty in
/-- **The small object argument across universes.** If the universe lifts of the members of a small
class `I` lift against `p`, then so do the universe lifts of all the maps generated by `I`. -/
theorem hasLiftingProperty_uliftFunctor_map [Small.{w} ι] (I : MorphismProperty (ShapeMarked T))
    [MorphismProperty.IsSmall.{w} I] {M N : ShapeMarked T'}
    (p : M ⟶ N) (hI : ∀ ⦃A B : ShapeMarked T⦄ (i : A ⟶ B), I i →
      HasLiftingProperty ((uliftFunctor.{w, u} e).map i) p)
    {A B : ShapeMarked T} {i : A ⟶ B} (hi : I.rlp.llp i) :
    HasLiftingProperty ((uliftFunctor.{w, u} e).map i) p := by
  let W : MorphismProperty (ShapeMarked T') := (ofHoms fun _ : PUnit.{1} ↦ p).llp
  have hI' : I ≤ W.inverseImage (uliftFunctor.{w, u} e) := by
    rintro _ _ i hi _ _ _ ⟨_⟩
    exact hI i hi
  have (J : Type w) := preservesColimitsOfShape_uliftFunctor.{w, u} e (Discrete J)
  have : (W.inverseImage (uliftFunctor.{w, u} e)).IsStableUnderCobaseChange :=
    .mk' fun _ _ _ f g _ hg ↦ by
      have := preservesColimitsOfShape_uliftFunctor.{w, u} e WalkingSpan
      exact W.of_isPushout ((IsPushout.of_hasPushout f g).map (uliftFunctor.{w, u} e)).flip hg
  have : IsStableUnderTransfiniteComposition.{w} (W.inverseImage (uliftFunctor.{w, u} e)) :=
    { isStableUnderTransfiniteCompositionOfShape J _ _ _ _ := by
        have (K : Type w) [Preorder K] := preservesColimitsOfShape_uliftFunctor.{w, u} e K
        have : PreservesWellOrderContinuousOfShape J (uliftFunctor.{w, u} e) := { }
        infer_instance }
  have hle : I.rlp.llp ≤ W.inverseImage (uliftFunctor.{w, u} e) := by
    rw [llp_rlp_of_hasSmallObjectArgument.{w}, retracts_le_iff, transfiniteCompositions_le_iff,
      pushouts_le_iff, coproducts_le_iff]
    exact hI'
  exact hle _ hi _ (ofHoms.mk PUnit.unit)

instance (T : ι → SSet.{w}) : HasTerminal (ShapeMarked T) := by
  have : PreservesLimitsOfShape (Discrete PEmpty.{1}) (shapeHom T) :=
    preservesLimitsOfShape_of_evaluation _ _ fun i ↦
      inferInstanceAs (PreservesLimitsOfShape _ (coyoneda.obj (.op (T i.as))))
  exact Comma.hasLimitsOfShape

open MorphismProperty in
/-- **Small fibrant replacements.** Consider a small family of morphisms `f z` between objects with
small sets of simplices and labels. Every object `A` of the smaller universe has a morphism
`k : A ⟶ B` such that the universe lift of `B` has the extension property for the `f z`, and such
that the universe lift of `k` lifts against every morphism against which the `f z` lift. -/
theorem exists_small_replacement [Small.{w} ι] {Z : Type w} {X Y : Z → ShapeMarked T'}
    (f : ∀ z, X z ⟶ Y z) [∀ z, Small.{w} (Σ n : ℕ, (X z).right _⦋n⦌)]
    [∀ z, Small.{w} (Σ n : ℕ, (Y z).right _⦋n⦌)] [∀ z i, Small.{w} ((X z).Label i)]
    [∀ z i, Small.{w} ((Y z).Label i)] (A : ShapeMarked T) :
    ∃ (B : ShapeMarked T) (k : A ⟶ B),
      (∀ z (g : X z ⟶ (uliftFunctor.{w, u} e).obj B), ∃ l, f z ≫ l = g) ∧
      ∀ ⦃M N : ShapeMarked T'⦄ (p : M ⟶ N), (∀ z, HasLiftingProperty (f z) p) →
        HasLiftingProperty ((uliftFunctor.{w, u} e).map k) p := by
  choose X' eX using fun z ↦ exists_iso_uliftFunctor_obj.{w, u} e (X z)
  choose Y' eY using fun z ↦ exists_iso_uliftFunctor_obj.{w, u} e (Y z)
  let eX z := (eX z).some
  let eY z := (eY z).some
  let f' z : X' z ⟶ Y' z := (uliftFunctor.{w, u} e).preimage ((eX z).hom ≫ f z ≫ (eY z).inv)
  have hf' z : (uliftFunctor.{w, u} e).map (f' z) = (eX z).hom ≫ f z ≫ (eY z).inv :=
    (uliftFunctor.{w, u} e).map_preimage _
  let I : MorphismProperty (ShapeMarked T) := ofHoms f'
  let d := factorizationData I.rlp.llp I.rlp (terminal.from A)
  refine ⟨d.Z, d.i, fun z g ↦ ?_, fun M N p hp ↦ ?_⟩
  · let g' : X' z ⟶ d.Z := (uliftFunctor.{w, u} e).preimage ((eX z).hom ≫ g)
    have hg' : (uliftFunctor.{w, u} e).map g' = (eX z).hom ≫ g :=
      (uliftFunctor.{w, u} e).map_preimage _
    have := d.hp _ (ofHoms.mk z)
    have sq : CommSq g' (f' z) d.p (terminal.from _) := ⟨Subsingleton.elim _ _⟩
    refine ⟨(eY z).inv ≫ (uliftFunctor.{w, u} e).map sq.lift, ?_⟩
    have h := congrArg (uliftFunctor.{w, u} e).map sq.fac_left
    rw [Functor.map_comp, hf', hg', Category.assoc, Category.assoc, cancel_epi] at h
    exact h
  · refine hasLiftingProperty_uliftFunctor_map e I p ?_ d.hi
    rintro _ _ _ ⟨z⟩
    have := hp z
    rw [hf']
    infer_instance

end

end ShapeMarked

end SSet
