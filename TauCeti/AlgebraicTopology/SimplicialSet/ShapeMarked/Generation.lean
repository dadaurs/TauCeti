/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.SimplicialSet.ShapeMarked.Single
import TauCeti.AlgebraicTopology.SimplicialSet.Skeleton
import TauCeti.AlgebraicTopology.SimplicialSet.Subcomplex
import Mathlib.AlgebraicTopology.SimplicialSet.Monomorphisms
public import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton
public import Mathlib.CategoryTheory.Adjunction.Limits

/-!
# Generation of simplicial sets with marked maps

A class of simplicial sets with marked maps which is closed under coproducts and under pushouts
along monomorphisms, and which contains the simplices without marked maps and the shapes with their
universal marked map, contains all objects of finite dimension. If it is also closed under colimits
of sequences, then it contains all objects.

## Main definitions

* `SSet.ShapeMarked.unmarkedFunctor`: the functor to simplicial sets without marked maps, and
  `SSet.ShapeMarked.unmarkedAdjunction`, its right adjoint.
* `SSet.ShapeMarked.IsMono`: morphisms that are injective on simplices and on labels.
* `SSet.ShapeMarked.IsCellClosed`: the closure properties.

## Main results

* `SSet.ShapeMarked.isPushout_marked`: every object is obtained from its underlying simplicial set
  by a pushout that adds the marked maps.
* `SSet.ShapeMarked.IsCellClosed.of_hasDimensionLT`: the case of finite dimension.
* `SSet.ShapeMarked.IsCellClosed.of_sequential`: the general case.
-/

public section

open CategoryTheory Limits Simplicial Opposite

universe w u

namespace SSet.ShapeMarked

variable {ι : Type w} {T : ι → SSet.{w}}

variable (T) in
/-- The functor that sends a simplicial set to itself, without marked maps. -/
@[expose, simps]
def unmarkedFunctor : SSet.{w} ⥤ ShapeMarked T where
  obj := unmarked T
  map f := unmarkedDesc (A := unmarked T _) f
  map_id _ := unmarked_hom_ext rfl
  map_comp _ _ := unmarked_hom_ext rfl

variable (T) in
/-- Simplicial sets without marked maps are left adjoint to the underlying simplicial set. -/
@[expose]
def unmarkedAdjunction : unmarkedFunctor T ⊣ Comma.snd _ _ :=
  Adjunction.mkOfHomEquiv
    { homEquiv _ _ :=
        { toFun f := f.right
          invFun f := unmarkedDesc f
          left_inv _ := unmarked_hom_ext rfl
          right_inv _ := rfl }
      homEquiv_naturality_left_symm _ _ := unmarked_hom_ext rfl
      homEquiv_naturality_right _ _ := rfl }

instance : (unmarkedFunctor T).IsLeftAdjoint := (unmarkedAdjunction T).isLeftAdjoint

/-- Morphisms that are injective on simplices and on labels. -/
structure IsMono {ι : Type*} {T : ι → SSet.{u}} {A B : ShapeMarked T} (f : A ⟶ B) : Prop where
  /-- The map of simplicial sets is a monomorphism. -/
  mono_right : Mono f.right
  /-- The map of labels is injective. -/
  injective_label (i : ι) : Function.Injective (f.left.app ⟨i⟩ : A.Label i → B.Label i)

/-- A functor to sets that preserves coproducts preserves injectivity of coproducts of maps. -/
private lemma injective_map_sigmaMap {C : Type*} [Category* C] {I : Type w}
    [HasCoproductsOfShape I C] (G : C ⥤ Type w) [PreservesColimitsOfShape (Discrete I) G]
    {F F' : I → C} (f : ∀ i, F i ⟶ F' i) (h : ∀ i, Function.Injective (G.map (f i))) :
    Function.Injective (G.map (Limits.Sigma.map f)) := by
  have hF := isColimitCofanMkObjOfIsColimit G F _ (coproductIsCoproduct F)
  have hF' := isColimitCofanMkObjOfIsColimit G F' _ (coproductIsCoproduct F')
  have hf (i : I) (x : G.obj (F i)) : G.map (Limits.Sigma.map f) (G.map (Sigma.ι F i) x) =
      G.map (Sigma.ι F' i) (G.map (f i) x) := by
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← G.map_comp, ← G.map_comp,
      Sigma.ι_map]
  intro x y hxy
  obtain ⟨i, x, rfl⟩ := Cofan.inj_jointly_surjective_of_isColimit hF x
  obtain ⟨j, y, rfl⟩ := Cofan.inj_jointly_surjective_of_isColimit hF y
  have hxy' := (hf i x).symm.trans (hxy.trans (hf j y))
  obtain rfl := Cofan.eq_of_inj_apply_eq_of_isColimit hF' _ _ hxy'
  exact congrArg _ (h i (Cofan.inj_injective_of_isColimit hF' i hxy'))

/-- Coproducts of monomorphisms are monomorphisms. -/
theorem IsMono.sigmaMap {I : Type w} {F F' : I → ShapeMarked T} (f : ∀ i, F i ⟶ F' i)
    (hf : ∀ i, IsMono (f i)) : IsMono (Limits.Sigma.map f) where
  mono_right := (NatTrans.mono_iff_mono_app _).2 fun n ↦ (mono_iff_injective _).2 <|
    injective_map_sigmaMap (Comma.snd _ _ ⋙ (CategoryTheory.evaluation _ _).obj n) f fun i ↦
      (mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app _).1 (hf i).mono_right n)
  injective_label j :=
    injective_map_sigmaMap (Comma.fst _ _ ⋙
      (CategoryTheory.evaluation (Discrete ι) (Type w)).obj (Discrete.mk j)) f fun i ↦
      (hf i).injective_label j

/-- The closure properties of a class of simplicial sets with marked maps under cell
attachments. -/
structure IsCellClosed (X : ObjectProperty (ShapeMarked T)) : Prop where
  /-- The class is closed under isomorphisms. -/
  isClosedUnderIsomorphisms : X.IsClosedUnderIsomorphisms
  /-- The class contains the simplices. -/
  stdSimplex (n : ℕ) : X (unmarked T Δ[n])
  /-- The class contains the shapes. -/
  shape (i : ι) : X (single (𝟙 (T i)))
  /-- The class is closed under coproducts. -/
  sigma {I : Type w} (F : I → ShapeMarked T) (hF : ∀ i, X (F i)) : X (∐ F)
  /-- The class is closed under pushouts along monomorphisms. -/
  pushout {A B C P : ShapeMarked T} {t : A ⟶ C} {l : A ⟶ B} {r : C ⟶ P} {b : B ⟶ P}
    (h : IsPushout t l r b) (hl : IsMono l) (hA : X A) (hB : X B) (hC : X C) : X P

section Marks

variable (M : ShapeMarked T)

/-- The labels of all marked maps. -/
abbrev AllLabels : Type w := Σ i, M.Label i

/-- The coproduct of the shapes of the marked maps, without marks. -/
noncomputable abbrev shapes : ShapeMarked T := ∐ fun m : M.AllLabels ↦ unmarked T (T m.1)

/-- The coproduct of the shapes of the marked maps, with their marks. -/
noncomputable abbrev markedShapes : ShapeMarked T := ∐ fun m : M.AllLabels ↦ single (𝟙 (T m.1))

/-- The marks of the shapes. -/
noncomputable def shapesMap : M.shapes ⟶ M.markedShapes :=
  Limits.Sigma.map fun m ↦ unmarkedDesc (A := single (𝟙 (T m.1))) (𝟙 (T m.1))

/-- The marked maps, as a map of simplicial sets. -/
noncomputable def shapesDesc : M.shapes ⟶ unmarked T M.right :=
  Sigma.desc fun m ↦ unmarkedDesc (A := unmarked T M.right) (M.marked m.2)

/-- The marked maps, as a morphism. -/
noncomputable def markedShapesDesc : M.markedShapes ⟶ M :=
  Sigma.desc fun m ↦ singleDesc (M.marked m.2) m.2 (Category.id_comp _)

/-- **Every object is obtained by adding its marks.** -/
theorem isPushout_marked : IsPushout M.shapesDesc M.shapesMap
    (unmarkedDesc (𝟙 M.right)) M.markedShapesDesc := by
  have w : M.shapesDesc ≫ unmarkedDesc (𝟙 M.right) = M.shapesMap ≫ M.markedShapesDesc := by
    refine Sigma.hom_ext _ _ fun m ↦ ?_
    rw [shapesDesc, shapesMap, markedShapesDesc, Sigma.ι_comp_desc_assoc, Sigma.ι_map_assoc,
      Sigma.ι_comp_desc]
    exact unmarked_hom_ext ((Category.comp_id _).trans (Category.id_comp _).symm)
  have hs (s : PushoutCocone M.shapesDesc M.shapesMap) (m : M.AllLabels) :
      M.marked m.2 ≫ s.inl.right =
        (Sigma.ι (fun m : M.AllLabels ↦ single (𝟙 (T m.1))) m ≫ s.inr).right := by
    have h := congrArg (Sigma.ι (fun m : M.AllLabels ↦ unmarked T (T m.1)) m ≫ ·) s.condition
    simp only [shapesDesc, shapesMap, Sigma.ι_comp_desc_assoc, Sigma.ι_map_assoc] at h
    exact (congrArg (·.right) h).trans (Category.id_comp _)
  let d (s : PushoutCocone M.shapesDesc M.shapesMap) : M ⟶ s.pt :=
    homMk s.inl.right (fun i m ↦ (Sigma.ι (fun m : M.AllLabels ↦ single (𝟙 (T m.1))) ⟨i, m⟩ ≫
      s.inr).left.app ⟨i⟩ (singleLabel _)) fun i m ↦ (hs s ⟨i, m⟩).trans
        ((Category.id_comp _).symm.trans (marked_single_comp _))
  refine ⟨⟨w⟩, ⟨PushoutCocone.IsColimit.mk _ d (fun s ↦ unmarked_hom_ext (Category.id_comp _))
    (fun s ↦ Sigma.hom_ext _ _ fun m ↦ ?_) fun s k h₁ h₂ ↦ hom_ext ?_ fun i m ↦ ?_⟩⟩
  · rw [markedShapesDesc, Sigma.ι_comp_desc_assoc]
    exact single_hom_ext (hs s m) rfl
  · exact (Category.id_comp _).symm.trans (congrArg (·.right) h₁)
  · have h := congrArg (Sigma.ι (fun m : M.AllLabels ↦ single (𝟙 (T m.1))) ⟨i, m⟩ ≫ ·) h₂
    rw [markedShapesDesc, Sigma.ι_comp_desc_assoc] at h
    exact congrArg (fun f ↦ f.left.app ⟨i⟩ (singleLabel _)) h

theorem isMono_shapesMap : IsMono M.shapesMap :=
  .sigmaMap _ fun m ↦ ⟨inferInstanceAs (Mono (𝟙 (T m.1))), fun _ x ↦ isEmptyElim x⟩

end Marks

namespace IsCellClosed

variable {X : ObjectProperty (ShapeMarked T)} (hX : IsCellClosed X)

include hX

lemma of_iso {A B : ShapeMarked T} (e : A ≅ B) (hA : X A) : X B :=
  have := hX.isClosedUnderIsomorphisms
  X.prop_of_iso e hA

lemma skeleton (n : ℕ) (K : SSet.{w}) : X (unmarked T (K.skeleton n : SSet)) := by
  have hsum {I : Type w} (F : I → SSet.{w}) (hF : ∀ i, X (unmarked T (F i))) :
      X (unmarked T (∐ F)) :=
    hX.of_iso (PreservesCoproduct.iso (unmarkedFunctor T) F).symm (hX.sigma _ hF)
  rw [← skeletonOfMono_bot_eq_skeleton]
  induction n generalizing K with
  | zero =>
    rw [skeletonOfMono_bot_eq_skeleton, skeleton_zero]
    let A := ∐ fun _ : PEmpty.{w + 1} ↦ (Δ[0] : SSet.{w})
    let hA : IsInitial A := IsInitial.ofUniqueHom (fun _ ↦ Sigma.desc fun i ↦ PEmpty.elim i)
      (fun _ _ ↦ Sigma.hom_ext _ _ fun i ↦ PEmpty.elim i)
    exact hX.of_iso ((unmarkedFunctor T).mapIso
      (hA.uniqueUpToIso (isInitialOfNotNonempty Subcomplex.not_nonempty_bot)))
        (hsum _ fun i ↦ i.elim)
  | succ n ih =>
    let i := (⊥ : K.Subcomplex).ι
    have hB : X (unmarked T (relativeCellComplexOfMono.sigmaBoundary i n)) := by
      have h := ih (relativeCellComplexOfMono.sigmaBoundary i n)
      rw [skeletonOfMono_bot_eq_skeleton, skeleton_eq_top_of_hasDimensionLT] at h
      exact hX.of_iso ((unmarkedFunctor T).mapIso (Subcomplex.topIso _)) h
    have : Mono (relativeCellComplexOfMono.l i n) := inferInstanceAs (Mono (Limits.Sigma.map
      (fun (_ : relativeCellComplexOfMono.Cell i n) ↦ (∂Δ[n] : (Δ[n] : SSet.{w}).Subcomplex).ι)))
    exact hX.pushout ((relativeCellComplexOfMono.isPushout i n).map (unmarkedFunctor T))
      ⟨this, fun j x ↦
        isEmptyElim (α := (unmarked T (relativeCellComplexOfMono.sigmaBoundary i n)).Label j) x⟩ hB
      (hsum _ fun _ ↦ hX.stdSimplex n) (ih K)

/-- A class closed under cell attachments contains all objects of finite dimension. -/
theorem of_hasDimensionLT {n : ℕ} (hT : ∀ i, (T i).HasDimensionLT n) (M : ShapeMarked T)
    [M.right.HasDimensionLT n] : X M := by
  have h (K : SSet.{w}) [K.HasDimensionLT n] : X (unmarked T K) := by
    have := hX.skeleton n K
    rw [skeleton_eq_top_of_hasDimensionLT] at this
    exact hX.of_iso ((unmarkedFunctor T).mapIso (Subcomplex.topIso K)) this
  exact hX.pushout M.isPushout_marked M.isMono_shapesMap (hX.sigma _ fun m ↦ h _)
    (hX.sigma _ fun m ↦ hX.shape _) (h _)

/-- A class closed under cell attachments and under colimits of sequences contains all
objects. -/
theorem of_sequential (hseq : ∀ (F : ℕ ⥤ ShapeMarked T) (c : Cocone F), IsColimit c →
    (∀ n, X (F.obj n)) → X c.pt) (M : ShapeMarked T) : X M := by
  have h (K : SSet.{w}) : X (unmarked T K) := by
    refine hseq _ _ (isColimitOfPreserves (unmarkedFunctor T) (relativeCellComplex K).isColimit)
      fun n ↦ ?_
    have := hX.skeleton n K
    rwa [← skeletonOfMono_bot_eq_skeleton] at this
  exact hX.pushout M.isPushout_marked M.isMono_shapesMap (hX.sigma _ fun m ↦ h _)
    (hX.sigma _ fun m ↦ hX.shape _) (h _)

end IsCellClosed

end SSet.ShapeMarked
