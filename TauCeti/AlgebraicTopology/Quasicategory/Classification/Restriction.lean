/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.Classification.ClassifyingMap
public import TauCeti.AlgebraicTopology.Quasicategory.Classification.Gluing
public import TauCeti.AlgebraicTopology.Quasicategory.StrictDiagram.ModelHomotopy
import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.DiagramUniqueness
import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.StrictFamily
import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.MultilinearReplacement
import TauCeti.AlgebraicTopology.Quasicategory.StrictDiagram.IndexRestriction

/-!
# Restriction and transport of classifying maps

We restrict a strict family of `κ`-presentable symmetric monoidal quasicategories over the simplices
of `K` along a map `f : L ⟶ K`. If the family is classified by a functor `Φ` on `K` then the
restriction is classified by the restriction of `Φ`. A strict family with a levelwise equivalence to
a family classified by `Φ` is classified by `Φ`. Conversely, families classified by the same functor
are levelwise equivalent.

## Main definitions and results

* `SSet.PresentableFamily.comap`: the restriction.
* `SSet.PresentableFamily.IsClassifiedBy.comap`
* `SSet.PresentableFamily.IsClassifiedBy.of_isLevelwiseEquivalence`
* `SSet.PresentableFamily.IsClassifiedBy.levelwiseEquivalent`

## References

* J. Lurie, *Higher Algebra*, Remark 2.4.2.6 and §4.8.1.
-/

public section

universe v u w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial TauCeti
  SimplicialCategory SimplicialNerve SSet.InfinityOperad

open scoped Prod

namespace SSet

open QCat MultilinearOperators CopresheafDiagram TauCeti.SSet

/-- The last vertex map is natural. -/
@[reassoc]
lemma SimplexIndex.nerveMap_map_lastVertex {S T : SSet.{u}} (f : S ⟶ T) :
    nerveMap (SimplexIndex.map f) ≫ lastVertex T = lastVertex S ≫ f := by
  have h := lastVertexMap.naturality f
  have h' : nerveMapHetero.{u, 0, u} (ULiftHom.down : SimplexIndex S ⥤ _) ≫
      simplicesNerve.map f = nerveMap (SimplexIndex.map f) ≫
        nerveMapHetero.{u, 0, u} (ULiftHom.down : SimplexIndex T ⥤ _) :=
    (nerveMapHetero_comp_nerveMap.{u, 0, u} (ULiftHom.down : SimplexIndex S ⥤ _) _).trans
      (nerveMap_comp_nerveMapHetero.{u, 0, u} (SimplexIndex.map f)
        (ULiftHom.down : SimplexIndex T ⥤ _)).symm
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ lastVertexMap.app T) h'.symm).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h).trans (Category.assoc _ _ _).symm)))

/-- The diagram of the restriction of a functor to commutative algebras along a functor. -/
@[reassoc]
lemma commAlgebras.toDiagram_nerveMap_comp {X : SSet.{u}} {q : X ⟶ nerve FinPointed.{u}}
    {T T' : Type u} [SmallCategory T] [SmallCategory T'] (F : T' ⥤ T)
    (Φ : nerve T ⟶ commAlgebras q) :
    toDiagram (nerveMap F ≫ Φ) = nerveMap ((𝟭 FinPointed.{u}).prod F) ≫ toDiagram Φ := by
  rw [toDiagram_def, toDiagram_def, Category.assoc, ihomOver.homEquiv_comp_coe, ← Category.assoc,
    ← Category.assoc]
  congr 1
  ext1
  · rw [Category.assoc, whiskerLeft_fst, Category.assoc, nerve.prodIso_hom_fst,
      nerve.prodIso_hom_fst]
    rfl
  · rw [Category.assoc, whiskerLeft_snd, Category.assoc, nerve.prodIso_hom_snd,
      nerve.prodIso_hom_snd_assoc]
    rfl

namespace PresentableFamily

private instance : Small.{v} FinPointed.{u} :=
  small_of_injective (f := FinPointed.len) fun _ _ h ↦ congrArg FinPointed.mk h

private instance : LocallySmall.{v} FinPointed.{u} :=
  ⟨fun _ _ ↦ small_of_injective (f := FinPointed.Hom.toFun) fun _ _ h ↦
    FinPointed.hom_ext (congrFun h)⟩

private instance {A B : Type*} [Category* A] [Category* B] [LocallySmall.{v} A]
    [LocallySmall.{v} B] : LocallySmall.{v} (A × B) :=
  ⟨fun x y ↦ inferInstanceAs (Small.{v} ((x.1 ⟶ y.1) × (x.2 ⟶ y.2)))⟩

attribute [local instance] uliftCategory

variable {κ : Cardinal.{w}} {K L : SSet.{w + 1}} (S : PresentableFamily κ K) (f : L ⟶ K)

/-- **The restriction of a strict family.** -/
@[expose, simps functor]
def comap : PresentableFamily κ L where
  functor := (𝟭 _).prod (SimplexIndex.map f) ⋙ S.functor
  quasicategory _ := S.quasicategory _
  isSegalDiagram t := S.isSegalDiagram ((SimplexIndex.map f).obj t)
  presentable t := S.presentable ((SimplexIndex.map f).obj t)
  isMultilinearFamily :=
    ⟨fun t ↦ S.isMultilinearFamily.isMultilinearMonoid ((SimplexIndex.map f).obj t),
      fun g ↦ S.isMultilinearFamily.preservesColimitsOfShapes ((SimplexIndex.map f).map g)⟩
  isCategoricalEquivalence_transition g hg :=
    S.isCategoricalEquivalence_transition ((SimplexIndex.map f).map g) hg

lemma PreservesCompactObjects.comap {S : PresentableFamily κ K} (hS : S.PreservesCompactObjects) :
    (S.comap f).PreservesCompactObjects :=
  fun _ _ β x hx j ↦ hS (((𝟭 _).prod (SimplexIndex.map f)).map β) x hx j

variable {S} {Φ : uliftFunctor.{w + 2}.obj K ⟶ commAlgebras (projection
    (toFinPointed smallShape.{w, w + 1} (PresentableTensor.objects.{w, w + 1} κ)))}

/-- The restriction is classified by the restriction. -/
theorem IsClassifiedBy.comap (h : S.IsClassifiedBy Φ) :
    (S.comap f).IsClassifiedBy (uliftFunctor.{w + 2}.map f ≫ Φ) := by
  let F : ULift.{w + 2} (FinPointed.{w + 1} × SimplexIndex L) ⥤
      ULift.{w + 2} (FinPointed.{w + 1} × SimplexIndex K) :=
    ULift.downFunctor ⋙ (𝟭 _).prod (SimplexIndex.map f) ⋙ ULift.upFunctor
  let G := (𝟭 FinPointed.{w + 2}).prod (SimplexIndex.map (uliftFunctor.{w + 2}.map f))
  let β : familyIndex (SimplexIndex.ofULift L) ⋙ F ≅ G ⋙ familyIndex (SimplexIndex.ofULift K) :=
    NatIso.ofComponents (fun _ ↦ Iso.refl _) fun f ↦ by
      refine (Category.comp_id _).trans (.trans ?_ (Category.id_comp _).symm)
      rfl
  have h' := Cograph.Corepresents.restrictIndex β.hom
    S.isMultilinearFamily.isMultilinear.kanComplex_diagram
    (fun l Y ↦ S.isMultilinearFamily.isMultilinear.isWeakHomotopyEquivalence_corepMap
      (fun l _ ↦ S.presentable l.2) l.down
      (fun _ ↦ (S.exists_isInitialVertex l.down.2).choose_spec)
        (S.isSegalDiagram l.down.2 l.down.1) Y) h
  rw [← commAlgebras.toDiagram_nerveMap_comp, SimplexIndex.nerveMap_map_lastVertex_assoc] at h'
  exact h'

/-- **Families classified by the same functor are levelwise equivalent.** -/
theorem IsClassifiedBy.levelwiseEquivalent {S' : PresentableFamily κ K} (h : S.IsClassifiedBy Φ)
    (h' : S'.IsClassifiedBy Φ) : LevelwiseEquivalent S.functor S'.functor := by
  have : (SimplexIndex.ofULift K).IsEquivalence :=
    (SimplexIndex.ofULiftEquivalence K).isEquivalence_functor
  have : Small.{w + 1} (SimplexIndex (uliftFunctor.{w + 2}.obj K)) :=
    small_of_surjective (f := fun x : ULift.{w + 2} (SimplexIndex K) ↦
      (SimplexIndex.ofULiftEquivalence K).inverse.obj x)
        fun x ↦ ⟨(SimplexIndex.ofULift K).obj x, rfl⟩
  have : LocallySmall.{w + 1} (SimplexIndex (uliftFunctor.{w + 2}.obj K)) :=
    locallySmall_of_faithful (SimplexIndex.ofULift K)
  exact MultilinearDiagram.IsMultilinear.IsAssociated.levelwiseEquivalent
    (M := monoidFamily S.functor) (M' := monoidFamily S'.functor)
    (fun l _ ↦ S.exists_isInitialVertex l.2) (fun l ↦ S.isSegalDiagram l.2 l.1)
    (fun l _ ↦ S'.exists_isInitialVertex l.2) (fun l ↦ S'.isSegalDiagram l.2 l.1) h h' (.refl _)

/-- **Transport of classifying maps** along levelwise equivalences. -/
theorem IsClassifiedBy.of_isLevelwiseEquivalence {S' : PresentableFamily κ K}
    (h : S.IsClassifiedBy Φ) {θ : S'.functor ⟶ S.functor} (hθ : IsLevelwiseEquivalence θ) :
    S'.IsClassifiedBy Φ := by
  obtain ⟨_, _, hθ⟩ := hθ
  have h₁ : MultilinearDiagram.IsReplacement (monoidFamily S.functor)
      (S' := S'.functor) (A' := fun l _ ↦ S'.functor.obj (.mk 1, l.2))
      (fun l i ↦ S'.functor.map (FinPointed.ρ i ×ₘ 𝟙 l.2)) θ (fun l _ ↦ θ.app (.mk 1, l.2)) :=
    ⟨hθ, fun l _ ↦ hθ _, fun l i ↦ .of_eq (θ.naturality _)⟩
  exact h₁.isAssociated (hM := S.isMultilinearFamily.isMultilinear) (fun l _ ↦ S'.presentable l.2)
    (fun l _ ↦ S.exists_isInitialVertex l.2) (fun l _ ↦ S'.exists_isInitialVertex l.2)
    (fun l ↦ S.isSegalDiagram l.2 l.1) h

end PresentableFamily

end SSet

end
