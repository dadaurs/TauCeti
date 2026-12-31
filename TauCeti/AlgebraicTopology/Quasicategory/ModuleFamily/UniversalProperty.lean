/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.ModuleFamily.RigidityProperty
import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.RelativeCounit
import TauCeti.AlgebraicTopology.Quasicategory.LiftEquivalence

/-!
# Universal maps of commutative algebras

Let `F : C ⟶ D` be a symmetric monoidal functor, let `a` be a commutative algebra of `C` and let
`φ : F a ⟶ b` be a map of commutative algebras of `D`. The map `φ` is *universal* if composition
with `φ` gives a bijection from the maps `c ⟶ a` to the maps `F c ⟶ b`, for all families `c` of
objects of `C`, and in particular for all commutative algebras `c` of `C`. This means that `a` is
the image of `b` under the right adjoint of `F`. For the free module functor `C ⟶ Mod_A(C)` the
multiplication `A ⊗ A ⟶ A` is universal, since `A` is the underlying object of the module `A`.

## Main declarations

* `SSet.CoCartesianFunctor.IsUniversal`: universal maps.
* `SSet.CoCartesianFunctor.IsUniversal.comp`: invariance under equivalences.
* `SSet.LiftCategory.bijective_transpose`: transposition along an adjunction.
* `SSet.modulesOver.isUniversal_freeFunctor`: the multiplication `A ⊗ A ⟶ A` is universal.

## References

* P. Scholze, *Geometry and Higher Category Theory*, Lecture III, Theorem 3.11.
-/

public section

universe u

open CategoryTheory Simplicial TauCeti SSet.InfinityOperad

namespace SSet

open LiftCategory moduleFamily

namespace LiftCategory

variable {D S X K : SSet.{u}} {q : D ⟶ S} {t : X ⟶ S} [InnerFibration q] [InnerFibration t]

/-- **Transposition along an adjunction.** Let `η : 𝟙 ⟶ V ∘ F` and `ε : F ∘ V ⟶ 𝟙` satisfy the
triangle identity for `V`, and let the composite `F ⟶ F ∘ V ∘ F ⟶ F` be an isomorphism. Then the
transformations `c ⟶ V ∘ d` correspond to the transformations `F ∘ c ⟶ d`. -/
theorem bijective_transpose {F : X ⟶ D} {V : D ⟶ X} (hF : F ≫ q = t) (hV : V ≫ t = q)
    (η : of (p := t) (r := t) (𝟙 X) (Category.id_comp t) ⟶
      of (F ≫ V) (by rw [Category.assoc, hV, hF]))
    (ε : of (p := q) (r := q) (V ≫ F) (by rw [Category.assoc, hF, hV]) ⟶
      of (𝟙 D) (Category.id_comp q))
    (h : (precomp V t hV).map η ≫ (push V hV q).map ε = 𝟙 (of V hV))
    (hz : IsIso ((push F hF t).map η ≫ (precomp F q hF).map ε)) {i : K ⟶ S}
    (c : LiftCategory t i) (d : LiftCategory q i) :
    Function.Bijective fun ψ : c ⟶ (push V hV i).obj d ↦
      (push F hF i).map ψ ≫ (precomp d.val q d.property).map ε := by
  let ηc : c ⟶ (push V hV i).obj ((push F hF i).obj c) := (precomp c.val t c.property).map η
  let εd : (push F hF i).obj ((push V hV i).obj d) ⟶ d := (precomp d.val q d.property).map ε
  have h₁ (ψ : c ⟶ (push V hV i).obj d) :
      ηc ≫ (push V hV i).map ((push F hF i).map ψ ≫ εd) = ψ := by
    have e₁ : ηc ≫ (push V hV i).map ((push F hF i).map ψ) =
        ψ ≫ (precomp (d.val ≫ V) t (by rw [Category.assoc, hV, d.property])).map η := by
      refine (congrArg (ηc ≫ ·) (push_map_push_map F hF V hV ψ)).trans ?_
      exact (push_map_comp_precomp_map η ψ).symm.trans (congrArg (· ≫ _) (push_id_map ψ))
    have e₂ : (precomp (d.val ≫ V) t (by rw [Category.assoc, hV, d.property])).map η ≫
        (push V hV i).map εd = 𝟙 ((push V hV i).obj d) := by
      refine (congrArg₂ (· ≫ ·) (precomp_map_precomp_map V hV d.val d.property η).symm
        (push_map_precomp_map V hV d.val d.property ε)).trans ?_
      exact ((precomp d.val t d.property).map_comp _ _).symm.trans
        ((congrArg (precomp d.val t d.property).map h).trans
          ((precomp d.val t d.property).map_id _))
    refine (congrArg (ηc ≫ ·) ((push V hV i).map_comp _ _)).trans ?_
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e₁).trans ?_)
    exact (Category.assoc _ _ _).trans ((congrArg (ψ ≫ ·) e₂).trans (Category.comp_id _))
  let z : (push F hF i).obj c ⟶ (push F hF i).obj c :=
    (precomp c.val q c.property).map ((push F hF t).map η ≫ (precomp F q hF).map ε)
  have hz' : IsIso z := (precomp c.val q c.property).map_isIso _
  have h₂ (χ : (push F hF i).obj c ⟶ d) :
      (push F hF i).map (ηc ≫ (push V hV i).map χ) ≫ εd = z ≫ χ := by
    have e₁ : (push F hF i).map ((push V hV i).map χ) ≫ εd =
        (precomp (c.val ≫ F) q (by rw [Category.assoc, hF, c.property])).map ε ≫ χ := by
      refine (congrArg (· ≫ εd) (push_map_push_map V hV F hF χ)).trans ?_
      exact (push_map_comp_precomp_map ε χ).trans (congrArg (_ ≫ ·) (push_id_map χ))
    have e₂ : (push F hF i).map ηc ≫
        (precomp (c.val ≫ F) q (by rw [Category.assoc, hF, c.property])).map ε = z := by
      refine (congrArg₂ (· ≫ ·) (push_map_precomp_map F hF c.val c.property η)
        (precomp_map_precomp_map F hF c.val c.property ε).symm).trans ?_
      exact ((precomp c.val q c.property).map_comp _ _).symm
    refine (congrArg (· ≫ εd) ((push F hF i).map_comp _ _)).trans ?_
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) e₁).trans ?_)
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ χ) e₂)
  refine ⟨fun ψ ψ' h ↦ (h₁ ψ).symm.trans ((congrArg (fun χ ↦ ηc ≫ (push V hV i).map χ) h).trans
    (h₁ ψ')), fun χ ↦ ⟨ηc ≫ (push V hV i).map (inv z ≫ χ), (h₂ _).trans ?_⟩⟩
  exact IsIso.hom_inv_id_assoc z χ

end LiftCategory

private lemma bijective_of_forall_eq {α β : Type*} {f g : α → β} (hf : Function.Bijective f)
    (h : ∀ x, f x = g x) : Function.Bijective g :=
  funext h ▸ hf

variable {X Y : SSet.{u}} {q : X ⟶ nerve FinPointed.{u}} {y : Y ⟶ nerve FinPointed.{u}}

/-- *Universality* of a map of commutative algebras `φ : F a ⟶ b`: for each family `c` of objects
of `C` over the finite pointed sets, the maps `c ⟶ a` correspond to the maps `F c ⟶ b`. -/
@[expose]
def CoCartesianFunctor.IsUniversal (F : CoCartesianFunctor q y)
    {a : LiftCategory q (𝟙 (nerve FinPointed.{u}))} {b : LiftCategory y (𝟙 (nerve FinPointed.{u}))}
    (φ : (push F.hom F.hom_comp (𝟙 _)).obj a ⟶ b) : Prop :=
  ∀ ⦃K : SSet.{u}⦄ (i : K ⟶ nerve FinPointed.{u}) (c : LiftCategory q i),
    Function.Bijective fun ψ : c ⟶ (precomp i q (Category.comp_id i)).obj a ↦
      (push F.hom F.hom_comp i).map ψ ≫ (precomp i y (Category.comp_id i)).map φ

/-- **Invariance of universality.** Let `E : D ⟶ D'` be an equivalence of symmetric monoidal
quasicategories which identifies `φ : F a ⟶ b` with `φ' : F' a ⟶ b'`. If `φ` is universal, then so
is `φ'`. -/
theorem CoCartesianFunctor.IsUniversal.comp [CoCartesianFibration q] {Y' : SSet.{u}}
    {y' : Y' ⟶ nerve FinPointed.{u}} [CoCartesianFibration y] [CoCartesianFibration y']
    {F : CoCartesianFunctor q y} {F' : CoCartesianFunctor q y'}
    {a : LiftCategory q (𝟙 (nerve FinPointed.{u}))} {b : LiftCategory y (𝟙 (nerve FinPointed.{u}))}
    {b' : LiftCategory y' (𝟙 (nerve FinPointed.{u}))}
    {φ : (push F.hom F.hom_comp (𝟙 _)).obj a ⟶ b} (h : F.IsUniversal φ)
    {φ' : (push F'.hom F'.hom_comp (𝟙 _)).obj a ⟶ b'} {E : CoCartesianFunctor y y'}
    (hE : E.IsFiberwiseEquivalence)
    (χ : of (p := y') (r := q) (F.hom ≫ E.hom) (by rw [Category.assoc, E.hom_comp, F.hom_comp]) ≅
      of F'.hom F'.hom_comp) (β : (push E.hom E.hom_comp (𝟙 _)).obj b ≅ b')
    (hφ : (push E.hom E.hom_comp (𝟙 _)).map φ ≫ β.hom =
      (precomp a.val y' a.property).map χ.hom ≫ φ') :
    F'.IsUniversal φ' := by
  intro K i c
  have := quasicategory_of_innerFibration y
  have := quasicategory_of_innerFibration y'
  have := hE.isEquivalence_push i
  let P := push E.hom E.hom_comp i
  let I := precomp i y' (Category.comp_id i)
  let χc := (precomp c.val y' c.property).mapIso χ
  let β' := I.mapIso β
  have key (ψ : c ⟶ (precomp i q (Category.comp_id i)).obj a) :
      (push F'.hom F'.hom_comp i).map ψ ≫ I.map φ' =
        χc.inv ≫ P.map ((push F.hom F.hom_comp i).map ψ ≫
          (precomp i y (Category.comp_id i)).map φ) ≫ β'.hom := by
    have e₁ : P.map ((push F.hom F.hom_comp i).map ψ) ≫
        I.map ((precomp a.val y' a.property).map χ.hom) =
          χc.hom ≫ (push F'.hom F'.hom_comp i).map ψ := by
      refine (congrArg₂ (· ≫ ·) (push_map_push_map F.hom F.hom_comp E.hom E.hom_comp ψ)
        (precomp_map_precomp_map a.val a.property i (Category.comp_id i) χ.hom)).trans ?_
      exact push_map_comp_precomp_map χ.hom ψ
    have e₂ : P.map ((precomp i y (Category.comp_id i)).map φ) ≫ β'.hom =
        I.map ((precomp a.val y' a.property).map χ.hom) ≫ I.map φ' := by
      refine (congrArg (· ≫ _) (push_map_precomp_map E.hom E.hom_comp i _ φ)).trans ?_
      exact (I.map_comp _ _).symm.trans ((congrArg I.map hφ).trans (I.map_comp _ _))
    refine (Iso.eq_inv_comp χc).2 ?_
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ I.map φ') e₁.symm).trans ?_)
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) e₂.symm).trans ?_)
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ β'.hom) (P.map_comp _ _).symm)
  have hP : Function.Bijective fun x : (push F.hom F.hom_comp i).obj c ⟶
      (precomp i y (Category.comp_id i)).obj b ↦ χc.inv ≫ P.map x ≫ β'.hom :=
    (χc.homCongr β').bijective.comp (Functor.FullyFaithful.ofFullyFaithful P).homEquiv.bijective
  exact bijective_of_forall_eq (hP.comp (h i c)) fun ψ ↦ (key ψ).symm

namespace modulesOver

variable [SymmetricMonoidal q] (A : (commAlgebras q : SSet) _⦋0⦌) (hq : HasFiberwiseRealizations q)
  (c : UnitalCleavage q) {s : X ⟶ bare A} (hs : s ≫ bareEval A = 𝟙 X)

/-- **The multiplication `A ⊗ A ⟶ A` is universal** for the free module functor. -/
theorem isUniversal_freeFunctor [InnerFibration (π A)]
    {ε : of (p := π A) (r := π A) (forgetTensor A ≫ (freeFunctor A hq c hs).hom)
      (by rw [Category.assoc, CoCartesianFunctor.hom_comp, forgetTensor_comp]) ⟶
        of (𝟙 _) (Category.id_comp _)}
    (hε : (precomp (forgetTensor A) q (forgetTensor_comp A)).map (freeUnitHom A hq c hs) ≫
      (push (forgetTensor A) (forgetTensor_comp A) (π A)).map ε =
        𝟙 (of (forgetTensor A) (forgetTensor_comp A))) :
    (freeFunctor A hq c hs).IsUniversal
      (a := of (self A ≫ forgetTensor A) (by rw [Category.assoc, forgetTensor_comp, self_π]))
      (b := of (self A) (self_π A)) ((precomp (self A) (π A) (self_π A)).map ε) := by
  have : CoCartesianFibration q := SymmetricMonoidal.toCoCartesianFibration
  intro K i c'
  have h := bijective_transpose (CoCartesianFunctor.hom_comp _) (forgetTensor_comp A)
    (freeUnitHom A hq c hs) ε hε (isIso_push_freeUnitHom_comp A hq c hs ε hε) c'
      (of (i ≫ self A) (by rw [Category.assoc, self_π, Category.comp_id]))
  exact bijective_of_forall_eq h fun ψ ↦ congrArg (_ ≫ ·)
    (precomp_map_precomp_map (self A) (self_π A) i (Category.comp_id i) ε).symm

end modulesOver

end SSet

end
