/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import Mathlib.SetTheory.Ordinal.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.Cofree
public import TauCeti.AlgebraicTopology.SimplicialSet.SmallSimplices

import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.ExtendFibration
import TauCeti.CategoryTheory.Monoidal.Cartesian.Pullback

/-!
# The simplicial set of small left fibrations

An `n`-simplex of the ∞-category of spaces is a left fibration over `Δ[n]` with small fibres. To
make pullback strictly functorial, the total space is taken to be a subcomplex of the product
`Δ[n] ⊗ N`, where `N` is a fixed simplicial set which is large enough: we take for `N` the cofree
simplicial set on the ordinals of the universe `w`. This gives the simplicial set
`SSet.smallSpaces.{w}`.

A map `φ : K ⟶ smallSpaces` is then the same as a subcomplex of `K ⊗ N` whose projection to `K` is a
left fibration with small fibres (`SSet.smallSpaces.homEquiv`). It is denoted
`SSet.smallSpaces.total φ`, with the projection `SSet.smallSpaces.proj φ`.

This is the universal left fibration of Cisinski, in a version whose base has strictly functorial
pullbacks.

## Main declarations

* `SSet.SmallLeftFibration K`: subcomplexes of `K ⊗ N` which are left fibrations with small fibres,
  and their pullback `SSet.SmallLeftFibration.pullback`.
* `SSet.smallSpaces`: the simplicial set of small left fibrations.
* `SSet.smallSpaces.homEquiv`: maps `K ⟶ smallSpaces` are small left fibrations over `K`.

## References

* D.-C. Cisinski, *Higher Categories and Homotopical Algebra*, Section 5.2.
* C. Kapulkin and P. LeFanu Lumsdaine, *The simplicial model of univalent foundations (after
  Voevodsky)*, Section 2.
-/

public section

universe w u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory Limits

namespace SSet

/-- The simplicial set whose simplices serve as names for the simplices of small left fibrations. -/
abbrev spaceNames : SSet.{w + 1} := cofree Ordinal.{w}

/-- A left fibration over `K` with `w`-small fibres, whose total space is a subcomplex of the
product of `K` with the simplicial set of names. -/
@[ext]
structure SmallLeftFibration (K : SSet.{w + 1}) : Type (w + 1) where
  /-- The total space. -/
  total : (K ⊗ spaceNames.{w}).Subcomplex
  /-- The projection is a left fibration. -/
  leftFibration : LeftFibration (total.ι ≫ fst _ _)
  /-- The projection has small fibres. -/
  hasSmallFibers : HasSmallFibers.{w} (total.ι ≫ fst _ _)

namespace SmallLeftFibration

variable {K L M : SSet.{w + 1}}

/-- The projection of a small left fibration. -/
abbrev proj (E : SmallLeftFibration.{w} K) : (E.total : SSet) ⟶ K := E.total.ι ≫ fst _ _

instance (E : SmallLeftFibration.{w} K) : LeftFibration E.proj := E.leftFibration

instance (E : SmallLeftFibration.{w} K) : HasSmallFibers.{w} E.proj := E.hasSmallFibers

/-- The preimage of a subcomplex of `L ⊗ N` in `K ⊗ N` is the pullback of its projection to `L`. -/
lemma isPullback_preimage {N : SSet.{u}} {K L : SSet.{u}} (E : (L ⊗ N).Subcomplex) (f : K ⟶ L) :
    IsPullback (E.fromPreimage (f ▷ N)) ((E.preimage (f ▷ N)).ι ≫ fst _ _) (E.ι ≫ fst _ _) f := by
  exact (Subcomplex.isPullback_fromPreimage E (f ▷ N)).flip.paste_vert
    (TauCeti.isPullback_fst_whiskerRight f N).flip

/-- The pullback of a small left fibration. -/
@[expose, simps]
def pullback (E : SmallLeftFibration.{w} L) (f : K ⟶ L) : SmallLeftFibration.{w} K where
  total := E.total.preimage (f ▷ _)
  leftFibration := .of_isPullback (isPullback_preimage E.total f)
  hasSmallFibers := .of_isPullback (isPullback_preimage E.total f)

/-- The map from the total space of a pullback to the original total space. -/
abbrev pullbackMap (E : SmallLeftFibration.{w} L) (f : K ⟶ L) :
    ((E.pullback f).total : SSet) ⟶ E.total :=
  E.total.fromPreimage (f ▷ _)

lemma isPullback_pullbackMap (E : SmallLeftFibration.{w} L) (f : K ⟶ L) :
    IsPullback (E.pullbackMap f) (E.pullback f).proj E.proj f :=
  isPullback_preimage E.total f

lemma pullback_id (E : SmallLeftFibration.{w} K) : E.pullback (𝟙 K) = E := by
  ext1
  simp

lemma pullback_comp (E : SmallLeftFibration.{w} M) (f : K ⟶ L) (g : L ⟶ M) :
    E.pullback (f ≫ g) = (E.pullback g).pullback f := by
  ext1
  simp [Subcomplex.preimage_comp]

end SmallLeftFibration

/-- The simplicial set of spaces: its `n`-simplices are the small left fibrations over `Δ[n]`. -/
@[expose]
def smallSpaces : SSet.{w + 1} where
  obj n := SmallLeftFibration.{w} (stdSimplex.obj n.unop)
  map f := ↾fun E ↦ E.pullback (stdSimplex.map f.unop)
  map_id _ := ConcreteCategory.hom_ext _ _ fun E ↦
    (congrArg E.pullback (stdSimplex.map_id _)).trans E.pullback_id
  map_comp _ _ := ConcreteCategory.hom_ext _ _ fun E ↦
    (congrArg E.pullback (stdSimplex.map_comp _ _)).trans (E.pullback_comp _ _)

namespace smallSpaces

variable {K L : SSet.{w + 1}}

lemma map_eq {m n : SimplexCategoryᵒᵖ} (f : m ⟶ n) (E : smallSpaces.{w}.obj m) :
    smallSpaces.{w}.map f E = SmallLeftFibration.pullback E (stdSimplex.map f.unop) :=
  rfl

/-- The map to `smallSpaces` which classifies a small left fibration over `K`. -/
@[expose]
def classify (E : SmallLeftFibration.{w} K) : K ⟶ smallSpaces.{w} where
  app n := ↾fun k ↦ E.pullback (yonedaEquiv.symm k)
  naturality m n f := ConcreteCategory.hom_ext _ _ fun k ↦ by
    change E.pullback (yonedaEquiv.symm (K.map f k)) =
      (E.pullback (yonedaEquiv.symm k)).pullback (stdSimplex.map f.unop)
    rw [← E.pullback_comp]
    congr 1
    exact (yonedaEquiv_symm_naturality_left f.unop _).symm

/-- A simplex of `smallSpaces` contains a simplex `(f, x)` of `Δ[n] ⊗ N` exactly when its
restriction along `f` contains the simplex `(𝟙, x)`. -/
private lemma mem_total_iff (φ : K ⟶ smallSpaces.{w}) {m n : SimplexCategoryᵒᵖ} (k : K.obj n)
    (f : n ⟶ m) (x : spaceNames.{w}.obj m) :
    (⟨stdSimplex.objEquiv.symm f.unop, x⟩ : (stdSimplex.obj n.unop ⊗ spaceNames.{w}).obj m) ∈
        (φ.app n k).total.obj m ↔
      (⟨stdSimplex.objEquiv.symm (𝟙 _), x⟩ : (stdSimplex.obj m.unop ⊗ spaceNames.{w}).obj m) ∈
        (φ.app m (K.map f k)).total.obj m := by
  have h : φ.app m (K.map f k) = (φ.app n k).pullback (stdSimplex.map f.unop) :=
    NatTrans.naturality_apply φ f k
  rw [h]
  change _ ↔ (⟨(stdSimplex.map f.unop).app m (stdSimplex.objEquiv.symm (𝟙 _)), x⟩ :
    (stdSimplex.obj n.unop ⊗ spaceNames.{w}).obj m) ∈ (φ.app n k).total.obj m
  have : (stdSimplex.map f.unop).app m (stdSimplex.objEquiv.symm (𝟙 _)) =
      stdSimplex.objEquiv.symm f.unop :=
    (stdSimplex.objEquiv_symm_comp (𝟙 _) f.unop).symm.trans
      (congrArg stdSimplex.objEquiv.symm (Category.id_comp _))
  rw [this]

/-- The total space of the left fibration classified by a map to `smallSpaces`. -/
@[expose]
def totalSubcomplex (φ : K ⟶ smallSpaces.{w}) : (K ⊗ spaceNames.{w}).Subcomplex where
  obj n := {z | (⟨stdSimplex.objEquiv.symm (𝟙 _), z.2⟩ :
    (stdSimplex.obj n.unop ⊗ spaceNames.{w}).obj n) ∈ (φ.app n z.1).total.obj n}
  map {n m} f := by
    rintro ⟨k, x⟩ hx
    refine (mem_total_iff φ k f _).1 ?_
    have h : (stdSimplex.obj n.unop).map f (stdSimplex.objEquiv.symm (𝟙 _)) =
        stdSimplex.objEquiv.symm f.unop :=
      (stdSimplex.map_objEquiv_symm _ _).trans
        (congrArg stdSimplex.objEquiv.symm (Category.comp_id _))
    rw [← h]
    exact (φ.app n k).total.map f hx

/-- The restriction of the total space to a simplex `k` of the base is the value of the classifying
map at `k`. -/
lemma preimage_totalSubcomplex (φ : K ⟶ smallSpaces.{w}) {n : ℕ} (k : K _⦋n⦌) :
    (totalSubcomplex φ).preimage (yonedaEquiv.symm k ▷ _) = (φ.app _ k).total := by
  ext m ⟨s, x⟩
  obtain ⟨g, rfl⟩ := stdSimplex.objEquiv.symm.surjective s
  exact (mem_total_iff φ k g.op x).symm

/-- The square expressing the left fibration `φ k` over a simplex `k` as a base change of the total
space. -/
private lemma isPullback_simplex (φ : K ⟶ smallSpaces.{w}) {n : ℕ} (k : K _⦋n⦌) :
    ∃ f, IsPullback f (φ.app _ k).proj ((totalSubcomplex φ).ι ≫ fst _ _) (yonedaEquiv.symm k) := by
  have h : ∃ f, IsPullback f
      (((totalSubcomplex φ).preimage (yonedaEquiv.symm k ▷ _)).ι ≫ fst _ _)
      ((totalSubcomplex φ).ι ≫ fst _ _) (yonedaEquiv.symm k) :=
    ⟨_, SmallLeftFibration.isPullback_preimage (totalSubcomplex φ) (yonedaEquiv.symm k)⟩
  rwa [preimage_totalSubcomplex] at h

/-- The small left fibration classified by a map to `smallSpaces`. -/
@[expose, simps total]
def fibration (φ : K ⟶ smallSpaces.{w}) : SmallLeftFibration.{w} K where
  total := totalSubcomplex φ
  leftFibration := by
    rw [leftFibration_iff, leftFibrations_eq_rlp]
    rintro _ _ _ ⟨i, hi⟩
    refine ⟨fun {a b} sq ↦ ?_⟩
    obtain ⟨k, rfl⟩ := yonedaEquiv.symm.surjective b
    obtain ⟨f, hf⟩ := isPullback_simplex φ k
    have := (leftFibration_iff_hasLiftingProperty _).1 (φ.app _ k).leftFibration i hi
    have sq' : CommSq (hf.lift a (Λ[_, i].ι) sq.w) (Λ[_, i].ι) (φ.app _ k).proj (𝟙 _) := ⟨by simp⟩
    exact ⟨⟨{ l := sq'.lift ≫ f
              fac_left := by rw [← Category.assoc, sq'.fac_left, hf.lift_fst]
              fac_right := by rw [Category.assoc, hf.w, sq'.fac_right_assoc, Category.id_comp] }⟩⟩
  hasSmallFibers := ⟨by
    intro n k
    have := (φ.app n k).hasSmallFibers.small n (stdSimplex.objEquiv.symm (𝟙 _))
    refine small_of_injective (β := {x // (φ.app n k).proj.app n x =
      stdSimplex.objEquiv.symm (𝟙 _)})
      (f := fun x ↦ ⟨⟨⟨stdSimplex.objEquiv.symm (𝟙 _), x.val.val.2⟩, ?_⟩, rfl⟩) fun x y h ↦ ?_
    · obtain ⟨⟨⟨_, x⟩, hx⟩, rfl⟩ := x
      exact hx
    · exact Subtype.ext (Subtype.ext (Prod.ext (x.property.trans y.property.symm)
        (congrArg (fun z ↦ z.val.val.2) h)))⟩

lemma fibration_classify (E : SmallLeftFibration.{w} K) : fibration (classify E) = E := by
  ext n ⟨k, x⟩
  change (⟨(yonedaEquiv.symm k).app n (stdSimplex.objEquiv.symm (𝟙 _)), x⟩ :
    (K ⊗ spaceNames.{w}).obj n) ∈ E.total.obj n ↔ _
  rw [yonedaEquiv_symm_app_objEquiv_symm]
  exact Eq.to_iff (congrArg (fun k ↦ (⟨k, x⟩ : (K ⊗ spaceNames.{w}).obj n) ∈ E.total.obj n)
    congr($(K.map_id n) k))

lemma classify_fibration (φ : K ⟶ smallSpaces.{w}) : classify (fibration φ) = φ := by
  refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun k ↦ ?_)
  exact SmallLeftFibration.ext (preimage_totalSubcomplex φ k)

/-- Maps to `smallSpaces` are small left fibrations. -/
@[expose, simps]
def homEquiv : (K ⟶ smallSpaces.{w}) ≃ SmallLeftFibration.{w} K where
  toFun := fibration
  invFun := classify
  left_inv := classify_fibration
  right_inv := fibration_classify

lemma classify_pullback (E : SmallLeftFibration.{w} L) (f : K ⟶ L) :
    classify (E.pullback f) = f ≫ classify E := by
  refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun k ↦ ?_)
  change (E.pullback f).pullback (yonedaEquiv.symm k) = E.pullback (yonedaEquiv.symm (f.app n k))
  rw [← E.pullback_comp, yonedaEquiv_symm_comp]

lemma fibration_comp (f : K ⟶ L) (φ : L ⟶ smallSpaces.{w}) :
    fibration (f ≫ φ) = (fibration φ).pullback f := by
  apply homEquiv.symm.injective
  simp [classify_pullback, classify_fibration]

end smallSpaces

end SSet
