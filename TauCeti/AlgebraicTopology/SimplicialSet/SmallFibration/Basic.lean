/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.SetTheory.Ordinal.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.Cofree
public import TauCeti.AlgebraicTopology.SimplicialSet.SmallSimplices

import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.ExtendFibration
import TauCeti.CategoryTheory.Monoidal.Cartesian.Pullback

/-!
# The simplicial set of small fibrations of a given kind

Let `P` be a class of maps of simplicial sets which is stable under base change and can be checked
on the base changes to simplices, such as the class of fibrations or of coCartesian fibrations.
This file constructs a simplicial set `SSet.smallFibrations P` whose `n`-simplices are the maps to
`Δ[n]` in `P` with small fibres. To make pullback strictly functorial, the total space is taken to
be a subcomplex of the product `Δ[n] ⊗ N`, where `N` is a fixed simplicial set which is large
enough: we take for `N` the cofree simplicial set on the ordinals of the universe `w`.

A map `φ : K ⟶ smallFibrations P` is then the same as a subcomplex of `K ⊗ N` whose projection to
`K` belongs to `P` and has small fibres (`SSet.smallFibrations.homEquiv`).

## Main declarations

* `SSet.IsLocalOnSimplices P`: a map belongs to `P` as soon as its base changes to simplices do.
* `SSet.SmallFibration P K`: subcomplexes of `K ⊗ N` whose projection to `K` belongs to `P` and has
  small fibres, and their pullback `SSet.SmallFibration.pullback`.
* `SSet.smallFibrations P`: the simplicial set of small fibrations.
* `SSet.smallFibrations.homEquiv`: maps `K ⟶ smallFibrations P` are small fibrations over `K`.

## References

* D.-C. Cisinski, *Higher Categories and Homotopical Algebra*, Section 5.2.
* C. Kapulkin and P. LeFanu Lumsdaine, *The simplicial model of univalent foundations (after
  Voevodsky)*, Section 2.
-/

public section

universe w u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory Limits

namespace SSet

/-- A class of maps of simplicial sets is *local on simplices* if a map belongs to it as soon as all
its base changes along maps from standard simplices do. -/
class IsLocalOnSimplices (P : MorphismProperty SSet.{u}) : Prop where
  of_forall_stdSimplex {X S : SSet.{u}} (p : X ⟶ S)
    (h : ∀ {n : ℕ} (τ : Δ[n] ⟶ S), P (Limits.pullback.snd p τ)) : P p

lemma IsLocalOnSimplices.of_forall_exists_isPullback (P : MorphismProperty SSet.{u})
    [IsLocalOnSimplices P] [P.RespectsIso] {X S : SSet.{u}} (p : X ⟶ S)
    (h : ∀ {n : ℕ} (τ : Δ[n] ⟶ S), ∃ (Y : SSet.{u}) (f : Y ⟶ X) (q : Y ⟶ Δ[n]),
      IsPullback f q p τ ∧ P q) : P p := by
  refine IsLocalOnSimplices.of_forall_stdSimplex p fun τ ↦ ?_
  obtain ⟨Y, f, q, sq, hq⟩ := h τ
  rwa [← sq.isoPullback_inv_snd, P.cancel_left_of_respectsIso]

variable (P : MorphismProperty SSet.{w + 1})

/-- The simplicial set whose simplices serve as names for the simplices of small fibrations. -/
abbrev simplexNames : SSet.{w + 1} := cofree Ordinal.{w}

/-- A map to `K` in `P` with `w`-small fibres, whose total space is a subcomplex of the
product of `K` with the simplicial set of names. -/
@[ext]
structure SmallFibration (K : SSet.{w + 1}) : Type (w + 1) where
  /-- The total space. -/
  total : (K ⊗ simplexNames.{w}).Subcomplex
  /-- The projection belongs to `P`. -/
  mem : P (total.ι ≫ fst _ _)
  /-- The projection has small fibres. -/
  hasSmallFibers : HasSmallFibers.{w} (total.ι ≫ fst _ _)

namespace SmallFibration

variable {P} {K L M : SSet.{w + 1}}

/-- The projection of a small fibration. -/
abbrev proj (E : SmallFibration.{w} P K) : (E.total : SSet) ⟶ K := E.total.ι ≫ fst _ _

instance (E : SmallFibration.{w} P K) : HasSmallFibers.{w} E.proj := E.hasSmallFibers

/-- The preimage of a subcomplex of `L ⊗ N` in `K ⊗ N` is the pullback of its projection to `L`. -/
lemma isPullback_preimage {N : SSet.{u}} {K L : SSet.{u}} (E : (L ⊗ N).Subcomplex) (f : K ⟶ L) :
    IsPullback (E.fromPreimage (f ▷ N)) ((E.preimage (f ▷ N)).ι ≫ fst _ _) (E.ι ≫ fst _ _) f := by
  exact (Subcomplex.isPullback_preimage E (f ▷ N)).flip.paste_vert
    (TauCeti.isPullback_fst_whiskerRight f N).flip

variable [P.IsStableUnderBaseChange]

/-- The pullback of a small fibration. -/
@[expose, simps]
def pullback (E : SmallFibration.{w} P L) (f : K ⟶ L) : SmallFibration.{w} P K where
  total := E.total.preimage (f ▷ _)
  mem := P.of_isPullback (isPullback_preimage E.total f) E.mem
  hasSmallFibers := .of_isPullback (isPullback_preimage E.total f)

/-- The map from the total space of a pullback to the original total space. -/
abbrev pullbackMap (E : SmallFibration.{w} P L) (f : K ⟶ L) :
    ((E.pullback f).total : SSet) ⟶ E.total :=
  E.total.fromPreimage (f ▷ _)

lemma isPullback_pullbackMap (E : SmallFibration.{w} P L) (f : K ⟶ L) :
    IsPullback (E.pullbackMap f) (E.pullback f).proj E.proj f :=
  isPullback_preimage E.total f

lemma pullback_id (E : SmallFibration.{w} P K) : E.pullback (𝟙 K) = E := by
  ext1
  simp

lemma pullback_comp (E : SmallFibration.{w} P M) (f : K ⟶ L) (g : L ⟶ M) :
    E.pullback (f ≫ g) = (E.pullback g).pullback f := by
  ext1
  simp [Subcomplex.preimage_comp]

end SmallFibration

/-- The simplicial set of small fibrations: its `n`-simplices are the small fibrations over `Δ[n]`. -/
@[expose]
def smallFibrations [P.IsStableUnderBaseChange] : SSet.{w + 1} where
  obj n := SmallFibration.{w} P (stdSimplex.obj n.unop)
  map f := ↾fun E ↦ E.pullback (stdSimplex.map f.unop)
  map_id _ := ConcreteCategory.hom_ext _ _ fun E ↦
    (congrArg E.pullback (stdSimplex.map_id _)).trans E.pullback_id
  map_comp _ _ := ConcreteCategory.hom_ext _ _ fun E ↦
    (congrArg E.pullback (stdSimplex.map_comp _ _)).trans (E.pullback_comp _ _)

namespace smallFibrations

variable {P} [P.IsStableUnderBaseChange] {K L : SSet.{w + 1}}

lemma map_eq {m n : SimplexCategoryᵒᵖ} (f : m ⟶ n) (E : (smallFibrations.{w} P).obj m) :
    (smallFibrations.{w} P).map f E = SmallFibration.pullback E (stdSimplex.map f.unop) :=
  rfl

/-- The map to `smallFibrations` which classifies a small fibration over `K`. -/
@[expose]
def classify (E : SmallFibration.{w} P K) : K ⟶ smallFibrations.{w} P where
  app n := ↾fun k ↦ E.pullback (yonedaEquiv.symm k)
  naturality m n f := ConcreteCategory.hom_ext _ _ fun k ↦ by
    change E.pullback (yonedaEquiv.symm (K.map f k)) =
      (E.pullback (yonedaEquiv.symm k)).pullback (stdSimplex.map f.unop)
    rw [← E.pullback_comp]
    congr 1
    exact (yonedaEquiv_symm_naturality_left f.unop _).symm

/-- A simplex of `smallFibrations` contains a simplex `(f, x)` of `Δ[n] ⊗ N` exactly when its
restriction along `f` contains the simplex `(𝟙, x)`. -/
private lemma mem_total_iff (φ : K ⟶ smallFibrations.{w} P) {m n : SimplexCategoryᵒᵖ} (k : K.obj n)
    (f : n ⟶ m) (x : simplexNames.{w}.obj m) :
    (⟨stdSimplex.objEquiv.symm f.unop, x⟩ : (stdSimplex.obj n.unop ⊗ simplexNames.{w}).obj m) ∈
        (φ.app n k).total.obj m ↔
      (⟨stdSimplex.objEquiv.symm (𝟙 _), x⟩ : (stdSimplex.obj m.unop ⊗ simplexNames.{w}).obj m) ∈
        (φ.app m (K.map f k)).total.obj m := by
  have h : φ.app m (K.map f k) = (φ.app n k).pullback (stdSimplex.map f.unop) :=
    NatTrans.naturality_apply φ f k
  rw [h]
  change _ ↔ (⟨(stdSimplex.map f.unop).app m (stdSimplex.objEquiv.symm (𝟙 _)), x⟩ :
    (stdSimplex.obj n.unop ⊗ simplexNames.{w}).obj m) ∈ (φ.app n k).total.obj m
  have : (stdSimplex.map f.unop).app m (stdSimplex.objEquiv.symm (𝟙 _)) =
      stdSimplex.objEquiv.symm f.unop :=
    (stdSimplex.objEquiv_symm_comp (𝟙 _) f.unop).symm.trans
      (congrArg stdSimplex.objEquiv.symm (Category.id_comp _))
  rw [this]

/-- The total space of the fibration classified by a map to `smallFibrations`. -/
@[expose]
def totalSubcomplex (φ : K ⟶ smallFibrations.{w} P) : (K ⊗ simplexNames.{w}).Subcomplex where
  obj n := {z | (⟨stdSimplex.objEquiv.symm (𝟙 _), z.2⟩ :
    (stdSimplex.obj n.unop ⊗ simplexNames.{w}).obj n) ∈ (φ.app n z.1).total.obj n}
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
lemma preimage_totalSubcomplex (φ : K ⟶ smallFibrations.{w} P) {n : ℕ} (k : K _⦋n⦌) :
    (totalSubcomplex φ).preimage (yonedaEquiv.symm k ▷ _) = (φ.app _ k).total := by
  ext m ⟨s, x⟩
  obtain ⟨g, rfl⟩ := stdSimplex.objEquiv.symm.surjective s
  exact (mem_total_iff φ k g.op x).symm

/-- The square expressing the fibration `φ k` over a simplex `k` as a base change of the total
space. -/
private lemma isPullback_simplex (φ : K ⟶ smallFibrations.{w} P) {n : ℕ} (k : K _⦋n⦌) :
    ∃ f, IsPullback f (φ.app _ k).proj ((totalSubcomplex φ).ι ≫ fst _ _) (yonedaEquiv.symm k) := by
  have h : ∃ f, IsPullback f
      (((totalSubcomplex φ).preimage (yonedaEquiv.symm k ▷ _)).ι ≫ fst _ _)
      ((totalSubcomplex φ).ι ≫ fst _ _) (yonedaEquiv.symm k) :=
    ⟨_, SmallFibration.isPullback_preimage (totalSubcomplex φ) (yonedaEquiv.symm k)⟩
  rwa [preimage_totalSubcomplex] at h

variable [IsLocalOnSimplices P]

/-- The small fibration classified by a map to `smallFibrations`. -/
@[expose, simps total]
def fibration (φ : K ⟶ smallFibrations.{w} P) : SmallFibration.{w} P K where
  total := totalSubcomplex φ
  mem := IsLocalOnSimplices.of_forall_exists_isPullback P _ fun τ ↦ by
    obtain ⟨k, rfl⟩ := yonedaEquiv.symm.surjective τ
    obtain ⟨f, hf⟩ := isPullback_simplex φ k
    exact ⟨_, f, _, hf, (φ.app _ k).mem⟩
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

lemma fibration_classify (E : SmallFibration.{w} P K) : fibration (classify E) = E := by
  ext n ⟨k, x⟩
  change (⟨(yonedaEquiv.symm k).app n (stdSimplex.objEquiv.symm (𝟙 _)), x⟩ :
    (K ⊗ simplexNames.{w}).obj n) ∈ E.total.obj n ↔ _
  rw [yonedaEquiv_symm_app_objEquiv_symm]
  exact Eq.to_iff (congrArg (fun k ↦ (⟨k, x⟩ : (K ⊗ simplexNames.{w}).obj n) ∈ E.total.obj n)
    congr($(K.map_id n) k))

lemma classify_fibration (φ : K ⟶ smallFibrations.{w} P) : classify (fibration φ) = φ := by
  refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun k ↦ ?_)
  exact SmallFibration.ext (preimage_totalSubcomplex φ k)

/-- Maps to `smallFibrations` are small fibrations. -/
@[expose, simps]
def homEquiv : (K ⟶ smallFibrations.{w} P) ≃ SmallFibration.{w} P K where
  toFun := fibration
  invFun := classify
  left_inv := classify_fibration
  right_inv := fibration_classify

omit [IsLocalOnSimplices P] in
lemma classify_pullback (E : SmallFibration.{w} P L) (f : K ⟶ L) :
    classify (E.pullback f) = f ≫ classify E := by
  refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun k ↦ ?_)
  change (E.pullback f).pullback (yonedaEquiv.symm k) = E.pullback (yonedaEquiv.symm (f.app n k))
  rw [← E.pullback_comp, yonedaEquiv_symm_comp]

lemma fibration_comp (f : K ⟶ L) (φ : L ⟶ smallFibrations.{w} P) :
    fibration (f ≫ φ) = (fibration φ).pullback f := by
  apply homEquiv.symm.injective
  simp [classify_pullback, classify_fibration]

end smallFibrations

end SSet
