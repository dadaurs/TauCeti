/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.Multilinear
public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.Invariance
public import TauCeti.AlgebraicTopology.Quasicategory.FullyFaithful.Core

/-!
# Functors that are multilinear over a family of functors

Let `q i : T ⟶ A i` be a family of functors. A functor `F : T ⟶ D` is multilinear over the family
if it is equivalent to the composite of `T ⟶ ∏ A i` with a functor of several variables that
preserves colimits of given shapes in each variable. If precomposition with `T ⟶ ∏ A i` is fully
faithful, these functors represent the multilinear functors on `∏ A i`, but they are easier to
restrict along functors `T' ⟶ T`: the families for `T'` and `T` need not be strictly compatible.

## Main definitions

* `SSet.familyComp T B C`: composition of a family of functors `T ⟶ B j` with functors `∏ B j ⟶ C`.
* `SSet.IsMultilinearOver K q F`, `SSet.multilinearOver K D q`: the functors that are multilinear
  over `q`, and their space.

## Main results

* `SSet.IsMultilinearOver.comp`: composition with multilinear functors.
* `SSet.IsMultilinearOver.precomp`: restriction along a functor `T' ⟶ T`.
* `SSet.isWeakHomotopyEquivalence_toMultilinearOver`: the comparison with multilinear functors.

## References

* J. Lurie, *Higher Algebra*, §2.2.1 and §4.8.1.
-/

public section

universe w' u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite Simplicial

namespace SSet

open HomotopyCategory

variable {I J : Type}

section familyComp

variable (T : SSet.{u}) (B : J → SSet.{u}) (C : SSet.{u})

/-- Composition of a family of functors with a functor of several variables. -/
@[expose]
def familyComp : (piObj fun j ↦ (ihom T).obj (B j)) ⊗ (ihom (piObj B)).obj C ⟶ (ihom T).obj C where
  app n := ↾fun x ↦ show Functor.HomObj _ _ _ from
    { app c a := ↾fun y ↦ (x.2.app c a) fun j ↦ (x.1 j).app c a y
      naturality f a := by
        ext y
        refine .trans ?_ (ConcreteCategory.congr_hom (x.2.naturality f a) _)
        refine congrArg (x.2.app _ _) (funext fun j ↦ ?_)
        exact ConcreteCategory.congr_hom ((x.1 j).naturality f a) _ }

/-- Composition of simplices is natural. -/
lemma map_familyComp_app {n m : SimplexCategoryᵒᵖ} (f : n ⟶ m)
    (x : (piObj fun j ↦ (ihom T).obj (B j)).obj n) (y : ((ihom (piObj B)).obj C).obj n) :
    ((ihom T).obj C).map f ((familyComp T B C).app n (x, y)) =
      (familyComp T B C).app _ (fun j ↦ ((ihom T).obj (B j)).map f (x j),
        ((ihom (piObj B)).obj C).map f y) :=
  (NatTrans.naturality_apply (familyComp T B C) f _).symm

/-- On vertices, `familyComp` is composition of maps. -/
lemma ihomObj₀Equiv_familyComp (x : (piObj fun j ↦ (ihom T).obj (B j)) _⦋0⦌)
    (y : ((ihom (piObj B)).obj C) _⦋0⦌) :
    ihomObj₀Equiv _ _ ((familyComp T B C).app _ (x, y)) =
      piObj.lift (fun j ↦ ihomObj₀Equiv _ _ (x j)) ≫ ihomObj₀Equiv _ _ y := by
  have h : (fun j ↦ ihomObj₀Equiv _ _ (x j)) = fun j ↦
      CartesianMonoidalCategory.lift (𝟙 _) (const (x j)) ≫ (ihom.ev _).app _ :=
    funext fun j ↦ ihomObj₀Equiv_apply _
  rw [h, ihomObj₀Equiv_apply, ihomObj₀Equiv_apply]
  rfl

private lemma pre_app_eq_curry {A B C : SSet.{u}} (f : A ⟶ B) :
    (pre f).app C = curry (f ▷ _ ≫ (ihom.ev B).app C) := by
  rw [← uncurry_pre, curry_uncurry]

/-- Precomposition, on simplices. -/
lemma pre_app_app_app {A B C : SSet.{u}} (f : A ⟶ B) {n : SimplexCategoryᵒᵖ}
    (F : ((ihom B).obj C).obj n) {c : SimplexCategoryᵒᵖ} (a : n ⟶ c) (z : A.obj c) :
    Functor.HomObj.app (((pre f).app C).app n F) c a z = Functor.HomObj.app F c a (f.app c z) := by
  rw [pre_app_eq_curry]
  exact congrArg (fun p : n ⟶ c ↦ F.app c p (f.app c z)) (Category.comp_id a)

/-- Composition with a constant family of functors is precomposition. -/
lemma familyComp_app_const {n : SimplexCategoryᵒᵖ}
    (x : (piObj fun j ↦ (ihom T).obj (B j)) _⦋0⦌) (y : ((ihom (piObj B)).obj C).obj n) :
    (familyComp T B C).app n ((piObj _).map (SimplexCategory.const n.unop ⦋0⦌ 0).op x, y) =
      ((pre (piObj.lift fun j ↦ ihomObj₀Equiv _ _ (x j))).app C).app n y := by
  have h : (fun j ↦ ihomObj₀Equiv _ _ (x j)) = fun j ↦
      CartesianMonoidalCategory.lift (𝟙 _) (const (x j)) ≫ (ihom.ev _).app _ :=
    funext fun j ↦ ihomObj₀Equiv_apply _
  rw [h, pre_app_eq_curry]
  refine Functor.functorHom_ext fun c a ↦ ?_
  ext z
  exact congrArg₂ (fun (p : n ⟶ c) (b : (piObj B).obj c) ↦ y.app c p b) (Category.comp_id a).symm
    (funext fun j ↦ congrArg (fun p : op ⦋0⦌ ⟶ c ↦ (x j).app c p z)
      (Quiver.Hom.unop_inj (Subsingleton.elim _ _)))

variable {T} in
/-- Precomposition is compatible with `familyComp`. -/
lemma pre_app_familyComp_app {T' : SSet.{u}} (f : T' ⟶ T) {n : SimplexCategoryᵒᵖ}
    (x : (piObj fun j ↦ (ihom T).obj (B j)).obj n) (y : ((ihom (piObj B)).obj C).obj n) :
    ((pre f).app C).app n ((familyComp T B C).app n (x, y)) =
      (familyComp T' B C).app n (fun j ↦ ((pre f).app (B j)).app n (x j), y) := by
  refine Functor.functorHom_ext fun c a ↦ ?_
  ext z
  refine (pre_app_app_app _ _ _ _).trans ?_
  exact congrArg (y.app c a) (funext fun j ↦ (pre_app_app_app _ _ _ _).symm)

end familyComp

variable {ι : Type w'} (K : ι → SSet.{u}) {T T' : SSet.{u}} {A : I → SSet.{u}} {B : J → SSet.{u}}
  {C : SSet.{u}} (D : SSet.{u})

/-- A functor is multilinear over a family of functors `q i : T ⟶ A i` if it is equivalent to the
composite of `T ⟶ ∏ A i` with a functor preserving colimits in each variable. -/
@[expose]
def IsMultilinearOver {D : SSet.{u}} (q : ∀ i, T ⟶ A i) (F : T ⟶ D) : Prop :=
  ∃ g : piObj A ⟶ D, (ColimitSketch.pi fun i ↦ .ofSSet K (A i)).IsContinuous g ∧
    Nonempty (mk ((ihomObj₀Equiv _ _).symm F) ≅ mk ((ihomObj₀Equiv _ _).symm (piObj.lift q ≫ g)))

/-- The space of functors that are multilinear over a family. -/
@[expose]
def multilinearOver (q : ∀ i, T ⟶ A i) : ((ihom T).obj D).Subcomplex :=
  ((ihom T).obj D).fullEnhancedSubcategory (fun F ↦ IsMultilinearOver K q (ihomObj₀Equiv _ _ F)) ⊓
    ((ihom T).obj D).core

variable {K} {D : SSet.{u}} {q : ∀ i, T ⟶ A i}

lemma mem_multilinearOver_obj_zero_iff (F : ((ihom T).obj D) _⦋0⦌) :
    F ∈ (multilinearOver K D q).obj (op ⦋0⦌) ↔ IsMultilinearOver K q (ihomObj₀Equiv _ _ F) :=
  ⟨fun h ↦ (mem_fullEnhancedSubcategory_obj_zero_iff _ _).1 h.1,
    fun h ↦ ⟨(mem_fullEnhancedSubcategory_obj_zero_iff _ _).2 h, mem_core_obj_zero _⟩⟩

instance [D.Quasicategory] : KanComplex (multilinearOver K D q : SSet) :=
  inferInstanceAs (KanComplex
    (fullEnhancedSubcategory _ _ ⊓ ((ihom T).obj D).core : ((ihom T).obj D).Subcomplex))

variable (K) in
/-- The functors of a family with one member are multilinear over it. -/
lemma isMultilinearOver_self [Subsingleton I] (q : ∀ i, T ⟶ A i) (i : I) :
    IsMultilinearOver K q (q i) := by
  refine ⟨piObj.proj A i, ?_, ⟨Iso.refl _⟩⟩
  rintro k φ ⟨j, hj, -⟩
  obtain rfl := Subsingleton.elim i j
  exact hj

/-- Families of equivalent functors have equivalent products. -/
lemma nonempty_iso_mk_piObjLift {f g : ∀ j, T ⟶ B j} [∀ j, Quasicategory (B j)]
    (h : ∀ j, Nonempty
      (mk ((ihomObj₀Equiv _ _).symm (f j)) ≅ mk ((ihomObj₀Equiv _ _).symm (g j)))) :
    Nonempty (mk ((ihomObj₀Equiv _ _).symm (piObj.lift f)) ≅
      mk ((ihomObj₀Equiv _ _).symm (piObj.lift g))) := by
  choose α hα using fun j ↦ nonempty_iso_mk_iff.1 (h j)
  let e : Edge (X := piObj fun j ↦ (ihom T).obj (B j))
      (fun j ↦ (ihomObj₀Equiv _ _).symm (f j)) (fun j ↦ (ihomObj₀Equiv _ _).symm (g j)) :=
    .mk (fun j ↦ (α j).edge) (funext fun j ↦ (α j).src_eq) (funext fun j ↦ (α j).tgt_eq)
  have he : e.IsEquivalence := (Edge.isEquivalence_iff_of_edge_eq (e := .mk' _) (e' := e) rfl).1
    (piObj.isEquivalence_of_forall _ fun j ↦
      (Edge.isEquivalence_iff_of_edge_eq (e := α j) (e' := .mk' _) rfl).1 (hα j))
  exact nonempty_iso_mk_iff.2 ⟨(e.map (piObj.ihomLift T B)).ofEq
    (piObj.ihomLift_app_symm _) (piObj.ihomLift_app_symm _),
      (Edge.isEquivalence_ofEq_iff _ _).2 (he.map _)⟩

/-- Postcomposition preserves equivalence of functors. -/
lemma nonempty_iso_mk_comp {f f' : T ⟶ C}
    (h : Nonempty (mk ((ihomObj₀Equiv _ _).symm f) ≅ mk ((ihomObj₀Equiv _ _).symm f')))
    (g : C ⟶ D) : Nonempty (mk ((ihomObj₀Equiv _ _).symm (f ≫ g)) ≅
      mk ((ihomObj₀Equiv _ _).symm (f' ≫ g))) := by
  have h := h.map (mapHomotopyCategory ((ihom T).map g)).mapIso
  have hg (f : T ⟶ C) : ((ihom T).map g).app _ ((ihomObj₀Equiv _ _).symm f) =
      (ihomObj₀Equiv _ _).symm (f ≫ g) := by
    rw [Equiv.eq_symm_apply, ihomObj₀Equiv_ihom_map_app, Equiv.apply_symm_apply]
  rw [mapHomotopyCategory_obj_mk, mapHomotopyCategory_obj_mk, hg, hg] at h
  exact h

/-- Precomposition preserves equivalence of functors. -/
lemma nonempty_iso_mk_precomp (p : T' ⟶ T) {f f' : T ⟶ C}
    (h : Nonempty (mk ((ihomObj₀Equiv _ _).symm f) ≅ mk ((ihomObj₀Equiv _ _).symm f'))) :
    Nonempty (mk ((ihomObj₀Equiv _ _).symm (p ≫ f)) ≅ mk ((ihomObj₀Equiv _ _).symm (p ≫ f'))) := by
  have h := h.map (mapHomotopyCategory ((pre p).app C)).mapIso
  rw [mapHomotopyCategory_obj_mk, mapHomotopyCategory_obj_mk, pre_app_app_ihomObj₀Equiv_symm,
    pre_app_app_ihomObj₀Equiv_symm] at h
  exact h

/-- The map of underlying functors given by precomposition. -/
lemma ihomObj₀Equiv_pre_app (p : T' ⟶ T) (F : ((ihom T).obj C) _⦋0⦌) :
    ihomObj₀Equiv _ _ (((pre p).app C).app _ F) = p ≫ ihomObj₀Equiv _ _ F := by
  obtain ⟨F, rfl⟩ := (ihomObj₀Equiv _ _).symm.surjective F
  rw [pre_app_app_ihomObj₀Equiv_symm, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- A map takes the maximal Kan complex of a full subcategory to that of another one if it does so
on objects. -/
lemma app_mem_inf_core {X Y : SSet.{u}} {P : X _⦋0⦌ → Prop} {Q : Y _⦋0⦌ → Prop} {f : X ⟶ Y}
    (h : ∀ x, P x → Q (f.app _ x)) {n : SimplexCategoryᵒᵖ} {x : X.obj n}
    (hx : x ∈ (X.fullEnhancedSubcategory P ⊓ X.core).obj n) :
    f.app n x ∈ (Y.fullEnhancedSubcategory Q ⊓ Y.core).obj n := by
  refine ⟨(mem_fullEnhancedSubcategory_obj_iff _ _).2 fun v ↦ ?_, image_core_le f _ ⟨x, hx.2, rfl⟩⟩
  rw [← NatTrans.naturality_apply]
  exact h _ ((mem_fullEnhancedSubcategory_obj_iff _ _).1 hx.1 v)

section comp

variable {R : J → Type} (ρ : ∀ j, R j → I)

/-- **Composition with multilinear functors.** If the functors `f j` are multilinear over
subfamilies of `q`, and each member of `q` is used exactly once, then the composites of
`(f j)_j` with a functor that is multilinear in each variable is multilinear over `q`. -/
lemma IsMultilinearOver.comp [∀ j, Quasicategory (B j)]
    (hρ : Function.Bijective fun p : Σ j, R j ↦ ρ p.1 p.2) {f : ∀ j, T ⟶ B j}
    (hf : ∀ j, IsMultilinearOver K (fun r ↦ q (ρ j r)) (f j)) {g : piObj B ⟶ C}
    (hg : (ColimitSketch.pi fun j ↦ .ofSSet K (B j)).IsContinuous g) :
    IsMultilinearOver K q (piObj.lift f ≫ g) := by
  choose f' hf' h using hf
  exact ⟨piObj.lift (fun j ↦ piObj.reindex (ρ j) A ≫ f' j) ≫ g, isContinuous_multiComp ρ hρ hf' hg,
    nonempty_iso_mk_comp (nonempty_iso_mk_piObjLift h) g⟩

/-- **Restriction.** Let `p : T' ⟶ T` be a functor whose composites with the members of `q` are
multilinear over subfamilies of a family `q'`, each member of `q'` being used exactly once. Then
restriction along `p` takes functors multilinear over `q` to functors multilinear over `q'`. -/
lemma IsMultilinearOver.precomp [∀ j, Quasicategory (B j)] {q' : ∀ i, T' ⟶ A i} {q : ∀ j, T ⟶ B j}
    (hρ : Function.Bijective fun p : Σ j, R j ↦ ρ p.1 p.2) (p : T' ⟶ T)
    (hp : ∀ j, IsMultilinearOver K (fun r ↦ q' (ρ j r)) (p ≫ q j)) {F : T ⟶ D}
    (hF : IsMultilinearOver K q F) : IsMultilinearOver K q' (p ≫ F) := by
  obtain ⟨g, hg, h⟩ := hF
  obtain ⟨g', hg', h'⟩ := IsMultilinearOver.comp ρ hρ hp hg
  exact ⟨g', hg', ⟨(nonempty_iso_mk_precomp p h).some ≪≫ h'.some⟩⟩

/-- Composites with multilinear functors form a map of spaces. -/
lemma familyComp_mem [∀ j, Quasicategory (B j)]
    (hρ : Function.Bijective fun p : Σ j, R j ↦ ρ p.1 p.2) {n : SimplexCategoryᵒᵖ}
    {x : (piObj fun j ↦ (ihom T).obj (B j)).obj n} {y : ((ihom (piObj B)).obj C).obj n}
    (hx : ∀ j, x j ∈ (multilinearOver K (B j) fun r ↦ q (ρ j r)).obj n)
    (hy : y ∈ (multilinear K B C).obj n) :
    (familyComp T B C).app n (x, y) ∈ (multilinearOver K C q).obj n := by
  refine ⟨(mem_fullEnhancedSubcategory_obj_iff _ _).2 fun v ↦ ?_, (mem_core_iff _).2 fun f ↦ ?_⟩
  · refine (congrArg (IsMultilinearOver K q) ((congrArg _ (map_familyComp_app T B C v.op _ _)).trans
      (ihomObj₀Equiv_familyComp T B C _ _))).mpr ?_
    exact .comp ρ hρ (fun j ↦ (mem_fullEnhancedSubcategory_obj_iff _ _).1 (hx j).1 v)
      ((mem_fullEnhancedSubcategory_obj_iff _ _).1 hy.1 v)
  · rw [map_familyComp_app]
    refine Edge.IsEquivalence.mk'_app ?_ _
    exact (Edge.isEquivalence_tensor_iff _).2
      ⟨(Edge.isEquivalence_iff_of_edge_eq rfl).1 (piObj.isEquivalence_of_forall _ fun j ↦
        (mem_core_iff _).1 (hx j).2 f),
        (Edge.isEquivalence_iff_of_edge_eq rfl).1 ((mem_core_iff _).1 hy.2 f)⟩

/-- Restrictions of multilinear functors form a map of spaces. -/
lemma pre_app_mem_multilinearOver [∀ j, Quasicategory (B j)] {q' : ∀ i, T' ⟶ A i}
    {q : ∀ j, T ⟶ B j} (hρ : Function.Bijective fun p : Σ j, R j ↦ ρ p.1 p.2) (p : T' ⟶ T)
    (hp : ∀ j, IsMultilinearOver K (fun r ↦ q' (ρ j r)) (p ≫ q j)) {n : SimplexCategoryᵒᵖ}
    {x : ((ihom T).obj D).obj n} (hx : x ∈ (multilinearOver K D q).obj n) :
    ((pre p).app D).app n x ∈ (multilinearOver K D q').obj n := by
  refine app_mem_inf_core (fun F hF ↦ ?_) hx
  rw [ihomObj₀Equiv_pre_app]
  exact hF.precomp ρ hρ p hp

end comp

variable (K D q) in
/-- The map from the space of multilinear functors on `∏ A i` to the space of functors that are
multilinear over a family. -/
@[expose]
def toMultilinearOver : (multilinear K A D : SSet) ⟶ multilinearOver K D q :=
  Subcomplex.lift (Subcomplex.ι _ ≫ (pre (piObj.lift q)).app D) (by
    rintro n _ ⟨x, rfl⟩
    refine app_mem_inf_core (f := (pre (piObj.lift q)).app D) (fun F hF ↦ ?_) x.property
    exact ⟨_, hF, ⟨eqToIso (congrArg mk ((Equiv.symm_apply_apply _ _).trans
      ((Equiv.eq_symm_apply _).2 (ihomObj₀Equiv_pre_app _ _))))⟩⟩)

/-- The comparison map is composition with the family. -/
lemma familyComp_app_symm_eq_toMultilinearOver {n : SimplexCategoryᵒᵖ}
    (x : (multilinear K A D : SSet).obj n) :
    (familyComp T A D).app n ((piObj _).map (SimplexCategory.const n.unop ⦋0⦌ 0).op
      (fun i ↦ (ihomObj₀Equiv _ _).symm (q i)), x.val) =
        ((toMultilinearOver K D q).app n x).val := by
  obtain ⟨y, hy⟩ : ∃ y : (piObj fun i ↦ (ihom T).obj (A i)) _⦋0⦌,
      y = fun i ↦ (ihomObj₀Equiv _ _).symm (q i) := ⟨_, rfl⟩
  obtain rfl : (fun i ↦ ihomObj₀Equiv _ _ (y i)) = q :=
    funext fun i ↦ by rw [hy, Equiv.apply_symm_apply]
  rw [← hy]
  exact familyComp_app_const T A D y x.val

/-- **Comparison with multilinear functors.** If precomposition with `T ⟶ ∏ A i` is fully faithful
on the multilinear functors, the space of functors that are multilinear over the family is weakly
equivalent to the space of multilinear functors on `∏ A i`. -/
theorem isWeakHomotopyEquivalence_toMultilinearOver [D.Quasicategory]
    (hq : ∀ x y, (ColimitSketch.pi fun i ↦ .ofSSet K (A i)).IsContinuous (ihomObj₀Equiv _ _ x) →
      (ColimitSketch.pi fun i ↦ .ofSSet K (A i)).IsContinuous (ihomObj₀Equiv _ _ y) →
      IsWeakHomotopyEquivalence (rightMappingSpace.map x y ((pre (piObj.lift q)).app D))) :
    IsWeakHomotopyEquivalence (toMultilinearOver K D q) := by
  refine isWeakHomotopyEquivalence_of_inf_core hq (Subcomplex.lift_ι _ _) (fun F hF ↦ ?_)
    fun F ⟨g, hg, h⟩ ↦ ?_
  · exact ⟨_, hF, ⟨eqToIso (congrArg mk ((Equiv.symm_apply_apply _ _).trans
      ((Equiv.eq_symm_apply _).2 (ihomObj₀Equiv_pre_app _ _))))⟩⟩
  · refine ⟨(ihomObj₀Equiv _ _).symm g, (congrArg _ (Equiv.apply_symm_apply _ _)).mpr hg,
      nonempty_iso_mk_iff.1 ⟨eqToIso (congrArg mk (pre_app_app_ihomObj₀Equiv_symm _ _)) ≪≫
        h.some.symm ≪≫ eqToIso (congrArg mk (Equiv.symm_apply_apply _ _))⟩⟩

end SSet

end
