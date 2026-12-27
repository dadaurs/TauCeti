/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.Pi
public import TauCeti.AlgebraicTopology.Quasicategory.OuterHorn.Basic
import TauCeti.AlgebraicTopology.Quasicategory.LeftMappingSpace
import TauCeti.AlgebraicTopology.Quasicategory.PointwiseEquivalence
import TauCeti.AlgebraicTopology.Quasicategory.FullSubcategory.Core

/-!
# Multilinear functors

Let `A i` be a family of simplicial sets. The space `multilinear K A D` of multilinear functors is
the maximal Kan complex in the full subcategory of `Fun(∏ i, A i, D)` on the functors that preserve
colimits of the shapes `K` in each variable. We construct it as a subcomplex of `Fun(∏ i, A i, D)`
and show that multilinear functors compose. The composition is defined elementwise, so that it is
strictly associative.

## Main definitions

* `SSet.multilinear K A D`: the space of multilinear functors.
* `SSet.multiComp ρ A B C`: composition of a functor on `∏ j, B j` with functors
  `∏ i, A (ρ j i) ⟶ B j`.

## Main results

* `SSet.multiComp_mem`: composites of multilinear functors are multilinear, if every variable is
  used exactly once.
* `SSet.exists_lift_multilinear_pre`: precomposition with a local equivalence is a trivial fibration on
  spaces of multilinear functors.

## References

* J. Lurie, *Higher Algebra*, §2.2.1 and §4.8.1.
-/

public section

universe w' u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite Simplicial

namespace SSet

variable {I J : Type}

/-- An edge of an elementwise product is an equivalence if its components are. -/
lemma piObj.isEquivalence_of_forall {X : J → SSet.{u}} (s : (piObj X) _⦋1⦌)
    (h : ∀ j, (Edge.mk' (s j)).IsEquivalence) : (Edge.mk' s).IsEquivalence := by
  let I := fun j ↦ (h j).invStruct
  exact Edge.InvStruct.isEquivalence {
    inv := .mk (fun j ↦ (I j).inv.edge) (funext fun j ↦ (I j).inv.src_eq)
      (funext fun j ↦ (I j).inv.tgt_eq)
    homInvId := .mk (fun j ↦ (I j).homInvId.simplex) (funext fun j ↦ (I j).homInvId.d₂)
      (funext fun j ↦ (I j).homInvId.d₀) (funext fun j ↦ (I j).homInvId.d₁)
    invHomId := .mk (fun j ↦ (I j).invHomId.simplex) (funext fun j ↦ (I j).invHomId.d₂)
      (funext fun j ↦ (I j).invHomId.d₀) (funext fun j ↦ (I j).invHomId.d₁) }

variable {R : J → Type} (ρ : ∀ j, R j → I) (A : I → SSet.{u}) (B : J → SSet.{u}) (C : SSet.{u})

/-- Composition of functors of several variables. -/
@[expose]
def multiComp : (piObj fun j ↦ (ihom (piObj fun i ↦ A (ρ j i))).obj (B j)) ⊗
    (ihom (piObj B)).obj C ⟶ (ihom (piObj A)).obj C where
  app n := ↾fun x ↦ show Functor.HomObj _ _ _ from
    { app c a := ↾fun y ↦ (x.2.app c a) fun j ↦ (x.1 j).app c a fun i ↦ y (ρ j i)
      naturality f a := by
        ext y
        refine .trans ?_ (ConcreteCategory.congr_hom (x.2.naturality f a) _)
        refine congrArg (x.2.app _ _) (funext fun j ↦ ?_)
        exact ConcreteCategory.congr_hom ((x.1 j).naturality f a) _ }

/-- Composition of simplices is natural. -/
lemma map_multiComp_app {n m : SimplexCategoryᵒᵖ} (f : n ⟶ m)
    (x : (piObj fun j ↦ (ihom (piObj fun i ↦ A (ρ j i))).obj (B j)).obj n)
    (y : ((ihom (piObj B)).obj C).obj n) :
    ((ihom (piObj A)).obj C).map f ((multiComp ρ A B C).app n (x, y)) =
      (multiComp ρ A B C).app _
        (fun j ↦ ((ihom (piObj fun i ↦ A (ρ j i))).obj (B j)).map f (x j),
          ((ihom (piObj B)).obj C).map f y) :=
  (NatTrans.naturality_apply (multiComp ρ A B C) f _).symm

/-- On vertices, `multiComp` is composition of maps. -/
lemma ihomObj₀Equiv_multiComp (x : (piObj fun j ↦ (ihom (piObj fun i ↦ A (ρ j i))).obj (B j)) _⦋0⦌)
    (y : ((ihom (piObj B)).obj C) _⦋0⦌) :
    ihomObj₀Equiv _ _ ((multiComp ρ A B C).app _ (x, y)) =
      piObj.lift (fun j ↦ piObj.reindex (ρ j) A ≫ ihomObj₀Equiv _ _ (x j)) ≫
        ihomObj₀Equiv _ _ y := by
  have h : (fun j ↦ piObj.reindex (ρ j) A ≫ ihomObj₀Equiv _ _ (x j)) = fun j ↦
      piObj.reindex (ρ j) A ≫ CartesianMonoidalCategory.lift (𝟙 _) (const (x j)) ≫
        (ihom.ev _).app _ := funext fun j ↦ by rw [ihomObj₀Equiv_apply]
  rw [h, ihomObj₀Equiv_apply, ihomObj₀Equiv_apply]
  rfl

private lemma pre_app_eq_curry {A B C : SSet.{u}} (f : A ⟶ B) :
    (pre f).app C = curry (f ▷ _ ≫ (ihom.ev B).app C) := by
  rw [← uncurry_pre, curry_uncurry]

/-- Composition with a fixed family of functors is precomposition with a map of products. -/
lemma multiComp_app_const {n : SimplexCategoryᵒᵖ}
    (x : (piObj fun j ↦ (ihom (piObj fun i ↦ A (ρ j i))).obj (B j)) _⦋0⦌)
    (y : ((ihom (piObj B)).obj C).obj n) :
    (multiComp ρ A B C).app n ((piObj _).map (SimplexCategory.const n.unop ⦋0⦌ 0).op x, y) =
      ((pre (piObj.lift fun j ↦ piObj.reindex (ρ j) A ≫ ihomObj₀Equiv _ _ (x j))).app C).app n
        y := by
  have h : (fun j ↦ piObj.reindex (ρ j) A ≫ ihomObj₀Equiv _ _ (x j)) = fun j ↦
      piObj.reindex (ρ j) A ≫ CartesianMonoidalCategory.lift (𝟙 _) (const (x j)) ≫
        (ihom.ev _).app _ := funext fun j ↦ by rw [ihomObj₀Equiv_apply]
  rw [h, pre_app_eq_curry]
  refine Functor.functorHom_ext fun c a ↦ ?_
  ext z
  exact congrArg₂ (fun (p : n ⟶ c) (b : (piObj B).obj c) ↦ y.app c p b) (Category.comp_id a).symm
    (funext fun j ↦ congrArg (fun p : op ⦋0⦌ ⟶ c ↦ (x j).app c p fun i ↦ z (ρ j i))
      (Quiver.Hom.unop_inj (Subsingleton.elim _ _)))

variable {ι : Type w'} (K : ι → SSet.{u})

/-- The multilinear functors: the maximal Kan complex in the full subcategory of `Fun(∏ i, A i, D)`
on the functors that preserve colimits of the shapes `K` in each variable. -/
@[expose]
def multilinear (A : I → SSet.{u}) (D : SSet.{u}) : ((ihom (piObj A)).obj D).Subcomplex :=
  (ColimitSketch.pi fun i ↦ .ofSSet K (A i)).functors D ⊓ ((ihom (piObj A)).obj D).core

variable {K A B C}

lemma mem_multilinear_obj_zero_iff {D : SSet.{u}} (F : ((ihom (piObj A)).obj D) _⦋0⦌) :
    F ∈ (multilinear K A D).obj (op ⦋0⦌) ↔
      (ColimitSketch.pi fun i ↦ .ofSSet K (A i)).IsContinuous (ihomObj₀Equiv _ _ F) :=
  ⟨fun h ↦ (mem_fullEnhancedSubcategory_obj_zero_iff _ _).1 h.1,
    fun h ↦ ⟨(mem_fullEnhancedSubcategory_obj_zero_iff _ _).2 h, mem_core_obj_zero _⟩⟩

/-- Composites of functors which preserve colimits in each variable have this property, if every
variable is used exactly once. -/
lemma isContinuous_multiComp (hρ : Function.Bijective fun p : Σ j, R j ↦ ρ p.1 p.2)
    {f : ∀ j, (piObj fun i ↦ A (ρ j i)) ⟶ B j}
    (hf : ∀ j, (ColimitSketch.pi fun i ↦ .ofSSet K (A (ρ j i))).IsContinuous (f j))
    {g : piObj B ⟶ C} (hg : (ColimitSketch.pi fun j ↦ .ofSSet K (B j)).IsContinuous g) :
    (ColimitSketch.pi fun i ↦ .ofSSet K (A i)).IsContinuous
      (piObj.lift (fun j ↦ piObj.reindex (ρ j) A ≫ f j) ≫ g) := by
  rintro i φ ⟨a, ha, ha'⟩
  rw [← Category.assoc]
  obtain ⟨⟨j, r⟩, rfl⟩ := hρ.2 a
  refine hg i _ ⟨j, ?_, fun j' hj' ↦ ?_⟩
  · refine hf j i (φ ≫ piObj.reindex (ρ j) A) ⟨r, ha, fun r' hr' ↦ ha' _ fun h ↦ hr' ?_⟩
    simpa using hρ.1 (a₁ := ⟨j, r'⟩) (a₂ := ⟨j, r⟩) h
  · have h (r' : R j') : ∃ x, φ ≫ piObj.proj A (ρ j' r') = const x := ha' _ fun h ↦ hj'
      (congrArg Sigma.fst (hρ.1 (a₁ := ⟨j', r'⟩) (a₂ := ⟨j, r⟩) h))
    choose z hz using h
    have h' : φ ≫ piObj.reindex (ρ j') A = const (Y := piObj fun r ↦ A (ρ j' r)) z :=
      piObj.hom_ext hz
    exact ⟨(f j').app _ z, (congrArg (· ≫ f j') h').trans (const_comp _ _)⟩

/-- **Composites of multilinear functors are multilinear.** -/
lemma multiComp_mem (hρ : Function.Bijective fun p : Σ j, R j ↦ ρ p.1 p.2) {n : SimplexCategoryᵒᵖ}
    {x : (piObj fun j ↦ (ihom (piObj fun i ↦ A (ρ j i))).obj (B j)).obj n}
    {y : ((ihom (piObj B)).obj C).obj n}
    (hx : ∀ j, x j ∈ (multilinear K (fun i ↦ A (ρ j i)) (B j)).obj n)
    (hy : y ∈ (multilinear K B C).obj n) :
    (multiComp ρ A B C).app n (x, y) ∈ (multilinear K A C).obj n := by
  refine ⟨(mem_fullEnhancedSubcategory_obj_iff _ _).2 fun v ↦ ?_, (mem_core_iff _).2 fun f ↦ ?_⟩
  · refine (congrArg (ColimitSketch.IsContinuous _)
      ((congrArg _ (map_multiComp_app ρ A B C v.op _ _)).trans
        (ihomObj₀Equiv_multiComp ρ A B C _ _))).mpr ?_
    exact isContinuous_multiComp ρ hρ
      (fun j ↦ (mem_fullEnhancedSubcategory_obj_iff _ _).1 (hx j).1 v)
        ((mem_fullEnhancedSubcategory_obj_iff _ _).1 hy.1 v)
  · rw [map_multiComp_app]
    refine Edge.IsEquivalence.mk'_app ?_ _
    exact (Edge.isEquivalence_tensor_iff _).2
      ⟨(Edge.isEquivalence_iff_of_edge_eq rfl).1 (piObj.isEquivalence_of_forall _ fun j ↦
        (mem_core_iff _).1 (hx j).2 f),
        (Edge.isEquivalence_iff_of_edge_eq rfl).1 ((mem_core_iff _).1 hy.2 f)⟩

open modelCategoryQuillen in
/-- The space of multilinear functors is a Kan complex. -/
instance {D : SSet.{u}} [D.Quasicategory] : KanComplex (multilinear K A D : SSet) := by
  let P (F : ((ihom (piObj A)).obj D) _⦋0⦌) : Prop :=
    (ColimitSketch.pi fun i ↦ .ofSSet K (A i)).IsContinuous (ihomObj₀Equiv _ _ F)
  obtain ⟨e⟩ : Nonempty ((multilinear K A D : SSet) ≅ fullEnhancedSubcategory.inCore P) := ⟨
    { hom := { app n := ↾fun x ↦ ⟨⟨x.val, x.property.2⟩, (mem_fullEnhancedSubcategory_obj_iff _ _).2
                  ((mem_fullEnhancedSubcategory_obj_iff _ _).1 x.property.1)⟩ }
      inv := { app n := ↾fun x ↦ ⟨x.val.val, (mem_fullEnhancedSubcategory_obj_iff _ _).2
                  ((mem_fullEnhancedSubcategory_obj_iff _ _).1 x.property), x.val.property⟩ } }⟩
  exact HomotopicalAlgebra.isFibrant_of_fibration e.hom

/-- A map to the function complex takes values in the multilinear functors if and only if it does
so on vertices, and its edges are objectwise equivalences. -/
lemma range_le_multilinear_iff {D T : SSet.{u}} [D.Quasicategory] (g : piObj A ⊗ T ⟶ D) :
    Subcomplex.range (curry g) ≤ multilinear K A D ↔
      (∀ t : T _⦋0⦌, (ColimitSketch.pi fun i ↦ .ofSSet K (A i)).IsContinuous
        (CartesianMonoidalCategory.lift (𝟙 (piObj A)) (const t) ≫ g)) ∧
      ∀ (e : T _⦋1⦌) (a : (piObj A) _⦋0⦌),
        (Edge.mk' ((CartesianMonoidalCategory.lift (const a) (𝟙 T) ≫ g).app _ e)).IsEquivalence
    := by
  refine le_inf_iff.trans (and_congr
    ((range_le_fullEnhancedSubcategory_iff _ _).trans (forall_congr' fun t ↦ ?_))
    ((range_le_core_iff _).trans (forall_congr' fun e ↦ ?_)))
  · refine Iff.of_eq (congrArg (ColimitSketch.IsContinuous _) ?_)
    exact (ihomObj₀Equiv_app (curry g) t).trans (by rw [uncurry_curry]; rfl)
  · refine (Edge.isEquivalence_iff_forall_isEquivalence_map_evalAt _).trans
      (forall_congr' fun a ↦ ?_)
    refine Edge.isEquivalence_iff_of_edge_eq ?_
    rw [Edge.map_edge, ← curry_evalAt]
    rfl

/-- **Precomposition with local equivalences.** Precomposition with a local equivalence between
products is a trivial fibration on the spaces of multilinear functors. -/
theorem exists_lift_multilinear_pre {A' : J → SSet.{u}} {k : piObj A ⟶ piObj A'}
    (hk : ColimitSketch.IsLocalEquivalence (X := .pi fun i ↦ .ofSSet K (A i))
      (Y := .pi fun j ↦ .ofSSet K (A' j)) k) {D : SSet.{u}} [D.Quasicategory]
    (hD : HasColimitsOfShapes K D) {S T : SSet.{u}} (j : S ⟶ T) [Mono j]
    (t : S ⟶ multilinear K A' D) (b : T ⟶ multilinear K A D)
    (hw : t ≫ (multilinear K A' D).ι ≫ (pre k).app D = j ≫ b ≫ (multilinear K A D).ι) :
    ∃ q : T ⟶ multilinear K A' D, j ≫ q = t ∧
      q ≫ (multilinear K A' D).ι ≫ (pre k).app D = b ≫ (multilinear K A D).ι := by
  let g := uncurry (b ≫ (multilinear K A D).ι)
  let h := uncurry (t ≫ (multilinear K A' D).ι)
  have hg := (range_le_multilinear_iff (K := K) g).1 (by
    rw [curry_uncurry]
    exact (Subfunctor.range_comp_le _ _).trans (Subfunctor.range_ι _).le)
  have hh := (range_le_multilinear_iff (K := K) h).1 (by
    rw [curry_uncurry]
    exact (Subfunctor.range_comp_le _ _).trans (Subfunctor.range_ι _).le)
  have w : piObj A ◁ j ≫ g = k ▷ S ≫ h := by
    apply curry_injective
    rw [curry_natural_left, curry_uncurry, ← curry_pre_app, curry_uncurry, ← hw, Category.assoc]
  obtain ⟨l, hl₁, hl₂, hl₃⟩ : ∃ l : piObj A' ⊗ T ⟶ D, piObj A' ◁ j ≫ l = h ∧ k ▷ T ≫ l = g ∧
      ∀ t : T _⦋0⦌, (ColimitSketch.pi fun i ↦ .ofSSet K (A' i)).IsContinuous
        (CartesianMonoidalCategory.lift (𝟙 (piObj A')) (const t) ≫ l) :=
    hk.exists_extension hD j g h w hg.1 hh.1
  have hl := (range_le_multilinear_iff (K := K) l).2 ⟨hl₃, fun e ↦ hk.isEquivalence hD l hl₃ e
    fun (a : (piObj A) _⦋0⦌) ↦ by
      have h' : CartesianMonoidalCategory.lift (const (k.app _ a)) (𝟙 T) ≫ l =
          CartesianMonoidalCategory.lift (const a) (𝟙 T) ≫ g := by
        rw [← hl₂, lift_whiskerRight_assoc, const_comp]
      exact (Edge.isEquivalence_iff_of_edge_eq (congrArg (fun f ↦ f.app _ e) h')).2 (hg.2 e a)⟩
  let q : T ⟶ (multilinear K A' D : SSet) := Subcomplex.lift (curry l) hl
  have hq : q ≫ (multilinear K A' D).ι = curry l := Subcomplex.lift_ι _ _
  refine ⟨q, ?_, ?_⟩
  · rw [← cancel_mono (multilinear K A' D).ι, Category.assoc, hq, ← curry_natural_left, hl₁,
      curry_uncurry]
  · rw [reassoc_of% hq, curry_pre_app, hl₂, curry_uncurry]

end SSet

end
