/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import TauCeti.CategoryTheory.Category.Pointed.Fin

/-!
# The commutative monoid of a category with finite products

Let `C` be a category with finite products. The product makes `C` a commutative monoid up to
isomorphism. We construct a strictly functorial model of this monoid, as a functor from finite
pointed sets to categories. Its value at `⟨n⟩` consists of the contravariant functors `F` on the
partially ordered set of subsets `T` of `{1, …, n}` for which `F(T)` is the product of the objects
`F({i})` for `i ∈ T`. It is equivalent to `C ^ n`. A map `β : ⟨m⟩ ⟶ ⟨n⟩` of finite pointed sets
sends `F` to the functor `T ↦ F(β⁻¹(T))`. As taking preimages is strictly functorial, so is this
construction.

## Main definitions

* `TauCeti.FinPointed.Subsets n`: the subsets of `⟨n⟩` that do not contain the base point.
* `TauCeti.FinPointed.ProductDiagram C n`: the category of product diagrams.
* `TauCeti.FinPointed.ProductDiagram.pushforward`: the functor given by a map of finite pointed
  sets.
* `TauCeti.FinPointed.ProductDiagram.components`: the functor `F ↦ (F({i}))_i`.
* `TauCeti.productFunctor C S`: the functor `C ^ S ⥤ C` given by the product.

## Main results

* `TauCeti.FinPointed.ProductDiagram.isEquivalence_components`: if `C` has finite products, then
  product diagrams are equivalent to families of objects.
* `TauCeti.FinPointed.ProductDiagram.nonempty_iso_pushforward`: the functors given by maps of
  finite pointed sets are products of components.

## References

* J. Lurie, *Higher Algebra*, §2.4.1 and Construction 2.4.1.4.
-/

public section

universe w v u

open CategoryTheory Limits Opposite

namespace TauCeti.FinPointed

/-- The subsets of a finite pointed set that do not contain the base point. -/
abbrev Subsets (n : FinPointed.{w}) : Type := {T : Set (Fin (n.len + 1)) // 0 ∉ T}

/-- Taking preimages. -/
@[expose, simps]
def Subsets.comap {m n : FinPointed.{w}} (β : m ⟶ n) : Subsets n ⥤ Subsets m where
  obj T := ⟨β.toFun ⁻¹' T.val, fun h ↦ T.property (by
    rw [Set.mem_preimage, β.map_zero] at h
    exact h)⟩
  map f := homOfLE fun _ hx ↦ leOfHom f hx

/-- The nonempty subset of `⟨1⟩`. -/
@[expose]
def Subsets.one : Subsets (.mk.{w} 1) := ⟨{x | x = 1}, by simp⟩

/-- The subset `{i}`, given as a preimage under an inert map. -/
@[expose]
def Subsets.single {n : FinPointed.{w}} (i : Fin n.len) : Subsets n := (comap (ρ i)).obj one.{w}

lemma Subsets.mem_single_iff {n : FinPointed.{w}} (i : Fin n.len) (x : Fin (n.len + 1)) :
    x ∈ (single i).val ↔ x = i.succ := by
  change (ρ i).toFun x = 1 ↔ _
  rw [ρ_toFun]
  split_ifs with h <;> simp [h]

/-- The inclusion of `{i}`. -/
@[expose]
def Subsets.singleHom {n : FinPointed.{w}} {T : Subsets n} (i : {i : Fin n.len // i.succ ∈ T.val}) :
    single i.val ⟶ T :=
  homOfLE fun x hx ↦ by
    rw [(mem_single_iff _ x).1 hx]
    exact i.property

variable {C : Type u} [Category.{v} C]

/-- The components of a morphism to the value of a diagram at `T`. -/
@[expose]
def toComponents {n : FinPointed.{w}} (F : (Subsets n)ᵒᵖ ⥤ C) (T : Subsets n) (Z : C)
    (g : Z ⟶ F.obj (op T)) (i : {i : Fin n.len // i.succ ∈ T.val}) :
      Z ⟶ F.obj (op (Subsets.single i.val)) :=
  g ≫ F.map (Subsets.singleHom i).op

/-- A diagram on subsets is a product diagram if its value at each subset `T` is the product of its
values at `{i}` for `i ∈ T`. -/
@[expose]
def isProductDiagram (n : FinPointed.{w}) : ObjectProperty ((Subsets n)ᵒᵖ ⥤ C) := fun F ↦
  ∀ (T : Subsets n) (Z : C), Function.Bijective (toComponents F T Z)

/-- Preimages take product diagrams to product diagrams. -/
lemma isProductDiagram_comap {m n : FinPointed.{w}} (β : m ⟶ n) {F : (Subsets m)ᵒᵖ ⥤ C}
    (hF : isProductDiagram m F) : isProductDiagram n ((Subsets.comap β).op ⋙ F) := by
  intro T Z
  -- The element of `T` below an element of its preimage.
  have hj (i : {i : Fin m.len // i.succ ∈ ((Subsets.comap β).obj T).val}) :
      ∃ j : {j : Fin n.len // j.succ ∈ T.val}, β.toFun i.val.succ = j.val.succ := by
    have hi : β.toFun i.val.succ ∈ T.val := i.property
    obtain ⟨j, hj⟩ := Fin.exists_succ_eq.2 fun h : β.toFun i.val.succ = 0 ↦ T.property
        (by rwa [h] at hi)
    exact ⟨⟨j, by rwa [hj]⟩, hj.symm⟩
  choose j hj using hj
  have hj' (i) : i.val.succ ∈ ((Subsets.comap β).obj (Subsets.single (j i).val)).val :=
    (Subsets.mem_single_iff _ _).2 (hj i)
  refine ⟨fun g g' h ↦ (hF _ Z).1 (funext fun i ↦ ?_), fun x ↦ ?_⟩
  · have h₁ (g : Z ⟶ F.obj (op ((Subsets.comap β).obj T))) : toComponents F _ Z g i =
        toComponents ((Subsets.comap β).op ⋙ F) T Z g (j i) ≫
          F.map (Subsets.singleHom ⟨i.val, hj' i⟩).op := by
      rw [toComponents, toComponents, Category.assoc, Functor.comp_map, ← F.map_comp]
      rfl
    rw [h₁, h₁]
    exact congrArg (fun y ↦ y (j i) ≫ _) h
  · obtain ⟨g, hg⟩ := (hF ((Subsets.comap β).obj T) Z).2 fun i ↦
      x (j i) ≫ F.map (Subsets.singleHom ⟨i.val, hj' i⟩).op
    refine ⟨g, funext fun k ↦ (hF _ Z).1 (funext fun i ↦ ?_)⟩
    -- The element `i` of the preimage of `k`.
    have hi : β.toFun i.val.succ = k.val.succ := (Subsets.mem_single_iff _ _).1 i.property
    have hi' : i.val.succ ∈ ((Subsets.comap β).obj T).val := by
      change β.toFun i.val.succ ∈ T.val
      rw [hi]
      exact k.property
    have hk : j ⟨i.val, hi'⟩ = k := Subtype.ext (Fin.succ_injective _ ((hj _).symm.trans hi))
    have h₁ := congrFun hg ⟨i.val, hi'⟩
    rw [toComponents] at h₁
    rw [toComponents, toComponents, Category.assoc, Functor.comp_map, ← F.map_comp]
    refine h₁.trans ?_
    rw [toComponents]
    have h₂ (k') (hk : k' = k) (h : i.val.succ ∈
        ((Subsets.comap β).obj (Subsets.single k'.val)).val) :
        x k' ≫ F.map (Subsets.singleHom ⟨i.val, h⟩).op = x k ≫ F.map (Subsets.singleHom i).op := by
      subst hk
      rfl
    exact h₂ _ hk _

variable (C) in
/-- The category of product diagrams on the subsets of `⟨n⟩`. -/
abbrev ProductDiagram (n : FinPointed.{w}) : Type (max u v) :=
  (isProductDiagram (C := C) n).FullSubcategory

namespace ProductDiagram

variable (C) in
/-- The functor between product diagrams given by a map of finite pointed sets. -/
@[expose]
def pushforward {m n : FinPointed.{w}} (β : m ⟶ n) : ProductDiagram C m ⥤ ProductDiagram C n :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ (Functor.whiskeringLeft _ _ _).obj
    (Subsets.comap β).op) fun F ↦ isProductDiagram_comap β F.property

variable (C) in
/-- The value of a product diagram on `⟨1⟩` at the nonempty subset. -/
@[expose]
def evalOne : ProductDiagram C (.mk.{w} 1) ⥤ C :=
  ObjectProperty.ι _ ⋙ (evaluation _ _).obj (op Subsets.one.{w})

variable (C) in
/-- The components of a product diagram. -/
@[expose]
def components (n : FinPointed.{w}) : ProductDiagram C n ⥤ (Fin n.len → C) :=
  Functor.pi' fun i ↦ pushforward C (ρ i) ⋙ evalOne C

variable {n : FinPointed.{w}}

/-- Two morphisms to the value of a product diagram agree if their components do. -/
lemma hom_ext (F : ProductDiagram C n) {T : Subsets n} {Z : C} {g g' : Z ⟶ F.obj.obj (op T)}
    (h : ∀ i, g ≫ F.obj.map (Subsets.singleHom i).op = g' ≫ F.obj.map (Subsets.singleHom i).op) :
    g = g' :=
  (F.property T Z).1 (funext h)

lemma exists_lift (F : ProductDiagram C n) {T : Subsets n} {Z : C}
    (x : ∀ i : {i : Fin n.len // i.succ ∈ T.val}, Z ⟶ F.obj.obj (op (Subsets.single i.val))) :
    ∃ g : Z ⟶ F.obj.obj (op T), ∀ i, g ≫ F.obj.map (Subsets.singleHom i).op = x i := by
  obtain ⟨g, hg⟩ := (F.property T Z).2 x
  exact ⟨g, congrFun hg⟩

instance : (components C n).Faithful where
  map_injective {F G f g} h := by
    refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun T ↦ hom_ext G fun i ↦ ?_))
    rw [← f.hom.naturality, ← g.hom.naturality]
    exact congrArg (F.obj.map _ ≫ ·) (congrFun h i.val)

instance : (components C n).Full where
  map_surjective {F G} h := by
    let h' (i : Fin n.len) :
      F.obj.obj (op (Subsets.single i)) ⟶ G.obj.obj (op (Subsets.single i)) := h i
    let x (T : Subsets n) := exists_lift G (T := T) fun i ↦
      F.obj.map (Subsets.singleHom i).op ≫ h' i.val
    choose y hy using x
    refine ⟨ObjectProperty.homMk { app T := y T.unop, naturality T T' f := ?_ }, ?_⟩
    · refine hom_ext G fun i ↦ ?_
      have h₁ : f ≫ (Subsets.singleHom i).op =
          (Subsets.singleHom ⟨i.val, leOfHom f.unop i.property⟩).op := Subsingleton.elim _ _
      rw [Category.assoc, Category.assoc, hy, ← G.obj.map_comp, h₁, hy, ← F.obj.map_comp_assoc, h₁]
    · funext i
      change y (Subsets.single i) = h' i
      refine hom_ext G fun ⟨j, hj⟩ ↦ (hy _ _).trans ?_
      obtain rfl : j = i := Fin.succ_injective _ ((Subsets.mem_single_iff _ _).1 hj)
      have h₁ : (Subsets.singleHom ⟨j, hj⟩).op = 𝟙 (op (Subsets.single j)) :=
        Subsingleton.elim _ _
      rw [h₁, F.obj.map_id, G.obj.map_id, Category.id_comp, Category.comp_id]

section

variable [HasFiniteProducts C]

/-- The product diagram of a family of objects. -/
private noncomputable def ofFamily (X : Fin n.len → C) : (Subsets n)ᵒᵖ ⥤ C where
  obj T := ∏ᶜ fun i : {i : Fin n.len // i.succ ∈ T.unop.val} ↦ X i.val
  map {T T'} f := Pi.lift fun i ↦
    Pi.π (fun i : {i : Fin n.len // i.succ ∈ T.unop.val} ↦ X i.val)
      ⟨i.val, leOfHom f.unop i.property⟩

/-- A product with one factor. -/
private noncomputable def productIso {J : Type} [Finite J] (X : J → C) (j : J)
    (h : ∀ k, j = k) : ∏ᶜ X ≅ X j where
  hom := Pi.π X j
  inv := Pi.lift fun k ↦ eqToHom (congrArg X (h k))
  hom_inv_id := Pi.hom_ext _ _ fun k ↦ by
    obtain rfl := h k
    rw [Category.assoc, Pi.lift_comp_π, eqToHom_refl, Category.comp_id, Category.id_comp]
  inv_hom_id := by rw [Pi.lift_comp_π, eqToHom_refl]

private noncomputable def ofFamilySingle (X : Fin n.len → C) (i : Fin n.len) :
    (ofFamily X).obj (op (Subsets.single i)) ≅ X i :=
  productIso (fun j : {j : Fin n.len // j.succ ∈ (Subsets.single i).val} ↦ X j.val)
    ⟨i, (Subsets.mem_single_iff _ _).2 rfl⟩ fun k ↦
      Subtype.ext (Fin.succ_injective _ ((Subsets.mem_single_iff _ _).1 k.property)).symm

private lemma map_singleHom_ofFamilySingle (X : Fin n.len → C) {T : Subsets n}
    (i : {i : Fin n.len // i.succ ∈ T.val}) :
    (ofFamily X).map (Subsets.singleHom i).op ≫ (ofFamilySingle X i.val).hom =
      Pi.π (fun i : {i : Fin n.len // i.succ ∈ T.val} ↦ X i.val) i :=
  Pi.lift_comp_π _ _

private lemma isProductDiagram_ofFamily (X : Fin n.len → C) :
    isProductDiagram n (ofFamily X) := by
  refine fun T Z ↦ ⟨fun g g' h ↦ Pi.hom_ext _ _ fun i ↦ ?_, fun x ↦
    ⟨Pi.lift fun i ↦ x i ≫ (ofFamilySingle X i.val).hom, funext fun i ↦ ?_⟩⟩
  · have h₁ := congrArg (· ≫ (ofFamilySingle X i.val).hom) (congrFun h i)
    simp only [toComponents, Category.assoc, map_singleHom_ofFamilySingle] at h₁
    exact h₁
  · rw [← cancel_mono (ofFamilySingle X i.val).hom]
    refine (Category.assoc _ _ _).trans ?_
    rw [map_singleHom_ofFamilySingle]
    exact Pi.lift_comp_π _ _

/-- **Product diagrams are families of objects.** -/
instance isEquivalence_components : (components C n).IsEquivalence where
  essSurj := ⟨fun X ↦ ⟨⟨ofFamily X, isProductDiagram_ofFamily X⟩,
    ⟨Pi.isoMk fun i ↦ ofFamilySingle X i⟩⟩⟩

end

/-- The product of a finite family, as a functor. -/
@[expose, simps]
noncomputable def _root_.TauCeti.productFunctor (C : Type u) [Category.{v} C]
    [HasFiniteProducts C] (S : Type) [Finite S] : (S → C) ⥤ C where
  obj X := ∏ᶜ X
  map f := Limits.Pi.map f

variable (C) in
/-- The components of a product diagram at the elements of a fibre of a map of finite pointed
sets. -/
@[expose]
def fiberComponents {m n : FinPointed.{w}} (β : m ⟶ n) (l : Fin n.len) :
    ProductDiagram C m ⥤ ({i : Fin m.len // β.toFun i.succ = l.succ} → C) :=
  Functor.pi' fun i ↦ pushforward C (ρ i.val) ⋙ evalOne C

variable (C) in
/-- **Operations of product diagrams.** The component at `l` of the functor given by a map `β` is
the product of the components at the elements of the fibre of `β` at `l`. -/
theorem nonempty_iso_pushforward [HasFiniteProducts C] {m n : FinPointed.{w}} (β : m ⟶ n)
    (l : Fin n.len) : Nonempty (pushforward C β ⋙ pushforward C (ρ l) ⋙ evalOne C ≅
      fiberComponents C β l ⋙ productFunctor C _) := by
  have hT (i : {i : Fin m.len // β.toFun i.succ = l.succ}) :
      i.val.succ ∈ ((Subsets.comap β).obj (Subsets.single l)).val :=
    (Subsets.mem_single_iff _ _).2 i.property
  have hT' (i : {i : Fin m.len // i.succ ∈ ((Subsets.comap β).obj (Subsets.single l)).val}) :
      β.toFun i.val.succ = l.succ := (Subsets.mem_single_iff _ _).1 i.property
  let T := (Subsets.comap β).obj (Subsets.single l)
  let P (F : ProductDiagram C m) (i : {i : Fin m.len // β.toFun i.succ = l.succ}) : C :=
    F.obj.obj (op (Subsets.single i.val))
  let y (F : ProductDiagram C m) : F.obj.obj (op T) ⟶ ∏ᶜ P F :=
    Pi.lift fun i ↦ F.obj.map (Subsets.singleHom ⟨i.val, hT i⟩).op
  have hy {F G : ProductDiagram C m} (f : F ⟶ G) : f.hom.app (op T) ≫ y G =
      y F ≫ Limits.Pi.map fun i ↦ f.hom.app (op (Subsets.single i.val)) := by
    refine Pi.hom_ext _ _ fun i ↦ ?_
    rw [Category.assoc, Category.assoc, Pi.lift_comp_π, Pi.map_π, Pi.lift_comp_π_assoc]
    exact (f.hom.naturality _).symm
  have hy' (F : ProductDiagram C m) : IsIso (y F) := by
    obtain ⟨g, hg⟩ := exists_lift F (T := T) (Z := ∏ᶜ P F) fun i ↦ Pi.π (P F) ⟨i.val, hT' i⟩
    refine ⟨g, hom_ext F fun i ↦ ?_, Pi.hom_ext _ _ fun i ↦ ?_⟩
    · rw [Category.assoc, hg, Category.id_comp]
      exact Pi.lift_comp_π _ _
    · rw [Category.assoc, Pi.lift_comp_π, Category.id_comp]
      exact hg ⟨i.val, hT i⟩
  let φ : pushforward C β ⋙ pushforward C (ρ l) ⋙ evalOne C ⟶
      fiberComponents C β l ⋙ productFunctor C _ := { app := y, naturality _ _ f := hy f }
  have (F : ProductDiagram C m) : IsIso (φ.app F) := hy' F
  have := NatIso.isIso_of_isIso_app φ
  exact ⟨asIso φ⟩

end ProductDiagram

end TauCeti.FinPointed

end
