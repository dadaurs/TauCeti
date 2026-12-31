/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Localization
public import TauCeti.AlgebraicTopology.Quasicategory.PointwiseEquivalence
import TauCeti.AlgebraicTopology.SimplicialSet.Join.Square

/-!
# The homotopy category of maps

Let `X` and `Y` be simplicial sets. The category `SSet.MapCategory X Y` is the homotopy category of
`Fun(X, Y)`, with the maps `X ⟶ Y` themselves as objects. For a quasicategory `Y` its morphisms are
the classes of homotopies. Restriction along a map of sources and composition with a map of targets
are functors which are given on objects by composition of maps.

## Main definitions and results

* `SSet.MapCategory X Y`, `SSet.MapCategory.cls`: the category, and the class of a homotopy.
* `SSet.MapCategory.pre`, `SSet.MapCategory.post`: restriction and composition.
* `SSet.MapCategory.cls_precomp_comp_cls_postcomp`: the interchange law.
* `SSet.MapCategory.fullyFaithful_pre`: restriction along a localization is fully faithful.

## References

* J. Lurie, *Higher Topos Theory*, §§1.2.3 and 1.2.7.
-/

public section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite

namespace SSet

open HomotopyCategory

/-- The homotopy category of `Fun(X, Y)`, with the maps `X ⟶ Y` as objects. -/
abbrev MapCategory (X Y : SSet.{u}) :=
  InducedCategory (HomotopyCategory ((ihom X).obj Y))
    fun f : X ⟶ Y ↦ HomotopyCategory.mk ((ihomObj₀Equiv X Y).symm f)

namespace MapCategory

variable {X Y Z W : SSet.{u}}

/-- A map, as an object of the homotopy category of maps. -/
abbrev of (f : X ⟶ Y) : MapCategory X Y := f

section cls

variable {f g h : X ⟶ Y}

/-- The class of a homotopy. -/
noncomputable def cls (H : Homotopy f g) : of f ⟶ of g :=
  InducedCategory.homMk (homMk ((ihomEdgeEquiv _ _).symm H))

lemma cls_hom (H : Homotopy f g) : (cls H).hom = homMk ((ihomEdgeEquiv _ _).symm H) := (rfl)

lemma cls_eq_iff {H H' : Homotopy f g} : cls H = cls H' ↔
    homMk ((ihomEdgeEquiv _ _).symm H) = homMk ((ihomEdgeEquiv _ _).symm H') :=
  ⟨fun h ↦ congrArg (fun φ : of f ⟶ of g ↦ φ.hom) h, fun h ↦ InducedCategory.hom_ext h⟩

lemma cls_surjective [Y.Quasicategory] (φ : of f ⟶ of g) : ∃ H : Homotopy f g, cls H = φ := by
  obtain ⟨e, he⟩ := homMk_surjective φ.hom
  obtain ⟨H, rfl⟩ := (ihomEdgeEquiv _ _).symm.surjective e
  exact ⟨H, InducedCategory.hom_ext he⟩

lemma cls_congr {H H' : Homotopy f g} (h : H.h = H'.h) : cls H = cls H' := by
  refine cls_eq_iff.2 (congrArg homMk (Edge.ext ?_))
  rw [ihomEdgeEquiv_symm_apply_edge, ihomEdgeEquiv_symm_apply_edge, h]

/-- The class of a constant homotopy is an identity. -/
lemma cls_eq_eqToHom (hfg : f = g) (H : Homotopy f g) (h : H.h = fst _ _ ≫ f) :
    cls H = eqToHom (congrArg of hfg) := by
  subst hfg
  refine InducedCategory.hom_ext ((congrArg homMk (Edge.ext ?_)).trans (homMk_id _))
  rw [ihomEdgeEquiv_symm_apply_edge, h, Edge.id_edge, σ_zero_ihomObj₀Equiv_symm]

/-- Classes of homotopies with the same underlying map are equal. -/
lemma arrow_cls_eq {f' g' : X ⟶ Y} (hf : f = f') (hg : g = g') {H : Homotopy f g}
    {H' : Homotopy f' g'} (h : H.h = H'.h) : Arrow.mk (cls H) = Arrow.mk (cls H') := by
  subst hf hg
  exact congrArg Arrow.mk (cls_congr h)

/-- An equation between composites of classes of homotopies depends only on the underlying maps of
the homotopies. -/
lemma cls_comp_cls_eq_of_h_eq {a b c d a' b' c' d' : X ⟶ Y} {H₁ : Homotopy a b} {H₂ : Homotopy b d}
    {J₁ : Homotopy a c} {J₂ : Homotopy c d} {H₁' : Homotopy a' b'} {H₂' : Homotopy b' d'}
    {J₁' : Homotopy a' c'} {J₂' : Homotopy c' d'} (h₁ : H₁.h = H₁'.h) (h₂ : H₂.h = H₂'.h)
    (h₃ : J₁.h = J₁'.h) (h₄ : J₂.h = J₂'.h) (h : cls H₁ ≫ cls H₂ = cls J₁ ≫ cls J₂) :
    cls H₁' ≫ cls H₂' = cls J₁' ≫ cls J₂' := by
  obtain rfl : a = a' := by rw [← H₁.h₀, h₁, H₁'.h₀]
  obtain rfl : b = b' := by rw [← H₁.h₁, h₁, H₁'.h₁]
  obtain rfl : c = c' := by rw [← J₁.h₁, h₃, J₁'.h₁]
  obtain rfl : d = d' := by rw [← H₂.h₁, h₂, H₂'.h₁]
  rwa [← cls_congr h₁, ← cls_congr h₂, ← cls_congr h₃, ← cls_congr h₄]

/-- An equation between classes of homotopies depends only on the underlying maps of the
homotopies. -/
lemma cls_eq_of_h_eq {f' g' : X ⟶ Y} {H J : Homotopy f g} {H' J' : Homotopy f' g'}
    (h₁ : H.h = H'.h) (h₂ : J.h = J'.h) (h : cls H = cls J) : cls H' = cls J' := by
  obtain rfl : f = f' := by rw [← H.h₀, h₁, H'.h₀]
  obtain rfl : g = g' := by rw [← H.h₁, h₁, H'.h₁]
  rwa [← cls_congr h₁, ← cls_congr h₂]

/-- Whether the class of a homotopy is an isomorphism depends only on its underlying map. -/
lemma isIso_cls_of_h_eq {f' g' : X ⟶ Y} {H : Homotopy f g} {H' : Homotopy f' g'} (h : H.h = H'.h)
    (hH : IsIso (cls H)) : IsIso (cls H') := by
  obtain rfl : f = f' := by rw [← H.h₀, h, H'.h₀]
  obtain rfl : g = g' := by rw [← H.h₁, h, H'.h₁]
  rwa [← cls_congr h]

/-- Comparison of the classes of two homotopies with the same underlying map. -/
lemma eqToHom_comp_cls_comp_eqToHom {f' g' : X ⟶ Y} (hf : f' = f) (hg : g = g') {H : Homotopy f g}
    {H' : Homotopy f' g'} (h : H.h = H'.h) {t : of f ⟶ of g} (ht : cls H = t) :
    eqToHom (congrArg of hf) ≫ t ≫ eqToHom (congrArg of hg) = cls H' := by
  subst hf hg ht
  simpa using cls_congr h

/-- The class of a homotopy is an isomorphism exactly when the homotopy is an equivalence in
`Fun(X, Y)`. -/
lemma isIso_cls_iff_isEquivalence [Y.Quasicategory] (H : Homotopy f g) :
    IsIso (cls H) ↔ ((ihomEdgeEquiv _ _).symm H).IsEquivalence := by
  rw [Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk]
  refine ⟨fun h ↦ ⟨(inv (cls H)).hom, ?_, ?_⟩, fun h ↦ ⟨InducedCategory.homMk (inv (homMk
    ((ihomEdgeEquiv _ _).symm H))), ?_, ?_⟩⟩
  · exact congrArg (fun φ : of f ⟶ of f ↦ φ.hom) (IsIso.hom_inv_id (cls H))
  · exact congrArg (fun φ : of g ⟶ of g ↦ φ.hom) (IsIso.inv_hom_id (cls H))
  · exact InducedCategory.hom_ext (IsIso.hom_inv_id (homMk ((ihomEdgeEquiv _ _).symm H)))
  · exact InducedCategory.hom_ext (IsIso.inv_hom_id (homMk ((ihomEdgeEquiv _ _).symm H)))

/-- The class of a homotopy is an isomorphism exactly when its components are equivalences. -/
lemma isIso_cls_iff [Y.Quasicategory] (H : Homotopy f g) :
    IsIso (cls H) ↔ ∀ x, (H.component x).IsEquivalence := by
  rw [isIso_cls_iff_isEquivalence, Edge.isEquivalence_iff_forall_isEquivalence_map_evalAt]
  refine forall_congr' fun x ↦ Edge.isEquivalence_iff_of_edge_eq ?_
  rw [ihomEdgeEquiv_symm_map_evalAt_edge, Homotopy.component_edge]

end cls

section Functor

private lemma conj_eq {V : SSet.{u}} {x y x' y' : V _⦋0⦌} {e : Edge x y}
    {e' : Edge x' y'} (hx : x = x') (hy : y = y') (h : e.edge = e'.edge) :
    eqToHom (congrArg HomotopyCategory.mk hx.symm) ≫ homMk e ≫
      eqToHom (congrArg HomotopyCategory.mk hy) = homMk e' := by
  subst hx hy
  obtain rfl := Edge.ext h
  simp

private lemma conj_map_id {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D) {x : C} {x' : D}
    (hx : F.obj x = x') : eqToHom hx.symm ≫ F.map (𝟙 x) ≫ eqToHom hx = 𝟙 x' := by
  subst hx
  simp

private lemma conj_map_comp {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D) {x y z : C}
    {x' y' z' : D} (hx : F.obj x = x') (hy : F.obj y = y') (hz : F.obj z = z') (f : x ⟶ y)
    (g : y ⟶ z) : eqToHom hx.symm ≫ F.map (f ≫ g) ≫ eqToHom hz =
      (eqToHom hx.symm ≫ F.map f ≫ eqToHom hy) ≫ eqToHom hy.symm ≫ F.map g ≫ eqToHom hz := by
  subst hx hy hz
  simp

private lemma conj_bijective {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D)
    {x y : C} (h : Function.Bijective (F.map : (x ⟶ y) → _)) {x' y' : D} (hx : F.obj x = x')
    (hy : F.obj y = y') :
    Function.Bijective fun f : x ⟶ y ↦ eqToHom hx.symm ≫ F.map f ≫ eqToHom hy := by
  subst hx hy
  simpa only [eqToHom_refl, Category.id_comp, Category.comp_id] using h

private lemma mk_eq (F : X ⟶ Y) {x : X _⦋0⦌} {y : Y _⦋0⦌} (h : F.app _ x = y) :
    (mapHomotopyCategory F).obj (HomotopyCategory.mk x) = HomotopyCategory.mk y :=
  congrArg HomotopyCategory.mk h

/-- A map of simplicial sets of maps gives a functor. The action on objects is part of the data. -/
@[expose]
noncomputable def functorOfMap (Ξ : (ihom X).obj Y ⟶ (ihom Z).obj W)
    (o : (X ⟶ Y) → (Z ⟶ W))
    (h : ∀ f, Ξ.app _ ((ihomObj₀Equiv _ _).symm f) = (ihomObj₀Equiv _ _).symm (o f)) :
    MapCategory X Y ⥤ MapCategory Z W where
  obj := o
  map {f g} φ := InducedCategory.homMk (eqToHom (congrArg HomotopyCategory.mk (h f).symm) ≫
    (mapHomotopyCategory Ξ).map φ.hom ≫ eqToHom (congrArg HomotopyCategory.mk (h g)))
  map_id f := by
    exact InducedCategory.hom_ext
      (conj_map_id (mapHomotopyCategory Ξ) (mk_eq Ξ (h f)))
  map_comp {f g k} φ ψ := by
    exact InducedCategory.hom_ext (conj_map_comp (mapHomotopyCategory Ξ)
      (mk_eq Ξ (h f)) (mk_eq Ξ (h g)) (mk_eq Ξ (h k)) φ.hom ψ.hom)

lemma functorOfMap_map_cls (Ξ : (ihom X).obj Y ⟶ (ihom Z).obj W)
    (o : (X ⟶ Y) → (Z ⟶ W))
    (h : ∀ f, Ξ.app _ ((ihomObj₀Equiv _ _).symm f) = (ihomObj₀Equiv _ _).symm (o f))
    {f g : X ⟶ Y} (H : Homotopy f g) (H' : Homotopy (o f) (o g))
    (hH : curry H.h ≫ Ξ = curry H'.h) : (functorOfMap Ξ o h).map (cls H) = cls H' := by
  refine InducedCategory.hom_ext ((congrArg (fun z ↦ eqToHom _ ≫ z ≫ eqToHom _)
    (mapHomotopyCategory_map_homMk Ξ _)).trans (conj_eq (h f) (h g) ?_))
  rw [Edge.map_edge, ihomEdgeEquiv_symm_apply_edge, ihomEdgeEquiv_symm_apply_edge,
    ← yonedaEquiv_comp, hH]

/-- Restriction along a map of sources. -/
@[expose]
noncomputable def pre (i : Z ⟶ X) (Y : SSet.{u}) : MapCategory X Y ⥤ MapCategory Z Y :=
  functorOfMap ((MonoidalClosed.pre i).app Y) (fun f ↦ i ≫ f) (pre_app_app_ihomObj₀Equiv_symm i)

/-- Composition with a map of targets. -/
@[expose]
noncomputable def post (X : SSet.{u}) (r : Y ⟶ W) : MapCategory X Y ⥤ MapCategory X W :=
  functorOfMap ((ihom X).map r) (fun f ↦ f ≫ r) fun f ↦ by
    rw [Equiv.eq_symm_apply, ihomObj₀Equiv_ihom_map_app, Equiv.apply_symm_apply]

@[simp]
lemma pre_obj (i : Z ⟶ X) (f : X ⟶ Y) : (pre i Y).obj f = of (i ≫ f) := (rfl)

@[simp]
lemma post_obj (r : Y ⟶ W) (f : X ⟶ Y) : (post X r).obj f = of (f ≫ r) := (rfl)

variable {f g : X ⟶ Y}

lemma pre_map_cls (i : Z ⟶ X) (H : Homotopy f g) : (pre i Y).map (cls H) = cls (H.precomp i) :=
  functorOfMap_map_cls _ _ _ H (H.precomp i) (by rw [curry_pre_app, Homotopy.precomp_h])

lemma post_map_cls (r : Y ⟶ W) (H : Homotopy f g) : (post X r).map (cls H) = cls (H.postcomp r) :=
  functorOfMap_map_cls ((ihom X).map r) (fun f ↦ f ≫ r) _ H (H.postcomp r) (by
    rw [← curry_natural_right, Homotopy.postcomp_h])

/-- **The interchange law** for homotopies. -/
theorem cls_precomp_comp_cls_postcomp (H : Homotopy f g) {p q : Z ⟶ X} (h : Homotopy p q) :
    cls (H.precomp p) ≫ cls (h.postcomp g) = cls (h.postcomp f) ≫ cls (H.precomp q) := by
  refine InducedCategory.hom_ext ?_
  let τ : Δ[1] ⊗ Δ[1] ⟶ (ihom Z).obj Y := curry ((α_ _ _ _).inv ≫ h.h ▷ _ ≫ H.h)
  refine (square.homMk_comp_homMk_eq_of_edge_eq τ ?_ ?_ ?_ ?_).symm
  · rw [square.edgeFst_edge, ihomEdgeEquiv_symm_apply_edge, Homotopy.postcomp_h,
      ← curry_natural_left]
    refine congrArg (yonedaEquiv <| curry ·) ?_
    have h' : Z ◁ CartesianMonoidalCategory.lift (𝟙 Δ[1]) (const (stdSimplex.const 1 0 _)) ≫
        (α_ _ _ _).inv = ι₀ := by
      refine CartesianMonoidalCategory.hom_ext _ _ (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) ?_
        <;> simp [ι₀]
    rw [reassoc_of% h', ι₀_comp_assoc, H.h₀]
  · rw [square.edgeSnd_edge, ihomEdgeEquiv_symm_apply_edge, Homotopy.precomp_h,
      ← curry_natural_left]
    refine congrArg (yonedaEquiv <| curry ·) ?_
    have h' : Z ◁ CartesianMonoidalCategory.lift (const (stdSimplex.const 1 1 _)) (𝟙 Δ[1]) ≫
        (α_ _ _ _).inv = ι₁ ▷ _ := by
      refine CartesianMonoidalCategory.hom_ext _ _ (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) ?_
        <;> simp [ι₁]
    rw [reassoc_of% h', ← comp_whiskerRight_assoc, h.h₁]
  · rw [square.edgeSnd_edge, ihomEdgeEquiv_symm_apply_edge, Homotopy.precomp_h,
      ← curry_natural_left]
    refine congrArg (yonedaEquiv <| curry ·) ?_
    have h' : Z ◁ CartesianMonoidalCategory.lift (const (stdSimplex.const 1 0 _)) (𝟙 Δ[1]) ≫
        (α_ _ _ _).inv = ι₀ ▷ _ := by
      refine CartesianMonoidalCategory.hom_ext _ _ (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) ?_
        <;> simp [ι₀]
    rw [reassoc_of% h', ← comp_whiskerRight_assoc, h.h₀]
  · rw [square.edgeFst_edge, ihomEdgeEquiv_symm_apply_edge, Homotopy.postcomp_h,
      ← curry_natural_left]
    refine congrArg (yonedaEquiv <| curry ·) ?_
    have h' : Z ◁ CartesianMonoidalCategory.lift (𝟙 Δ[1]) (const (stdSimplex.const 1 1 _)) ≫
        (α_ _ _ _).inv = ι₁ := by
      refine CartesianMonoidalCategory.hom_ext _ _ (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) ?_
        <;> simp [ι₁]
    rw [reassoc_of% h', ι₁_comp_assoc, H.h₁]

/-- Restriction along `ℓ` is bijective on morphisms from `f` to `g` if this holds in the homotopy
categories of functors. -/
theorem bijective_pre_map_of_bijective {ℓ : Z ⟶ X} {f g : X ⟶ Y}
    (h : Function.Bijective ((mapHomotopyCategory ((MonoidalClosed.pre ℓ).app Y)).map :
      (HomotopyCategory.mk ((ihomObj₀Equiv _ _).symm f) ⟶
        HomotopyCategory.mk ((ihomObj₀Equiv _ _).symm g)) → _)) :
    Function.Bijective ((pre ℓ Y).map : (of f ⟶ of g) → _) := by
  have h' := conj_bijective _ h
    (mk_eq ((MonoidalClosed.pre ℓ).app Y) (pre_app_app_ihomObj₀Equiv_symm ℓ f))
    (mk_eq ((MonoidalClosed.pre ℓ).app Y) (pre_app_app_ihomObj₀Equiv_symm ℓ g))
  refine ⟨fun φ ψ w ↦ InducedCategory.hom_ext (h'.1 ?_), fun ψ ↦ ?_⟩
  · exact congrArg (fun φ : of (ℓ ≫ f) ⟶ of (ℓ ≫ g) ↦ φ.hom) w
  · obtain ⟨φ, hφ⟩ := h'.2 ψ.hom
    exact ⟨InducedCategory.homMk φ, InducedCategory.hom_ext hφ⟩

/-- **Restriction along a localization is fully faithful.** -/
theorem bijective_pre_map [Y.Quasicategory] {ℓ : Z ⟶ X} {S : Set (Z _⦋1⦌)}
    (h : IsLocalization ℓ S) (f g : X ⟶ Y) :
    Function.Bijective ((pre ℓ Y).map : (of f ⟶ of g) → _) :=
  bijective_pre_map_of_bijective (h.fullyFaithfulMapHomotopyCategoryPreApp Y).homEquiv.bijective

/-- Composition with a map `r` is fully faithful, if `r` induces a fully faithful functor on the
homotopy categories of functors. -/
theorem bijective_post_map {r : Y ⟶ W}
    (h : (mapHomotopyCategory ((ihom X).map r)).FullyFaithful) (f g : X ⟶ Y) :
    Function.Bijective ((post X r).map : (of f ⟶ of g) → _) := by
  have key (f : X ⟶ Y) : ((ihom X).map r).app _ ((ihomObj₀Equiv _ _).symm f) =
      (ihomObj₀Equiv _ _).symm (f ≫ r) := by
    rw [Equiv.eq_symm_apply, ihomObj₀Equiv_ihom_map_app, Equiv.apply_symm_apply]
  have h' := conj_bijective (mapHomotopyCategory ((ihom X).map r)) h.homEquiv.bijective
    (mk_eq ((ihom X).map r) (key f)) (mk_eq ((ihom X).map r) (key g))
  refine ⟨fun φ ψ w ↦ InducedCategory.hom_ext (h'.1 ?_), fun ψ ↦ ?_⟩
  · exact congrArg (fun φ : of (f ≫ r) ⟶ of (g ≫ r) ↦ φ.hom) w
  · obtain ⟨φ, hφ⟩ := h'.2 ψ.hom
    exact ⟨InducedCategory.homMk φ, InducedCategory.hom_ext hφ⟩

end Functor

end MapCategory

end SSet

end
