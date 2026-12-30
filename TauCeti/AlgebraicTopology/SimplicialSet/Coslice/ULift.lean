/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Comma
public import TauCeti.AlgebraicTopology.SimplicialSet.Join.ULift

/-!
# Coslices, comma simplicial sets and universe lifts

The formation of coslices `C_{p/}` and of comma simplicial sets `A ×_B B_{b/}` commutes with
universe lifts.

* `SSet.uliftJoin`: the map `K ⋆ L ⟶ C` in the larger universe obtained from a map of joins.
* `SSet.coslice.uliftIso`: the universe lift of `C_{p/}` is the coslice of the universe lift of `p`.
* `SSet.comma.uliftIso`: the universe lift of `A ×_B B_{b/}` is the comma simplicial set of the
  universe lifts.
-/

public section

open CategoryTheory Opposite Simplicial

universe v u

namespace SSet

variable {K L C D A A' B : SSet.{u}}

/-- The map of joins in the larger universe obtained from a map of joins. -/
noncomputable def uliftJoin (φ : join K L ⟶ C) :
    join (uliftFunctor.{v}.obj K) (uliftFunctor.{v}.obj L) ⟶ uliftFunctor.{v}.obj C :=
  (join.uliftIso K L).inv ≫ uliftFunctor.{v}.map φ

lemma uliftJoin_eq (φ : join K L ⟶ C) :
    uliftJoin.{v} φ = (join.uliftIso K L).inv ≫ uliftFunctor.{v}.map φ :=
  (rfl)

lemma uliftJoin_bijective : Function.Bijective
    (uliftJoin.{v} : (join K L ⟶ C) → _) :=
  ⟨fun _ _ h ↦ uliftFunctor.{v}.map_injective ((cancel_epi _).1 h), fun ψ ↦
    ⟨uliftFunctor.{v}.preimage ((join.uliftIso K L).hom ≫ ψ), by simp [uliftJoin]⟩⟩

@[reassoc (attr := simp)]
lemma inl_uliftJoin (φ : join K L ⟶ C) :
    join.inl _ _ ≫ uliftJoin.{v} φ = uliftFunctor.{v}.map (join.inl K L ≫ φ) := by
  rw [uliftJoin, Functor.map_comp, ← join.uliftFunctor_map_inl_comp_uliftIso_hom, Category.assoc,
    Iso.hom_inv_id_assoc]

@[reassoc (attr := simp)]
lemma inr_uliftJoin (φ : join K L ⟶ C) :
    join.inr _ _ ≫ uliftJoin.{v} φ = uliftFunctor.{v}.map (join.inr K L ≫ φ) := by
  rw [uliftJoin, Functor.map_comp, ← join.uliftFunctor_map_inr_comp_uliftIso_hom, Category.assoc,
    Iso.hom_inv_id_assoc]

@[reassoc]
lemma map_comp_uliftJoin {K' L' : SSet.{u}} (f : K' ⟶ K) (g : L' ⟶ L) (φ : join K L ⟶ C) :
    join.map (uliftFunctor.{v}.map f) (uliftFunctor.{v}.map g) ≫ uliftJoin φ =
      uliftJoin (join.map f g ≫ φ) := by
  rw [uliftJoin, uliftJoin, Functor.map_comp, ← cancel_epi (join.uliftIso _ _).hom,
    ← join.uliftFunctor_map_map_comp_uliftIso_hom_assoc, Iso.hom_inv_id_assoc,
    Iso.hom_inv_id_assoc]

lemma uliftJoin_comp (φ : join K L ⟶ C) (g : C ⟶ D) :
    uliftJoin.{v} (φ ≫ g) = uliftJoin φ ≫ uliftFunctor.{v}.map g := by
  rw [uliftJoin, uliftJoin, Functor.map_comp, Category.assoc]

/-- The point is isomorphic to the universe lift of the point. -/
def uliftPointIso : (Δ[0] : SSet.{max u v}) ≅ uliftFunctor.{v}.obj (Δ[0] : SSet.{u}) :=
  stdSimplexUliftIso.symm.app ⦋0⦌

@[simp]
lemma uliftFunctor_map_const {X : SSet.{u}} (b : B _⦋0⦌) :
    uliftFunctor.{v}.map (const b : X ⟶ B) = const (B.uliftFunctorObjEquiv.{v} _ b) := by
  ext m x
  apply (B.uliftFunctorObjEquiv m).symm.injective
  refine (uliftFunctorObjEquiv_symm_uliftFunctor_map _ m x).trans ?_
  refine Eq.trans ?_ (uliftFunctorObjEquiv_symm_map B (m.unop.const _ 0).op _).symm
  rw [Equiv.symm_apply_apply]
  rfl

namespace coslice

/-- The comparison from the universe lift of a coslice to the coslice of the universe lift. -/
noncomputable def uliftHom (p : K ⟶ C) :
    uliftFunctor.{v}.obj (coslice p) ⟶ coslice (uliftFunctor.{v}.map p) :=
  homEquiv.symm ⟨uliftJoin (homEquiv (𝟙 _)).val, by
    rw [inl_uliftJoin, (homEquiv (𝟙 (coslice p))).property]⟩

variable {p : K ⟶ C}

lemma homEquiv_uliftFunctor_map_comp_uliftHom_coe {X : SSet.{u}} (F : X ⟶ coslice p) :
    (homEquiv (uliftFunctor.{v}.map F ≫ uliftHom p)).val = uliftJoin (homEquiv F).val := by
  rw [homEquiv_comp_coe, uliftHom, Equiv.apply_symm_apply, ← CategoryTheory.Functor.map_id,
    map_comp_uliftJoin, ← homEquiv_comp_coe, Category.comp_id]

instance : IsIso (uliftHom.{v} p) :=
  isIso_of_bijective_uliftFunctor_map_comp _ fun W ↦ by
    constructor
    · intro F G h
      apply hom_ext
      apply uliftJoin_bijective.{v}.1
      rw [← homEquiv_uliftFunctor_map_comp_uliftHom_coe,
        ← homEquiv_uliftFunctor_map_comp_uliftHom_coe]
      exact congrArg (fun F ↦ (homEquiv F).val) h
    · intro G
      obtain ⟨τ, hτ⟩ := uliftJoin_bijective.{v}.2 (homEquiv G).val
      have h : join.inl K W ≫ τ = p := uliftFunctor.{v}.map_injective (by
        rw [← inl_uliftJoin, hτ, (homEquiv G).property])
      refine ⟨homEquiv.symm ⟨τ, h⟩, hom_ext ?_⟩
      rw [homEquiv_uliftFunctor_map_comp_uliftHom_coe, Equiv.apply_symm_apply, hτ]

variable (p) in
/-- The formation of coslices commutes with universe lifts. -/
noncomputable def uliftIso :
    uliftFunctor.{v}.obj (coslice p) ≅ coslice (uliftFunctor.{v}.map p) :=
  asIso (uliftHom p)

/-- The isomorphism `uliftIso` is compatible with the maps of coslices induced by maps of diagrams
and of simplicial sets. -/
@[reassoc]
lemma uliftFunctor_map_map_comp_uliftIso_hom {q : L ⟶ D} (i : L ⟶ K) (g : C ⟶ D)
    (h : i ≫ p ≫ g = q) :
    uliftFunctor.{v}.map (map i g h) ≫ (uliftIso q).hom =
      (uliftIso p).hom ≫ map (uliftFunctor.{v}.map i) (uliftFunctor.{v}.map g)
        (by rw [← h, Functor.map_comp, Functor.map_comp]) := by
  apply hom_ext
  refine (homEquiv_uliftFunctor_map_comp_uliftHom_coe _).trans ?_
  rw [homEquiv_comp_map_coe, ← Category.id_comp (map i g h), homEquiv_comp_map_coe,
    ← Category.id_comp (uliftIso p).hom, ← CategoryTheory.Functor.map_id]
  refine Eq.trans ?_ (congrArg (fun z ↦ join.map _ _ ≫ z ≫ _)
    (homEquiv_uliftFunctor_map_comp_uliftHom_coe (𝟙 _)).symm)
  rw [← uliftJoin_comp, map_comp_uliftJoin]

end coslice

namespace comma

/-- The comparison from the universe lift of a comma simplicial set to the comma simplicial set of
the universe lifts. -/
noncomputable def uliftHom (i : A ⟶ B) (b : B _⦋0⦌) : uliftFunctor.{v}.obj (comma i b) ⟶
    comma (uliftFunctor.{v}.map i) (B.uliftFunctorObjEquiv.{v} _ b) :=
  lift (uliftFunctor.{v}.map (π i b))
    (join.map (uliftPointIso.hom) (𝟙 _) ≫ uliftJoin (coneMap i b))
    (by rw [join.inl_map_assoc, inl_uliftJoin, inl_coneMap, uliftFunctor_map_const,
      comp_const])
    (by rw [join.inr_map_assoc, Category.id_comp, inr_uliftJoin, inr_coneMap, Functor.map_comp])

variable {i : A ⟶ B} {b : B _⦋0⦌}

lemma map_uliftFunctor_map_comp_uliftHom_coneMap {X : SSet.{u}} (F : X ⟶ comma i b) :
    join.map (𝟙 _) (uliftFunctor.{v}.map F ≫ uliftHom i b) ≫ coneMap _ _ =
      join.map (uliftPointIso.hom) (𝟙 _) ≫
        uliftJoin (join.map (𝟙 _) F ≫ coneMap i b) := by
  rw [← Category.comp_id (𝟙 (Δ[0] : SSet.{max u v})), join.map_comp, Category.assoc, uliftHom,
    map_lift_coneMap, ← map_comp_uliftJoin, ← join.map_comp_assoc, ← join.map_comp_assoc]
  simp

instance : IsIso (uliftHom.{v} i b) :=
  isIso_of_bijective_uliftFunctor_map_comp _ fun W ↦ by
    constructor
    · intro F G h
      apply hom_ext
      · apply uliftFunctor.{v}.map_injective
        have := congrArg (· ≫ π _ _) h
        simpa [uliftHom] using this
      · apply uliftJoin_bijective.{v}.1
        rw [← cancel_epi (join.map (uliftPointIso.{v}.hom) (𝟙 _)),
          ← map_uliftFunctor_map_comp_uliftHom_coneMap,
          ← map_uliftFunctor_map_comp_uliftHom_coneMap]
        exact congrArg (fun F ↦ join.map (𝟙 _) F ≫ coneMap _ _) h
    · intro G
      let c := join.map (𝟙 _) G ≫ coneMap _ _
      obtain ⟨τ, hτ⟩ := uliftJoin_bijective.{v}.2
        (join.map (uliftPointIso.inv) (𝟙 _) ≫ c)
      let a : W ⟶ A := uliftFunctor.{v}.preimage (G ≫ π _ _)
      have ha : uliftFunctor.{v}.map a = G ≫ π _ _ := uliftFunctor.{v}.map_preimage _
      refine ⟨lift a τ (uliftFunctor.{v}.map_injective ?_) (uliftFunctor.{v}.map_injective ?_),
        hom_ext ?_ ?_⟩
      · rw [← inl_uliftJoin, hτ, join.inl_map_assoc, join.inl_map_assoc, inl_coneMap,
          uliftFunctor_map_const, comp_const, comp_const]
      · rw [← inr_uliftJoin, hτ, join.inr_map_assoc, Category.id_comp, join.inr_map_assoc,
          inr_coneMap, Functor.map_comp, ha, Category.assoc]
      · simp [uliftHom, ← Functor.map_comp, ha]
      · rw [map_uliftFunctor_map_comp_uliftHom_coneMap, map_lift_coneMap, hτ,
          ← join.map_comp_assoc]
        simp [c]

variable (i b) in
/-- The formation of comma simplicial sets commutes with universe lifts. -/
noncomputable def uliftIso : uliftFunctor.{v}.obj (comma i b) ≅
    comma (uliftFunctor.{v}.map i) (B.uliftFunctorObjEquiv.{v} _ b) :=
  asIso (uliftHom i b)

@[reassoc (attr := simp)]
lemma uliftIso_hom_π : (uliftIso.{v} i b).hom ≫ π _ _ = uliftFunctor.{v}.map (π i b) :=
  lift_π _ _ _ _

/-- The isomorphism `uliftIso` is compatible with the maps induced by maps of the source. -/
@[reassoc]
lemma uliftFunctor_map_map_comp_uliftIso_hom {i' : A' ⟶ B} (a : A' ⟶ A) (h : a ≫ i = i') :
    uliftFunctor.{v}.map (map a h (b := b)) ≫ (uliftIso i b).hom =
      (uliftIso i' b).hom ≫ map (uliftFunctor.{v}.map a) (by rw [← h, Functor.map_comp]) := by
  apply hom_ext
  · simp [uliftIso, uliftHom, ← Functor.map_comp]
  · refine (map_uliftFunctor_map_comp_uliftHom_coneMap _).trans ?_
    rw [map_coneMap, ← Category.comp_id (𝟙 (Δ[0] : SSet.{max u v})), join.map_comp, Category.assoc,
      map_coneMap]
    have := map_uliftFunctor_map_comp_uliftHom_coneMap.{v} (𝟙 (comma i' b))
    rw [CategoryTheory.Functor.map_id, Category.id_comp, join.map_id, Category.id_comp] at this
    exact this.symm

end comma

end SSet
