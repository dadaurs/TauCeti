/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Comma

/-!
# Comma simplicial sets over a vertex

For `i : A ⟶ B` and a vertex `b` of `B`, `SSet.leftComma i b` is the pullback `A ×_B B_{/b}`. It
parametrizes vertices of `A` together with arrows from their images to `b`, and indexes the
pointwise formula for the value at `b` of a left Kan extension along `i`. The universal property of
the slice gives a cocone `leftComma i b ⋆ Δ[0] ⟶ B` with vertex `b` on its diagram in `B`
(`SSet.leftComma.coconeMap`).

This is the notion dual to `SSet.comma`: the opposite of `A ×_B B_{/b}` is the comma simplicial set
of `iᵒᵖ` under `b` (`SSet.leftComma.opIso`).

## References

* J. Lurie, *Higher Topos Theory*, §§1.2.9, 4.3.2–4.3.3.
-/

public section

universe u

open CategoryTheory Limits Simplicial

namespace SSet

variable {A B : SSet.{u}}

/-- The comma simplicial set `A ×_B B_{/b}` of a map `i : A ⟶ B` over a vertex `b`. Its projection
to `A` indexes the pointwise left Kan extension formula at `b`. -/
noncomputable def leftComma (i : A ⟶ B) (b : B _⦋0⦌) : SSet.{u} :=
  pullback i (slice.π (const b : Δ[0] ⟶ B))

namespace leftComma

variable (i : A ⟶ B) (b : B _⦋0⦌)

/-- The projection from the comma simplicial set to the source of `i`. -/
noncomputable def π : leftComma i b ⟶ A :=
  pullback.fst _ _

/-- The projection remembering the arrow in `B` with target `b`. -/
noncomputable def toSlice : leftComma i b ⟶ slice (const b : Δ[0] ⟶ B) :=
  pullback.snd _ _

/-- The defining square of the comma simplicial set is a pullback. -/
theorem isPullback : IsPullback (π i b) (toSlice i b) i (slice.π (const b : Δ[0] ⟶ B)) :=
  IsPullback.of_hasPullback _ _

/-- The tautological cocone in `B` with vertex `b` under the comma diagram. -/
noncomputable def coconeMap : join (leftComma i b) Δ[0] ⟶ B :=
  (slice.homEquiv (toSlice i b)).val

@[reassoc (attr := simp)]
lemma inr_coconeMap : join.inr _ _ ≫ coconeMap i b = const b :=
  (slice.homEquiv (toSlice i b)).property

@[reassoc (attr := simp)]
lemma inl_coconeMap : join.inl _ _ ≫ coconeMap i b = π i b ≫ i := by
  rw [coconeMap, ← slice.comp_π]
  exact (isPullback i b).w.symm

/-- The slice projection corresponds to the tautological cocone under the slice universal
property. -/
@[simp]
lemma homEquiv_toSlice :
    slice.homEquiv (toSlice i b) = ⟨coconeMap i b, inr_coconeMap i b⟩ :=
  (rfl)

variable {i b} {X : SSet.{u}}

/-- A map to `A` together with a cocone with vertex `b` under its image in `B` determines a map to
the comma simplicial set. -/
noncomputable def lift (a : X ⟶ A) (c : join X Δ[0] ⟶ B)
    (hc₀ : join.inr _ _ ≫ c = const b) (hc₁ : join.inl _ _ ≫ c = a ≫ i) : X ⟶ leftComma i b :=
  pullback.lift a (slice.homEquiv.symm ⟨c, hc₀⟩) (by
    rw [slice.comp_π, Equiv.apply_symm_apply, hc₁])

@[reassoc (attr := simp)]
lemma lift_π (a : X ⟶ A) (c : join X Δ[0] ⟶ B) (hc₀ hc₁) :
    lift a c hc₀ hc₁ ≫ π i b = a :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
lemma lift_toSlice (a : X ⟶ A) (c : join X Δ[0] ⟶ B) (hc₀ hc₁) :
    lift a c hc₀ hc₁ ≫ toSlice i b = slice.homEquiv.symm ⟨c, hc₀⟩ :=
  pullback.lift_snd _ _ _

/-- The cocone induced by a lift is the supplied cocone. -/
@[reassoc (attr := simp)]
lemma map_lift_coconeMap (a : X ⟶ A) (c : join X Δ[0] ⟶ B) (hc₀ hc₁) :
    join.map (lift a c hc₀ hc₁) (𝟙 _) ≫ coconeMap i b = c := by
  rw [coconeMap, ← slice.homEquiv_comp_coe]
  rw [lift_toSlice, Equiv.apply_symm_apply]

/-- Maps to the comma simplicial set are determined by their projections to `A` and their associated
cocones in `B`. -/
@[ext]
lemma hom_ext {f g : X ⟶ leftComma i b} (hπ : f ≫ π i b = g ≫ π i b)
    (hc : join.map f (𝟙 _) ≫ coconeMap i b = join.map g (𝟙 _) ≫ coconeMap i b) : f = g := by
  apply (isPullback i b).hom_ext hπ
  apply slice.hom_ext
  simpa only [slice.homEquiv_comp_coe, coconeMap] using hc

section precomp

variable {A' : SSet.{u}} (i' : A' ⟶ A) (i : A ⟶ B) (b : B _⦋0⦌)

/-- The map `A' ×_B B_{/b} ⟶ A ×_B B_{/b}` induced by `i' : A' ⟶ A`. -/
noncomputable def precomp : leftComma (i' ≫ i) b ⟶ leftComma i b :=
  lift (π _ b ≫ i') (coconeMap _ b) (inr_coconeMap _ _)
    ((inl_coconeMap _ _).trans (Category.assoc _ _ _).symm)

@[reassoc (attr := simp)]
lemma precomp_π : precomp i' i b ≫ π i b = π (i' ≫ i) b ≫ i' :=
  lift_π _ _ _ _

@[reassoc (attr := simp)]
lemma precomp_toSlice : precomp i' i b ≫ toSlice i b = toSlice (i' ≫ i) b :=
  (lift_toSlice _ _ _ _).trans (slice.homEquiv.symm_apply_eq.2 (homEquiv_toSlice _ _).symm)

/-- The map `A' ×_B B_{/b} ⟶ A ×_B B_{/b}` is the base change of `A' ⟶ A`. -/
theorem isPullback_precomp :
    IsPullback (π (i' ≫ i) b) (precomp i' i b) i' (π i b) :=
  .of_bot (by rw [precomp_toSlice]; exact isPullback (i' ≫ i) b) (precomp_π i' i b).symm
    (isPullback i b)

end precomp

variable (i b)

/-- The point is its own opposite. -/
private noncomputable def pointIso : (Δ[0] : SSet.{u}) ≅ Δ[0].op :=
  (stdSimplex.opIso ⦋0⦌).symm

/-- The identification of joins underlying `SSet.leftComma.opIso`. -/
private noncomputable def joinIso (X : SSet.{u}) : join Δ[0] X.op ≅ (join X Δ[0]).op where
  hom := join.map pointIso.hom (𝟙 _) ≫ (join.opIso X Δ[0]).inv
  inv := (join.opIso X Δ[0]).hom ≫ join.map pointIso.inv (𝟙 _)
  hom_inv_id := by simp [← join.map_comp]
  inv_hom_id := by simp [← join.map_comp_assoc]

private lemma joinIso_hom_naturality {X Y : SSet.{u}} (f : X ⟶ Y) :
    join.map (𝟙 _) (opFunctor.map f) ≫ (joinIso Y).hom =
      (joinIso X).hom ≫ opFunctor.map (join.map f (𝟙 _)) := by
  simp only [joinIso, Category.assoc, join.opIso_inv_comp_opFunctor_map_map,
    CategoryTheory.Functor.map_id, ← join.map_comp_assoc, Category.id_comp, Category.comp_id]

private lemma inl_joinIso_hom (X : SSet.{u}) :
    join.inl _ _ ≫ (joinIso X).hom = pointIso.hom ≫ opFunctor.map (join.inr X Δ[0]) := by
  simp only [joinIso, join.inl_map_assoc]
  rw [← join.opFunctor_map_inr_comp_opIso_hom, Category.assoc, Iso.hom_inv_id, Category.comp_id]

private lemma inr_joinIso_hom (X : SSet.{u}) :
    join.inr _ _ ≫ (joinIso X).hom = opFunctor.map (join.inl X Δ[0]) := by
  simp only [joinIso, join.inr_map_assoc]
  rw [← join.opFunctor_map_inl_comp_opIso_hom, Category.assoc, Iso.hom_inv_id, Category.id_comp,
    Category.comp_id]

/-- The comparison of the opposite of the comma simplicial set over `b` with the one of `iᵒᵖ` under
`b`. -/
private noncomputable def opHom :
    (leftComma i b).op ⟶ comma (opFunctor.map i) (B.opObjEquiv.symm b) :=
  comma.lift (opFunctor.map (π i b)) ((joinIso _).hom ≫ opFunctor.map (coconeMap i b))
    (by rw [← Category.assoc, inl_joinIso_hom, Category.assoc, ← Functor.map_comp, inr_coconeMap,
      opFunctor_map_const, comp_const])
    (by rw [← Category.assoc, inr_joinIso_hom, ← Functor.map_comp, inl_coconeMap,
      Functor.map_comp])

private lemma opHom_π : opHom i b ≫ comma.π _ _ = opFunctor.map (π i b) :=
  comma.lift_π _ _ _ _

private lemma map_opHom_coneMap {X : SSet.{u}} (f : X ⟶ leftComma i b) :
    join.map (𝟙 _) (opFunctor.map f ≫ opHom i b) ≫ comma.coneMap _ _ =
      (joinIso X).hom ≫ opFunctor.map (join.map f (𝟙 _) ≫ coconeMap i b) := by
  have h := join.map_comp (𝟙 Δ[0]) (opFunctor.map f) (𝟙 _) (opHom i b)
  rw [Category.comp_id] at h
  rw [h, Category.assoc, opHom, comma.map_lift_coneMap, ← Category.assoc,
    joinIso_hom_naturality, Category.assoc, ← Functor.map_comp]

private lemma injective_comp_opHom (X : SSet.{u}) :
    Function.Injective fun f : X ⟶ leftComma i b ↦ opFunctor.map f ≫ opHom i b := by
  intro f g h
  refine hom_ext (opFunctor.map_injective ?_) (opFunctor.map_injective ?_)
  · rw [Functor.map_comp, Functor.map_comp, ← opHom_π, ← Category.assoc, ← Category.assoc]
    exact congr($h ≫ _)
  · rw [← cancel_epi (joinIso X).hom, ← map_opHom_coneMap, ← map_opHom_coneMap]
    exact congr(join.map (𝟙 _) $h ≫ _)

private lemma surjective_comp_opHom (X : SSet.{u}) :
    Function.Surjective fun f : X ⟶ leftComma i b ↦ opFunctor.map f ≫ opHom i b := by
  intro g
  obtain ⟨a, ha⟩ := opFunctor.map_surjective (g ≫ comma.π _ _)
  obtain ⟨c, hc⟩ := opFunctor.map_surjective
    ((joinIso X).inv ≫ join.map (𝟙 _) g ≫ comma.coneMap _ _)
  rw [Iso.eq_inv_comp] at hc
  refine ⟨lift a c (opFunctor.map_injective ?_) (opFunctor.map_injective ?_),
    comma.hom_ext ?_ ?_⟩
  · rw [← cancel_epi pointIso.hom, Functor.map_comp, ← Category.assoc, ← inl_joinIso_hom,
      Category.assoc, hc, join.inl_map_assoc, Category.id_comp, comma.inl_coneMap,
      opFunctor_map_const, comp_const]
  · rw [Functor.map_comp, ← inr_joinIso_hom, Category.assoc, hc, join.inr_map_assoc,
      comma.inr_coneMap, Functor.map_comp, ha, Category.assoc]
  · rw [Category.assoc, opHom_π, ← Functor.map_comp, lift_π, ha]
  · rw [map_opHom_coneMap, map_lift_coconeMap, hc]

private instance isIso_opHom : IsIso (opHom i b) := by
  refine isIso_of_yoneda_map_bijective _ fun X ↦ ?_
  let e := opFunctor.objObjPreimageIso X
  refine ⟨fun f g h ↦ ?_, fun g ↦ ?_⟩
  · obtain ⟨f', hf⟩ := opFunctor.map_surjective (e.hom ≫ f)
    obtain ⟨g', hg⟩ := opFunctor.map_surjective (e.hom ≫ g)
    rw [← cancel_epi e.hom, ← hf, ← hg]
    refine congrArg _ (injective_comp_opHom i b _ ?_)
    dsimp only at h ⊢
    rw [hf, hg, Category.assoc, Category.assoc, h]
  · obtain ⟨f, hf⟩ := surjective_comp_opHom i b _ (e.hom ≫ g)
    exact ⟨e.inv ≫ opFunctor.map f, (Category.assoc _ _ _).trans ((Iso.inv_comp_eq _).2 hf)⟩

/-- **The opposite of a comma simplicial set**: `(A ×_B B_{/b})ᵒᵖ ≅ Aᵒᵖ ×_{Bᵒᵖ} (Bᵒᵖ)_{b/}`. -/
noncomputable def opIso :
    (leftComma i b).op ≅ comma (opFunctor.map i) (B.opObjEquiv.symm b) :=
  asIso (opHom i b)

@[reassoc (attr := simp)]
lemma opIso_hom_π : (opIso i b).hom ≫ comma.π _ _ = opFunctor.map (π i b) :=
  opHom_π i b

/-- Through `SSet.leftComma.opIso`, the tautological cone is the opposite of the tautological
cocone. -/
lemma map_opIso_hom_coneMap :
    join.map (𝟙 _) (opIso i b).hom ≫ comma.coneMap _ _ =
      join.map (stdSimplex.opIso ⦋0⦌).inv (𝟙 _) ≫ (join.opIso _ _).inv ≫
        opFunctor.map (coconeMap i b) := by
  have := map_opHom_coneMap i b (𝟙 _)
  rw [CategoryTheory.Functor.map_id, Category.id_comp, join.map_id, Category.id_comp] at this
  exact this.trans (Category.assoc _ _ _)

end leftComma

end SSet
