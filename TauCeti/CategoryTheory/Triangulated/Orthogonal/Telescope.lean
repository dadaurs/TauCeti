/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Localization.Bousfield
public import TauCeti.CategoryTheory.Preadditive.Telescope
public import TauCeti.CategoryTheory.Triangulated.IsoLocus

import Mathlib.CategoryTheory.Functor.OfSequence
import TauCeti.CategoryTheory.ObjectProperty.Reflective
import TauCeti.CategoryTheory.Triangulated.Orthogonal.Basic

/-!
# Inverting an endomorphism of a triangulated functor by a telescope

Let `C` be a triangulated category with countable coproducts, `H : C ⥤ C` a triangulated functor
that preserves them, and `δ : H ⟶ H` a transformation that commutes with the shift. This file gives
a condition under which the inclusion of the objects `X` with `δ.app X` invertible has a left
adjoint. The condition is the existence of transformations `ε : H ⟶ 𝟭 C` and `Δ : H ⟶ H ⋙ H` with

* `Δ.app X ≫ ε.app (H.obj X) = 𝟙 _` and `Δ.app X ≫ H.map (ε.app X) = 𝟙 _`,
* `Δ.app X ≫ δ.app (H.obj X) = δ.app X ≫ Δ.app X` and
  `Δ.app X ≫ H.map (δ.app X) = δ.app X ≫ Δ.app X`.

For instance, `H` can be the internal Hom out of a monoid `A`, with `ε` and `Δ` induced by the unit
and the multiplication, and `δ` induced by multiplication by a central element of `A`.

The proof is a construction of the reflection. For an object `X`, let `E` be the fibre of
`δ.app X`, and let `X ⟶ X'` be the cone of `E ⟶ H.obj X ⟶ X`. Then `E` is left orthogonal to the
objects at which `δ` is invertible, so `X ⟶ X'` induces bijections on morphisms to such objects.
Further, `H.map (X ⟶ X')` is divisible by `δ` on both sides
(`TauCeti.exists_isLocal_and_factorization`). Hence `δ` is invertible on the homotopy colimit of the
sequence `X ⟶ X' ⟶ X'' ⟶ ⋯`, and this homotopy colimit is the reflection of `X`. No compactness
assumption is needed.

## Main results

* `TauCeti.isLocal_telescope`: if the transition maps of a sequence are local for a shift-stable
  class, then so is the map from the first stage to the homotopy colimit.
* `TauCeti.isIso_app_telescope`: a transformation that divides the transition maps of a sequence is
  invertible on its homotopy colimit.
* `TauCeti.isRightAdjoint_ι_isoLocus`: the inclusion of the isomorphism locus of `δ` has a left
  adjoint.
-/

public section

open CategoryTheory Limits Pretriangulated

namespace TauCeti

section Bijective

variable {A : Type*} [Category* A] [Preadditive A] {H : A ⥤ A} [H.Additive] {δ : H ⟶ H}
  {ε : H ⟶ 𝟭 A} {Δ : H ⟶ H ⋙ H}

/-- Precomposition with `δ` is bijective on morphisms from the image of `H` to an object at which
`δ` is invertible. -/
private lemma bijective_app_comp (h₁ : ∀ X, Δ.app X ≫ ε.app (H.obj X) = 𝟙 _)
    (h₃ : ∀ X, Δ.app X ≫ δ.app (H.obj X) = δ.app X ≫ Δ.app X)
    (h₄ : ∀ X, Δ.app X ≫ H.map (δ.app X) = δ.app X ≫ Δ.app X) (X : A) {Y : A}
    [IsIso (δ.app Y)] : Function.Bijective fun a : H.obj X ⟶ Y ↦ δ.app X ≫ a := by
  -- Every such morphism `a` is recovered from `H.map a`.
  have ha (a : H.obj X ⟶ Y) : a = Δ.app X ≫ H.map a ≫ ε.app Y := by
    have := ε.naturality a
    dsimp at this
    rw [this, reassoc_of% h₁ X]
  constructor
  · refine (injective_iff_map_eq_zero (Preadditive.leftComp Y (δ.app X))).2 fun a h ↦ ?_
    have h : δ.app X ≫ a = 0 := h
    have : (Δ.app X ≫ H.map a) ≫ δ.app Y = 0 := by
      rw [Category.assoc, δ.naturality, reassoc_of% h₃ X, ← reassoc_of% h₄ X, ← H.map_comp, h,
        H.map_zero, comp_zero]
    rw [ha a, ← Category.assoc, (cancel_mono (δ.app Y)).1 (this.trans zero_comp.symm), zero_comp]
  · intro b
    refine ⟨Δ.app X ≫ H.map b ≫ inv (δ.app Y) ≫ ε.app Y, ?_⟩
    dsimp only
    rw [← reassoc_of% h₃ X, ← NatTrans.naturality_assoc, IsIso.hom_inv_id_assoc, ← ha]

end Bijective

section Surjective

variable {A : Type*} [Category* A] [Preadditive A] {D : ℕ ⥤ A} [HasCoproduct D.obj]
  {P : ObjectProperty A}

/-- If the transition maps of a sequence are local for `P`, then precomposition with the telescope
map is surjective on morphisms to objects of `P`. -/
private lemma telescopeMap_comp_surjective
    (hD : ∀ n, P.isLocal (D.map (homOfLE (Nat.le_add_right n 1)))) {Y : A} (hY : P Y)
    (g : ∐ D.obj ⟶ Y) : ∃ f : ∐ D.obj ⟶ Y, D.telescopeMap ≫ f = g := by
  choose s hs using fun n (u : D.obj n ⟶ Y) ↦ (hD n Y hY).surjective u
  let f : ∀ n, D.obj n ⟶ Y := Nat.rec 0 fun n u ↦ s n (u - Sigma.ι D.obj n ≫ g)
  refine ⟨Sigma.desc f, Sigma.hom_ext _ _ fun n ↦ ?_⟩
  have h : D.map (homOfLE (Nat.le_add_right n 1)) ≫ f (n + 1) = f n - Sigma.ι D.obj n ≫ g := hs n _
  simp [Preadditive.sub_comp, h]

end Surjective

variable {C : Type*} [Category* C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

section Local

variable {D : ℕ ⥤ C} [HasCoproduct D.obj] {L : C} {p : ∐ D.obj ⟶ L} {d : L ⟶ (∐ D.obj)⟦(1 : ℤ)⟧}
  {P : ObjectProperty C}

/-- If the transition maps of a sequence are local for a shift-stable class `P`, then so is the map
from the first stage to the homotopy colimit. -/
theorem isLocal_telescope [P.IsStableUnderShift ℤ]
    (hT : Triangle.mk D.telescopeMap p d ∈ distTriang C)
    (hD : ∀ n, P.isLocal (D.map (homOfLE (Nat.le_add_right n 1)))) :
    P.isLocal (Sigma.ι D.obj 0 ≫ p) := by
  intro Y hY
  have hp : D.telescopeMap ≫ p = 0 := comp_distTriang_mor_zero₁₂ _ hT
  constructor
  · refine (injective_iff_map_eq_zero (Preadditive.leftComp Y (Sigma.ι D.obj 0 ≫ p))).2
      fun f hf ↦ ?_
    have hf₀ : Sigma.ι D.obj 0 ≫ p ≫ f = 0 := by simpa [Preadditive.leftComp] using hf
    -- The morphism `f` vanishes on every stage, hence factors through the connecting morphism.
    have hf' : p ≫ f = 0 := Sigma.hom_ext _ _ fun n ↦ by
      rw [comp_zero]
      induction n with
      | zero => exact hf₀
      | succ n ih =>
        refine (hD n Y hY).1 ?_
        dsimp only
        rw [Functor.map_comp_ι_comp_of_telescopeMap_comp_eq_zero_assoc hp, ih, comp_zero]
    obtain ⟨g, rfl⟩ := Triangle.yoneda_exact₃ _ hT f hf'
    -- Such a morphism is zero, since the shifted telescope map is surjective on morphisms to `Y`.
    let adj : shiftFunctor C (1 : ℤ) ⊣ shiftFunctor C (-1 : ℤ) :=
      (shiftEquiv' C (1 : ℤ) (-1) (by simp)).toAdjunction
    obtain ⟨g', hg'⟩ := telescopeMap_comp_surjective hD (P.le_shift (-1 : ℤ) Y hY)
      (adj.homEquiv _ _ g)
    have hg : D.telescopeMap⟦(1 : ℤ)⟧' ≫ (adj.homEquiv _ _).symm g' = g := by
      rw [← adj.homEquiv_naturality_left_symm, hg', Equiv.symm_apply_apply]
    have hd : d ≫ D.telescopeMap⟦(1 : ℤ)⟧' = 0 := comp_distTriang_mor_zero₃₁ _ hT
    dsimp
    rw [← hg, reassoc_of% hd, zero_comp]
  · intro g
    -- Extend `g` to all stages.
    choose s hs using fun n (u : D.obj n ⟶ Y) ↦ (hD n Y hY).surjective u
    let f : ∀ n, D.obj n ⟶ Y := Nat.rec g s
    obtain ⟨h, hh⟩ : ∃ h : L ⟶ Y, Sigma.desc f = p ≫ h :=
      Triangle.yoneda_exact₂ _ hT _ (Sigma.hom_ext _ _ fun n ↦ by
        have h : D.map (homOfLE (Nat.le_add_right n 1)) ≫ f (n + 1) = f n := hs n _
        simp [Preadditive.sub_comp, h])
    refine ⟨h, ?_⟩
    exact (Category.assoc _ _ _).trans ((Sigma.ι D.obj 0 ≫= hh.symm).trans (Sigma.ι_comp_desc _ _))

end Local

section Iso

variable {H : C ⥤ C} [H.CommShift ℤ] [H.IsTriangulated] (δ : H ⟶ H) [NatTrans.CommShift δ ℤ]
  {D : ℕ ⥤ C} [HasCoproduct D.obj] [PreservesColimit (Discrete.functor D.obj) H]
  {L : C} {p : ∐ D.obj ⟶ L} {d : L ⟶ (∐ D.obj)⟦(1 : ℤ)⟧}

/-- Suppose that the image under `H` of each transition map of a sequence is divisible by `δ` on
both sides, with the same quotient. Then `δ` is invertible on the homotopy colimit. -/
theorem isIso_app_telescope (hT : Triangle.mk D.telescopeMap p d ∈ distTriang C)
    (r : ∀ n, H.obj (D.obj n) ⟶ H.obj (D.obj (n + 1)))
    (h₁ : ∀ n, δ.app _ ≫ r n = H.map (D.map (homOfLE (Nat.le_add_right n 1))))
    (h₂ : ∀ n, r n ≫ δ.app _ = H.map (D.map (homOfLE (Nat.le_add_right n 1)))) :
    IsIso (δ.app L) := by
  let hc := isColimitCofanMkObjOfIsColimit H D.obj _ (coproductIsCoproduct D.obj)
  -- The quotients assemble to an endomorphism `ρ` of the image of the coproduct.
  let ρ : H.obj (∐ D.obj) ⟶ H.obj (∐ D.obj) :=
    Cofan.IsColimit.desc hc fun n ↦ r n ≫ H.map (Sigma.ι D.obj (n + 1))
  have hρ (n : ℕ) : H.map (Sigma.ι D.obj n) ≫ ρ = r n ≫ H.map (Sigma.ι D.obj (n + 1)) :=
    Cofan.IsColimit.fac hc _ n
  have ext {Z : C} {f g : H.obj (∐ D.obj) ⟶ Z}
      (h : ∀ n, H.map (Sigma.ι D.obj n) ≫ f = H.map (Sigma.ι D.obj n) ≫ g) : f = g :=
    Cofan.IsColimit.hom_ext hc _ _ h
  have hδ (n : ℕ) : H.map (Sigma.ι D.obj n) ≫ δ.app _ = δ.app _ ≫ H.map (Sigma.ι D.obj n) :=
    δ.naturality _
  -- Both composites of `ρ` and `δ` are the identity minus the telescope map.
  have h₁' : δ.app _ ≫ ρ = 𝟙 _ - H.map D.telescopeMap := ext fun n ↦ by
    rw [reassoc_of% hδ n, hρ, reassoc_of% h₁ n, Preadditive.comp_sub, ← H.map_comp,
      ← H.map_comp, D.ι_telescopeMap, H.map_sub]
    simp
  have h₂' : ρ ≫ δ.app _ = 𝟙 _ - H.map D.telescopeMap := ext fun n ↦ by
    rw [reassoc_of% hρ n, hδ, reassoc_of% h₂ n, Preadditive.comp_sub, ← H.map_comp,
      ← H.map_comp, D.ι_telescopeMap, H.map_sub]
    simp
  have hT' := H.map_distinguished _ hT
  have hcomm : H.map D.telescopeMap ≫ ρ = ρ ≫ H.map D.telescopeMap := by
    have h := (Category.assoc ρ (δ.app _) ρ)
    rw [h₁', h₂'] at h
    simpa [Preadditive.sub_comp, Preadditive.comp_sub] using h
  have hp : H.map D.telescopeMap ≫ H.map p = 0 := comp_distTriang_mor_zero₁₂ _ hT'
  have hd : (H.map d ≫ (H.commShiftIso (1 : ℤ)).hom.app _) ≫ (H.map D.telescopeMap)⟦(1 : ℤ)⟧' = 0 :=
    comp_distTriang_mor_zero₃₁ _ hT'
  obtain ⟨l, hl₁, hl₂⟩ := complete_distinguished_triangle_morphism _ _ hT' hT' ρ ρ hcomm
  dsimp at l hl₁ hl₂
  have hδd : δ.app L ≫ H.map d ≫ (H.commShiftIso (1 : ℤ)).hom.app _ =
      (H.map d ≫ (H.commShiftIso (1 : ℤ)).hom.app _) ≫ (δ.app _)⟦(1 : ℤ)⟧' := by
    rw [← δ.naturality_assoc, Category.assoc, NatTrans.shift_app_comm]
  -- An endomorphism of the image of `L` that is the identity on the rest of the triangle is
  -- invertible.
  have key (u : H.obj L ⟶ H.obj L) (hu₁ : H.map p ≫ u = H.map p)
      (hu₂ : u ≫ H.map d ≫ (H.commShiftIso (1 : ℤ)).hom.app _ =
        H.map d ≫ (H.commShiftIso (1 : ℤ)).hom.app _) : IsIso u :=
    isIso₃_of_isIso₁₂ (T := H.mapTriangle.obj (Triangle.mk D.telescopeMap p d))
      (T' := H.mapTriangle.obj (Triangle.mk D.telescopeMap p d))
      { hom₁ := 𝟙 _, hom₂ := 𝟙 _, hom₃ := u
        comm₁ := by simp
        comm₂ := by simpa using hu₁
        comm₃ := by simpa using hu₂.symm } hT' hT' inferInstance inferInstance
  have hd' : (H.map d ≫ (H.commShiftIso (1 : ℤ)).hom.app _) ≫
      (𝟙 _ - H.map D.telescopeMap)⟦(1 : ℤ)⟧' = H.map d ≫ (H.commShiftIso (1 : ℤ)).hom.app _ := by
    rw [Functor.map_sub, Preadditive.comp_sub, hd]
    simp
  have i₁ : IsIso (δ.app L ≫ l) := key _
    (by rw [δ.naturality_assoc, hl₁, reassoc_of% h₁', Preadditive.sub_comp, hp]; simp)
    (by
      rw [Category.assoc, ← hl₂, ← Category.assoc (δ.app L), hδd, Category.assoc,
        ← Functor.map_comp, h₁', hd'])
  have i₂ : IsIso (l ≫ δ.app L) := key _
    (by rw [reassoc_of% hl₁, δ.naturality, reassoc_of% h₂', Preadditive.sub_comp, hp]; simp)
    (by
      rw [Category.assoc, hδd, ← Category.assoc l, ← hl₂, Category.assoc, ← Functor.map_comp,
        h₂', hd'])
  have : IsSplitMono (δ.app L) := .mk' ⟨l ≫ inv (δ.app L ≫ l), by simp [← Category.assoc]⟩
  have : IsSplitEpi (δ.app L) := .mk' ⟨inv (l ≫ δ.app L) ≫ l, by simp⟩
  exact isIso_of_epi_of_isSplitMono _

end Iso

section Reflection

variable {H : C ⥤ C} [H.CommShift ℤ] [H.IsTriangulated] {δ : H ⟶ H} [NatTrans.CommShift δ ℤ]
  {ε : H ⟶ 𝟭 C} {Δ : H ⟶ H ⋙ H}

/-- One step of the construction of the reflection: every object `X` has a morphism `q` to an object
`X'` which is local for the objects at which `δ` is invertible, and such that `H.map q` is divisible
by `δ` on both sides. -/
theorem exists_isLocal_and_factorization (h₁ : ∀ X, Δ.app X ≫ ε.app (H.obj X) = 𝟙 _)
    (h₂ : ∀ X, Δ.app X ≫ H.map (ε.app X) = 𝟙 _)
    (h₃ : ∀ X, Δ.app X ≫ δ.app (H.obj X) = δ.app X ≫ Δ.app X)
    (h₄ : ∀ X, Δ.app X ≫ H.map (δ.app X) = δ.app X ≫ Δ.app X) (X : C) :
    ∃ (X' : C) (q : X ⟶ X') (r : H.obj X ⟶ H.obj X'), (NatTrans.isoLocus δ).isLocal q ∧
      δ.app X ≫ r = H.map q ∧ r ≫ δ.app X' = H.map q := by
  obtain ⟨E, i, j, hE⟩ := distinguished_cocone_triangle₁ (δ.app X)
  obtain ⟨X', q, k, hq⟩ := distinguished_cocone_triangle (i ≫ ε.app X)
  have hi : (i ≫ ε.app X) ≫ q = 0 := comp_distTriang_mor_zero₁₂ _ hq
  obtain ⟨t, ht⟩ : ∃ t : H.obj X ⟶ X', ε.app X ≫ q = δ.app X ≫ t :=
    Triangle.yoneda_exact₂ _ hE _ (by simpa using hi)
  have hr : H.map q = Δ.app X ≫ H.map (δ.app X) ≫ H.map t := by
    rw [← H.map_comp, ← ht, H.map_comp, reassoc_of% h₂ X]
  refine ⟨X', q, Δ.app X ≫ H.map t, ?_, by rw [hr, reassoc_of% h₄ X], ?_⟩
  · have hE' : (NatTrans.isoLocus δ).leftOrthogonal E :=
      ((NatTrans.isoLocus δ).leftOrthogonal_obj₁_iff_isLocal hE).2 fun Y hY ↦
        have : IsIso (δ.app Y) := (NatTrans.isoLocus_iff δ Y).1 hY
        bijective_app_comp h₁ h₃ h₄ X
    exact (ObjectProperty.leftOrthogonal_obj₁_iff_isLocal _ hq).1 hE'
  · rw [hr, Category.assoc, δ.naturality, reassoc_of% h₃ X, reassoc_of% h₄ X]

variable [HasColimitsOfShape (Discrete ℕ) C] [PreservesColimitsOfShape (Discrete ℕ) H]

/-- **Inverting an endomorphism of a triangulated functor.** Let `H` be a triangulated endofunctor
that preserves countable coproducts, with a counit `ε` and a comultiplication `Δ`, and let `δ` be an
endomorphism of `H` compatible with `Δ` on both sides. Then the inclusion of the objects at which
`δ` is invertible has a left adjoint. -/
theorem isRightAdjoint_ι_isoLocus (h₁ : ∀ X, Δ.app X ≫ ε.app (H.obj X) = 𝟙 _)
    (h₂ : ∀ X, Δ.app X ≫ H.map (ε.app X) = 𝟙 _)
    (h₃ : ∀ X, Δ.app X ≫ δ.app (H.obj X) = δ.app X ≫ Δ.app X)
    (h₄ : ∀ X, Δ.app X ≫ H.map (δ.app X) = δ.app X ≫ Δ.app X) :
    (NatTrans.isoLocus δ).ι.IsRightAdjoint := by
  rw [Functor.isRightAdjoint_iff_leftAdjointObjIsDefined_eq_top, eq_top_iff]
  intro X _
  rw [ObjectProperty.leftAdjointObjIsDefined_ι_iff]
  choose Z q r hq hr hr' using exists_isLocal_and_factorization h₁ h₂ h₃ h₄
  let A : ℕ → C := Nat.rec X fun _ A ↦ Z A
  let D : ℕ ⥤ C := Functor.ofSequence (X := A) fun n ↦ q (A n)
  have hD (n : ℕ) : D.map (homOfLE (Nat.le_add_right n 1)) = q (A n) :=
    Functor.ofSequence_map_homOfLE_succ _ n
  obtain ⟨L, p, d, hT⟩ := distinguished_cocone_triangle D.telescopeMap
  exact ⟨L, Sigma.ι D.obj 0 ≫ p,
    (NatTrans.isoLocus_iff δ L).2 (isIso_app_telescope δ hT (fun n ↦ r (A n))
      (fun n ↦ by rw [hD]; exact hr _) (fun n ↦ by rw [hD]; exact hr' _)),
    isLocal_telescope hT fun n ↦ by rw [hD]; exact hq _⟩

end Reflection

end TauCeti
