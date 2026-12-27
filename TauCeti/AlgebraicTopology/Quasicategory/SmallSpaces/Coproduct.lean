/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.SmallSpaces.Extension

import Mathlib.CategoryTheory.Extensive
import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-!
# Classifying maps with prescribed restrictions to two disjoint subobjects

Let `p : F ⟶ L` be a left fibration with small fibres, and let `a : K ⟶ L` and `b : W ⟶ L` be
disjoint subobjects of `L`. If maps `φ₀ : K ⟶ smallSpaces` and `φ₁ : W ⟶ smallSpaces` classify the
restrictions of `p`, then there is a map `L ⟶ smallSpaces` which classifies `p` and restricts to
`φ₀` and `φ₁` (`SSet.smallSpaces.exists_classify_coprod`).
-/

public section

universe u w

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory Limits

namespace SSet

/-- Every simplex of a coproduct comes from one of the summands. -/
lemma exists_inl_or_exists_inr {K W : SSet.{u}} {n : SimplexCategoryᵒᵖ} (x : (K ⨿ W).obj n) :
    (∃ k, (coprod.inl : K ⟶ K ⨿ W).app n k = x) ∨ ∃ y, (coprod.inr : W ⟶ K ⨿ W).app n y = x := by
  let A : (K ⨿ W).Subcomplex := Subcomplex.range coprod.inl ⊔ Subcomplex.range coprod.inr
  let s : K ⨿ W ⟶ A := 
    have h₀ : Subcomplex.range (coprod.inl : K ⟶ K ⨿ W) ≤ A := le_sup_left
    have h₁ : Subcomplex.range (coprod.inr : W ⟶ K ⨿ W) ≤ A := le_sup_right
    coprod.desc (Subcomplex.lift _ h₀) (Subcomplex.lift _ h₁)
  have hs : s ≫ A.ι = 𝟙 _ := by
    ext1 <;> simp [s]
  have : (s.app n x).val = x := congr($(hs).app n x)
  rw [← this]
  exact (s.app n x).property

/-- A map from a simplicial set `T` over a coproduct to `F` may be defined on the two parts, and it
is a base change if its restrictions to the two parts are. -/
lemma exists_isPullback_coprod_desc {F L K W T T₀ T₁ : SSet.{u}} {p : F ⟶ L} {a : K ⟶ L} {b : W ⟶ L}
    {r : T ⟶ K ⨿ W} {r₀ : T₀ ⟶ K} {r₁ : T₁ ⟶ W} {α₀ : T₀ ⟶ T} {α₁ : T₁ ⟶ T}
    (h₀ : IsPullback α₀ r₀ r coprod.inl) (h₁ : IsPullback α₁ r₁ r coprod.inr)
    {g₀ : T₀ ⟶ F} {g₁ : T₁ ⟶ F} (sq₀ : IsPullback g₀ r₀ p a) (sq₁ : IsPullback g₁ r₁ p b) :
    ∃ g : T ⟶ F, α₀ ≫ g = g₀ ∧ α₁ ≫ g = g₁ ∧ IsPullback g r p (coprod.desc a b) := by
  obtain ⟨hT⟩ : Nonempty (IsColimit (BinaryCofan.mk α₀ α₁)) :=
    ((BinaryCofan.isVanKampen_iff _).1 (FinitaryExtensive.vanKampen _ (coprodIsCoprod K W))
      (BinaryCofan.mk α₀ α₁) r₀ r₁ r h₀.w.symm h₁.w.symm).2 ⟨h₀, h₁⟩
  obtain ⟨g, hg₀, hg₁⟩ : ∃ g : T ⟶ F, α₀ ≫ g = g₀ ∧ α₁ ≫ g = g₁ :=
    ⟨hT.desc (BinaryCofan.mk g₀ g₁), hT.fac _ ⟨.left⟩, hT.fac _ ⟨.right⟩⟩
  have hw : g ≫ p = r ≫ coprod.desc a b := by
    refine BinaryCofan.IsColimit.hom_ext hT ?_ ?_
    · change α₀ ≫ _ = α₀ ≫ _
      rw [reassoc_of% hg₀, sq₀.w, reassoc_of% h₀.w, coprod.inl_desc]
    · change α₁ ≫ _ = α₁ ≫ _
      rw [reassoc_of% hg₁, sq₁.w, reassoc_of% h₁.w, coprod.inr_desc]
  have ev {A₁ A₂ A₃ A₄ : SSet.{u}} {f₁ : A₁ ⟶ A₂} {f₂ : A₁ ⟶ A₃} {f₃ : A₂ ⟶ A₄} {f₄ : A₃ ⟶ A₄}
      (h : IsPullback f₁ f₂ f₃ f₄) (n) := (Limits.Types.isPullback_iff _ _ _ _).1
    (h.map ((CategoryTheory.evaluation _ _).obj n))
  have hi (n k) : (coprod.desc a b).app n ((coprod.inl : K ⟶ K ⨿ W).app n k) = a.app n k :=
    congr($(coprod.inl_desc a b).app n k)
  have hi' (n k) : (coprod.desc a b).app n ((coprod.inr : W ⟶ K ⨿ W).app n k) = b.app n k :=
    congr($(coprod.inr_desc a b).app n k)
  have hg₀' (n t) : g.app n (α₀.app n t) = g₀.app n t := congr($(hg₀).app n t)
  have hg₁' (n t) : g.app n (α₁.app n t) = g₁.app n t := congr($(hg₁).app n t)
  refine ⟨g, hg₀, hg₁, .of_forall_isPullback_app fun n ↦
    (Limits.Types.isPullback_iff _ _ _ _).2 ⟨congr($(hw).app n), fun x y h ↦ ?_, fun x k h ↦ ?_⟩⟩
  · obtain ⟨hg, hr⟩ := h
    obtain ⟨k, hk⟩ | ⟨k, hk⟩ := exists_inl_or_exists_inr (r.app n x)
    · obtain ⟨x, rfl, rfl⟩ := (ev h₀ n).2.2 x k hk.symm
      obtain ⟨y, rfl, hy⟩ := (ev h₀ n).2.2 y _ (hr.symm.trans hk.symm)
      exact congrArg _ ((ev sq₀ n).2.1 x y ⟨(hg₀' n x).symm.trans (hg.trans (hg₀' n y)), hy.symm⟩)
    · obtain ⟨x, rfl, rfl⟩ := (ev h₁ n).2.2 x k hk.symm
      obtain ⟨y, rfl, hy⟩ := (ev h₁ n).2.2 y _ (hr.symm.trans hk.symm)
      exact congrArg _ ((ev sq₁ n).2.1 x y ⟨(hg₁' n x).symm.trans (hg.trans (hg₁' n y)), hy.symm⟩)
  · obtain ⟨k, rfl⟩ | ⟨k, rfl⟩ := exists_inl_or_exists_inr k
    · obtain ⟨t, rfl, rfl⟩ := (ev sq₀ n).2.2 x k (h.trans (hi n k))
      exact ⟨α₀.app n t, hg₀' n t, congr($(h₀.w).app n t)⟩
    · obtain ⟨t, rfl, rfl⟩ := (ev sq₁ n).2.2 x k (h.trans (hi' n k))
      exact ⟨α₁.app n t, hg₁' n t, congr($(h₁.w).app n t)⟩

/-- **Classifying maps with prescribed restrictions to two disjoint subobjects.** Let `p : F ⟶ L`
be a left fibration with small fibres whose restrictions along `a : K ⟶ L` and `b : W ⟶ L` are
classified by `φ₀` and `φ₁`, where `a` and `b` are disjoint monomorphisms. Then `p` is classified by
a map `ψ` whose restrictions are `φ₀` and `φ₁`, compatibly with the given identifications. -/
theorem smallSpaces.exists_classify_coprod {K W L F : SSet.{w + 1}} (a : K ⟶ L) (b : W ⟶ L)
    [Mono a] [Mono b] (hab : ∀ n k y, a.app n k ≠ b.app n y) (φ₀ : K ⟶ smallSpaces.{w})
    (φ₁ : W ⟶ smallSpaces.{w}) (p : F ⟶ L) [LeftFibration p] [HasSmallFibers.{w} p]
    {g₀ : ((fibration φ₀).total : SSet) ⟶ F} (h₀ : IsPullback g₀ (fibration φ₀).proj p a)
    {g₁ : ((fibration φ₁).total : SSet) ⟶ F} (h₁ : IsPullback g₁ (fibration φ₁).proj p b) :
    ∃ (ψ : L ⟶ smallSpaces.{w}) (e : F ≅ (fibration ψ).total), a ≫ ψ = φ₀ ∧ b ≫ ψ = φ₁ ∧
      e.hom ≫ (fibration ψ).proj = p ∧
      g₀ ≫ e.hom ≫ (fibration ψ).total.ι ≫ snd _ _ = (fibration φ₀).total.ι ≫ snd _ _ ∧
      g₁ ≫ e.hom ≫ (fibration ψ).total.ι ≫ snd _ _ = (fibration φ₁).total.ι ≫ snd _ _ := by
  have : Mono (coprod.desc a b) := by
    refine (NatTrans.mono_iff_mono_app _).2 fun n ↦ (mono_iff_injective _).2 fun x y h ↦ ?_
    have ha := (mono_iff_injective (a.app n)).1 inferInstance
    have hb := (mono_iff_injective (b.app n)).1 inferInstance
    have hi (k) : (coprod.desc a b).app n ((coprod.inl : K ⟶ K ⨿ W).app n k) = a.app n k :=
      congr($(coprod.inl_desc a b).app n k)
    have hi' (k) : (coprod.desc a b).app n ((coprod.inr : W ⟶ K ⨿ W).app n k) = b.app n k :=
      congr($(coprod.inr_desc a b).app n k)
    obtain ⟨x, rfl⟩ | ⟨x, rfl⟩ := exists_inl_or_exists_inr x <;>
      obtain ⟨y, rfl⟩ | ⟨y, rfl⟩ := exists_inl_or_exists_inr y
    · exact congrArg _ (ha ((hi x).symm.trans (h.trans (hi y))))
    · exact (hab n x y ((hi x).symm.trans (h.trans (hi' y)))).elim
    · exact (hab n y x ((hi y).symm.trans (h.symm.trans (hi' x)))).elim
    · exact congrArg _ (hb ((hi' x).symm.trans (h.trans (hi' y))))
  obtain ⟨φ, rfl, rfl⟩ : ∃ φ : K ⨿ W ⟶ smallSpaces.{w}, φ₀ = coprod.inl ≫ φ ∧ φ₁ = coprod.inr ≫ φ :=
    ⟨coprod.desc φ₀ φ₁, by simp, by simp⟩
  revert g₀ g₁
  rw [fibration_comp, fibration_comp]
  intro g₀ h₀ g₁ h₁
  obtain ⟨g, hg₀, hg₁, hg⟩ := exists_isPullback_coprod_desc
    ((fibration φ).isPullback_pullbackMap coprod.inl)
    ((fibration φ).isPullback_pullbackMap coprod.inr) h₀ h₁
  obtain ⟨ψ, e, hψ, he, hn⟩ := exists_classify_extension (coprod.desc a b) φ p g hg
  refine ⟨ψ, e, ?_, ?_, he, ?_, ?_⟩
  · rw [← hψ, coprod.inl_desc_assoc]
  · rw [← hψ, coprod.inr_desc_assoc]
  · rw [← hg₀, Category.assoc, hn]
    rfl
  · rw [← hg₁, Category.assoc, hn]
    rfl

end SSet
