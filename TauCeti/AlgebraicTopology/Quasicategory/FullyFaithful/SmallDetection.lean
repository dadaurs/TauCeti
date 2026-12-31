/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CategoricalEquivalence
public import TauCeti.AlgebraicTopology.Quasicategory.LocallySmall

import TauCeti.AlgebraicTopology.Quasicategory.FullyFaithful.Equivalence
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.Functors
import TauCeti.AlgebraicTopology.Quasicategory.SmallModel

/-!
# Categorical equivalences are detected by functors out of small quasicategories

Let `Φ : P ⟶ W` be a functor between locally small quasicategories. If composition with `Φ` is a
bijection from isomorphism classes of functors `K ⟶ P` to isomorphism classes of functors `K ⟶ W`
for every small quasicategory `K`, then `Φ` is a categorical equivalence
(`SSet.QCat.isCategoricalEquivalence_of_small`).

If `P` and `W` were small, then the inverse of `Φ` would be given by the functor `𝟙 W`. In general,
we apply the two out of six property to the functors `P₀ ⟶ W₀ ⟶ P ⟶ W` for small full
subcategories `P₀` of `P` and `W₀` of `W`.

## References

* J. Lurie, *Higher Topos Theory*, §5.4.1.
-/

public section

universe w u

open CategoryTheory Simplicial Opposite

namespace SSet.QCat

/-- **Small full subcategories.** A small set of vertices of a locally small quasicategory `D` is
the set of vertices of a small quasicategory with a fully faithful functor to `D`, and a functor
with values in this set factors through it. -/
theorem exists_small_fullSubcategory (D : QCat.{u}) [IsLocallySmall.{w} D.obj]
    (S : Set (D.obj _⦋0⦌)) [Small.{w} S] :
    ∃ (K : QCat.{u}) (i : K ⟶ D), Small.{w} (Σ n : ℕ, K.obj _⦋n⦌) ∧
      (∀ a b, IsWeakHomotopyEquivalence (rightMappingSpace.map a b i.hom)) ∧
      (∀ x ∈ S, ∃ a, i.hom.app _ a = x) ∧
      ∀ (A : QCat.{u}) (f : A ⟶ D), (∀ a, f.hom.app _ a ∈ S) →
        ∃ g : A ⟶ K, Nonempty (g ≫ i ≅ f) := by
  let F : QCat.{u} := ⟨D.obj.fullEnhancedSubcategory (· ∈ S), inferInstance⟩
  have hF (x : F.obj _⦋0⦌) : x.val ∈ S :=
    (mem_fullEnhancedSubcategory_obj_zero_iff _ _).1 x.property
  have : Small.{w} (F.obj _⦋0⦌) := small_of_injective (β := S) (f := fun x ↦ ⟨x.val, hF x⟩)
    fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
  have : IsLocallySmall.{w} F.obj := isLocallySmall_fullEnhancedSubcategory _ _
  obtain ⟨T, R, _, hR, hT, h⟩ := exists_small_isCategoricalEquivalence_ι_of_isFillerClosed.{w} F.obj
  obtain ⟨K, hs, hK, hK₀, hK₁⟩ := Subcomplex.exists_small_isFillerClosed.{w} hR T
  have := hK.quasicategory
  have hK' := h K hK hK₀ hK₁
  let j : (⟨K, inferInstance⟩ : QCat.{u}) ⟶ F := ObjectProperty.homMk K.ι
  let ι : F ⟶ D := ObjectProperty.homMk (D.obj.fullEnhancedSubcategory (· ∈ S)).ι
  have h₁ a b : IsWeakHomotopyEquivalence (rightMappingSpace.map a b K.ι) :=
    hK'.isWeakHomotopyEquivalence_rightMappingSpace_map a b
  refine ⟨_, j ≫ ι, hs, fun a b ↦ ?_, fun x hx ↦
    ⟨⟨⟨x, (mem_fullEnhancedSubcategory_obj_zero_iff _ _).2 hx⟩, hK₀ _ (hT _)⟩, rfl⟩,
    fun A f hf ↦ ?_⟩
  · change IsWeakHomotopyEquivalence (rightMappingSpace.map a b (K.ι ≫ Subcomplex.ι _))
    rw [rightMappingSpace.map_comp]
    infer_instance
  obtain ⟨e, he⟩ := (isCategoricalEquivalence_iff_exists_equivalence j).1 hK'
  let f' : A ⟶ F := ObjectProperty.homMk (Subcomplex.lift f.hom
    ((range_le_fullEnhancedSubcategory_iff _ _).2 hf))
  have i : e.inv ≫ j ≅ 𝟙 F := eqToIso (congrArg (e.inv ≫ ·) he.symm) ≪≫ e.counit
  exact ⟨f' ≫ e.inv, ⟨Bicategory.whiskerLeftIso f' (Bicategory.whiskerRightIso i ι)⟩⟩

private lemma isWeakHomotopyEquivalence_map_iff_of_iso {X Y : QCat.{u}} {f g : X ⟶ Y} (e : f ≅ g)
    (a b : X.obj _⦋0⦌) : IsWeakHomotopyEquivalence (rightMappingSpace.map a b f.hom) ↔
      IsWeakHomotopyEquivalence (rightMappingSpace.map a b g.hom) := by
  obtain ⟨α, hα⟩ := exists_isEquivalence_of_iso e
  have := rightMappingSpace.isWeakHomotopyEquivalence_map_iff_of_isEquivalence hα a b
  rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this

/-- **Detection of categorical equivalences by small quasicategories.** A functor between locally
small quasicategories which induces bijections on isomorphism classes of functors from small
quasicategories is a categorical equivalence. -/
theorem isCategoricalEquivalence_of_small {P W : QCat.{u}} [IsLocallySmall.{w} P.obj]
    [IsLocallySmall.{w} W.obj] (Φ : P ⟶ W)
    (h₁ : ∀ (K : QCat.{u}) [Small.{w} (Σ n : ℕ, K.obj _⦋n⦌)] (g : K ⟶ W),
      ∃ h : K ⟶ P, Nonempty (h ≫ Φ ≅ g))
    (h₂ : ∀ (K : QCat.{u}) [Small.{w} (Σ n : ℕ, K.obj _⦋n⦌)] (g h : K ⟶ P),
      Nonempty (g ≫ Φ ≅ h ≫ Φ) → Nonempty (g ≅ h)) : IsCategoricalEquivalence Φ := by
  refine (isCategoricalEquivalence_iff Φ).2 ⟨fun x y ↦ ?_, fun y ↦ ?_⟩
  · obtain ⟨P₀, i, _, hi, hxy, -⟩ := exists_small_fullSubcategory.{w} P {x, y}
    obtain ⟨a, rfl⟩ := hxy x (.inl rfl)
    obtain ⟨b, rfl⟩ := hxy y (.inr rfl)
    have : Small.{w} (P₀.obj _⦋0⦌) := small_of_injective (β := Σ n : ℕ, P₀.obj _⦋n⦌)
      (f := fun x ↦ ⟨0, x⟩) fun _ _ h ↦ by simpa using h
    obtain ⟨W₀, k, _, hk, -, hW⟩ := exists_small_fullSubcategory.{w} W
      (Set.range ((i ≫ Φ).hom.app (op ⦋0⦌)))
    obtain ⟨u, ⟨α⟩⟩ := hW P₀ (i ≫ Φ) fun a ↦ ⟨a, rfl⟩
    obtain ⟨g, ⟨β⟩⟩ := h₁ W₀ k
    obtain ⟨γ⟩ := h₂ P₀ (u ≫ g) i ⟨Bicategory.whiskerLeftIso u β ≪≫ α⟩
    have hug := (isWeakHomotopyEquivalence_map_iff_of_iso γ a b).2 (hi a b)
    have hgΦ := (isWeakHomotopyEquivalence_map_iff_of_iso β (u.hom.app _ a) (u.hom.app _ b)).2
      (hk _ _)
    have hu : IsWeakHomotopyEquivalence (rightMappingSpace.map a b u.hom) := by
      change IsWeakHomotopyEquivalence (rightMappingSpace.map a b (u.hom ≫ g.hom)) at hug
      change IsWeakHomotopyEquivalence (rightMappingSpace.map _ _ (g.hom ≫ Φ.hom)) at hgΦ
      rw [rightMappingSpace.map_comp] at hug hgΦ
      have := IsWeakHomotopyEquivalence.of_comp_of_comp (rightMappingSpace.map a b u.hom)
        (rightMappingSpace.map (u.hom.app _ a) (u.hom.app _ b) g.hom)
        (rightMappingSpace.map _ _ Φ.hom)
      exact .of_postcomp (f := rightMappingSpace.map a b u.hom)
        (rightMappingSpace.map (u.hom.app _ a) (u.hom.app _ b) g.hom)
    have h : IsWeakHomotopyEquivalence (rightMappingSpace.map a b (i.hom ≫ Φ.hom)) := by
      refine (isWeakHomotopyEquivalence_map_iff_of_iso α a b).1 ?_
      change IsWeakHomotopyEquivalence (rightMappingSpace.map a b (u.hom ≫ k.hom))
      rw [rightMappingSpace.map_comp]
      have := hk (u.hom.app _ a) (u.hom.app _ b)
      infer_instance
    rw [rightMappingSpace.map_comp] at h
    have := hi a b
    exact .of_precomp (f := rightMappingSpace.map a b i.hom) _
  · have : Small.{w} (Σ n : ℕ, (Δ[0] : SSet.{u}) _⦋n⦌) := inferInstance
    obtain ⟨h, ⟨e⟩⟩ := h₁ ⟨Δ[0], inferInstance⟩ (ObjectProperty.homMk (yonedaEquiv.symm y))
    obtain ⟨i⟩ := nonempty_iso_app e (stdSimplex.obj₀Equiv.symm 0)
    obtain ⟨α, hα⟩ := HomotopyCategory.nonempty_iso_mk_iff.1 ⟨i⟩
    refine ⟨h.hom.app _ (stdSimplex.obj₀Equiv.symm 0), α.ofEq rfl ?_,
      (Edge.isEquivalence_ofEq_iff _ _).2 hα⟩
    simp

end SSet.QCat

end
