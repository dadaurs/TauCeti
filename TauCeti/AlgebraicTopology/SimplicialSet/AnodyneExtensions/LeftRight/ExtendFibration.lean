/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.PushoutProduct
public import TauCeti.AlgebraicTopology.SimplicialSet.TrivialFibration
public import TauCeti.AlgebraicTopology.SimplicialSet.Subcomplex

import Mathlib.AlgebraicTopology.SimplicialSet.SubcomplexColimits
import TauCeti.CategoryTheory.Subfunctor.Pullback

/-!
# Extending left fibrations along monomorphisms

Let `p : F ⟶ L` be a left fibration, let `K` be a subcomplex of `L`, and let `E` be a subcomplex of
the restriction `D = p⁻¹(K)` of `F` to `K`. Suppose that `E ⟶ K` is a left fibration and that the
inclusion `E ⟶ D` is left anodyne. Then `E` is the restriction to `K` of a left fibration over `L`,
namely of the largest subcomplex of `F` whose intersection with `D` is contained in `E`.

Indeed `E` is a deformation retract of `D` over `K`, relative to `E`, and the deformation extends to
one of `F` over `L`, relative to that largest subcomplex. Its end is a retraction over `L`.

This is the step by which a left fibration over a horn, or over any subcomplex of `L` such that the
restriction functor is an equivalence, is extended to `L`: factor `E ⟶ L` as a left anodyne
extension followed by a left fibration, and correct the restriction to `K`. It is the form taken
for monomorphisms by the extension of equivalences of Kapulkin, Lumsdaine and Voevodsky, and it is
used to construct the quasicategory of spaces.

## Main declarations

* `SSet.Subcomplex.relativeCore D E`: the largest subcomplex whose intersection with `D` is
  contained in `E`.
* `SSet.exists_retraction_relativeCore`: the retraction of `F` onto it, over `L`.
* `SSet.leftFibration_relativeCore`: it is a left fibration over `L`.
* `SSet.leftAnodyneExtensions_homOfLE_relativeCore`: if `E ⟶ F` is left anodyne, then so is the
  inclusion of `E` in the extended left fibration.

## References

* D.-C. Cisinski, *Higher Categories and Homotopical Algebra*, Section 5.2.
* C. Kapulkin and P. LeFanu Lumsdaine, *The simplicial model of univalent foundations (after
  Voevodsky)*, Theorem 3.4.1.
-/

public section

universe u

open CategoryTheory MorphismProperty MonoidalCategory CartesianMonoidalCategory Simplicial
  MonoidalClosed

namespace SSet

namespace Subcomplex

variable {X : SSet.{u}}

/-- The largest subcomplex of `X` whose intersection with `D` is contained in `E`. -/
def relativeCore (D E : X.Subcomplex) : X.Subcomplex where
  obj n := {x | ∀ ⦃m : SimplexCategoryᵒᵖ⦄ (f : n ⟶ m), X.map f x ∈ D.obj m → X.map f x ∈ E.obj m}
  map {n m} f x hx k g hg := by
    have h : X.map g (X.map f x) = X.map (f ≫ g) x := (congr($(X.map_comp f g) x)).symm
    rw [h] at hg ⊢
    exact hx _ hg

lemma mem_relativeCore_iff (D E : X.Subcomplex) {n : SimplexCategoryᵒᵖ} (x : X.obj n) :
    x ∈ (relativeCore D E).obj n ↔
      ∀ ⦃m : SimplexCategoryᵒᵖ⦄ (f : n ⟶ m), X.map f x ∈ D.obj m → X.map f x ∈ E.obj m :=
  Iff.rfl

lemma relativeCore_inf_le (D E : X.Subcomplex) : relativeCore D E ⊓ D ≤ E := by
  rintro n x ⟨hx, hD⟩
  simpa using hx (𝟙 n) (by simpa using hD)

lemma le_relativeCore (D E : X.Subcomplex) : E ≤ relativeCore D E :=
  fun _ _ hx _ f _ ↦ E.map f hx

/-- A subcomplex is contained in `relativeCore D E` when its intersection with `D` is contained in
`E`. -/
lemma le_relativeCore_iff (D E A : X.Subcomplex) : A ≤ relativeCore D E ↔ A ⊓ D ≤ E :=
  ⟨fun h ↦ (inf_le_inf_right D h).trans (relativeCore_inf_le D E),
    fun h _ _ hx _ f hf ↦ h _ ⟨A.map f hx, hf⟩⟩

lemma relativeCore_inf_eq {D E : X.Subcomplex} (h : E ≤ D) : relativeCore D E ⊓ D = E :=
  le_antisymm (relativeCore_inf_le D E) (le_inf (le_relativeCore D E) h)

/-- The restriction of a map to the preimage of a subcomplex is a pullback. -/
lemma isPullback_fromPreimage {Y : SSet.{u}} (K : X.Subcomplex) (p : Y ⟶ X) :
    IsPullback (K.preimage p).ι (K.fromPreimage p) p K.ι :=
  (NatTrans.isPullback_of_preimage_range _ _ _ _ (K.fromPreimage_ι p) (by ext; simp)).flip

end Subcomplex

/-- If the pullback-hom of `i` and `p` is a trivial fibration, two maps which agree on the source of
`i` and over the target of `p` are homotopic, relative to the source of `i` and over the target of
`p`. -/
theorem exists_homotopy_rel_of_rlp_pullbackObjObjπ {A B X Y : SSet.{u}} {i : A ⟶ B} {p : X ⟶ Y}
    (P : internalHom.PullbackObjObj i p) (hP : (monomorphisms SSet.{u}).rlp P.π)
    (f g : B ⟶ X) (hi : i ≫ f = i ≫ g) (hp : f ≫ p = g ≫ p) :
    ∃ H : Homotopy f g, H.h ≫ p = fst B Δ[1] ≫ f ≫ p ∧ i ▷ Δ[1] ≫ H.h = fst A Δ[1] ≫ i ≫ f := by
  let a := curry (fst B Δ[0] ≫ f)
  let b := curry (fst B Δ[0] ≫ g)
  -- Express the comparison in the curried hom so its source matches the codomain of curry.
  let π : (ihom B).obj X ⟶ P.pt := P.π
  let π₁ : P.pt ⟶ (ihom A).obj X := P.fst
  let π₂ : P.pt ⟶ (ihom B).obj Y := P.snd
  have hfst : π ≫ π₁ = (pre i).app X := P.π_fst
  have hsnd : π ≫ π₂ = (ihom B).map p := P.π_snd
  have he : a ≫ π = b ≫ π := by
    refine P.hom_ext ?_ ?_
    · change (a ≫ π) ≫ π₁ = (b ≫ π) ≫ π₁
      simp only [Category.assoc, hfst]
      simp only [a, b, curry_pre_app, whiskerRight_fst_assoc]
      exact congrArg (fun h : A ⟶ X ↦ curry (fst A Δ[0] ≫ h)) hi
    · change (a ≫ π) ≫ π₂ = (b ≫ π) ≫ π₂
      simp only [Category.assoc, hsnd]
      simp only [a, b, ← curry_natural_right, Category.assoc]
      exact congrArg (fun h : B ⟶ Y ↦ curry (fst B Δ[0] ≫ h)) hp
  obtain ⟨H, hH⟩ := exists_homotopy_of_rlp_monomorphisms
    (X := (ihom B).obj X) (p := π) hP a b he
  let K := H.uncurry.precomp (lift (𝟙 B) (stdSimplex.isTerminalObj₀.from B))
  have e₁ : H.h ≫ (pre i).app X = fst _ _ ≫ a ≫ (pre i).app X := by
    simpa only [Category.assoc, hfst] using congr($hH ≫ π₁)
  have e₂ : H.h ≫ (ihom B).map p = fst _ _ ≫ a ≫ (ihom B).map p := by
    simpa only [Category.assoc, hsnd] using congr($hH ≫ π₂)
  have hu₁ : i ▷ _ ≫ uncurry H.h = i ▷ _ ≫ uncurry (fst _ _ ≫ a) := by
    rw [← uncurry_pre_app, e₁, ← Category.assoc, uncurry_pre_app]
  have hu₂ : uncurry H.h ≫ p = uncurry (fst _ _ ≫ a) ≫ p := by
    rw [← uncurry_natural_right, e₂, ← Category.assoc, uncurry_natural_right]
  refine ⟨.mk' K.h ?_ ?_, ?_, ?_⟩
  · simp only [K.h₀, a, uncurry_curry, lift_fst_assoc, Category.id_comp]
  · simp only [K.h₁, b, uncurry_curry, lift_fst_assoc, Category.id_comp]
  · simp only [K, Homotopy.mk'_h, Homotopy.precomp_h, Homotopy.uncurry_h, Category.assoc, hu₂]
    rw [uncurry_natural_left]
    simp [a]
  · have hc : i ≫ lift (𝟙 B) (stdSimplex.isTerminalObj₀.from B) =
        lift (𝟙 A) (stdSimplex.isTerminalObj₀.from A) ≫ i ▷ Δ[0] := by
      ext : 1
      · simp
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    simp only [K, Homotopy.mk'_h, Homotopy.precomp_h, Homotopy.uncurry_h, ← Category.assoc]
    rw [← comp_whiskerRight, hc, comp_whiskerRight]
    simp only [Category.assoc, associator_naturality_left_assoc, hu₁]
    rw [uncurry_natural_left]
    simp [a]

variable {F L : SSet.{u}} (p : F ⟶ L) (K : L.Subcomplex) {E : F.Subcomplex}

/-- Let `E` be a subcomplex of the restriction `D` of a left fibration `F ⟶ L` to a subcomplex `K`
of `L`. If `E ⟶ K` is a left fibration and `E ⟶ D` is left anodyne, then the largest subcomplex of
`F` whose intersection with `D` is contained in `E` is a deformation retract of `F` over `L`. -/
theorem exists_retraction_relativeCore [LeftFibration p] (h : E ≤ K.preimage p)
    [LeftFibration (Subcomplex.homOfLE h ≫ K.fromPreimage p)]
    (he : leftAnodyneExtensions (Subcomplex.homOfLE h)) :
    ∃ (r : F ⟶ Subcomplex.relativeCore (K.preimage p) E)
      (H : Homotopy (𝟙 F) (r ≫ (Subcomplex.relativeCore (K.preimage p) E).ι)),
      (Subcomplex.relativeCore (K.preimage p) E).ι ≫ r = 𝟙 _ ∧ H.h ≫ p = fst _ _ ≫ p ∧
      (Subcomplex.relativeCore (K.preimage p) E).ι ▷ Δ[1] ≫ H.h =
        fst _ _ ≫ (Subcomplex.relativeCore (K.preimage p) E).ι := by
  set D := K.preimage p
  set G := Subcomplex.relativeCore D E
  let j : (E : SSet.{u}) ⟶ D := Subcomplex.homOfLE h
  let q : (D : SSet.{u}) ⟶ K := K.fromPreimage p
  have : LeftFibration q := .of_isPullback (Subcomplex.isPullback_fromPreimage K p)
  have : LeftFibration (j ≫ q) := ‹_›
  -- The deformation of `D` onto `E`.
  have sq : CommSq (𝟙 _) j (j ≫ q) q := ⟨by simp⟩
  have := he.hasLiftingProperty (j ≫ q)
  obtain ⟨H₀, h₀, h₀'⟩ := exists_homotopy_rel_of_rlp_pullbackObjObjπ
    (Functor.PullbackObjObj.ofHasPullback internalHom j q)
    (leftAnodyneExtensions.rlp_monomorphisms_pullbackObjObjπ he _) (𝟙 _) (sq.lift ≫ j)
    (by simp [← Category.assoc, sq.fac_left]) (by simp [sq.fac_right])
  -- Glue it with the constant homotopy of `G`, and extend to `F`.
  have hDG : D ⊓ G = E := by rw [inf_comm]; exact Subcomplex.relativeCore_inf_eq h
  have po₀ := Subcomplex.BicartSq.isPushout (A₁ := D ⊓ G) (A₂ := D) (A₃ := G) (A₄ := D ⊔ G)
    ⟨rfl, rfl⟩
  have po : IsPushout (Subcomplex.homOfLE (inf_le_left : D ⊓ G ≤ D) ▷ Δ[1])
      (Subcomplex.homOfLE (inf_le_right : D ⊓ G ≤ G) ▷ Δ[1])
      (Subcomplex.homOfLE (le_sup_left : D ≤ D ⊔ G) ▷ Δ[1])
      (Subcomplex.homOfLE (le_sup_right : G ≤ D ⊔ G) ▷ Δ[1]) := po₀.map (tensorRight Δ[1])
  let L₀ : ((D ⊔ G : F.Subcomplex) : SSet.{u}) ⊗ Δ[1] ⟶ F :=
    po.desc (H₀.h ≫ D.ι) (fst _ _ ≫ G.ι) (by
      have e : Subcomplex.homOfLE (inf_le_left : D ⊓ G ≤ D) =
        Subcomplex.homOfLE hDG.le ≫ j := rfl
      rw [e, comp_whiskerRight, Category.assoc, reassoc_of% h₀']
      simp [j])
  have hL₁ : Subcomplex.homOfLE le_sup_left ▷ Δ[1] ≫ L₀ = H₀.h ≫ D.ι := po.inl_desc _ _ _
  have hL₂ : Subcomplex.homOfLE le_sup_right ▷ Δ[1] ≫ L₀ = fst _ _ ≫ G.ι := po.inr_desc _ _ _
  have hq : q ≫ K.ι = D.ι ≫ p := K.fromPreimage_ι p
  have hLp : L₀ ≫ p = (D ⊔ G).ι ▷ Δ[1] ≫ fst _ _ ≫ p := by
    refine po.hom_ext ?_ ?_
    · rw [reassoc_of% hL₁, ← hq, reassoc_of% h₀, hq]
      simp
    · rw [reassoc_of% hL₂]
      simp
  have hL₀ : (D ⊔ G).ι ≫ 𝟙 F = ι₀ ≫ L₀ := by
    refine po₀.hom_ext ?_ ?_
    · rw [← ι₀_comp_assoc, hL₁]
      simp
    · rw [← ι₀_comp_assoc, hL₂]
      simp
  obtain ⟨L', h₀L, hL, hLp'⟩ := exists_lift_cylinder_ι₀_of_mono (D ⊔ G).ι p (fst _ _ ≫ p) (𝟙 F) L₀
    (by simp) hLp hL₀
  have hD : D.ι ▷ Δ[1] ≫ L' = H₀.h ≫ D.ι := by
    rw [← hL₁, ← hL, ← comp_whiskerRight_assoc, Subcomplex.homOfLE_ι]
  have hG : G.ι ▷ Δ[1] ≫ L' = fst _ _ ≫ G.ι := by
    rw [← hL₂, ← hL, ← comp_whiskerRight_assoc, Subcomplex.homOfLE_ι]
  -- The end of the deformation takes values in `G`.
  let ρ : F ⟶ F := ι₁ ≫ L'
  have hρp : ρ ≫ p = p := by simp [ρ, hLp']
  have hρD : D.ι ≫ ρ = sq.lift ≫ E.ι := by
    rw [← ι₁_comp_assoc, hD, H₀.h₁_assoc]
    simp [j]
  have hρ : Subcomplex.range ρ ≤ G := by
    rintro n _ ⟨x, rfl⟩ m f hf
    rw [← NatTrans.naturality_apply] at hf ⊢
    have hy : F.map f x ∈ D.obj m := by
      have : p.app m (ρ.app m (F.map f x)) = p.app m (F.map f x) := congr($(hρp).app m _)
      simpa only [D, Subcomplex.preimage_obj, Set.mem_preimage, this] using hf
    have : ρ.app m (F.map f x) = (sq.lift.app m ⟨_, hy⟩).val := congr($(hρD).app m ⟨_, hy⟩)
    rw [this]
    exact (sq.lift.app m ⟨_, hy⟩).property
  refine ⟨Subcomplex.lift ρ hρ, .mk' L' h₀L (by simp [ρ]), ?_, hLp', hG⟩
  rw [← cancel_mono G.ι]
  rw [Category.assoc, Subcomplex.lift_ι, ← ι₁_comp_assoc, hG]
  simp

/-- Under the assumptions of `SSet.exists_retraction_relativeCore`, the largest subcomplex of `F`
whose intersection with the restriction of `F` to `K` is contained in `E` is a left fibration over
`L`. By `SSet.Subcomplex.relativeCore_inf_eq`, its restriction to `K` is `E`. -/
theorem leftFibration_relativeCore [LeftFibration p] (h : E ≤ K.preimage p)
    [LeftFibration (Subcomplex.homOfLE h ≫ K.fromPreimage p)]
    (he : leftAnodyneExtensions (Subcomplex.homOfLE h)) :
    LeftFibration ((Subcomplex.relativeCore (K.preimage p) E).ι ≫ p) := by
  obtain ⟨r, H, hr, hH, -⟩ := exists_retraction_relativeCore p K h he
  have hrp : r ≫ (Subcomplex.relativeCore (K.preimage p) E).ι ≫ p = p := by
    have := congr(ι₁ ≫ $hH)
    simpa using this
  refine ⟨leftFibrations.of_retract (Y := L) (g := p) ?_ (mem_leftFibrations p)⟩
  exact
    { i := Arrow.homMk (Subcomplex.relativeCore (K.preimage p) E).ι (𝟙 L) (by simp)
      r := Arrow.homMk r (𝟙 L) (by simpa using hrp)
      retract := by ext1 <;> simp [hr] }

/-- Under the assumptions of `SSet.exists_retraction_relativeCore`, if the inclusion of `E` in `F`
is left anodyne, then so is its inclusion in the largest subcomplex whose intersection with the
restriction of `F` to `K` is contained in `E`. -/
theorem leftAnodyneExtensions_homOfLE_relativeCore [LeftFibration p] (h : E ≤ K.preimage p)
    [LeftFibration (Subcomplex.homOfLE h ≫ K.fromPreimage p)]
    (he : leftAnodyneExtensions (Subcomplex.homOfLE h)) (hE : leftAnodyneExtensions E.ι) :
    leftAnodyneExtensions
      (Subcomplex.homOfLE (Subcomplex.le_relativeCore (K.preimage p) E)) := by
  obtain ⟨r, -, hr, -, -⟩ := exists_retraction_relativeCore p K h he
  have hEr : E.ι ≫ r = Subcomplex.homOfLE (Subcomplex.le_relativeCore (K.preimage p) E) := by
    rw [← Subcomplex.homOfLE_ι (Subcomplex.le_relativeCore (K.preimage p) E), Category.assoc, hr,
      Category.comp_id]
  refine leftAnodyneExtensions.of_retract (g := E.ι) ?_ hE
  exact
    { i := Arrow.homMk (𝟙 _) (Subcomplex.relativeCore (K.preimage p) E).ι (by simp)
      r := Arrow.homMk (𝟙 _) r (by simpa using hEr.symm)
      retract := by ext1 <;> simp [hr] }

end SSet
