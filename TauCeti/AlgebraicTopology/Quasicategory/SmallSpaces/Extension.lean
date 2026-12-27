/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.SmallSpaces.Basic
public import TauCeti.AlgebraicTopology.Quasicategory.LeftFibration.Extension

import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.SetTheory.Cardinal.Order
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.DeformationRetract
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.HornLastVertex
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.Sieve
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.SmallFactorization

/-!
# Spaces form a quasicategory

Every small left fibration over `L` is isomorphic to one classified by a map `L ⟶ smallSpaces`, and
the classifying map can be chosen to extend a given one over a subobject
(`SSet.smallSpaces.exists_classify_extension`). Combined with the extension theorem for left
fibrations this gives a criterion for the extension of maps to `smallSpaces`
(`SSet.smallSpaces.exists_extension`), from which it follows that `smallSpaces` is a quasicategory.

## References

* D.-C. Cisinski, *Higher Categories and Homotopical Algebra*, Theorem 5.2.10.
-/

public section

universe w

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory Limits

namespace SSet.smallSpaces

variable {K L : SSet.{w + 1}}

private lemma nonempty_embedding_ordinal (X : Type (w + 1)) [Small.{w} X] :
    Nonempty (X ↪ Ordinal.{w}) :=
  ⟨(equivShrink.{w} X).toEmbedding.trans
    (embeddingToCardinal.trans ⟨Cardinal.ord, Cardinal.ord_injective⟩)⟩

/-- **Classifying maps extend along monomorphisms.** Let `p : F ⟶ L` be a left fibration with small
fibres, and let `φ` classify its restriction along a monomorphism `i : K ⟶ L`. Then `φ` extends to a
map `ψ` which classifies `p`, compatibly with the given identification over `K`. -/
theorem exists_classify_extension (i : K ⟶ L) [Mono i] (φ : K ⟶ smallSpaces.{w}) {F : SSet.{w + 1}}
    (p : F ⟶ L) [LeftFibration p] [HasSmallFibers.{w} p] (g : ((fibration φ).total : SSet) ⟶ F)
    (h : IsPullback g (fibration φ).proj p i) :
    ∃ (ψ : L ⟶ smallSpaces.{w}) (e : F ≅ (fibration ψ).total), i ≫ ψ = φ ∧
      e.hom ≫ (fibration ψ).proj = p ∧
      g ≫ e.hom ≫ (fibration ψ).total.ι ≫ snd _ _ = (fibration φ).total.ι ≫ snd _ _ := by
  classical
  have : Mono g := h.mono_fst_of_mono
  have hg (n : SimplexCategoryᵒᵖ) := (Limits.Types.isPullback_iff _ _ _ _).1
    (h.map ((CategoryTheory.evaluation _ _).obj n))
  -- Name the simplices of `F` over `K` as prescribed, and the others by injections of the fibres.
  let ν (n : ℕ) (l : L _⦋n⦌) : {x // p.app (op ⦋n⦌) x = l} ↪ Ordinal.{w} :=
    have := HasSmallFibers.small.{w} p (op ⦋n⦌) l
    (nonempty_embedding_ordinal.{w} _).some
  let ν' := cofree.homEquiv ((fibration φ).total.ι ≫ snd K spaceNames.{w})
  let α (n : ℕ) (x : F _⦋n⦌) : Ordinal.{w} :=
    if hx : ∃ y, g.app _ y = x then ν' n hx.choose else ν n (p.app _ x) ⟨x, rfl⟩
  have hα (n : ℕ) (y) : α n (g.app _ y) = ν' n y := by
    have hx : ∃ y', g.app _ y' = g.app _ y := ⟨y, rfl⟩
    simp only [α, dite_eq_left hx]
    congr 1
    exact (mono_iff_injective (g.app _)).1 inferInstance hx.choose_spec
  have hgα : g ≫ cofree.lift α = (fibration φ).total.ι ≫ snd K spaceNames.{w} := by
    apply cofree.homEquiv.injective
    funext n y
    rw [cofree.homEquiv_comp, cofree.homEquiv_lift, hα]
  let m : F ⟶ L ⊗ spaceNames.{w} := lift p (cofree.lift α)
  have : Mono m := by
    refine (NatTrans.mono_iff_mono_app _).2 fun ⟨⟨n⟩⟩ ↦ (mono_iff_injective _).2 fun x y hxy ↦ ?_
    have h₁ : p.app _ x = p.app _ y := congrArg Prod.fst hxy
    have h₂ : (cofree.lift α).app _ x = (cofree.lift α).app _ y := congrArg Prod.snd hxy
    have h₃ : α n x = α n y := by
      have := congrFun h₂ ⟨n, 𝟙 _⟩
      simpa [cofree.lift_app_apply] using this
    by_cases hk : ∃ k, i.app _ k = p.app _ x
    · obtain ⟨k, hk⟩ := hk
      obtain ⟨x', rfl, hx'⟩ := (hg (op ⦋n⦌)).2.2 x k hk.symm
      obtain ⟨y', rfl, hy'⟩ := (hg (op ⦋n⦌)).2.2 y k (h₁.symm.trans hk.symm)
      refine congrArg (g.app _) (Subtype.ext (Prod.ext ?_ ?_))
      · exact hx'.trans hy'.symm
      · have (z : ((fibration φ).total : SSet) _⦋n⦌) :
            (cofree.lift α).app _ (g.app _ z) = z.val.2 :=
          congr($(hgα).app _ z)
        exact (this x').symm.trans (h₂.trans (this y'))
    · have hx : ¬ ∃ z, g.app _ z = x := by
        rintro ⟨z, rfl⟩
        exact hk ⟨_, (congr($(h.w).app _ z)).symm⟩
      have hy : ¬ ∃ z, g.app _ z = y := by
        rintro ⟨z, rfl⟩
        exact hk ⟨_, ((congr($(h.w).app _ z)).symm.trans h₁.symm)⟩
      simp only [α, dite_eq_right hx, dite_eq_right hy] at h₃
      have key : ∀ (l l') (_ : l = l') (hl : p.app _ x = l) (hl' : p.app _ y = l'),
          ν n l ⟨x, hl⟩ = ν n l' ⟨y, hl'⟩ → x = y := by
        rintro l _ rfl hl hl' e
        exact congrArg Subtype.val ((ν n l).injective e)
      exact key _ _ h₁ rfl rfl h₃
  -- The range of `m` is the required left fibration.
  let e : F ≅ (Subcomplex.range m : SSet) := asIso (Subcomplex.toRange m)
  have he : e.inv ≫ p = (Subcomplex.range m).ι ≫ fst _ _ := by
    rw [Iso.inv_comp_eq]
    simp [e, m]
  let E : SmallLeftFibration.{w} L :=
    { total := Subcomplex.range m
      leftFibration := by
        rw [← he]
        exact ⟨(leftFibrations.cancel_left_of_respectsIso _ _).2 (mem_leftFibrations p)⟩
      hasSmallFibers := by
        rw [← he]
        exact .comp_of_mono _ _ }
  have hE : E.pullback i = fibration φ := by
    ext n ⟨k, x⟩
    constructor
    · rintro ⟨z, hz⟩
      obtain ⟨z', rfl, hz'⟩ := (hg n).2.2 z k (congrArg Prod.fst hz)
      have h₁ : z'.val.1 = k := hz'
      have h₂ : z'.val.2 = x := congr($(hgα).app _ z').symm.trans (congrArg Prod.snd hz)
      have : z'.val = ⟨k, x⟩ := Prod.ext h₁ h₂
      rw [← this]
      exact z'.property
    · intro hk
      refine ⟨g.app n ⟨_, hk⟩, Prod.ext ?_ ?_⟩
      · exact congr($(h.w).app _ ⟨_, hk⟩)
      · exact congr($(hgα).app _ ⟨_, hk⟩)
  have hψ : (fibration (classify E)).total = Subcomplex.range m :=
    congrArg SmallLeftFibration.total (fibration_classify E)
  refine ⟨classify E, e ≪≫ Subcomplex.eqToIso hψ.symm, ?_, ?_, ?_⟩
  · rw [← classify_pullback, hE, classify_fibration]
  · simp [e, m]
  · simpa [e, m] using hgα

/-- Every left fibration with small fibres is classified by a map to `smallSpaces`. -/
theorem exists_classify {F : SSet.{w + 1}} (p : F ⟶ L) [LeftFibration p] [HasSmallFibers.{w} p] :
    ∃ (ψ : L ⟶ smallSpaces.{w}) (e : F ≅ (fibration ψ).total),
      e.hom ≫ (fibration ψ).proj = p := by
  -- Extend the unique map on the empty subcomplex.
  let B : L.Subcomplex := ⊥
  have hB {Z Y : SSet.{w + 1}} (a : Z ⟶ B) (f g : Z ⟶ Y) : f = g := by
    ext n z
    exact (a.app n z).property.elim
  let φ : (B : SSet) ⟶ smallSpaces.{w} := Subcomplex.isInitialBot.to _
  let g : ((fibration φ).total : SSet) ⟶ F := (fibration φ).proj ≫ Subcomplex.isInitialBot.to _
  have h : IsPullback g (fibration φ).proj p B.ι :=
    ⟨⟨hB (fibration φ).proj _ _⟩, ⟨PullbackCone.IsLimit.mk _
      (fun s ↦ s.snd ≫ Subcomplex.isInitialBot.to _) (fun s ↦ hB s.snd _ _) (fun s ↦ hB s.snd _ _)
      fun s _ _ _ ↦ hB s.snd _ _⟩⟩
  obtain ⟨ψ, e, -, he, -⟩ := exists_classify_extension B.ι φ p g h
  exact ⟨ψ, e, he⟩

/-- **The extension criterion.** Let `K` be a subcomplex of a simplicial set `L` with a small set of
simplices, and let `φ : K ⟶ smallSpaces` classify the left fibration `E ⟶ K`. Suppose that every
left anodyne extension from `E` to a left fibration over `L` is a weak homotopy equivalence on the
fibres over the vertices of `K`. Then `φ` extends to `ψ : L ⟶ smallSpaces`, and the inclusion of `E`
in the left fibration classified by `ψ` can be taken to be left anodyne. -/
theorem exists_extension [Small.{w} (Σ n : ℕ, L _⦋n⦌)] {K : L.Subcomplex}
    (φ : (K : SSet.{w + 1}) ⟶ smallSpaces.{w})
    (hφ : ∀ ⦃F : SSet.{w + 1}⦄ (i : ((fibration φ).total : SSet) ⟶ F) (p : F ⟶ L)
      (hip : i ≫ p = (fibration φ).proj ≫ K.ι), leftAnodyneExtensions i → LeftFibration p →
      ∀ s ∈ K.obj (op ⦋0⦌), IsWeakHomotopyEquivalence (fiber.map i hip s)) :
    ∃ ψ : L ⟶ smallSpaces.{w}, K.ι ≫ ψ = φ ∧
      leftAnodyneExtensions ((fibration ψ).pullbackMap K.ι) := by
  have := small_sigma_subcomplex.{w} K
  have := small_sigma_of_hasSmallFibers.{w} (fibration φ).proj
  obtain ⟨F, i, p, _, hi, hp, hip⟩ :=
    exists_small_leftAnodyne_leftFibration_factorization.{w, w + 1} ((fibration φ).proj ≫ K.ι)
  obtain ⟨G, e, hG, -, he, hsq⟩ :=
    LeftFibration.exists_extension (fibration φ).proj hi p hip (hφ i p hip hi hp)
  have := small_sigma_subcomplex.{w} G
  have := HasSmallFibers.of_small.{w} (G.ι ≫ p)
  obtain ⟨ψ, e', hψ, h₁, h₂⟩ := exists_classify_extension K.ι φ (G.ι ≫ p) e hsq
  refine ⟨ψ, hψ, ?_⟩
  have ht : (fibration φ).total = ((fibration ψ).pullback K.ι).total := by
    rw [← fibration_comp, hψ]
  have h : (Subcomplex.eqToIso ht).hom ≫ (fibration ψ).pullbackMap K.ι = e ≫ e'.hom := by
    rw [← cancel_mono (fibration ψ).total.ι]
    ext1
    · simp only [Category.assoc, h₁, hsq.w]
      rfl
    · simp only [Category.assoc, h₂]
      rfl
  rw [← leftAnodyneExtensions.cancel_left_of_respectsIso (Subcomplex.eqToIso ht).hom, h]
  exact (leftAnodyneExtensions.cancel_right_of_respectsIso _ _).2 he

/-- The simplicial set `smallSpaces` is a quasicategory. -/
instance quasicategory : smallSpaces.{w}.Quasicategory := by
  refine ⟨fun {n k} φ h₀ hn ↦ ?_⟩
  have := small_sigma_stdSimplex.{w, w + 1} (n + 2)
  suffices h : _ by
    obtain ⟨ψ, hψ, -⟩ := exists_extension φ h
    exact ⟨ψ, hψ.symm⟩
  intro F i p hip hi hp s hs
  obtain ⟨s, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective s
  obtain rfl | hs' := eq_or_ne s (Fin.last _)
  · -- The last vertex is right anodyne in the horn and in the simplex.
    have := LeftFibration.isWeakHomotopyEquivalence_toPullback_of_subcomplex (fibration φ).proj
      (𝟙 Δ[n + 2]) ⟨_, hs⟩ (rightAnodyneExtensions_const_horn_last k h₀ hn _ rfl)
    exact LeftFibration.isWeakHomotopyEquivalence_fiber_map hi hip (𝟙 Δ[n + 2]) _
      (rightAnodyneExtensions_const_last _)
  · -- The face on the vertices up to `s` is a sieve contained in the horn.
    refine LeftFibration.isWeakHomotopyEquivalence_fiber_map_of_sieve (fibration φ).proj hi p hip
      (stdSimplex.initialFace s) ?_ _ ?_
    · rintro ⟨⟨d⟩⟩ x hx
      rw [stdSimplex.mem_initialFace_iff] at hx
      rw [mem_horn_iff_notMem_range]
      refine ⟨Fin.last _, hn.ne', ?_⟩
      rintro ⟨j, hj⟩
      exact hs' (le_antisymm (Fin.le_last s)
        (hj ▸ (stdSimplex.monotone_apply x (Fin.le_last j)).trans hx))
    · rw [stdSimplex.mem_initialFace_iff]
      exact le_rfl

end SSet.smallSpaces
