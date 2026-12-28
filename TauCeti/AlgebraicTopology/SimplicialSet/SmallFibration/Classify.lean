/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.SmallFibration.Basic

import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.SetTheory.Cardinal.Order

/-!
# Extension of classifying maps

Let `P` be a class of maps of simplicial sets which is stable under base change and local on
simplices. Every map `p : F ⟶ L` in `P` with small fibres is isomorphic to one classified by a map
`L ⟶ smallFibrations P` (`SSet.smallFibrations.exists_classify`), and the classifying map can be
chosen to extend a given one over a subobject (`SSet.smallFibrations.exists_classify_extension`).

## References

* D.-C. Cisinski, *Higher Categories and Homotopical Algebra*, Section 5.2.
* C. Kapulkin and P. LeFanu Lumsdaine, *The simplicial model of univalent foundations (after
  Voevodsky)*, Section 2.
-/

public section

universe w

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory Limits

namespace SSet.smallFibrations

variable {P : MorphismProperty SSet.{w + 1}} [P.IsStableUnderBaseChange] [IsLocalOnSimplices P]
  {K L : SSet.{w + 1}}

private lemma nonempty_embedding_ordinal (X : Type (w + 1)) [Small.{w} X] :
    Nonempty (X ↪ Ordinal.{w}) :=
  ⟨(equivShrink.{w} X).toEmbedding.trans
    (embeddingToCardinal.trans ⟨Cardinal.ord, Cardinal.ord_injective⟩)⟩

/-- **Classifying maps extend along monomorphisms.** Let `p : F ⟶ L` be a map in `P` with small
fibres, and let `φ` classify its restriction along a monomorphism `i : K ⟶ L`. Then `φ` extends to a
map `ψ` which classifies `p`, compatibly with the given identification over `K`. -/
theorem exists_classify_extension (i : K ⟶ L) [Mono i] (φ : K ⟶ smallFibrations.{w} P)
    {F : SSet.{w + 1}} (p : F ⟶ L) (hp : P p) [HasSmallFibers.{w} p]
    (g : ((fibration φ).total : SSet) ⟶ F)
    (h : IsPullback g (fibration φ).proj p i) :
    ∃ (ψ : L ⟶ smallFibrations.{w} P) (e : F ≅ (fibration ψ).total), i ≫ ψ = φ ∧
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
  let ν' := cofree.homEquiv ((fibration φ).total.ι ≫ snd K simplexNames.{w})
  let α (n : ℕ) (x : F _⦋n⦌) : Ordinal.{w} :=
    if hx : ∃ y, g.app _ y = x then ν' n hx.choose else ν n (p.app _ x) ⟨x, rfl⟩
  have hα (n : ℕ) (y) : α n (g.app _ y) = ν' n y := by
    have hx : ∃ y', g.app _ y' = g.app _ y := ⟨y, rfl⟩
    simp only [α, dite_eq_left hx]
    congr 1
    exact (mono_iff_injective (g.app _)).1 inferInstance hx.choose_spec
  have hgα : g ≫ cofree.lift α = (fibration φ).total.ι ≫ snd K simplexNames.{w} := by
    apply cofree.homEquiv.injective
    funext n y
    rw [cofree.homEquiv_comp, cofree.homEquiv_lift, hα]
  let m : F ⟶ L ⊗ simplexNames.{w} := lift p (cofree.lift α)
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
  -- The range of `m` is the required fibration.
  let e : F ≅ (Subcomplex.range m : SSet) := asIso (Subcomplex.toRange m)
  have he : e.inv ≫ p = (Subcomplex.range m).ι ≫ fst _ _ := by
    rw [Iso.inv_comp_eq]
    simp [e, m]
  let E : SmallFibration.{w} P L :=
    { total := Subcomplex.range m
      mem := by
        rw [← he]
        exact (P.cancel_left_of_respectsIso _ _).2 hp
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
    congrArg SmallFibration.total (fibration_classify E)
  refine ⟨classify E, e ≪≫ Subcomplex.eqToIso hψ.symm, ?_, ?_, ?_⟩
  · rw [← classify_pullback, hE, classify_fibration]
  · simp [e, m]
  · simpa [e, m] using hgα

/-- Every map in `P` with small fibres is classified by a map to `smallFibrations`. -/
theorem exists_classify {F : SSet.{w + 1}} (p : F ⟶ L) (hp : P p) [HasSmallFibers.{w} p] :
    ∃ (ψ : L ⟶ smallFibrations.{w} P) (e : F ≅ (fibration ψ).total),
      e.hom ≫ (fibration ψ).proj = p := by
  -- Extend the unique map on the empty subcomplex.
  let B : L.Subcomplex := ⊥
  have hB {Z Y : SSet.{w + 1}} (a : Z ⟶ B) (f g : Z ⟶ Y) : f = g := by
    ext n z
    exact (a.app n z).property.elim
  let φ : (B : SSet) ⟶ smallFibrations.{w} P := Subcomplex.isInitialBot.to _
  let g : ((fibration φ).total : SSet) ⟶ F := (fibration φ).proj ≫ Subcomplex.isInitialBot.to _
  have h : IsPullback g (fibration φ).proj p B.ι :=
    ⟨⟨hB (fibration φ).proj _ _⟩, ⟨PullbackCone.IsLimit.mk _
      (fun s ↦ s.snd ≫ Subcomplex.isInitialBot.to _) (fun s ↦ hB s.snd _ _) (fun s ↦ hB s.snd _ _)
      fun s _ _ _ ↦ hB s.snd _ _⟩⟩
  obtain ⟨ψ, e, -, he, -⟩ := exists_classify_extension B.ι φ p hp g h
  exact ⟨ψ, e, he⟩

end SSet.smallFibrations
