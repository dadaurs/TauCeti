/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.InitialVertex
public import TauCeti.AlgebraicTopology.Quasicategory.SmallSpaces.Total
public import TauCeti.AlgebraicTopology.SimplicialSet.WeaklyContractible
import TauCeti.AlgebraicTopology.Quasicategory.PointwiseEquivalence
import TauCeti.AlgebraicTopology.Quasicategory.SmallSpaces.Equivalence
import TauCeti.AlgebraicTopology.Quasicategory.SmallSpaces.NaturalTransformation
import TauCeti.AlgebraicTopology.Quasicategory.SmallSpaces.Gluing
import TauCeti.AlgebraicTopology.Quasicategory.VertexContraction
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.PushoutProduct
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.Sieve

/-!
# The universal property of representable functors to spaces

Let `X` be a simplicial set and let `φ : X ⟶ smallSpaces` classify a left fibration `R ⟶ X`. Suppose
that `R` has an initial vertex `r`, over the vertex `a` of `X`; then `φ` is said to be corepresented
by `a`. We prove that `(φ, r)` is an initial vertex of the left fibration over `Fun(X, smallSpaces)`
which is classified by evaluation at `a`
(`SSet.smallSpaces.isInitialVertex_of_isInitialVertex`). In other words, maps from `φ` to `F` are
the points of `F a`, which is the Yoneda lemma.

For the proof, let `L` be this left fibration over `Fun(X, smallSpaces)`, and let `E ⟶ X ⊗ L` be the
left fibration classified by the evaluation map. It has a tautological section over `{a} ⊗ L`. Since
the inclusion of `r` in `R` is left anodyne, the section extends to a map `R ⊗ L ⟶ E` over `X ⊗ L`,
which can be chosen to be the identity over `(φ, r)`. Glueing along this map gives a left fibration
over `X ⊗ L ⊗ Δ[1]`, whose classifying map is a contraction of `L` to `(φ, r)`.

## References

* J. Lurie, *Higher Topos Theory*, Lemma 5.1.5.2 and Proposition 5.1.3.1.
* D.-C. Cisinski, *Higher Categories and Homotopical Algebra*, Section 5.8.
-/

public section

universe w u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed

namespace SSet

/-- Let `r` be a vertex of `R` whose inclusion is left anodyne, and let `x` be a vertex of `L`. Then
a lift to a left fibration of a map on `R ⊗ L` can be prescribed on `{r} ⊗ L` and `R ⊗ {x}`. -/
private lemma exists_lift_of_leftAnodyneExtensions_const {R L E B : SSet.{u}} {r : R _⦋0⦌}
    (hr : leftAnodyneExtensions (const r : Δ[0] ⟶ R)) (x : L _⦋0⦌) (p : E ⟶ B) [LeftFibration p]
    (b : R ⊗ L ⟶ B) (s : L ⟶ E) (t : R ⟶ E) (hs : s ≫ p = lift (const r) (𝟙 L) ≫ b)
    (ht : t ≫ p = lift (𝟙 R) (const x) ≫ b) (hst : s.app _ x = t.app _ r) :
    ∃ θ : R ⊗ L ⟶ E, θ ≫ p = b ∧ lift (const r) (𝟙 L) ≫ θ = s ∧ lift (𝟙 R) (const x) ≫ θ = t := by
  let sq := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) (const r : Δ[0] ⟶ R)
    (const x : Δ[0] ⟶ L)
  have : Mono (const x : Δ[0] ⟶ L) := stdSimplex.isTerminalObj₀.mono_from _
  have := (leftAnodyneExtensions_pushoutObjObjι' sq hr).hasLiftingProperty p
  let f : sq.pt ⟶ E := sq.isPushout.desc (fst _ _ ≫ t) (snd _ _ ≫ s) (by
    change const r ▷ Δ[0] ≫ fst _ _ ≫ t = Δ[0] ◁ const x ≫ snd _ _ ≫ s
    rw [whiskerRight_fst_assoc, whiskerLeft_snd_assoc, const_comp, const_comp, hst]
    simp only [comp_const])
  have hf₁ : sq.inl ≫ f = fst R Δ[0] ≫ t := sq.isPushout.inl_desc _ _ _
  have hf₂ : sq.inr ≫ f = snd Δ[0] L ≫ s := sq.isPushout.inr_desc _ _ _
  have h₁ : ((curriedTensor SSet).obj R).map (const x : Δ[0] ⟶ L) =
      fst R Δ[0] ≫ lift (𝟙 R) (const x) := by
    change R ◁ (const x : Δ[0] ⟶ L) = _
    ext1 <;> simp [comp_const]
  have h₂ : ((curriedTensor SSet).map (const r : Δ[0] ⟶ R)).app L =
      snd Δ[0] L ≫ lift (const r) (𝟙 L) := by
    change (const r : Δ[0] ⟶ R) ▷ L = _
    ext1 <;> simp [comp_const]
  have w : CommSq f sq.ι p b := ⟨sq.hom_ext
    (by rw [reassoc_of% hf₁, sq.inl_ι_assoc, h₁, Category.assoc, ht])
    (by rw [reassoc_of% hf₂, sq.inr_ι_assoc, h₂, Category.assoc, hs])⟩
  have e₁ := sq.inl ≫= w.fac_left
  have e₂ := sq.inr ≫= w.fac_left
  rw [sq.inl_ι_assoc, h₁, hf₁] at e₁
  rw [sq.inr_ι_assoc, h₂, hf₂] at e₂
  refine ⟨w.lift, w.fac_right, ?_, ?_⟩
  · simpa only [Category.assoc, lift_snd_assoc, Category.id_comp] using
      lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 L) ≫= e₂
  · simpa only [Category.assoc, lift_fst_assoc, Category.id_comp] using
      lift (𝟙 R) (const (stdSimplex.obj₀Equiv.symm 0)) ≫= e₁

namespace smallSpaces

variable {X : SSet.{w + 1}}

/-- Evaluation at `a` of a map to the simplicial set of maps `X ⟶ smallSpaces`. -/
private lemma lift_const_id_uncurry {Y : SSet.{w + 1}} (a : X _⦋0⦌)
    (g : Y ⟶ (ihom X).obj smallSpaces.{w}) :
    lift (const a) (𝟙 Y) ≫ uncurry g = g ≫ evalAt a _ := by
  rw [uncurry_eq, evalAt_eq, lift_whiskerLeft_assoc, comp_lift_assoc, comp_const,
    Category.id_comp, Category.comp_id]

/-- **The Yoneda lemma for functors to spaces.** Let `φ : X ⟶ smallSpaces` classify a left fibration
which has an initial vertex `r` over `a`. Then the pair of `φ` and `r` is an initial vertex of the
left fibration over `Fun(X, smallSpaces)` classified by evaluation at `a`. -/
theorem isInitialVertex_of_isInitialVertex (φ : X ⟶ smallSpaces.{w}) (a : X _⦋0⦌)
    {r : ((fibration φ).total : SSet) _⦋0⦌} (hr : IsInitialVertex r)
    (hra : (fibration φ).proj.app _ r = a)
    {x : ((fibration (evalAt a smallSpaces.{w})).total : SSet) _⦋0⦌}
    (hx : (fibration (evalAt a smallSpaces.{w})).proj.app _ x = (ihomObj₀Equiv _ _).symm φ)
    (hxr : (name _).app _ x = (name φ).app _ r) : IsInitialVertex x := by
  let S := smallSpaces.{w}
  let R : SSet := (fibration φ).total
  let L : SSet := (fibration (evalAt a S)).total
  let pL : L ⟶ (ihom X).obj S := (fibration (evalAt a S)).proj
  have sq := isPullback_totalMap (evalAt a S) (𝟙 S) (Category.comp_id _)
  let s : L ⟶ universalTotal := totalMap (evalAt a S) (𝟙 S) (Category.comp_id _)
  let t : R ⟶ universalTotal := totalMap φ (𝟙 S) (Category.comp_id _)
  -- A map over `X`, from `R` to the left fibration classified by the universal functor over `L`.
  obtain ⟨θ, hθ, hsθ, htθ⟩ := exists_lift_of_leftAnodyneExtensions_const
    hr.leftAnodyneExtensions_const x universalProj ((fibration φ).proj ▷ L ≫ uncurry pL) s t
    (by
      rw [lift_whiskerRight_assoc, const_comp, hra, lift_const_id_uncurry]
      exact sq.w)
    (by
      have h : lift (fibration φ).proj (const x) =
          (fibration φ).proj ≫ lift (𝟙 X) (const x : X ⟶ L) := by
        rw [comp_lift, comp_const, Category.comp_id]
      rw [lift_whiskerRight_assoc, Category.id_comp, h, Category.assoc, uncurry_eq,
        lift_whiskerLeft_assoc, const_comp, hx, lift_const_ihomObj₀Equiv_symm_ev]
      exact totalMap_proj φ (𝟙 S) _)
    (Subtype.ext (Prod.ext
      ((congrArg ((evalAt a S).app _) hx).trans ((evalAt_app_ihomObj₀Equiv_symm a φ).trans
        (congrArg (φ.app _) hra).symm)) hxr))
  -- It exhibits `L` as a retract of `homTotal φ`.
  let f : L ⟶ homTotal φ := homTotal.lift pL θ hθ
  let c : homTotal φ ⟶ L := sq.lift (lift (const r) (𝟙 _) ≫ homTotal.ev φ) (homTotal.proj φ) (by
    rw [Category.assoc, homTotal.ev_universalProj, lift_whiskerRight_assoc, const_comp, hra,
      lift_const_id_uncurry])
  refine .of_retract f c (sq.hom_ext ?_ ?_) (isInitialVertex_homTotal φ ?_ ?_)
  · rw [Category.assoc, sq.lift_fst, Category.id_comp, comp_lift_assoc, comp_const,
      Category.comp_id]
    refine Eq.trans ?_ hsθ
    rw [← homTotal.whiskerLeft_lift_ev pL θ hθ, lift_whiskerLeft_assoc, Category.id_comp]
  · rw [Category.assoc, sq.lift_snd, Category.id_comp]
    exact homTotal.lift_proj _ _ _
  · exact congr($(homTotal.lift_proj pL θ hθ).app _ x).trans hx
  · refine Eq.trans ?_ htθ
    rw [← homTotal.whiskerLeft_lift_ev pL θ hθ, lift_whiskerLeft_assoc, const_comp]

end smallSpaces

end SSet
