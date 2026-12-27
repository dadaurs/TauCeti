/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.SmallSpaces.Coproduct
public import TauCeti.AlgebraicTopology.SimplicialSet.Gluing

/-!
# Classifying maps of glued left fibrations

Let `K` be a sieve in `B` and let `z : B ⟶ Z`. Given maps `φ₀ : K ⟶ smallSpaces` and
`φ₁ : Z ⟶ smallSpaces` and a map `θ` over `Z` between the left fibrations which they classify, there
is a map `B ⟶ smallSpaces` which restricts to `φ₀` on `K` and to `z ≫ φ₁` on a subobject disjoint
from `K` (`SSet.smallSpaces.exists_classify_gluing`). For `B = Z ⊗ Δ[1]` this turns a map of left
fibrations over `Z` into a natural transformation of maps `Z ⟶ smallSpaces`.
-/

public section

universe u w

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory

namespace SSet

/-- The left fibration `gluing` has small fibres if the given ones have. -/
lemma gluing.hasSmallFibers_π {B Z E U : SSet.{u}} (z : B ⟶ Z) (p : E ⟶ Z) {K : B.Subcomplex}
    (q : U ⟶ K) (θ : U ⟶ E) [HasSmallFibers.{w} p] [HasSmallFibers.{w} q] :
    HasSmallFibers.{w} (π z p q θ) := ⟨by
  rintro ⟨⟨n⟩⟩ b
  have h₁ := HasSmallFibers.small.{w} p (op ⦋n⦌) (z.app _ b)
  let I := {i : Σ k : ℕ, (⦋k⦌ ⟶ ⦋n⦌) // B.map i.2.op b ∈ K.obj (op ⦋i.1⦌)}
  have h₂ (i : I) := HasSmallFibers.small.{w} q (op ⦋i.val.1⦌) ⟨_, i.property⟩
  have hb (x : {x : (gluing z p q θ : SSet.{u}) _⦋n⦌ // (π z p q θ).app _ x = b}) {k : ℕ}
      (f : ⦋k⦌ ⟶ ⦋n⦌) :
      (π z p q θ).app _ ((gluing z p q θ : SSet.{u}).map f.op x.val) = B.map f.op b :=
    (NatTrans.naturality_apply _ _ _).trans (congrArg _ x.property)
  have h (i : I) (x : {x : (gluing z p q θ : SSet.{u}) _⦋n⦌ // (π z p q θ).app _ x = b}) :
      (gluing z p q θ : SSet.{u}).map i.val.2.op x.val ∈ (K.preimage (π z p q θ)).obj _ := by
    change (π z p q θ).app _ _ ∈ K.obj _
    rw [hb]
    exact i.property
  refine small_of_injective
    (β := {e // p.app (op ⦋n⦌) e = z.app _ b} ×
      ∀ i : I, {u // q.app (op ⦋i.val.1⦌) u = ⟨B.map i.val.2.op b, i.property⟩})
    (f := fun x ↦ ⟨⟨(toRight z p q θ).app _ x.val, ?_⟩,
      fun i ↦ ⟨(toLeft z p q θ).app _ ⟨_, h i x⟩, ?_⟩⟩) fun x y hxy ↦ ?_
  · exact congr($(toRight_comp z p q θ).app _ x.val).trans (congrArg _ x.property)
  · refine (congr($(toLeft_comp z p q θ).app _ ⟨_, h i x⟩)).trans (Subtype.ext ?_)
    exact hb x i.val.2
  · refine Subtype.ext (ext_simplex z p q θ (x.property.trans y.property.symm)
      (congrArg (fun a ↦ a.1.val) hxy) fun k f hx _ ↦ ?_)
    have hf : B.map f.op b ∈ K.obj (op ⦋k⦌) := by
      have hx' : (π z p q θ).app _ ((gluing z p q θ : SSet.{u}).map f.op x.val) ∈ K.obj _ := hx
      rwa [hb] at hx'
    exact congrArg (fun a ↦ (a.2 ⟨⟨k, f⟩, hf⟩).val) hxy⟩

namespace smallSpaces

/-- **Classifying glued left fibrations.** Let `K` be a sieve in `B`, let `w : W ⟶ B` be a
monomorphism disjoint from `K`, and let `z : B ⟶ Z`. A map `θ` over `Z` from the left fibration
classified by `φ₀ : K ⟶ smallSpaces` to the one classified by `φ₁ : Z ⟶ smallSpaces` gives a map
`B ⟶ smallSpaces` which classifies the glued left fibration, and restricts to `φ₀` on `K` and to
`φ₁` on `W`. The last two statements say that the identification of its left fibration with the
glued one is the given one over `K` and `W`. -/
theorem exists_classify_gluing {B Z W : SSet.{w + 1}} (z : B ⟶ Z) (K : B.Subcomplex)
    [RightFibration K.ι] (w : W ⟶ B) [Mono w] (hw : K.preimage w = ⊥)
    (φ₀ : (K : SSet) ⟶ smallSpaces.{w}) (φ₁ : Z ⟶ smallSpaces.{w})
    (θ : ((fibration φ₀).total : SSet) ⟶ (fibration φ₁).total)
    (hθ : θ ≫ (fibration φ₁).proj = (fibration φ₀).proj ≫ K.ι ≫ z) :
    ∃ (ψ : B ⟶ smallSpaces.{w})
      (e : (gluing z (fibration φ₁).proj (fibration φ₀).proj θ : SSet) ≅ (fibration ψ).total),
      K.ι ≫ ψ = φ₀ ∧ w ≫ ψ = w ≫ z ≫ φ₁ ∧ e.hom ≫ (fibration ψ).proj = gluing.π _ _ _ θ ∧
      (∀ (n : ℕ) (x : (gluing z (fibration φ₁).proj (fibration φ₀).proj θ : SSet) _⦋n⦌) (hx),
        (e.hom.app _ x).val.2 = ((gluing.toLeft _ _ _ θ).app (op ⦋n⦌) ⟨x, hx⟩).val.2) ∧
      ∀ (n : ℕ) (x : (gluing z (fibration φ₁).proj (fibration φ₀).proj θ : SSet) _⦋n⦌)
        (y : W _⦋n⦌), (gluing.π _ _ _ θ).app _ x = w.app _ y →
          (e.hom.app _ x).val.2 = ((gluing.toRight _ _ _ θ).app _ x).val.2 := by
  have := gluing.leftFibration_π z (fibration φ₁).proj (fibration φ₀).proj θ hθ
  have := gluing.hasSmallFibers_π.{w + 1, w} z (fibration φ₁).proj (fibration φ₀).proj θ
  obtain ⟨g₀, _, h₀, hg₀'⟩ :=
    gluing.isPullback_left z (fibration φ₁).proj (fibration φ₀).proj θ hθ
  obtain ⟨g₁, hg₁, h₁⟩ := gluing.isPullback_right z (fibration φ₁).proj (fibration φ₀).proj θ w hw
    ((fibration φ₁).isPullback_pullbackMap (w ≫ z))
  have key (E : SmallLeftFibration.{w} W) (hE : fibration ((w ≫ z) ≫ φ₁) = E)
      (g₁ : (E.total : SSet) ⟶ gluing z (fibration φ₁).proj (fibration φ₀).proj θ)
      (h₁ : IsPullback g₁ E.proj (gluing.π _ _ _ θ) w) : ∃ (ψ : B ⟶ smallSpaces.{w})
      (e : (gluing z (fibration φ₁).proj (fibration φ₀).proj θ : SSet) ≅ (fibration ψ).total),
      K.ι ≫ ψ = φ₀ ∧ w ≫ ψ = (w ≫ z) ≫ φ₁ ∧ e.hom ≫ (fibration ψ).proj = gluing.π _ _ _ θ ∧
      g₀ ≫ e.hom ≫ (fibration ψ).total.ι ≫ snd _ _ = (fibration φ₀).total.ι ≫ snd _ _ ∧
      g₁ ≫ e.hom ≫ (fibration ψ).total.ι ≫ snd _ _ =
        E.total.ι ≫ snd _ _ := by
    subst hE
    refine exists_classify_coprod K.ι w (fun n k y h ↦ ?_) φ₀ _ (gluing.π _ _ _ θ) h₀ h₁
    have : y ∈ (K.preimage w).obj n := by
      change w.app n y ∈ K.obj n
      rw [← h]
      exact k.property
    rw [hw] at this
    exact this
  obtain ⟨ψ, e, hψ₀, hψ₁, he, h₃, h₄⟩ := key _ (fibration_comp (w ≫ z) φ₁) g₁ h₁
  refine ⟨ψ, e, hψ₀, by rw [hψ₁, Category.assoc], he, fun n x hx ↦ ?_, fun n x y hy ↦ ?_⟩
  · obtain ⟨u, rfl, -⟩ := ((Limits.Types.isPullback_iff _ _ _ _).1
      (h₀.map ((CategoryTheory.evaluation _ _).obj (op ⦋n⦌)))).2.2 x ⟨_, hx⟩ rfl
    exact congr($(h₃).app _ u).trans (congrArg (fun u ↦ u.val.2) (hg₀' n u hx)).symm
  · obtain ⟨u, rfl, -⟩ := ((Limits.Types.isPullback_iff _ _ _ _).1
      (h₁.map ((CategoryTheory.evaluation _ _).obj (op ⦋n⦌)))).2.2 x y hy
    refine (congr($(h₄).app _ u)).trans ?_
    exact congr(($(hg₁).app _ u).val.2).symm

end smallSpaces

end SSet
