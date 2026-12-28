/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.SmallSpaces.Yoneda
public import TauCeti.AlgebraicTopology.Quasicategory.Limit.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.TwistedArrow.Transport

import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import TauCeti.AlgebraicTopology.Quasicategory.Limit.Objectwise
import TauCeti.AlgebraicTopology.Quasicategory.SmallSpaces.Colimit
import TauCeti.AlgebraicTopology.Quasicategory.SmallSpaces.Equivalence
import TauCeti.AlgebraicTopology.Quasicategory.SmallSpaces.Gluing
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.BaseChange
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.Join
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.WeakHomotopyEquivalence

/-!
# Every presheaf of spaces is a small colimit of representable presheaves

Let `A` be a small quasicategory and `F` a presheaf of spaces on `A`, which classifies a left
fibration `ρ : E ⟶ Aᵒᵖ`. The opposite of `E` is the simplicial set of elements of `F`, and is again
small. We show that `F` is the colimit of the composite of `Eᵒᵖ ⟶ A` with the Yoneda embedding
(`SSet.yonedaEmbedding.exists_isColimit`).

A cocone under this composite with vertex `F` is a map `Aᵒᵖ ⊗ (Eᵒᵖ ⋆ Δ[0]) ⟶ smallSpaces`, or a left
fibration. We obtain it by gluing `E` to the left fibration `U` over `Aᵒᵖ ⊗ Eᵒᵖ` whose fibre over
`(a, e)` is the space of maps from `a` to the image of `e`, along the contravariant transport
`θ : U ⟶ E`. Colimits are computed objectwise. Over a vertex `a` of `Aᵒᵖ` the glued left fibration
retracts to the fibre `E_a`, and the restriction of the retraction to `U_a` is that of `θ`, which is
a weak homotopy equivalence (`SSet.twistedArrow.exists_transport`).

## References

* J. Lurie, *Higher Topos Theory*, Lemma 5.1.5.3 and Corollary 5.1.5.8.
-/

public section

universe w

open CategoryTheory Opposite Simplicial Limits MonoidalCategory CartesianMonoidalCategory
  MonoidalClosed

namespace SSet.yonedaEmbedding

open smallSpaces twistedArrow

variable {A : SSet.{w + 1}} [Quasicategory A] [Small.{w} (Σ n : ℕ, A _⦋n⦌)]

private lemma small_op (X : SSet.{w + 1}) [Small.{w} (Σ n : ℕ, X _⦋n⦌)] :
    Small.{w} (Σ n : ℕ, X.op _⦋n⦌) :=
  small_of_injective (f := fun x : (Σ n : ℕ, X.op _⦋n⦌) ↦ (⟨x.1, opObjEquiv x.2⟩ : Σ n : ℕ, X _⦋n⦌))
    fun ⟨n, x⟩ ⟨m, y⟩ h ↦ by
      obtain rfl : n = m := congrArg Sigma.fst h
      simpa using h

/-- The part of `X ⊗ (K ⋆ L)` over `K`. -/
private abbrev part (X K L : SSet.{w + 1}) : (X ⊗ join K L).Subcomplex :=
  (Subcomplex.range (join.inl K L)).preimage (snd _ _)

private lemma isPullback_part (X K L : SSet.{w + 1}) :
    ∃ ε : X ⊗ K ≅ part X K L, ε.hom ≫ (part X K L).ι = X ◁ join.inl K L := by
  let ε : X ⊗ K ⟶ part X K L := Subcomplex.lift (X ◁ join.inl K L) (by
    rintro d _ ⟨x, rfl⟩
    exact ⟨x.2, rfl⟩)
  have hε : ε ≫ (part X K L).ι = X ◁ join.inl K L := Subcomplex.lift_ι _ _
  have : Mono ε := by
    have : Mono (ε ≫ (part X K L).ι) := by
      rw [hε]
      refine ⟨fun a b h ↦ CartesianMonoidalCategory.hom_ext _ _ (by simpa using h =≫ fst _ _) ?_⟩
      rw [← cancel_mono (join.inl K L)]
      simpa using h =≫ snd _ _
    exact mono_of_mono ε (part X K L).ι
  have : Epi ε := by
    rw [NatTrans.epi_iff_epi_app]
    intro d
    rw [epi_iff_surjective]
    rintro ⟨⟨x, y⟩, ⟨k, hk⟩⟩
    exact ⟨(x, k), Subtype.ext (Prod.ext rfl hk)⟩
  have : IsIso ε := isIso_of_mono_of_epi ε
  exact ⟨asIso ε, hε⟩

private lemma preimage_part_eq_bot {X K L Y : SSet.{w + 1}} (u : Y ⟶ X ⊗ join K L) (t : Y ⟶ L)
    (h : u ≫ snd _ _ = t ≫ join.inr K L) : (part X K L).preimage u = ⊥ := by
  rw [part, join.range_inl, joinFiber, ← Subcomplex.preimage_comp, ← Subcomplex.preimage_comp,
    h, Category.assoc, join.inr_π, comp_const]
  exact joinFiber_const_of_ne (by decide)

/-- **Every presheaf of spaces is a small colimit of representable presheaves**, for a presheaf
which is given by a map `φ : Aᵒᵖ ⟶ smallSpaces`. The indexing simplicial set is the opposite of the
total space of the left fibration over `Aᵒᵖ` which `φ` classifies, with its projection to `A`. -/
theorem exists_isColimit_of_total (φ : A.op ⟶ smallSpaces.{w}) :
    ∃ c : (coslice (opProj (fibration φ).proj ≫ yonedaEmbedding A)) _⦋0⦌,
      Small.{w} (Σ n : ℕ, ((fibration φ).total : SSet).op _⦋n⦌) ∧ coslice.IsColimit _ c ∧
        (coslice.π _).app _ c = (ihomObj₀Equiv A.op smallSpaces.{w}).symm φ := by
  let ρ := (fibration φ).proj
  let K : SSet.{w + 1} := ((fibration φ).total : SSet).op
  let r : K ⟶ A := opProj ρ
  have := small_op A
  have := small_sigma_of_hasSmallFibers.{w} ρ
  have hK : Small.{w} (Σ n : ℕ, K _⦋n⦌) := small_op _
  -- The part over `K`, with the left fibration of maps to the image of a point of `K`.
  let P := part A.op K Δ[0]
  obtain ⟨ε, hε⟩ := isPullback_part A.op K Δ[0]
  let φ₀ : (P : SSet) ⟶ smallSpaces.{w} := ε.inv ≫ A.op ◁ r ≫ homFunctor A
  let q : ((fibration φ₀).total : SSet) ⟶ A.op ⊗ K := (fibration φ₀).proj ≫ ε.inv
  have hq : q ≫ ε.hom = (fibration φ₀).proj := by simp [q]
  have hz : ε.inv ≫ fst _ _ = P.ι ≫ fst _ _ := by
    rw [Iso.inv_comp_eq, reassoc_of% hε, whiskerLeft_fst]
  let g : ((fibration φ₀).total : SSet) ⟶ twistedArrow A :=
    totalMap (ε.inv ≫ A.op ◁ r) (homFunctor A) (Category.assoc _ _ _) ≫ (homFunctorIso A).inv
  have sq : IsPullback g q (twistedArrow.proj A) (A.op ◁ r) := by
    have h₁ := isPullback_totalMap (ε.inv ≫ A.op ◁ r) (homFunctor A) (Category.assoc _ _ _)
    have h₂ : IsPullback (homFunctorIso A).inv (fibration (homFunctor A)).proj
        (twistedArrow.proj A) (𝟙 _) := .of_horiz_isIso ⟨by simp [← homFunctorIso_hom_proj]⟩
    have h₃ := h₁.paste_horiz h₂
    refine h₃.of_iso (Iso.refl _) (Iso.refl _) ε.symm (Iso.refl _) (by simp [g])
      (Category.id_comp _).symm (by simp) (by simp)
  obtain ⟨θ, hθ, hθ'⟩ := exists_transport ρ sq
  -- Glue along `θ`.
  have := rightFibration_range_inl_ι K
  have : RightFibration P.ι := .of_isPullback (Subcomplex.isPullback_preimage _ _).flip
  let w : A.op ⟶ A.op ⊗ join K Δ[0] :=
    lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _ ≫ join.inr _ _)
  have : Mono w := by
    have : Mono (w ≫ fst _ _) := by simp only [w, lift_fst]; infer_instance
    exact mono_of_mono w (fst _ _)
  have hθ₁ : θ ≫ ρ = (fibration φ₀).proj ≫ P.ι ≫ fst _ _ := by
    rw [hθ, ← hz, ← Category.assoc]
  obtain ⟨ψ, e, hψ₀, hψ₁, he, -, -⟩ := exists_classify_gluing (fst _ _) P w
    (preimage_part_eq_bot w _ (lift_snd _ _)) φ₀ φ θ hθ₁
  -- The cocone.
  have hv : join.inl K Δ[0] ≫ curry ψ = r ≫ yonedaEmbedding A := by
    rw [comp_eq_curry, ← curry_natural_left, ← hε, Category.assoc, hψ₀, Iso.hom_inv_id_assoc]
  let c : (coslice (r ≫ yonedaEmbedding A)) _⦋0⦌ := coslice.objEquiv.symm ⟨curry ψ, hv⟩
  have hc : (coslice.objEquiv c).val = curry ψ := by rw [Equiv.apply_symm_apply]
  refine ⟨c, hK, ?_, ?_⟩
  · refine (coslice.isColimit_iff_forall_evalAt
      (fun _ ↦ (smallSpaces.exists_isColimit _).imp fun _ h ↦ h.1) c).2 fun a ↦ ?_
    refine isColimit_of_isWeakHomotopyEquivalence _ ?_
    rw [coslice.objEquiv_map_app_coe, join.map_id, Category.id_comp, hc, curry_evalAt]
    -- The restriction `D` of the glued left fibration to the cone over `a`.
    let l : join K Δ[0] ⟶ A.op ⊗ join K Δ[0] := lift (const a) (𝟙 _)
    let π := gluing.π (fst A.op (join K Δ[0])) ρ (fibration φ₀).proj θ
    let δ := (fibration (l ≫ ψ)).proj
    let j : ((fibration (l ≫ ψ)).total : SSet) ⟶ gluing (fst _ _) ρ (fibration φ₀).proj θ :=
      totalMap l ψ rfl ≫ e.inv
    have sqD : IsPullback j δ π l := by
      have h : IsPullback e.inv (fibration ψ).proj π (𝟙 _) :=
        .of_horiz_isIso ⟨by rw [Category.comp_id, Iso.inv_comp_eq]; exact he.symm⟩
      simpa using (isPullback_totalMap l ψ rfl).paste_horiz h
    -- Its map to the fibre of `ρ` over `a`.
    let t : ((fibration (l ≫ ψ)).total : SSet) ⟶ fiber ρ a :=
      fiber.lift (j ≫ gluing.toRight _ _ _ _) ρ a (by
        rw [Category.assoc, gluing.toRight_comp, ← Category.assoc, sqD.w]
        simp [l, comp_const])
    have ht : t ≫ (fiber ρ a).ι = j ≫ gluing.toRight _ _ _ _ := fiber.lift_ι _ _ _ _
    -- The map `t` is a weak homotopy equivalence, since the part over the cone point is `E_a`.
    have ht' : IsWeakHomotopyEquivalence t := by
      obtain ⟨g₁, hg₁, sq₁⟩ := gluing.isPullback_right (fst _ _) ρ (fibration φ₀).proj θ
        (join.inr K Δ[0] ≫ l) (preimage_part_eq_bot _ (𝟙 _) (by simp [l]))
        (q' := stdSimplex.isTerminalObj₀.from _) (e := (fiber ρ a).ι)
        (by simpa [l] using fiber.isPullback ρ a)
      let k := sqD.lift g₁ (stdSimplex.isTerminalObj₀.from _ ≫ join.inr K Δ[0])
        (by rw [sq₁.w, Category.assoc])
      have hk : k ≫ j = g₁ := sqD.lift_fst _ _ _
      have sqk : IsPullback k (stdSimplex.isTerminalObj₀.from _) δ (join.inr K Δ[0]) :=
        .of_right (by rw [hk]; exact sq₁) (sqD.lift_snd _ _ _) sqD
      have := (rightAnodyneExtensions_le_anodyneExtensions _
        (rightAnodyneExtensions.of_isPullback sqk.flip
          (join.rightAnodyneExtensions_inr K))).isWeakHomotopyEquivalence
      have hkt : k ≫ t = 𝟙 _ := by
        rw [← cancel_mono (fiber ρ a).ι, Category.assoc, ht, reassoc_of% hk, hg₁, Category.id_comp]
      have : IsWeakHomotopyEquivalence (k ≫ t) := by rw [hkt]; infer_instance
      exact .of_precomp k t
    -- The part over `K` is that of `U` over `a`, and the restriction of `t` to it is that of `θ`.
    obtain ⟨g₀, hg₀, sq₀, -⟩ := gluing.isPullback_left (fst _ _) ρ (fibration φ₀).proj θ hθ₁
    have sqG := IsPullback.of_hasPullback q (lift (const a) (𝟙 K))
    have sqq : IsPullback (𝟙 _) q (fibration φ₀).proj ε.hom := .of_horiz_isIso ⟨by simp [hq]⟩
    have hl : (lift (const a) (𝟙 K) ≫ ε.hom) ≫ P.ι = join.inl K Δ[0] ≫ l := by
      rw [Category.assoc, hε]
      ext1 <;> simp [l, comp_const]
    have sqG' := (sqG.paste_horiz sqq).paste_horiz sq₀
    rw [hl, Category.comp_id] at sqG'
    let k := sqD.lift _ _ (sqG'.w.trans (Category.assoc _ _ _).symm)
    have hk : k ≫ j = _ := sqD.lift_fst _ _ _
    have sqk : IsPullback k (pullback.snd _ _) δ (join.inl K Δ[0]) :=
      .of_right (by rw [hk]; exact sqG') (sqD.lift_snd _ _ _) sqD
    rw [(fibration _).isWeakHomotopyEquivalence_pullbackMap_iff_of_isPullback _ sqk]
    have := hθ' a _ _ (k ≫ t) sqG (by
      rw [Category.assoc, ht, reassoc_of% hk, hg₀])
    exact .of_postcomp k t
  · have h : join.inr K Δ[0] ≫ curry ψ =
        yonedaEquiv.symm ((ihomObj₀Equiv A.op smallSpaces.{w}).symm φ) := by
      rw [yonedaEquiv_symm_ihomObj₀Equiv_symm, ← curry_natural_left]
      have hw : A.op ◁ join.inr K Δ[0] = fst _ _ ≫ w := by
        ext1
        · simp [w]
        · simp only [w, Category.assoc, whiskerLeft_snd, lift_snd]
          rw [← Category.assoc]
          exact congrArg (· ≫ _) (stdSimplex.isTerminalObj₀.hom_ext _ _)
      rw [hw, Category.assoc, hψ₁]
      simp [w]
    rw [coslice.π_app, hc, h, Equiv.apply_symm_apply]

/-- **Every presheaf of spaces is a small colimit of representable presheaves.** -/
theorem exists_isColimit (x : (presheaves A) _⦋0⦌) : ∃ (K : SSet.{w + 1}) (r : K ⟶ A)
    (c : (coslice (r ≫ yonedaEmbedding A)) _⦋0⦌), Small.{w} (Σ n : ℕ, K _⦋n⦌) ∧
      coslice.IsColimit _ c ∧ (coslice.π _).app _ c = x := by
  obtain ⟨φ, rfl⟩ := (ihomObj₀Equiv A.op smallSpaces.{w}).symm.surjective x
  exact ⟨_, _, exists_isColimit_of_total φ⟩

end SSet.yonedaEmbedding
