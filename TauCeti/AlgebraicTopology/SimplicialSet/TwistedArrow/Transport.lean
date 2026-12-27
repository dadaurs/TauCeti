/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.RightFibration.WeaklyContractiblePullback
public import TauCeti.AlgebraicTopology.SimplicialSet.TwistedArrow.Basic

import TauCeti.AlgebraicTopology.Quasicategory.RightFibration.KanComplex
import TauCeti.AlgebraicTopology.SimplicialSet.TwistedArrow.Map
import TauCeti.AlgebraicTopology.SimplicialSet.TwistedArrow.Op
import TauCeti.AlgebraicTopology.SimplicialSet.TwistedArrow.Target
import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.TrivialFibration

/-!
# Contravariant transport along twisted arrows

Let `A` be a quasicategory and let `ρ : E ⟶ Aᵒᵖ` be a left fibration, which we think of as the
presheaf of its fibres `E_a`. An arrow `f : a ⟶ b` of `A` and a point `e` of `E_b` give a point
`f^* e` of `E_a`. In terms of the left fibration `U` over `Aᵒᵖ ⊗ Eᵒᵖ` whose fibre over `(a, e)` is
the space of maps from `a` to the image of `e`, this is a map `θ : U ⟶ E` over `Aᵒᵖ`. We construct
it by means of the trivial fibration from `twistedArrow E` to `U`.

The restriction of `θ` to the parts over a vertex `a` of `Aᵒᵖ` is a weak homotopy equivalence. This
is the Yoneda formula for `E_a`, as the colimit of the spaces of maps from `a` to the images of the
points `e` of `Eᵒᵖ`.

## Main results

* `SSet.twistedArrow.exists_transport`: the map `θ` and its restriction to the fibres.

## References

* J. Lurie, *Higher Topos Theory*, Lemma 5.1.5.3.
-/

public section

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace SSet.twistedArrow

variable {A E U : SSet.{u}}

/-- The map `Eᵒᵖ ⟶ A` opposite to a map `E ⟶ Aᵒᵖ`. -/
@[expose]
def opProj (ρ : E ⟶ A.op) : E.op ⟶ A := opFunctor.map ρ ≫ (opFunctorCompOpFunctorIso.app A).hom

/-- **Contravariant transport.** Let `ρ : E ⟶ Aᵒᵖ` be a left fibration over the opposite of a
quasicategory, and let `U` be the base change of `twistedArrow A` to `Aᵒᵖ ⊗ Eᵒᵖ`. There is a map
`θ : U ⟶ E` over `Aᵒᵖ` whose restrictions to the parts over the vertices of `Aᵒᵖ` are weak homotopy
equivalences. -/
theorem exists_transport [Quasicategory A] (ρ : E ⟶ A.op) [LeftFibration ρ]
    {g : U ⟶ twistedArrow A} {q : U ⟶ A.op ⊗ E.op}
    (sq : IsPullback g q (proj A) (A.op ◁ opProj ρ)) :
    ∃ θ : U ⟶ E, θ ≫ ρ = q ≫ fst _ _ ∧
      ∀ (a : A.op _⦋0⦌) ⦃G : SSet.{u}⦄ (u : G ⟶ U) (d : G ⟶ E.op) (e : G ⟶ fiber ρ a),
        IsPullback u d q (lift (const a) (𝟙 E.op)) → e ≫ (fiber ρ a).ι = u ≫ θ →
          IsWeakHomotopyEquivalence e := by
  let o : A.op.op ≅ A := opFunctorCompOpFunctorIso.app A
  have : Quasicategory E := quasicategory_of_innerFibration ρ
  have ho : left A.op ≫ o.hom = (opIso A).hom ≫ right A := by
    ext ⟨⟨n⟩⟩ x
    exact (right_app_opIso_hom_app x).symm
  -- `U` is the target of the trivial fibration from the twisted arrows of `E`.
  let g' : U ⟶ twistedArrow A.op := g ≫ (opIso A).inv
  have hg : g ≫ left A = q ≫ fst _ _ := by simpa using sq.w =≫ fst _ _
  have hg' : g' ≫ right A.op = q ≫ fst _ _ := by
    rw [← opIso_hom_left, Category.assoc, Iso.inv_hom_id_assoc, hg]
  have hr : g ≫ right A = q ≫ snd _ _ ≫ opProj ρ := by simpa using sq.w =≫ snd _ _
  have hl : (q ≫ snd _ _) ≫ opFunctor.map ρ = g' ≫ left A.op := by
    rw [← cancel_mono o.hom, Category.assoc, Category.assoc, Category.assoc, ho,
      Category.assoc, Iso.inv_hom_id_assoc, hr]
    rfl
  have sqU : IsPullback (q ≫ snd _ _) g' (opFunctor.map ρ) (left A.op) := by
    refine ⟨⟨hl⟩, ⟨PullbackCone.IsLimit.mk _ (fun s ↦ sq.lift (s.snd ≫ (opIso A).hom)
      (lift (s.snd ≫ right A.op) s.fst) ?_) (fun s ↦ by simp) (fun s ↦ by simp [g'])
      fun s m h₁ h₂ ↦ ?_⟩⟩
    · ext1
      · simp
      · have h := s.condition =≫ o.hom
        simp only [Category.assoc, ho] at h
        simpa [opProj, o] using h.symm
    · have h₂' : m ≫ g = s.snd ≫ (opIso A).hom := by simp [← h₂, g']
      refine sq.hom_ext (by simpa using h₂') ?_
      ext1
      · simp [← hg', ← h₂]
      · simpa using h₁
  let κ := sqU.isoPullback
  let p : twistedArrow E ⟶ U :=
    pullback.lift (left E) (map ρ) (map_left ρ).symm ≫ κ.inv
  have hp : (MorphismProperty.monomorphisms SSet.{u}).rlp p :=
    MorphismProperty.comp_mem _ _ _ (rlp_lift_left_map ρ) (MorphismProperty.of_isIso _ _)
  have hpq : p ≫ q ≫ fst _ _ = right E ≫ ρ := by
    have h : p ≫ g' = map ρ := by simp [p, κ]
    rw [← hg', reassoc_of% h, map_right]
  have := isSplitEpi_of_rlp_monomorphisms hp
  let s : U ⟶ twistedArrow E := section_ p
  have hs : s ≫ p = 𝟙 _ := IsSplitEpi.id p
  refine ⟨s ≫ right E, ?_, fun a G u d e sqG he ↦ ?_⟩
  · rw [Category.assoc, ← hpq, reassoc_of% hs]
  -- Restrict the trivial fibration to the parts over `a`.
  have sqT := IsPullback.of_hasPullback (right E) (fiber ρ a).ι
  have hT := isWeakHomotopyEquivalence_of_isPullback_right sqT
  have sqT' := sqT.paste_vert (fiber.isPullback ρ a)
  rw [← hpq] at sqT'
  have sqa : IsPullback (lift (const a) (𝟙 E.op)) (stdSimplex.isTerminalObj₀.from _)
      (fst A.op E.op) (const a : Δ[0] ⟶ A.op) :=
    ⟨⟨by simp⟩, ⟨PullbackCone.IsLimit.mk _ (fun s ↦ s.fst ≫ snd _ _)
      (fun s ↦ by
        ext1
        · simpa using s.condition.symm
        · simp)
      (fun s ↦ stdSimplex.isTerminalObj₀.hom_ext _ _) fun s m h₁ _ ↦ by simp [← h₁]⟩⟩
  have sqG' := sqG.paste_vert sqa
  let pG : pullback (right E) (fiber ρ a).ι ⟶ G := sqG'.lift (pullback.fst _ _ ≫ p)
    (stdSimplex.isTerminalObj₀.from _) (by simpa using sqT'.w)
  have hpG : pG ≫ u = pullback.fst _ _ ≫ p := sqG'.lift_fst _ _ _
  have sqp : IsPullback (pullback.fst (right E) (fiber ρ a).ι) pG p u := by
    refine .of_bot ?_ hpG.symm sqG'
    rw [stdSimplex.isTerminalObj₀.hom_ext (pG ≫ _) (pullback.snd _ _ ≫
      stdSimplex.isTerminalObj₀.from _)]
    exact sqT'
  have hpG' := isWeakHomotopyEquivalence_of_rlp_monomorphisms
    (MorphismProperty.of_isPullback sqp hp)
  -- The section `s` restricts to a section of the base change.
  let sG : G ⟶ pullback (right E) (fiber ρ a).ι := pullback.lift (u ≫ s) e (by simp [he])
  have hsG : sG ≫ pG = 𝟙 _ := by
    refine sqG'.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
    rw [Category.assoc, hpG, pullback.lift_fst_assoc, Category.assoc, hs]
    simp
  have : IsWeakHomotopyEquivalence (sG ≫ pG) := by rw [hsG]; infer_instance
  have := IsWeakHomotopyEquivalence.of_postcomp sG pG
  have h : sG ≫ pullback.snd _ _ = e := pullback.lift_snd _ _ _
  rw [← h]
  infer_instance

end SSet.twistedArrow
