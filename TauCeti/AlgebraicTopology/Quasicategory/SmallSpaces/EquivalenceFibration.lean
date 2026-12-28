/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.EquivalentFunctors
public import TauCeti.AlgebraicTopology.Quasicategory.SmallSpaces.Extension
public import TauCeti.AlgebraicTopology.SimplicialSet.TrivialFibration.Span
import TauCeti.AlgebraicTopology.Quasicategory.CoherentIso
import TauCeti.AlgebraicTopology.Quasicategory.InitialVertex
import TauCeti.AlgebraicTopology.Quasicategory.RightFibration.Whitehead
import TauCeti.AlgebraicTopology.Quasicategory.SmallSpaces.NaturalTransformation
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.BaseChange
import TauCeti.AlgebraicTopology.SimplicialSet.CoherentIso

/-!
# The left fibrations classified by equivalent functors

Let `φ` and `ψ` be equivalent functors from `X` to the quasicategory of spaces. We show that the
left fibrations over `X` which they classify have a common replacement by trivial fibrations. For
the proof, an equivalence of functors is a map `X ⊗ J ⟶ smallSpaces` out of the product with the
coherent isomorphism `J`. It classifies a left fibration `T` over `X ⊗ J`, and the inclusions of
the restrictions of `T` to the ends of `J` are equivalences on the fibres over `X`.

## Main results

* `SSet.EquivalentFunctors.hasTrivialFibrationSpan`

## References

* J. Lurie, *Higher Topos Theory*, Section 3.3.2.
-/

public section

universe w u

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
  MonoidalClosed

namespace SSet

private lemma rightAnodyneExtensions_const_coherentIso (v : coherentIso.{u} _⦋0⦌) :
    rightAnodyneExtensions (const v : Δ[0] ⟶ coherentIso.{u}) :=
  ((isTerminalVertex_iff_of_rlp_monomorphisms
    (coherentIso.rlp_monomorphisms_of_isTerminal
      (stdSimplex.isTerminalObj₀.from _) stdSimplex.isTerminalObj₀) v).1
    (isTerminalVertex_of_isTerminal stdSimplex.isTerminalObj₀ _)).rightAnodyneExtensions_const

private lemma leftFibration_of_rlp {E S : SSet.{u}} {p : E ⟶ S}
    (hp : (MorphismProperty.monomorphisms SSet.{u}).rlp p) : LeftFibration p := by
  refine ⟨?_⟩
  rw [leftFibrations_eq_rlp]
  intro A B i hi
  have : Mono i := by
    cases hi
    infer_instance
  exact hp i this

private lemma rlp_fst_coherentIso (X : SSet.{u}) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (fst X coherentIso.{u}) := by
  intro A B i hi
  refine ⟨fun {f g} sq ↦ ?_⟩
  have := coherentIso.rlp_monomorphisms_of_isTerminal
    (stdSimplex.isTerminalObj₀.from coherentIso.{u}) stdSimplex.isTerminalObj₀ i hi
  have sq' : CommSq (f ≫ snd _ _) i (stdSimplex.isTerminalObj₀.from coherentIso.{u})
    (stdSimplex.isTerminalObj₀.from _) := ⟨stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  exact ⟨⟨⟨lift g sq'.lift, CartesianMonoidalCategory.hom_ext _ _
    (by rw [Category.assoc, lift_fst, sq.w]) (by rw [Category.assoc, lift_snd, sq'.fac_left]),
    lift_fst _ _⟩⟩⟩

private lemma isPullback_fst {X Y : SSet.{u}} (x : X _⦋0⦌) :
    IsPullback (lift (const x) (𝟙 Y)) (stdSimplex.isTerminalObj₀.from Y) (fst X Y) (const x) where
  w := by rw [lift_fst, comp_const]
  isLimit' := ⟨PullbackCone.IsLimit.mk _ (fun s ↦ s.fst ≫ snd _ _)
    (fun s ↦ by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, lift_fst, comp_const, s.condition, comp_const]
      · rw [Category.assoc, lift_snd, Category.comp_id])
    (fun s ↦ stdSimplex.isTerminalObj₀.hom_ext _ _)
    (fun s m h _ ↦ by rw [← h, Category.assoc, lift_snd, Category.comp_id])⟩

/-- Let `T` be a left fibration over the product of `X` with the coherent isomorphism. The
restriction of `T` to a vertex of the coherent isomorphism is equivalent to `T` over `X`. -/
private lemma hasTrivialFibrationSpan_of_coherentIso {X T T₀ : SSet.{u}} {p : T ⟶ X ⊗ coherentIso}
    [LeftFibration p] (j : coherentIso.{u} _⦋0⦌) {t₀ : T₀ ⟶ T} {q₀ : T₀ ⟶ X}
    (sq : IsPullback t₀ q₀ p (lift (𝟙 X) (const j))) :
    HasTrivialFibrationSpan q₀ (p ≫ fst _ _) := by
  have : LeftFibration (fst X coherentIso.{u}) := leftFibration_of_rlp (rlp_fst_coherentIso X)
  have : LeftFibration (p ≫ fst _ _) := inferInstance
  have : LeftFibration q₀ := .of_isPullback sq
  have hq : t₀ ≫ p ≫ fst _ _ = q₀ := by rw [sq.w_assoc, lift_fst, Category.comp_id]
  have h (x : X _⦋0⦌) : IsWeakHomotopyEquivalence (fiber.map t₀ hq x) := by
    let r : (fiber (p ≫ fst _ _) x : SSet) ⟶ coherentIso := (fiber _ x).ι ≫ p ≫ snd _ _
    have h₁ : IsPullback (fiber (p ≫ fst _ _) x).ι r p (lift (const x) (𝟙 _)) := by
      refine IsPullback.of_bot (h₃₁ := const x) (v₂₂ := fst _ _)
        (v₂₁ := stdSimplex.isTerminalObj₀.from _) ?_ ?_ (isPullback_fst x)
      · rw [stdSimplex.isTerminalObj₀.hom_ext (r ≫ _) (stdSimplex.isTerminalObj₀.from _)]
        exact fiber.isPullback _ x
      · apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, fiber.ι_comp, Category.assoc, lift_fst, comp_const]
        · rw [Category.assoc, Category.assoc, lift_snd, Category.comp_id]
    have : LeftFibration r := .of_isPullback h₁
    have h₂ : IsPullback (fiber.map t₀ hq x) (stdSimplex.isTerminalObj₀.from _) r (const j) := by
      refine IsPullback.of_right (h₁₂ := (fiber _ x).ι) (h₂₂ := lift (const x) (𝟙 _)) (v₁₃ := p)
        ?_ ?_ h₁
      · have h₃ := (fiber.isPullback q₀ x).paste_horiz sq
        rw [comp_lift, Category.comp_id, comp_const] at h₃
        rw [fiber.map_ι, comp_lift, Category.comp_id, comp_const]
        exact h₃
      · rw [← Category.assoc, fiber.map_ι, Category.assoc, sq.w_assoc, lift_snd, comp_const,
          comp_const, comp_const]
    exact (rightAnodyneExtensions_le_anodyneExtensions _
      ((rightAnodyneExtensions_const_coherentIso j).of_isPullback
        h₂.flip)).isWeakHomotopyEquivalence
  obtain ⟨Z, i, a, b, -, -, hab, ha, -, hb⟩ :=
    LeftFibration.exists_trivial_graph_factorization hq h
  exact hasTrivialFibrationSpan_iff.2 ⟨Z, a, b, hab.symm, ha, hb⟩

/-- **Equivalent functors to spaces classify equivalent left fibrations.** If `φ` and `ψ` are
equivalent functors from `X` to the quasicategory of spaces, then there is a simplicial set over `X`
with trivial fibrations over `X` to the left fibrations classified by `φ` and by `ψ`. -/
theorem EquivalentFunctors.hasTrivialFibrationSpan {X : SSet.{w + 1}} {φ ψ : X ⟶ smallSpaces.{w}}
    (h : EquivalentFunctors φ ψ) : HasTrivialFibrationSpan (smallSpaces.fibration φ).proj
      (smallSpaces.fibration ψ).proj := by
  obtain ⟨e, he⟩ := EquivalentFunctors.iff_exists_edge.1 h
  obtain ⟨g, hg⟩ := (exists_extension_coherentIso_iff (yonedaEquiv.symm e.edge)).2
    ((Edge.isEquivalence_iff_of_edge_eq (by simp)).2 he)
  have key {χ : X ⟶ smallSpaces.{w}} {j : coherentIso.{w + 1} _⦋0⦌}
      (hj : g.app _ j = (ihomObj₀Equiv _ _).symm χ) :
      HasTrivialFibrationSpan (smallSpaces.fibration χ).proj
        ((smallSpaces.fibration (uncurry g)).proj ≫ fst _ _) := by
    refine hasTrivialFibrationSpan_of_coherentIso j
      (smallSpaces.isPullback_totalMap (lift (𝟙 X) (const j)) (uncurry g) ?_)
    rw [uncurry_eq, lift_whiskerLeft_assoc, const_comp, hj,
      smallSpaces.lift_const_ihomObj₀Equiv_symm_ev]
  have hg' : (coherentIso.hom.map g).edge = e.edge := by
    rw [Edge.map_edge, ← coherentIso.yonedaEquiv_edgeInclusion, ← yonedaEquiv_comp, hg,
      Equiv.apply_symm_apply]
  exact (key (((coherentIso.hom.map g).src_eq).symm.trans (by rw [hg']; exact e.src_eq))).trans
    (key (((coherentIso.hom.map g).tgt_eq).symm.trans (by rw [hg']; exact e.tgt_eq))).symm

end SSet
