/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.RightFibration.HomotopyPresheaf
public import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence
import TauCeti.AlgebraicTopology.Quasicategory.RightFibration.KanComplex
import TauCeti.AlgebraicTopology.Quasicategory.RightFibration.Pairing
import TauCeti.AlgebraicTopology.Quasicategory.InitialVertex
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.BaseChange
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.WeakHomotopyEquivalence

/-!
# Transport along an edge as a weak homotopy equivalence

Let `p : E ⟶ S` be a right fibration and `e` an edge of `S` from `x` to `y`. This file gives two
criteria for the transport `SSet.RightFibration.transport p e` from the fibre over `y` to the fibre
over `x` to be a weak homotopy equivalence.

The first is a lifting criterion. If every horn `Λ[n + 1, 0] ⟶ E` lifts over every simplex of `S`
with first edge `e`, then transport along `e` is a weak homotopy equivalence
(`SSet.RightFibration.isWeakHomotopyEquivalence_transport_of_hasLift_horn_zero`). Under this
hypothesis the base change `Q ⟶ Δ[1]` of `p` along `e` is a left fibration as well: the remaining
horns `Λ[n + 1, 0] ⟶ Q` have a first edge over a degenerate edge of `Δ[1]`, hence an equivalence,
and lift by Joyal's theorem on special outer horns. So the inclusions into `Q` of the fibres over both
vertices of `Δ[1]` are weak homotopy equivalences, and transport is a homotopy between them.

The second compares two right fibrations. A square from `p` to a right fibration `q` inducing weak
homotopy equivalences on the fibres over `x` and `y` identifies transport along `e` with transport
along its image (`SSet.RightFibration.isWeakHomotopyEquivalence_transport_iff_of_commSq`).

## References

* J. Lurie, *Higher Topos Theory*, §2.1.3 and §2.4.2.
-/

public section

open CategoryTheory Limits MorphismProperty MonoidalCategory CartesianMonoidalCategory Simplicial

universe u

namespace SSet

namespace RightFibration

variable {E F S T : SSet.{u}} {p : E ⟶ S} {q : F ⟶ T} {x y : S _⦋0⦌}

section naturality

variable {g : E ⟶ F} {j : S ⟶ T}

/-- A commutative square of simplicial sets sends families of lifts of an edge to families of lifts
of its image. -/
lemma _root_.SSet.fiber.HasLiftOver.mapOfCommSq {K : SSet.{u}} {e : S.Edge x y}
    {a : K ⟶ fiber p x} {b : K ⟶ fiber p y} (h : fiber.HasLiftOver p e a b)
    (sq : CommSq g p q j) :
    fiber.HasLiftOver q (e.map j) (a ≫ fiber.mapOfCommSq sq x) (b ≫ fiber.mapOfCommSq sq y) := by
  obtain ⟨h, hh⟩ := fiber.hasLiftOver_iff.1 h
  rw [fiber.hasLiftOver_iff, Category.assoc, Category.assoc, fiber.mapOfCommSq_ι,
    fiber.mapOfCommSq_ι, ← Category.assoc, ← Category.assoc]
  exact ⟨h.postcomp g, by
    rw [Homotopy.postcomp_h, Category.assoc, sq.w, reassoc_of% hh, Edge.map_edge,
      yonedaEquiv_symm_comp]⟩

variable [RightFibration p] [RightFibration q]

/-- **Transport and maps of right fibrations.** Let `p : E ⟶ S` and `q : F ⟶ T` be right fibrations
and `sq` a commutative square from `p` to `q` over `j : S ⟶ T`. If `sq` induces weak homotopy
equivalences on the fibres over the endpoints of an edge `e` of `S`, then transport along `e` is a
weak homotopy equivalence exactly when transport along the image of `e` in `T` is. -/
theorem isWeakHomotopyEquivalence_transport_iff_of_commSq (e : S.Edge x y) (sq : CommSq g p q j)
    (hx : IsWeakHomotopyEquivalence (fiber.mapOfCommSq sq x))
    (hy : IsWeakHomotopyEquivalence (fiber.mapOfCommSq sq y)) :
    IsWeakHomotopyEquivalence (transport p e) ↔
      IsWeakHomotopyEquivalence (transport q (e.map j)) := by
  have h := (hasLiftOver_transport p e).mapOfCommSq sq
  rw [Category.id_comp] at h
  obtain ⟨H⟩ := (SpacesΔ.homotopyClass_eq_iff (A := fiberSpace p y)
    (B := fiberSpace q (j.app _ x))).1 ((SpacesΔ.homotopyClass_eq_iff
      (A := fiberSpace p y) (B := fiberSpace q (j.app _ x))).2 (homotopy_transport q h)).symm
  exact H.isWeakHomotopyEquivalence_iff_of_square hy hx

end naturality

variable [RightFibration p]

/-- A right fibration whose horns `Λ[n + 1, 0]` lift over the simplices with first edge `e` becomes
a left fibration after base change along the map `Δ[1] ⟶ S` given by `e`. -/
private lemma leftFibration_pullback_fst (e : S.Edge x y)
    (h : ∀ (n : ℕ) (σ : Δ[n + 1] ⟶ S),
      σ.app _ (stdSimplex.edge (n + 1) 0 1 (Fin.zero_le _)) = e.edge →
        ∀ (a : (Λ[n + 1, 0] : SSet.{u}) ⟶ E) (sq : CommSq a Λ[n + 1, 0].ι p σ), sq.HasLift) :
    LeftFibration (pullback.fst (yonedaEquiv.symm e.edge) p) := by
  let r := pullback.fst (yonedaEquiv.symm e.edge) p
  have : RightFibration r := RightFibration.of_isPullback (IsPullback.of_hasPullback _ _).flip
  have := quasicategory_of_innerFibration r
  rw [leftFibration_iff_hasLiftingProperty]
  intro n i hi
  obtain _ | n := n
  · exact absurd hi (by simp)
  by_cases hi0 : i = 0
  · subst hi0
    refine ⟨fun {a β} sq ↦ ?_⟩
    let s : (Δ[n + 1] : SSet.{u}) _⦋1⦌ := stdSimplex.edge (n + 1) 0 1 (Fin.zero_le _)
    by_cases hs : β.app _ s = stdSimplex.edge 1 0 1 (Fin.zero_le _)
    · have sq' : CommSq (a ≫ pullback.snd _ _) Λ[n + 1, 0].ι p
          (β ≫ yonedaEquiv.symm e.edge) := ⟨by
        rw [Category.assoc, ← pullback.condition, reassoc_of% sq.w]⟩
      have := h n _ (by
        rw [NatTrans.comp_app_apply]
        refine (congrArg _ hs).trans ?_
        conv_rhs => rw [← yonedaEquiv.apply_symm_apply e.edge, ← Category.id_comp
          (yonedaEquiv.symm e.edge), yonedaEquiv_comp]
        exact congrArg _ (stdSimplex.ext _ _ fun i ↦ by fin_cases i <;> rfl)) _ sq'
      exact ⟨⟨pullback.lift β sq'.lift sq'.fac_right.symm,
        pullback.hom_ext (by simpa using sq.w.symm) (by simp), by simp⟩⟩
    · have he : (Edge.mk' (β.app _ s)).IsEquivalence := by
        -- An edge of `Δ[1]` other than the nondegenerate one is an identity edge.
        have h01 : β.app _ s 0 = β.app _ s 1 := by
          have hle : β.app _ s 0 ≤ β.app _ s 1 := stdSimplex.monotone_apply _ (Fin.zero_le _)
          by_contra hne
          have key : ∀ a b : Fin 2, a ≤ b → a ≠ b → a = 0 ∧ b = 1 := by decide
          obtain ⟨h₀, h₁⟩ := key _ _ hle hne
          exact hs (stdSimplex.ext _ _ fun i ↦ by
            fin_cases i
            · exact h₀
            · exact h₁)
        have h01' : (Δ[1] : SSet.{u}).δ 0 (β.app _ s) = (Δ[1] : SSet.{u}).δ 1 (β.app _ s) :=
          stdSimplex.ext _ _ fun i ↦ by
            fin_cases i
            exact h01.symm
        rw [← Edge.isEquivalence_ofEq_iff rfl h01', Subsingleton.elim
          ((Edge.mk' (β.app _ s)).ofEq rfl h01') (Edge.id _)]
        exact Edge.isEquivalence_id _
      obtain _ | n := n
      · refine hasLift_of_isEquivalence r sq ((Edge.isEquivalence_iff_of_edge_eq ?_).1 he)
        rw [Edge.mk'_edge, Edge.mk'_edge]
        conv_rhs => rw [← Category.id_comp β, yonedaEquiv_comp]
        exact congrArg _ (stdSimplex.ext _ _ fun i ↦ by fin_cases i <;> rfl)
      · refine InnerFibration.hasLift_horn_zero r sq
          ((Edge.isEquivalence_map_iff_of_rightFibration r _).1
            ((Edge.isEquivalence_iff_of_edge_eq ?_).1 he))
        rw [Edge.mk'_edge, Edge.map_edge, Edge.mk'_edge, ← NatTrans.comp_app_apply, sq.w]
        rfl
  · exact (rightFibration_iff_hasLiftingProperty r).1 inferInstance i (Fin.pos_iff_ne_zero.2 hi0)

/-- **Transport along an edge and left horns.** Let `p : E ⟶ S` be a right fibration and `e` an edge
of `S`. If every horn `Λ[n + 1, 0] ⟶ E` lifts over every simplex of `S` with first edge `e`, then
transport along `e` is a weak homotopy equivalence between the fibres of `p`. -/
theorem isWeakHomotopyEquivalence_transport_of_hasLift_horn_zero (e : S.Edge x y)
    (h : ∀ (n : ℕ) (σ : Δ[n + 1] ⟶ S),
      σ.app _ (stdSimplex.edge (n + 1) 0 1 (Fin.zero_le _)) = e.edge →
        ∀ (a : (Λ[n + 1, 0] : SSet.{u}) ⟶ E) (sq : CommSq a Λ[n + 1, 0].ι p σ), sq.HasLift) :
    IsWeakHomotopyEquivalence (transport p e) := by
  let ē : Δ[1] ⟶ S := yonedaEquiv.symm e.edge
  have := leftFibration_pullback_fst e h
  have h₀ := e.yonedaEquiv_symm_edge_app_zero
  have h₁ : ē.app _ (stdSimplex.obj₀Equiv.symm (Fin.last 1)) = y :=
    e.yonedaEquiv_symm_edge_app_one
  let j₀ := fiber.toPairRight ē p h₀
  let j₁ := fiber.toPairRight ē p h₁
  have hj₀ : IsWeakHomotopyEquivalence j₀ :=
    fiber.isWeakHomotopyEquivalence_toPairRight ē p h₀ (stdSimplex.isInitialVertex_zero 1)
  -- The inclusion of the fibre over the terminal vertex is right anodyne, being a base change of
  -- the inclusion of this vertex along a left fibration.
  have hj₁ : IsWeakHomotopyEquivalence j₁ := by
    have hP : IsPullback j₁ (stdSimplex.isTerminalObj₀.from _) (pullback.fst ē p)
        (const (stdSimplex.obj₀Equiv.symm (Fin.last 1)) : Δ[0] ⟶ Δ[1]) := by
      refine .of_right ?_ (by simp [j₁]) (IsPullback.of_hasPullback ē p).flip
      rw [fiber.toPairRight_snd, const_comp, h₁]
      exact fiber.isPullback p y
    exact (rightAnodyneExtensions_le_anodyneExtensions _
      ((stdSimplex.isTerminalVertex_last 1).rightAnodyneExtensions_const.of_isPullback
        hP.flip)).isWeakHomotopyEquivalence
  obtain ⟨H, hH⟩ := fiber.hasLiftOver_iff.1 (hasLiftOver_transport p e)
  let K : Homotopy (transport p e ≫ j₀) (j₁ ≫ 𝟙 _) := Homotopy.mk'
    (pullback.lift (snd _ _) H.h hH.symm)
    (by
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, Category.assoc, fiber.toPairRight_fst]
        simp
      · rw [Category.assoc, pullback.lift_snd, Category.assoc, fiber.toPairRight_snd, H.h₀])
    (by
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, Category.comp_id, fiber.toPairRight_fst]
        simp
      · rw [Category.assoc, pullback.lift_snd, Category.comp_id, fiber.toPairRight_snd, H.h₁,
          Category.id_comp])
  exact (K.isWeakHomotopyEquivalence_iff_of_square hj₁ hj₀).2 inferInstance

end RightFibration

end SSet
