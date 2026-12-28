/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.InitialVertex
public import TauCeti.AlgebraicTopology.Quasicategory.SmallSpaces.Density
import TauCeti.AlgebraicTopology.Quasicategory.Comma.FullyFaithful
import TauCeti.AlgebraicTopology.Quasicategory.SmallSpaces.Compact
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.BaseChange
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.Join
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.WeakHomotopyEquivalence

/-!
# The restriction of a representable right fibration to the representable presheaves

Let `A` be a small quasicategory, `y : A ⟶ P(A)` the Yoneda embedding and `φ` a presheaf of spaces
on `A`. The right fibration over `P(A)` which `φ` represents, whose fibre over `ψ` is the space of
maps from `ψ` to `φ`, restricts along `y` to the right fibration over `A` which `φ` classifies. This
is the Yoneda lemma `Map(y a, φ) ≃ φ a` with its naturality in `a`.

We state it for any right fibration `p : Q ⟶ P(A)` with a terminal vertex over `φ`. The map
`θ : E^op ⟶ Q` from the opposite of the left fibration `E` classified by `φ` is obtained from the
cocone which exhibits `φ` as the colimit of `E^op ⟶ A ⟶ P(A)`: it has a lift to `Q` whose cone
point is the terminal vertex.

## Main results

* `SSet.yonedaEmbedding.exists_fiberwise_of_isTerminalVertex`: the map `θ`, which is a weak homotopy
  equivalence on all fibres over `A`.

## References

* J. Lurie, *Higher Topos Theory*, Lemma 5.1.5.2 and Corollary 5.1.5.8.
-/

public section

universe w

open CategoryTheory Opposite Simplicial

namespace SSet.yonedaEmbedding

open smallSpaces twistedArrow

variable {A : SSet.{w + 1}} [Quasicategory A] [Small.{w} (Σ n : ℕ, A _⦋n⦌)]

/-- **The Yoneda lemma for representable right fibrations.** Let `p : Q ⟶ P(A)` be a right fibration
with a terminal vertex over the presheaf `φ`. There is a map to `Q`, over the Yoneda embedding, from
the opposite of the left fibration classified by `φ`, which is a weak homotopy equivalence from the
fibre over each vertex `a` of `A` to the fibre over the presheaf represented by `a`. -/
theorem exists_fiberwise_of_isTerminalVertex (φ : A.op ⟶ smallSpaces.{w}) {Q : SSet.{w + 1}}
    (p : Q ⟶ presheaves A) [RightFibration p] {t : Q _⦋0⦌} (ht : IsTerminalVertex t)
    (hφ : p.app _ t = (ihomObj₀Equiv A.op smallSpaces.{w}).symm φ) :
    ∃ (θ : ((fibration φ).total : SSet).op ⟶ Q)
      (sq : CommSq θ (opProj (fibration φ).proj) p (yonedaEmbedding A)),
      ∀ a : A _⦋0⦌, IsWeakHomotopyEquivalence (fiber.mapOfCommSq sq a) := by
  obtain ⟨c, _, hc, hcφ⟩ := exists_isColimit_of_total φ
  let K : SSet := ((fibration φ).total : SSet).op
  let r : K ⟶ A := opProj (fibration φ).proj
  let y : A ⟶ presheaves A := yonedaEmbedding A
  let g : join K Δ[0] ⟶ presheaves A := (coslice.objEquiv c).val
  have hg : join.inl K Δ[0] ≫ g = r ≫ y := (coslice.objEquiv c).property
  -- Lift the colimit cocone to `Q`.
  have sq : CommSq (const t) (join.inr K Δ[0]) p g := ⟨by
    rw [const_comp, hφ, ← hcφ, coslice.π_app]
    exact (yonedaEquiv_symm_zero _).symm.trans (Equiv.symm_apply_apply _ _)⟩
  have := (join.rightAnodyneExtensions_inr K).hasLiftingProperty p
  let l := sq.lift
  have hl₁ : join.inr K Δ[0] ≫ l = const t := sq.fac_left
  have hl₂ : l ≫ p = g := sq.fac_right
  have sqθ : CommSq (join.inl K Δ[0] ≫ l) r p y := ⟨by rw [Category.assoc, hl₂, hg]⟩
  refine ⟨join.inl K Δ[0] ≫ l, sqθ, fun a ↦ ?_⟩
  -- Compare the maps from the presheaf represented by `a` to the objects of the diagram, of the
  -- cocone and of `Q`.
  let b := y.app _ a
  have h₁ : IsWeakHomotopyEquivalence (comma.ofFiber r a) := by
    have : RightFibration r := by
      change RightFibration (opFunctor.map _ ≫ _); infer_instance
    exact comma.isWeakHomotopyEquivalence_ofFiber _ _
  have h₂ : IsWeakHomotopyEquivalence (comma.postcomp r y a) :=
    comma.isWeakHomotopyEquivalence_postcomp _ _ _ fun k ↦ isWeakHomotopyEquivalence_map _ _
  have h₃ : IsWeakHomotopyEquivalence (comma.map (b := b) (join.inl K Δ[0]) hg) :=
    isWeakHomotopyEquivalence_comma_map a hc
  have h₄ : IsWeakHomotopyEquivalence (comma.map (b := b) l hl₂) := by
    have e₁ : IsWeakHomotopyEquivalence (comma.map (b := b) (join.inr K Δ[0]) (i := g) rfl) :=
      (rightAnodyneExtensions_le_anodyneExtensions _ (rightAnodyneExtensions.of_isPullback
        (comma.isPullback_map _ _) (join.rightAnodyneExtensions_inr K))).isWeakHomotopyEquivalence
    have e₂ : IsWeakHomotopyEquivalence (comma.map (b := b) (join.inr K Δ[0] ≫ l) (i := p)
        (i' := join.inr K Δ[0] ≫ g) (by rw [Category.assoc, hl₂])) :=
      (rightAnodyneExtensions_le_anodyneExtensions _ (rightAnodyneExtensions.of_isPullback
        (comma.isPullback_map _ _)
          (by rw [hl₁]; exact ht.rightAnodyneExtensions_const))).isWeakHomotopyEquivalence
    have e₃ : IsWeakHomotopyEquivalence (comma.map (b := b) (join.inr K Δ[0]) (i := g) rfl ≫
        comma.map l hl₂) := by
      have h := comma.map_comp (b := b) l hl₂ (join.inr K Δ[0]) (i'' := join.inr K Δ[0] ≫ g) rfl
      exact h ▸ e₂
    exact .of_precomp (comma.map (join.inr K Δ[0]) rfl) _
  have h₅ : IsWeakHomotopyEquivalence (comma.ofFiber p b) :=
    comma.isWeakHomotopyEquivalence_ofFiber _ _
  have key : comma.ofFiber r a ≫ comma.postcomp r y a ≫
      comma.map (b := b) (join.inl K Δ[0]) hg ≫ comma.map (b := b) l hl₂ =
        fiber.mapOfCommSq sqθ a ≫ comma.ofFiber p b := by
    refine (comma.isPullback p b).hom_ext ?_ ?_
    · simp [b]
    · simp only [Category.assoc, comma.map_toCoslice, comma.ofFiber_toCoslice, comp_const]
      refine (comma.ofFiber r a ≫= comma.postcomp_toCoslice r y a).trans ?_
      rw [comma.ofFiber_toCoslice_assoc, const_comp]
      exact congrArg (fun v ↦ const v) (coslice.map_app_idVertex (b := a) y rfl)
  have : IsWeakHomotopyEquivalence (fiber.mapOfCommSq sqθ a ≫ comma.ofFiber p b) := by
    rw [← key]
    infer_instance
  exact .of_postcomp _ (comma.ofFiber p b)

end SSet.yonedaEmbedding
