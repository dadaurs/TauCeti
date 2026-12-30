/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.FiberTerminal
public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.WeightedNerve

/-!
# The section of terminal objects of a diagram of quasicategories

Let `Φ` be a diagram of quasicategories which have terminal objects. Then the unstraightening
`weightedNerve Φ` has a section whose values are the terminal objects, and this section is
coCartesian over the morphisms along which `Φ` preserves terminal objects.

## Main results

* `CategoryTheory.Functor.weightedNerve.exists_section_isTerminalVertex`
* `CategoryTheory.Functor.weightedNerve.isCoCartesian_of_isTerminalVertex`

## References

* J. Lurie, *Higher Topos Theory*, Proposition 2.4.4.9.
-/

public section

universe u v

open CategoryTheory Simplicial SSet Opposite

namespace CategoryTheory.Functor.weightedNerve

variable {B : Type u} [Category.{v} B] (Φ : B ⥤ SSet.{max u v}) [∀ b, Quasicategory (Φ.obj b)]

/-- A diagram of quasicategories with terminal objects has a section of terminal objects. -/
theorem exists_section_isTerminalVertex (h : ∀ b, ∃ x, (Φ.obj b).IsTerminalVertex x) :
    ∃ s : nerve B ⟶ weightedNerve Φ, s ≫ π Φ = 𝟙 _ ∧
      ∀ k : (nerve B) _⦋0⦌, IsTerminalVertexOver (π Φ) (s.app _ k) := by
  obtain ⟨s, hs, hs'⟩ := exists_section_of_exists_isTerminalVertex (p := π Φ) (𝟙 _) fun k ↦ by
    obtain ⟨b, rfl⟩ := nerveEquiv.symm.surjective k
    obtain ⟨x, hx⟩ := h b
    exact ⟨(fiberIso Φ b).inv.app _ x, hx.map_iso (fiberIso Φ b).symm⟩
  exact ⟨s, hs, hs'⟩

variable {Φ}

omit [∀ b, Quasicategory (Φ.obj b)] in
/-- The values of a section of relatively terminal objects are terminal objects of the diagram. -/
lemma exists_isTerminalVertex_of_section {s : nerve B ⟶ weightedNerve Φ} (hs : s ≫ π Φ = 𝟙 _)
    (hs' : ∀ k : (nerve B) _⦋0⦌, IsTerminalVertexOver (π Φ) (s.app _ k)) (b : B) :
    ∃ x, (Φ.obj b).IsTerminalVertex x ∧
      s.app (op ⦋0⦌) (nerveEquiv.symm b) = (ι Φ b).app _ x := by
  have hι (b : B) (x : (Φ.obj b) _⦋0⦌) : ((fiberIso Φ b).inv.app _ x).val = (ι Φ b).app _ x := by
    rw [← fiberIso_inv_ι, NatTrans.comp_app_apply]
    rfl
  obtain ⟨x, hx⟩ := exists_ι_app_eq (s.app (op ⦋0⦌) (nerveEquiv.symm b))
    (b := b) ((π_app _).symm.trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app hs (op ⦋0⦌)) (nerveEquiv.symm b)))
  refine ⟨x, ?_, hx.symm⟩
  have h' : IsTerminalVertexOver (π Φ) ((fiberIso Φ b).inv.app _ x).val := by
    rw [hι, hx]
    exact hs' _
  exact (isTerminalVertex_iff_of_iso (fiberIso Φ b).symm x).1 h'.isTerminalVertex_fiber

/-- An edge between terminal objects of the fibres is coCartesian if the transport preserves
terminal objects. -/
theorem isCoCartesian_of_isTerminalVertex {b b' : B} (f : b ⟶ b') {x : (Φ.obj b) _⦋0⦌}
    {y : (Φ.obj b') _⦋0⦌} (hx : (Φ.obj b').IsTerminalVertex ((Φ.map f).app _ x))
    (hy : (Φ.obj b').IsTerminalVertex y)
    (e : (weightedNerve Φ).Edge ((ι Φ b).app _ x) ((ι Φ b').app _ y))
    (he : (e.map (π Φ)).edge = (nerve.edgeMk f).edge) : e.IsCoCartesian (π Φ) := by
  obtain ⟨⟨f', e'⟩, rfl⟩ := edgeEquiv.symm.surjective e
  rw [edgeEquiv_symm_apply] at he ⊢
  obtain rfl : f' = f := by
    have : ComposableArrows.mk₁ f' = .mk₁ f :=
      (edgeMk_edge_base f' e').symm.trans
        ((π_app _).symm.trans ((Edge.map_edge _ _).symm.trans he))
    exact eq_of_heq (congr_arg_heq (fun F : ComposableArrows B 1 ↦ F.map' 0 1) this)
  rw [isCoCartesian_edgeMk_iff]
  exact (hx.nonempty_invStruct hy e').some.isEquivalence

/-- A section of relatively terminal objects is coCartesian over the morphisms along which the
diagram preserves terminal objects. -/
theorem isCoCartesian_map_section {s : nerve B ⟶ weightedNerve Φ} (hs : s ≫ π Φ = 𝟙 _)
    (hs' : ∀ k : (nerve B) _⦋0⦌, IsTerminalVertexOver (π Φ) (s.app _ k)) {b b' : B} (f : b ⟶ b')
    (h : ∀ x, (Φ.obj b).IsTerminalVertex x → (Φ.obj b').IsTerminalVertex ((Φ.map f).app _ x)) :
    ((nerve.edgeMk f).map s).IsCoCartesian (π Φ) := by
  obtain ⟨x, hx, hx'⟩ := exists_isTerminalVertex_of_section hs hs' b
  obtain ⟨y, hy, hy'⟩ := exists_isTerminalVertex_of_section hs hs' b'
  exact (isCoCartesian_of_isTerminalVertex f (h x hx) hy
    (.ofEq ((nerve.edgeMk f).map s) hx' hy')
      (ConcreteCategory.congr_hom (NatTrans.congr_app hs (op ⦋1⦌)) _)).of_edge_eq rfl

end CategoryTheory.Functor.weightedNerve

end
