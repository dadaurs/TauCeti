/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Fiber
public import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence
import TauCeti.AlgebraicTopology.SimplicialSet.Horn

/-!
# Weak homotopy equivalences between fibres, and opposites

The opposite of a weak homotopy equivalence of simplicial sets is a weak homotopy equivalence
(`SSet.IsWeakHomotopyEquivalence.op`). We apply this to the maps of fibres induced by a commutative
square: they are weak homotopy equivalences for the opposite square if they are for the given one
(`SSet.fiber.isWeakHomotopyEquivalence_mapOfCommSq_op`), and isomorphisms if the square is a
pullback (`SSet.fiber.isIso_mapOfCommSq`).
-/

public section

universe u

open CategoryTheory Limits Simplicial

namespace SSet

variable {X Y X' Y' : SSet.{u}}

/-- The opposite of a weak homotopy equivalence is a weak homotopy equivalence. -/
theorem IsWeakHomotopyEquivalence.op (f : X ⟶ Y) [IsWeakHomotopyEquivalence f] :
    IsWeakHomotopyEquivalence (opFunctor.map f) := by
  rw [isWeakHomotopyEquivalence_iff_homotopy]
  intro Z _
  have : KanComplex Z.op := (kanComplex_op_iff _).2 inferInstance
  let e : Z.op.op ≅ Z := opFunctorCompOpFunctorIso.app Z
  have key {W : SSet.{u}} (g : W.op ⟶ Z) : ∃ g' : W ⟶ Z.op, opFunctor.map g' ≫ e.hom = g :=
    ⟨opFunctor.preimage (g ≫ e.inv), by simp⟩
  refine ⟨fun g ↦ ?_, fun h h' ⟨H⟩ ↦ ?_⟩
  · obtain ⟨g', rfl⟩ := key g
    obtain ⟨h, ⟨H⟩⟩ := exists_homotopy f g'
    obtain ⟨H'⟩ := H.nonempty_symm
    refine ⟨opFunctor.map h ≫ e.hom, ⟨?_⟩⟩
    have := H'.op.postcomp e.hom
    rwa [Functor.map_comp, Category.assoc] at this
  · obtain ⟨a, rfl⟩ := key h
    obtain ⟨b, rfl⟩ := key h'
    have h₁ (c : Y ⟶ Z.op) : opFunctor.map (opFunctor.map f ≫ opFunctor.map c ≫ e.hom) =
          (opFunctorCompOpFunctorIso.app X).hom ≫ f ≫ c := rfl
    obtain ⟨H'⟩ := H.op.nonempty_symm
    rw [h₁, h₁] at H'
    have H₂ := H'.precomp (opFunctorCompOpFunctorIso.app X).inv
    rw [Iso.inv_hom_id_assoc, Iso.inv_hom_id_assoc] at H₂
    obtain ⟨H₃⟩ := nonempty_homotopy f ⟨H₂⟩
    obtain ⟨H₄⟩ := H₃.nonempty_symm
    exact ⟨H₄.op.postcomp e.hom⟩

namespace fiber

variable {t : X ⟶ X'} {q : X ⟶ Y} {q' : X' ⟶ Y'} {b : Y ⟶ Y'}

/-- The map of fibres induced by a pullback square is an isomorphism. -/
lemma isIso_mapOfCommSq (sq : IsPullback t q q' b) (y : Y _⦋0⦌) :
    IsIso (mapOfCommSq sq.toCommSq y) := by
  have h := (fiber.isPullback q y).paste_horiz sq
  rw [const_comp] at h
  let e := h.isoIsPullback _ _ (fiber.isPullback q' (b.app _ y))
  have : mapOfCommSq sq.toCommSq y = e.hom := by
    rw [← cancel_mono (fiber q' (b.app _ y)).ι, mapOfCommSq_ι]
    exact (IsPullback.isoIsPullback_hom_fst _ _ _ _).symm
  rw [this]
  infer_instance

/-- If a commutative square induces a weak homotopy equivalence of fibres, then so does its
opposite. -/
lemma isWeakHomotopyEquivalence_mapOfCommSq_op (sq : CommSq t q q' b) (y : Y _⦋0⦌)
    (h : IsWeakHomotopyEquivalence (mapOfCommSq sq y)) :
    IsWeakHomotopyEquivalence (mapOfCommSq (sq.map opFunctor) (Y.opObjEquiv.symm y)) := by
  let a : (fiber q y : SSet).op ≅ (fiber (opFunctor.map q) (Y.opObjEquiv.symm y) : SSet) :=
    Subcomplex.opIso _ ≪≫ Subcomplex.eqToIso (fiber_opFunctor_map q y).symm
  let b' : (fiber q' (b.app _ y) : SSet).op ≅
      (fiber (opFunctor.map q') (Y'.opObjEquiv.symm (b.app _ y)) : SSet) :=
    Subcomplex.opIso _ ≪≫ Subcomplex.eqToIso (fiber_opFunctor_map q' (b.app _ y)).symm
  have ha : a.hom ≫ (fiber _ _).ι = opFunctor.map (fiber q y).ι := by simp [a]
  have hb : b'.hom ≫ (fiber _ _).ι = opFunctor.map (fiber q' (b.app _ y)).ι := by simp [b']
  have := IsWeakHomotopyEquivalence.op (mapOfCommSq sq y)
  have hc : a.hom ≫ mapOfCommSq (sq.map opFunctor) (Y.opObjEquiv.symm y) =
      opFunctor.map (mapOfCommSq sq y) ≫ b'.hom := by
    refine (cancel_mono (Subcomplex.ι _)).1 (Eq.trans ?_
      ((Category.assoc _ _ _).trans (opFunctor.map (mapOfCommSq sq y) ≫= hb)).symm)
    rw [Category.assoc, mapOfCommSq_ι, reassoc_of% ha, ← Functor.map_comp]
    exact congrArg opFunctor.map (mapOfCommSq_ι sq y).symm
  have : IsWeakHomotopyEquivalence
      (a.hom ≫ mapOfCommSq (sq.map opFunctor) (Y.opObjEquiv.symm y)) :=
    (congrArg IsWeakHomotopyEquivalence hc).mpr
      (.comp (opFunctor.map (mapOfCommSq sq y)) b'.hom)
  exact .of_precomp a.hom _

end fiber

end SSet
