/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.RelativeComparison
public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.FactorizationShape
public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.DiagramReindex

/-!
# Contractibility of the space of factorizations

Fix a span s. Consider triangles of correspondences with long edge s,
first short edge having invertible right leg and second short edge
having invertible left leg. Their relative diagram anima is contractible.
We use the relative mapping comparison with the pair of marked edges at
the middle vertex, then contract the interval diagram relative to s.
-/

@[expose] public section

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace SSet.corr

variable {C : SSet.{u}} {E : Set (C _⦋1⦌)} {n : ℕ}

lemma diagram_id (g : twistedArrow.obj Δ[n] ⟶ C) :
    diagram g (yonedaEquiv (𝟙 _)) = twistedArrowIso.inv.app ⦋n⦌ ≫ g := by
  erw [diagram, Equiv.symm_apply_apply, twistedArrow.map_id, Category.id_comp]

lemma twistedArrowIso_inv_toTwistedArrow (f : Δ[n] ⟶ corr C E) :
    twistedArrowIso.inv.app ⦋n⦌ ≫ toTwistedArrow f = (yonedaEquiv f).val := by
  rw [← diagram_id, diagram_toTwistedArrow, ← yonedaEquiv_comp, Category.id_comp]

lemma isAdmissible_stdSimplex_iff (g : twistedArrow.obj Δ[n] ⟶ C) :
    IsAdmissible E g ↔ IsSimplex E (twistedArrowIso.inv.app ⦋n⦌ ≫ g) := by
  constructor
  · intro h
    rw [← diagram_id]
    exact h _ _
  · intro h m x
    obtain ⟨θ, rfl⟩ := stdSimplex.objEquiv.symm.surjective x
    have hw : diagram g (stdSimplex.objEquiv.symm θ) =
        shape.map θ ≫ twistedArrowIso.inv.app ⦋n⦌ ≫ g := by
      rw [← Category.assoc, twistedArrowIso.inv.naturality, Category.assoc]
      rfl
    rw [hw]
    exact h.precomp θ

namespace factorization

/-- The first short span comes from the contravariant class and the
second from the covariant class, allowing equivalent representatives. -/
def HasLegs (t : (corr C E) _⦋2⦌) : Prop :=
  (Edge.mk' (sndLeg ((corr C E).δ 2 t))).IsEquivalence ∧
  (Edge.mk' (fstLeg ((corr C E).δ 0 t))).IsEquivalence

lemma hasLegs_iff (t : (corr C E) _⦋2⦌) :
    HasLegs t ↔ Inverts marked t.val := by
  rw [HasLegs, inverts_iff, ← edgeFst_one, ← edgeSnd_one,
    Edge.isEquivalence_mk'_edge_iff, Edge.isEquivalence_mk'_edge_iff]
  rfl

/-- The same markings in the twisted arrows of the standard two-simplex. -/
noncomputable def marks : Set ((twistedArrow.{u}.obj Δ[2]) _⦋1⦌) :=
  (twistedArrowIso.inv.app ⦋2⦌).app (op ⦋1⦌) '' marked

lemma inverts_marks (f : twistedArrow.obj Δ[2] ⟶ C) :
    Inverts marks f ↔ Inverts marked (twistedArrowIso.inv.app ⦋2⦌ ≫ f) := by
  simp only [Inverts, marks, Set.forall_mem_image]
  rfl

variable (s : (corr C E) _⦋1⦌)

/-- The anima of factorizations of a correspondence. -/
noncomputable abbrev anima :=
  diagramAnima (stdSimplex.δ 1 : Δ[1] ⟶ Δ[2]) (yonedaEquiv.symm s)
    (fun f ↦ HasLegs (yonedaEquiv f))

/-- The actual triangles at the vertices. -/
noncomputable def obj₀Equiv :
    (anima s) _⦋0⦌ ≃ {t : (corr C E) _⦋2⦌ // (corr C E).δ 1 t = s ∧ HasLegs t} :=
  (diagramAnima.obj₀Equiv _ _ _).trans (yonedaEquiv.subtypeEquiv fun f ↦ by
    rw [← stdSimplex.yonedaEquiv_δ_comp, Equiv.eq_symm_apply])

lemma anima_eq_source :
    anima s = relative.source (stdSimplex.δ 1 : Δ[1] ⟶ Δ[2]) (yonedaEquiv.symm s) marks := by
  apply congrArg (diagramAnima _ _)
  funext f
  exact propext ((hasLegs_iff _).trans (by rw [inverts_marks, twistedArrowIso_inv_toTwistedArrow]))

/-- Change from twisted arrows to the explicit interval shape, with its marked edges. -/
noncomputable def targetIso [Quasicategory C] :
    relative.target (stdSimplex.δ 1 : Δ[1] ⟶ Δ[2]) (yonedaEquiv.symm s) marks ≅
      diagramAnima long s.val (fun f ↦ IsSimplex E f ∧ Inverts marked f) :=
  diagramAnima.reindexIso (twistedArrowIso.symm.app ⦋2⦌) (twistedArrowIso.symm.app ⦋1⦌)
    (twistedArrowIso.inv.naturality (SimplexCategory.δ 1))
    (by
      change twistedArrowIso.inv.app ⦋1⦌ ≫ toTwistedArrow (yonedaEquiv.symm s) = _
      rw [twistedArrowIso_inv_toTwistedArrow, Equiv.apply_symm_apply])
    (fun f ↦ and_congr (isAdmissible_stdSimplex_iff _) (inverts_marks _))

/-- Every correspondence factors into a pullback followed by an admissible
pushforward, uniquely up to contractible choice. -/
theorem isWeaklyContractible [Quasicategory C] (hE : IsGeometricSetup C E) :
    IsWeaklyContractible (anima s) := by
  rw [anima_eq_source]
  have := relative.isWeakHomotopyEquivalence_comparison hE
    (stdSimplex.δ 1 : Δ[1] ⟶ Δ[2]) (yonedaEquiv.symm s) marks
  apply (isWeaklyContractible_iff_of_isWeakHomotopyEquivalence
    (relative.comparison _ _ _ hE)).mp
  have := isWeaklyContractible_shape s
  exact IsWeaklyContractible.of_iso (targetIso s).symm

end factorization

end SSet.corr
