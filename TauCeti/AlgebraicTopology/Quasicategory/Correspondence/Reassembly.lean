/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.TwistedFamilies

/-!
# Assembling a family of correspondences over an arbitrary parameter

On a single interval poset one can homotope the parameter map into
the diagram anima to a constant. The induced transformation of diagrams
is Cartesian, so the original interval diagram is admissible. The
resulting correspondence family is invertible in the parameter direction.
-/

@[expose] public section

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace SSet.corr.relative

open spanAnima (run)

variable {A X K C : SSet.{u}} {E : Set (C _⦋1⦌)} {n : SimplexCategory}

instance mono_twistedArrow_map (i : A ⟶ X) [Mono i] : Mono (twistedArrow.map i) := by
  rw [NatTrans.mono_iff_mono_app]
  intro m
  exact (NatTrans.mono_iff_mono_app i).1 inferInstance (double.op.obj m)

/-- Read a diagram on the product as a map on twisted arrows. -/
def raw (s : twistedArrow.obj X ⊗ twistedArrow.obj K ⟶ C) :
    twistedArrow.obj (X ⊗ K) ⟶ C := s

lemma diagram_raw (s : twistedArrow.obj X ⊗ twistedArrow.obj K ⟶ C)
    (x : X.obj (op n)) (k : K.obj (op n)) :
    diagram (raw s) (x, k) = lift (run x) (run k) ≫ s := rfl

lemma run_const (x : X _⦋0⦌) (k : K.obj (op n)) :
    run ((const x).app _ k) = const (show (twistedArrow.obj X) _⦋0⦌ from X.σ 0 x) := by
  unfold spanAnima.run
  rw [← yonedaEquiv_symm_comp, comp_const, twistedArrow_const, comp_const]

/-- Diagrams with fixed boundary and marked edges in correspondences. -/
noncomputable abbrev source (i : A ⟶ X) (a : A ⟶ corr C E)
    (W : Set ((twistedArrow.obj X) _⦋1⦌)) :=
  diagramAnima i a (fun f ↦ Inverts W (toTwistedArrow f))

/-- Admissible diagrams on right twisted arrows with fixed boundary and marked edges. -/
noncomputable abbrev target (i : A ⟶ X) (a : A ⟶ corr C E)
    (W : Set ((twistedArrow.obj X) _⦋1⦌)) :=
  diagramAnima (twistedArrow.map i) (toTwistedArrow a)
    (fun f ↦ IsAdmissible E f ∧ Inverts W f)

variable [Quasicategory C] {i : A ⟶ X} {a : A ⟶ corr C E}
  {W : Set ((twistedArrow.obj X) _⦋1⦌)}

theorem admissible_raw [Mono i] (hE : IsGeometricSetup C E)
    (g : twistedArrow.obj K ⟶ target i a W) :
    IsAdmissible E (raw (diagramAnima.homEquiv _ _ _ g).val) := by
  let s := diagramAnima.homEquiv _ _ _ (𝟙 (target i a W))
  intro n x
  obtain ⟨x, k⟩ := x
  have hn : IsWeaklyContractible (shape.obj n) :=
    (isWeaklyContractible_iff_of_isWeakHomotopyEquivalence
      (twistedArrowIso.hom.app n)).1 (twistedArrow_stdSimplex_isWeaklyContractible n.len)
  obtain ⟨z, ⟨H⟩⟩ := IsWeaklyContractible.exists_homotopy_const (run k ≫ g)
  obtain ⟨H'⟩ := H.nonempty_symm
  obtain ⟨T, hT⟩ := Homotopy.exists_isCartesian_lift s.property.invertible (run x) H'
  rw [diagram_raw, ← Category.comp_id g, diagramAnima.homEquiv_comp, lift_whiskerLeft_assoc]
  apply IsSimplex.of_isCartesian hE hT
  have ht := (s.property.objects z).1 n x
  change IsSimplex E (run x ≫ lift (𝟙 _) (const z) ≫ s.val) at ht
  rwa [comp_lift_assoc, Category.comp_id, comp_const] at ht

theorem isFamily_of_twist (hE : IsGeometricSetup C E) {p : X ⊗ K ⟶ corr C E}
    (h : diagramAnima.IsFamily (twistedArrow.map i) (toTwistedArrow a)
      (fun f ↦ IsAdmissible E f ∧ Inverts W f) (twist p)) :
    diagramAnima.IsFamily i a (fun f ↦ Inverts W (toTwistedArrow f)) p := by
  refine ⟨toTwistedArrow_injective h.fixed, ?_, ?_⟩
  · intro k
    rw [twist_vertex]
    exact (h.objects _).2
  intro x k
  have hw (e : Δ[1] ⟶ shape.obj ⦋1⦌) :
      (Edge.mk' (yonedaEquiv (e ≫ (p.app _ ((const x).app _ k, k)).val))).IsEquivalence := by
    rw [← diagram_toTwistedArrow]
    change (Edge.mk' (yonedaEquiv (e ≫
      diagram (raw (twist p)) ((const x).app _ k, k)))).IsEquivalence
    rw [diagram_raw, run_const, comp_lift_assoc, comp_const]
    exact h.invertible _ (yonedaEquiv (e ≫ run k))
  exact isEquivalence_of_legs hE _ (hw left) (hw right)

end SSet.corr.relative
