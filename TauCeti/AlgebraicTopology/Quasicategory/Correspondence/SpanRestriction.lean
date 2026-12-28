/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.SpanTransport

/-!
# Restricting a correspondence family to spans

To see the right leg at a fixed vertex of the twisted parameter, test a
two-simplex with projections 011 and 001. On its first horizontal edge the
parameter is constant as a twisted arrow.
-/

public section

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace SSet.corr.spanAnima

variable {K C : SSet.{u}} {E : Set (C _⦋1⦌)} {x y : C _⦋0⦌}

private abbrev i : ⦋1⦌ ⟶ ⦋2⦌ := SimplexCategory.δ 2
private abbrev r : Double.ord ⦋1⦌ ⟶ ⦋2⦌ := SimplexCategory.σ 2
private abbrev f : ⦋2⦌ ⟶ ⦋1⦌ := SimplexCategory.σ 1
private abbrev g : ⦋2⦌ ⟶ ⦋1⦌ := SimplexCategory.σ 0

private lemma right_chain :
    yonedaEquiv (horizontal.{u} i 2 (by decide)) = Double.chain (m := ⦋1⦌) r := by
  apply CategoryTheory.Functor.ext _ (fun _ _ _ ↦ Subsingleton.elim _ _)
  intro j
  fin_cases j <;> rfl

private lemma right_image :
    Double.chain.{u} (m := ⦋1⦌) (r ≫ f) = yonedaEquiv right := by
  apply CategoryTheory.Functor.ext _ (fun _ _ _ ↦ Subsingleton.elim _ _)
  intro j
  fin_cases j <;> rfl

private lemma const_image :
    r ≫ g = Double.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) := by
  apply Double.ext (m := ⦋1⦌) (n := Double.ord ⦋0⦌) <;> intro j <;> fin_cases j <;> rfl

private lemma right_projection (s : shape.obj ⦋1⦌ ⊗ twistedArrow.obj K ⟶ C)
    (k : (twistedArrow.obj K) _⦋0⦌) :
    (raw s).app (op ⦋1⦌)
      ((Δ[1] ⊗ K).map r.op (stdSimplex.objEquiv.symm f, K.map g.op k)) =
      yonedaEquiv (right ≫ lift (𝟙 _) (const k) ≫ s) := by
  change s.app _ (Double.chain (m := ⦋1⦌) (r ≫ f), K.map r.op (K.map g.op k)) = _
  erw [right_image, ← ConcreteCategory.comp_apply, ← K.map_comp, ← op_comp, const_image]
  rfl

lemma right_mem {s : shape.obj ⦋1⦌ ⊗ twistedArrow.obj K ⟶ C}
    (h : IsAdmissible E (raw s)) (k : (twistedArrow.obj K) _⦋0⦌) :
    yonedaEquiv (right ≫ lift (𝟙 _) (const k) ≫ s) ∈ E := by
  have w := (h ⦋2⦌ (stdSimplex.objEquiv.symm f, K.map g.op k)).mem i 2 (by decide)
  rw [yonedaEquiv_comp, right_chain] at w
  erw [diagram_chain (m := ⦋1⦌) _ _ r, right_projection] at w
  exact w

theorem of_admissible [Quasicategory C] {s : shape.obj ⦋1⦌ ⊗ twistedArrow.obj K ⟶ C}
    (h : IsAdmissible E (raw s))
    (hx : lift (const (tip 0)) (𝟙 _) ≫ s = const x)
    (hy : lift (const (tip 1)) (𝟙 _) ≫ s = const y) :
    IsFamily E x y s := by
  refine ⟨(descOne_whiskerRight_iff _ _ _ _ _).2 ⟨hx, hy⟩, right_mem h, ?_⟩
  intro z e
  rcases cases_vertex z with rfl | rfl | rfl
  · exact fixed_edge hx e
  · exact fixed_edge hy e
  · exact invertible_apex h hx hy e

end SSet.corr.spanAnima
