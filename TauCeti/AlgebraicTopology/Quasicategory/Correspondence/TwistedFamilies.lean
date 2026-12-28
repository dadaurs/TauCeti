/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.DiagramTransport

/-!
# Twisting families of correspondences

Passing to twisted arrows takes a family over a Kan parameter to an
invertible family of admissible diagrams. To check the object condition,
move each vertex of the twisted parameter to a degenerate edge.
-/

@[expose] public section

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace SSet.corr

variable {A X K L C : SSet.{u}} {E : Set (C _⦋1⦌)}

lemma toTwistedArrow_injective :
    Function.Injective (toTwistedArrow (X := X) (C := C) (E := E)) :=
  fun _ _ h ↦ (homEquiv X C E).injective (Subtype.ext h)

lemma twistedArrow_const (x : X _⦋0⦌) :
    twistedArrow.map (const x : K ⟶ X) =
      const (show (twistedArrow.obj X) _⦋0⦌ from X.σ 0 x) := by
  ext n k
  change X.map (SimplexCategory.const (Double.ord n.unop) ⦋0⦌ 0).op x =
    X.map (Double.map (SimplexCategory.const n.unop ⦋0⦌ 0)).op
      (X.map (SimplexCategory.σ 0).op x)
  erw [← ConcreteCategory.comp_apply, ← X.map_comp, ← op_comp]
  congr 3
  exact Subsingleton.elim _ _

namespace relative

private abbrev step : ⦋3⦌ ⟶ ⦋1⦌ := SimplexCategory.σ 0 ≫ SimplexCategory.σ 0

private lemma exists_step (v : (twistedArrow.obj K) _⦋0⦌) :
    ∃ k : K _⦋0⦌, Nonempty (Homotopy (const v : X ⟶ twistedArrow.obj K)
      (const (show (twistedArrow.obj K) _⦋0⦌ from K.σ 0 k))) := by
  let e : (twistedArrow.obj K) _⦋1⦌ := K.map step.op v
  have h₀ : (twistedArrow.obj K).δ 1 e = v := by
    change K.map (Double.map (SimplexCategory.δ (n := 0) 1)).op (K.map step.op v) = v
    have h : Double.map (SimplexCategory.δ (n := 0) 1) ≫ step = 𝟙 ⦋1⦌ := by
      ext i : 3
      fin_cases i <;> rfl
    erw [← ConcreteCategory.comp_apply, ← K.map_comp, ← op_comp, h, op_id, K.map_id]
    rfl
  have h₁ : (twistedArrow.obj K).δ 0 e = K.σ 0 (K.δ 1 v) := by
    change K.map (Double.map (SimplexCategory.δ (n := 0) 0)).op (K.map step.op v) =
      K.map (SimplexCategory.σ 0).op (K.map (SimplexCategory.δ (n := 0) 1).op v)
    have h : Double.map (SimplexCategory.δ (n := 0) 0) ≫ step =
        SimplexCategory.σ 0 ≫ SimplexCategory.δ (n := 0) 1 := by
      ext i : 3
      fin_cases i <;> rfl
    erw [← ConcreteCategory.comp_apply, ← K.map_comp, ← op_comp, h, op_comp, K.map_comp]
    rfl
  refine ⟨K.δ 1 v, ⟨.mk' (snd _ _ ≫ yonedaEquiv.symm e) ?_ ?_⟩⟩
  · rw [ι₀_snd_assoc, const_comp, ← h₀]
    rw [yonedaEquiv_symm_app]
    rw [show stdSimplex.objEquiv.{u} (stdSimplex.obj₀Equiv.symm 0) =
      SimplexCategory.δ (n := 0) 1 by ext i : 3; fin_cases i; rfl]
    rfl
  · rw [ι₁_snd_assoc, const_comp, ← h₁]
    rw [yonedaEquiv_symm_app]
    rw [show stdSimplex.objEquiv.{u} (stdSimplex.obj₀Equiv.symm 1) =
      SimplexCategory.δ (n := 0) 0 by ext i : 3; fin_cases i; rfl]
    rfl

/-- Twisted arrows commute with the parameter product. -/
def twist (s : X ⊗ K ⟶ corr C E) : twistedArrow.obj X ⊗ twistedArrow.obj K ⟶ C :=
  toTwistedArrow s

lemma twist_precomp (s : X ⊗ K ⟶ corr C E) (g : L ⟶ K) :
    twist (X ◁ g ≫ s) = twistedArrow.obj X ◁ twistedArrow.map g ≫ twist s := rfl

lemma twist_vertex (s : X ⊗ K ⟶ corr C E) (k : K _⦋0⦌) :
    toTwistedArrow (lift (𝟙 X) (const k) ≫ s) =
      lift (𝟙 _) (const (show (twistedArrow.obj K) _⦋0⦌ from K.σ 0 k)) ≫ twist s := by
  rw [← twistedArrow_const]
  rfl

variable [Quasicategory C] {i : A ⟶ X} {a : A ⟶ corr C E}
  {W : Set ((twistedArrow.obj X) _⦋1⦌)}

lemma twist_invertible [KanComplex K] (s : X ⊗ K ⟶ corr C E)
    (b : (twistedArrow.obj X) _⦋0⦌) (k : (twistedArrow.obj K) _⦋1⦌) :
    (Edge.mk' ((twist s).app _ ((const b).app _ k, k))).IsEquivalence :=
  (range_le_core_iff _).1 (ordinalSubdivision.range_le_core double
    (lift (const b) (𝟙 (twistedArrow.obj K)) ≫ twist s)) k

lemma twist_isFamily [KanComplex K] (hE : IsGeometricSetup C E) {s : X ⊗ K ⟶ corr C E}
    (h : diagramAnima.IsFamily i a (fun f ↦ Inverts W (toTwistedArrow f)) s) :
    diagramAnima.IsFamily (twistedArrow.map i) (toTwistedArrow a)
      (fun f ↦ IsAdmissible E f ∧ Inverts W f) (twist s) := by
  refine ⟨congrArg toTwistedArrow h.fixed, ?_, twist_invertible s⟩
  intro v
  obtain ⟨k, ⟨H⟩⟩ := exists_step (X := twistedArrow.obj X) v
  obtain ⟨T, hT⟩ := Homotopy.exists_isCartesian_lift (twist_invertible s) (𝟙 _) H
  refine ⟨IsAdmissible.of_isCartesian hE hT ?_, Inverts.of_isCartesian hT ?_⟩
  · rw [← twist_vertex]
    exact isAdmissible_toTwistedArrow _
  · rw [← twist_vertex]
    exact h.objects k

end relative

end SSet.corr
