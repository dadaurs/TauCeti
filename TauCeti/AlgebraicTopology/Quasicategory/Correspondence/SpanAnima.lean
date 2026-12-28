/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.Endpoints
public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.Universal
public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.Span

/-!
# The anima of admissible spans

We use the interval diagram of the one-simplex for the span shape. Its two
outer vertices are fixed and the second leg must be admissible. The comparison
with the mapping space of correspondences uses the corresponding diagrams
parameterized by the right twisted arrows of a variable simplicial set.
-/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace SSet.corr

variable {K L C : SSet.{u}} {E : Set (C _⦋1⦌)} {n : SimplexCategory}

namespace spanAnima

/-- The outside vertices of the span shape. -/
def tip (j : Fin 2) : (shape.{u}.obj ⦋1⦌) _⦋0⦌ :=
  ComposableArrows.mk₀ (interval j j le_rfl)

/-- The apex of the span. -/
def apex : (shape.{u}.obj ⦋1⦌) _⦋0⦌ :=
  ComposableArrows.mk₀ (interval 0 1 (by decide))

lemma cases_vertex (z : (shape.{u}.obj ⦋1⦌) _⦋0⦌) :
    z = tip 0 ∨ z = tip 1 ∨ z = apex := by
  have h (z : Index.{u} ⦋1⦌) :
      z = interval (n := ⦋1⦌) 0 0 le_rfl ∨ z = interval (n := ⦋1⦌) 1 1 le_rfl ∨
        z = interval (n := ⦋1⦌) 0 1 (by decide) := by
    rcases z with ⟨⟨⟨i,j⟩, h⟩⟩
    fin_cases i <;> fin_cases j
    · exact .inl rfl
    · exact .inr (.inr rfl)
    · exact False.elim (by revert h; decide)
    · exact .inr (.inl rfl)
  rcases h (z.obj 0) with h | h | h
  · exact .inl (CategoryTheory.Functor.ext (fun i ↦ by rw [Fin.eq_zero i]; exact h)
      (fun _ _ _ ↦ Subsingleton.elim _ _))
  · exact .inr (.inl (CategoryTheory.Functor.ext (fun i ↦ by rw [Fin.eq_zero i]; exact h)
      (fun _ _ _ ↦ Subsingleton.elim _ _)))
  · exact .inr (.inr (CategoryTheory.Functor.ext (fun i ↦ by rw [Fin.eq_zero i]; exact h)
      (fun _ _ _ ↦ Subsingleton.elim _ _)))

instance : Mono (boundary.descOne (tip.{u} 0) (tip 1)) := by
  have h : boundary.descOne (tip.{u} 0) (tip 1) ≫ lower ⦋1⦌ = ∂Δ[1].ι := by
    apply boundary.hom_ext
    intro i
    rw [boundary.ι_descOne_assoc, boundary.ι_ι]
    fin_cases i
    · change const (tip 1) ≫ _ = stdSimplex.δ 0
      rw [const_comp, stdSimplex.δ_zero_eq_const]
      rfl
    · change const (tip 0) ≫ _ = stdSimplex.δ 1
      rw [const_comp, stdSimplex.δ_one_eq_const]
      rfl
  exact mono_of_mono_fac h

end spanAnima

open spanAnima

/-- The groupoid of spans with the specified endpoints and admissible right leg. -/
noncomputable abbrev spanAnima (E : Set (C _⦋1⦌)) (x y : C _⦋0⦌) : SSet.{u} :=
  diagramAnima (boundary.descOne (tip 0) (tip 1)) (boundary.descOne x y)
    (fun s ↦ yonedaEquiv (right ≫ s) ∈ E)

namespace spanAnima

/-- Regard a parameterized span as a single diagram on twisted arrows. -/
def raw (s : shape.obj ⦋1⦌ ⊗ twistedArrow.obj K ⟶ C) :
    twistedArrow.obj (Δ[1] ⊗ K) ⟶ C :=
  twistedArrowIso.hom.app ⦋1⦌ ▷ twistedArrow.obj K ≫ s

/-- Reindex a parameterized correspondence on the interval shape. -/
def family (p : Δ[1] ⊗ K ⟶ corr C E) : shape.obj ⦋1⦌ ⊗ twistedArrow.obj K ⟶ C :=
  twistedArrowIso.inv.app ⦋1⦌ ▷ _ ≫ toTwistedArrow p

lemma raw_family (p : Δ[1] ⊗ K ⟶ corr C E) : raw (family p) = toTwistedArrow p := by
  unfold raw family
  erw [← comp_whiskerRight_assoc, Iso.hom_inv_id_app, id_whiskerRight, Category.id_comp]

lemma family_precomp (p : Δ[1] ⊗ K ⟶ corr C E) (f : L ⟶ K) :
    family (Δ[1] ◁ f ≫ p) = shape.obj ⦋1⦌ ◁ twistedArrow.map f ≫ family p := by
  unfold family
  ext n x
  rfl

/-- Reindex a simplex by nested intervals. -/
def run (x : K.obj (op n)) : shape.obj n ⟶ twistedArrow.obj K :=
  twistedArrowIso.inv.app n ≫ twistedArrow.map (yonedaEquiv.symm x)

lemma diagram_raw (s : shape.obj ⦋1⦌ ⊗ twistedArrow.obj K ⟶ C) (f : n ⟶ ⦋1⦌)
    (x : K.obj (op n)) :
    diagram (raw s) (stdSimplex.objEquiv.symm f, x) =
      lift (shape.map f) (run x) ≫ s := by
  have h := twistedArrowIso.inv.naturality f
  have w : shape.map f = twistedArrowIso.inv.app n ≫
      twistedArrow.map (stdSimplex.map f) ≫ twistedArrowIso.hom.app ⦋1⦌ := by
    rw [← Category.assoc, ← Functor.comp_map, ← h, Category.assoc, Iso.inv_hom_id_app,
      Category.comp_id]
  rw [w]
  ext m z
  rfl

lemma raw_injective :
    Function.Injective (raw (K := K) (C := C)) := by
  intro s t h
  have h' := (twistedArrowIso.inv.app ⦋1⦌ ▷ twistedArrow.obj K) ≫= h
  unfold raw at h'
  erw [← comp_whiskerRight_assoc, Iso.inv_hom_id_app, id_whiskerRight,
    Category.id_comp, ← comp_whiskerRight_assoc, Iso.inv_hom_id_app,
    id_whiskerRight, Category.id_comp] at h'
  exact h'

lemma toTwistedArrow_const (x : (corr C E) _⦋0⦌) :
    toTwistedArrow (const (X := K) x) = const (obj x) := by
  ext n k
  change (shape.map (SimplexCategory.const (Double.ord n.unop) ⦋0⦌ 0) ≫ x.val).app n _ = _
  rw [val_eq_const, comp_const]
  rfl

lemma raw_tip (s : shape.obj ⦋1⦌ ⊗ twistedArrow.obj K ⟶ C) (j : Fin 2) :
    twistedArrow.map (lift (const (stdSimplex.obj₀Equiv.symm j)) (𝟙 K)) ≫ raw s =
      lift (const (tip j)) (𝟙 _) ≫ s := by
  ext n x
  rfl

lemma at_tip_iff (p : Δ[1] ⊗ K ⟶ corr C E) (x : (corr C E) _⦋0⦌) (j : Fin 2) :
    lift (const (stdSimplex.obj₀Equiv.symm j)) (𝟙 K) ≫ p = const x ↔
    lift (const (tip j)) (𝟙 _) ≫ family p = const (obj x) := by
  rw [← raw_tip, raw_family, ← toTwistedArrow_precomp, ← toTwistedArrow_const]
  exact ⟨congrArg toTwistedArrow, fun h ↦
    (homEquiv K C E).injective (Subtype.ext h)⟩

/-- The family conditions for the anima of spans. -/
abbrev IsFamily (E : Set (C _⦋1⦌)) (x y : C _⦋0⦌)
    (s : shape.obj ⦋1⦌ ⊗ K ⟶ C) : Prop :=
  diagramAnima.IsFamily (boundary.descOne (tip 0) (tip 1)) (boundary.descOne x y)
    (fun f ↦ yonedaEquiv (right ≫ f) ∈ E) s

end spanAnima

end SSet.corr
