/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.Reassembly

/-!
# The relative universal property of correspondences on mapping anima

Let X be any simplicial set. Prescribe a correspondence diagram on a
subcomplex A and mark any collection of edges in the twisted arrows of X.
The anima of admissible diagrams on the twisted arrows with these boundary
values, inverting the marked edges, maps by a weak equivalence to the
corresponding anima of diagrams X → Corr(C,E).

The comparison is constructed by representing the functor of twisted
families and using the first projection of the twisted arrow object.
-/

@[expose] public section

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace SSet.corr.relative

variable {A X K L C : SSet.{u}} {E : Set (C _⦋1⦌)} [Quasicategory C]
  (hE : IsGeometricSetup C E) (i : A ⟶ X) [Mono i] (a : A ⟶ corr C E)
  (W : Set ((twistedArrow.obj X) _⦋1⦌))

include hE in
lemma isFamily (f : K ⟶ source i a W) [Quasicategory (corr C E)] :
    diagramAnima.IsFamily (twistedArrow.map i) (toTwistedArrow a)
      (fun p ↦ IsAdmissible E p ∧ Inverts W p)
      (twist (diagramAnima.homEquiv _ _ _ f).val) := by
  let s := diagramAnima.homEquiv _ _ _ (𝟙 (source i a W))
  let v := diagramAnima.homEquiv
    (K := twistedArrow.obj (source i a W)) (X := twistedArrow.obj X)
    (A := twistedArrow.obj A) (C := C)
    (i := twistedArrow.map i) (a := toTwistedArrow a)
    (P := fun p ↦ IsAdmissible E p ∧ Inverts W p)
  let t := v.symm ⟨twist s.val, twist_isFamily hE s.property⟩
  have ht : (v t).val = twist s.val := congrArg Subtype.val (v.apply_symm_apply _)
  have h := (diagramAnima.homEquiv _ _ _ (twistedArrow.map f ≫ t)).property
  dsimp only [v, t, s] at ht
  rw [diagramAnima.homEquiv_comp, ht, ← twist_precomp, ← diagramAnima.homEquiv_comp,
    Category.comp_id] at h
  exact h

/-- Exact representation on all test objects, including non-Kan parameters. -/
noncomputable def homEquiv (hE : IsGeometricSetup C E) (K : SSet.{u}) :
    (K ⟶ source i a W) ≃ (twistedArrow.obj K ⟶ target i a W) := by
  have := quasicategory hE
  refine (Equiv.ofBijective
    (fun f : K ⟶ source i a W ↦ ⟨_, isFamily hE i a W f⟩) ?_).trans
      (diagramAnima.homEquiv _ _ _).symm
  constructor
  · intro f g h
    apply (diagramAnima.homEquiv _ _ _).injective
    apply Subtype.ext
    exact toTwistedArrow_injective (congrArg Subtype.val h)
  · intro s
    obtain ⟨g, rfl⟩ := (diagramAnima.homEquiv _ _ _).surjective s
    let p := ofTwistedArrow _ (admissible_raw hE g)
    have hp : twist p = (diagramAnima.homEquiv _ _ _ g).val :=
      toTwistedArrow_ofTwistedArrow _ _
    have h := (diagramAnima.homEquiv _ _ _ g).property
    rw [← hp] at h
    let t := diagramAnima.homEquiv i a (fun p ↦ Inverts W (toTwistedArrow p)) (K := K)
    refine ⟨t.symm ⟨p, isFamily_of_twist hE h⟩, Subtype.ext ?_⟩
    change twist (t (t.symm _)).val = _
    rw [Equiv.apply_symm_apply]
    exact hp

include hE in
lemma homEquiv_apply [Quasicategory (corr C E)] (p : K ⟶ source i a W) :
    (diagramAnima.homEquiv _ _ _ (homEquiv i a W hE K p)).val =
      twist (diagramAnima.homEquiv _ _ _ p).val := by
  simp only [homEquiv, Equiv.trans_apply, Equiv.apply_symm_apply]
  rfl

include hE in
lemma homEquiv_naturality (g : L ⟶ K) (p : K ⟶ source i a W) :
    homEquiv i a W hE L (g ≫ p) = twistedArrow.map g ≫ homEquiv i a W hE K p := by
  have := quasicategory hE
  apply (diagramAnima.homEquiv _ _ _).injective
  apply Subtype.ext
  rw [homEquiv_apply, diagramAnima.homEquiv_comp, twist_precomp,
    diagramAnima.homEquiv_comp, homEquiv_apply]

/-- Assemble an admissible diagram on twisted arrows into correspondences. -/
noncomputable def comparison (hE : IsGeometricSetup C E) :
    target i a W ⟶ source i a W :=
  (homEquiv i a W hE _).symm (twistedArrowProjection.app _)

include hE in
/-- Relative mapping anima of correspondences classify admissible diagrams. -/
theorem isWeakHomotopyEquivalence_comparison :
    IsWeakHomotopyEquivalence (comparison i a W hE) :=
  ordinalSubdivision.isWeakHomotopyEquivalence_comparison firstHalf
    twistedArrow_stdSimplex_isWeaklyContractible (homEquiv i a W hE)
    (fun g f ↦ homEquiv_naturality hE i a W g f)

include hE in
theorem exists_homotopy_inverse :
    ∃ r : source i a W ⟶ target i a W,
      Nonempty (Homotopy (comparison i a W hE ≫ r) (𝟙 _)) ∧
      Nonempty (Homotopy (r ≫ comparison i a W hE) (𝟙 _)) := by
  have := quasicategory hE
  exact (isWeakHomotopyEquivalence_iff_exists_homotopy_inverse _).1
    (isWeakHomotopyEquivalence_comparison hE i a W)

end SSet.corr.relative
