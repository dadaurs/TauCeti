/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.Functors
public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.MultinerveComparison
public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.Multigrid
public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.UnfurlingFiber
public import TauCeti.AlgebraicTopology.Quasicategory.Gluing.MultinerveAxis

/-!
# Correspondences given by multigrids in one direction

We compute the maps from the cartesian multinerve to correspondences on the multigrids which are
constant in all directions but one. An edge `e` of `C` defines the correspondences
`SSet.corr.covariantEdge`, with first leg an identity and second leg `e`, and
`SSet.corr.contravariantEdge`, with first leg `e` and second leg an identity.

## Main results

* `SSet.left_diagram_axisEdge_none`, `SSet.right_diagram_axisEdge_some_none`,
  `SSet.right_diagram_reversedAxisEdge`: the nontrivial legs of the spans in `corr C I` which
  `SSet.multigridTwistedArrow` assigns to a multigrid in one direction.
* `SSet.multinerveToCorr_axisEdge_none`, `SSet.multinerveToCorr_axisEdge_some_none`,
  `SSet.multinerveToCorr_reversedAxisEdge`: the correspondences given by a multigrid in one
  direction.
-/

@[expose] public section

universe u

open CategoryTheory Simplicial MonoidalCategory CategoryTheory.nerve TauCeti Opposite

namespace SSet

variable {C : SSet.{u}} [Quasicategory C] {P I E : Set (C _⦋1⦌)}

namespace corr

/-- The correspondence with first leg an identity and second leg a given edge. -/
def covariantEdge (hE : IsGeometricSetup C E) {e : C _⦋1⦌} (he : e ∈ E) : (corr C E) _⦋1⦌ :=
  (covariant E).app _ ⟨e, (hE.mem_wideSubcategory_one_iff e).2 he⟩

/-- The correspondence with first leg a given edge and second leg an identity. -/
def contravariantEdge (hE : IsGeometricSetup C E) (e : C _⦋1⦌) : (corr C E) _⦋1⦌ :=
  (contravariant hE).app _ (opObjEquiv.symm e)

lemma covariantEdge_val (hE : IsGeometricSetup C E) {e : C _⦋1⦌} (he : e ∈ E) :
    (covariantEdge hE he).val = lower _ ≫ yonedaEquiv.symm e := rfl

lemma contravariantEdge_val (hE : IsGeometricSetup C E) (e : C _⦋1⦌) :
    (contravariantEdge hE e).val = upper _ ≫ yonedaEquiv.symm e := rfl

lemma objEquiv_symm_val (hE : IsGeometricSetup C E) (x : C _⦋0⦌) :
    ((objEquiv hE).symm x).val = const x := rfl

lemma σ_objEquiv_symm_val (hE : IsGeometricSetup C E) (x : C _⦋0⦌) :
    ((corr C E).σ 0 ((objEquiv hE).symm x)).val = const x := rfl

lemma δ_covariantEdge (hE : IsGeometricSetup C E) {e : C _⦋1⦌} (he : e ∈ E) (a : Fin 2) :
    (corr C E).δ a (covariantEdge hE he) = (objEquiv hE).symm (C.δ a e) := by
  refine (objEquiv hE).injective ?_
  rw [Equiv.apply_symm_apply]
  refine (congrArg obj (SSet.δ_naturality_apply (covariant E) a _).symm).trans ?_
  exact obj_covariant _

lemma δ_contravariantEdge (hE : IsGeometricSetup C E) (e : C _⦋1⦌) (a : Fin 2) :
    (corr C E).δ a (contravariantEdge hE e) = (objEquiv hE).symm (C.δ a.rev e) := by
  refine (objEquiv hE).injective ?_
  rw [Equiv.apply_symm_apply]
  refine (congrArg obj (SSet.δ_naturality_apply (contravariant hE) a _).symm).trans ?_
  refine (obj_contravariant hE _).trans ?_
  change C.map (SimplexCategory.rev.map (SimplexCategory.δ a)).op e = _
  rw [SimplexCategory.rev_map_δ]
  rfl

end corr

open corr

section Twisted

variable {κ : Type u} [Finite κ] {F : κ → Set (C _⦋1⦌)}
  (h : ∀ i : Option (Option κ), IsBaseChangeStable (i.elim P fun j ↦ j.elim I F))
  (hI : IsGeometricSetup C I)

omit [Finite κ] in
/-- The direction of `P` is not reversed. -/
lemma none_notMem_reversed : (none : Option (Option κ)) ∉ some '' (some '' Set.univ) := by simp

omit [Finite κ] in
/-- The direction of `I` is not reversed. -/
lemma some_none_notMem_reversed :
    (some none : Option (Option κ)) ∉ some '' (some '' Set.univ) := by simp

omit [Finite κ] in
/-- The other directions are reversed. -/
lemma some_some_mem_reversed (k : κ) :
    (some (some k) : Option (Option κ)) ∈ some '' (some '' Set.univ) := by simp

/-- The constant multigrid at `x` is sent to the vertex `x`. -/
lemma base_multigridTwistedArrow_vertex (i : Option (Option κ)) (x : C _⦋0⦌) :
    base (multigridTwistedArrow P I F) (cartesianMultinerve.vertex h i x) =
      (objEquiv hI).symm x := by
  rw [base, diagram_multigridTwistedArrow]
  rfl

private lemma yonedaEquiv_comp_diagram_multigridTwistedArrow
    (t : (cartesianMultinerve C (fun i : Option (Option κ) ↦ i.elim P fun j ↦ j.elim I F)
      (some '' (some '' Set.univ))) _⦋1⦌) (l : Δ[1] ⟶ shape.obj ⦋1⦌) :
    (yonedaEquiv (l ≫ diagram (multigridTwistedArrow P I F) t)).val =
      corrIndexDiagram (yonedaEquiv (l ≫ intervalCorrDiagram κ ⦋1⦌)) ≫ t.val := by
  rw [diagram_multigridTwistedArrow]
  rfl

private lemma eq_of_forall_interval {n : ℕ} {f g : shape.{u}.obj ⦋1⦌ ⟶ Δ[n]}
    (hfg : ∀ (i j : Fin 2) (hij : i ≤ j),
      f.app (op ⦋0⦌) (ComposableArrows.mk₀ (interval (n := ⦋1⦌) i j hij)) =
        g.app (op ⦋0⦌) (ComposableArrows.mk₀ (interval (n := ⦋1⦌) i j hij))) : f = g := by
  rw [← cancel_mono (stdSimplex.isoNerve n).hom]
  refine hom_ext_of_preorder fun J ↦ ?_
  obtain ⟨J, rfl⟩ := nerveEquiv.symm.surjective J
  obtain ⟨⟨⟨i, j⟩, hij⟩⟩ := J
  exact congrArg (fun x ↦ nerveEquiv ((stdSimplex.isoNerve n).hom.app _ x)) (hfg i j hij)

omit [Quasicategory C] in
private lemma const_comp_yonedaEquiv_symm_one {A : SSet.{u}} (a : Fin 2) (e : C _⦋1⦌) :
    (const (stdSimplex.obj₀Equiv.symm a) : A ⟶ Δ[1]) ≫ yonedaEquiv.symm e =
      const (C.δ a.rev e) := by
  rw [const_comp]
  refine congrArg const ?_
  have : stdSimplex.obj₀Equiv.symm a = stdSimplex.objEquiv.symm (SimplexCategory.δ a.rev) := by
    refine stdSimplex.obj₀Equiv.injective ?_
    fin_cases a <;> rfl
  rw [this]
  rfl

/-- The first leg of the span given by an edge in the direction of `P`. -/
lemma left_diagram_axisEdge_none {e : C _⦋1⦌} (he : e ∈ P) :
    yonedaEquiv (left ≫ diagram (multigridTwistedArrow P I F)
      (cartesianMultinerve.axisEdge h none_notMem_reversed he)) = contravariantEdge hI e := by
  refine Subtype.ext ((yonedaEquiv_comp_diagram_multigridTwistedArrow _ _).trans ?_)
  change _ ≫ multiIndexCoordinate _ 1 ≫ _ = _
  rw [← Category.assoc]
  refine congrArg (· ≫ yonedaEquiv.symm e) (eq_of_forall_interval fun i j hij ↦ ?_)
  refine stdSimplex.obj₀Equiv.injective ?_
  fin_cases i <;> fin_cases j <;> rfl

/-- The second leg of the span given by an edge in the direction of `P` is trivial. -/
lemma right_diagram_axisEdge_none {e : C _⦋1⦌} (he : e ∈ P) :
    yonedaEquiv (right ≫ diagram (multigridTwistedArrow P I F)
      (cartesianMultinerve.axisEdge h none_notMem_reversed he)) =
        (corr C I).σ 0 ((objEquiv hI).symm (C.δ 0 e)) := by
  refine Subtype.ext ((yonedaEquiv_comp_diagram_multigridTwistedArrow _ _).trans ?_)
  rw [σ_objEquiv_symm_val]
  change _ ≫ multiIndexCoordinate _ 1 ≫ _ = _
  rw [← Category.assoc]
  refine (congrArg (· ≫ yonedaEquiv.symm e) (eq_of_forall_interval fun i j hij ↦ ?_)).trans
    (const_comp_yonedaEquiv_symm_one 1 e)
  refine stdSimplex.obj₀Equiv.injective ?_
  fin_cases i <;> fin_cases j <;> rfl

/-- The first leg of the span given by an edge in the direction of `I` is trivial. -/
lemma left_diagram_axisEdge_some_none {e : C _⦋1⦌} (he : e ∈ I) :
    yonedaEquiv (left ≫ diagram (multigridTwistedArrow P I F)
      (cartesianMultinerve.axisEdge h some_none_notMem_reversed he)) =
        (corr C I).σ 0 ((objEquiv hI).symm (C.δ 1 e)) := by
  refine Subtype.ext ((yonedaEquiv_comp_diagram_multigridTwistedArrow _ _).trans ?_)
  rw [σ_objEquiv_symm_val]
  change _ ≫ multiIndexCoordinate _ 1 ≫ _ = _
  rw [← Category.assoc]
  refine (congrArg (· ≫ yonedaEquiv.symm e) (eq_of_forall_interval fun i j hij ↦ ?_)).trans
    (const_comp_yonedaEquiv_symm_one 0 e)
  refine stdSimplex.obj₀Equiv.injective ?_
  fin_cases i <;> fin_cases j <;> rfl

/-- The second leg of the span given by an edge in the direction of `I`. -/
lemma right_diagram_axisEdge_some_none {e : C _⦋1⦌} (he : e ∈ I) :
    yonedaEquiv (right ≫ diagram (multigridTwistedArrow P I F)
      (cartesianMultinerve.axisEdge h some_none_notMem_reversed he)) = covariantEdge hI he := by
  refine Subtype.ext ((yonedaEquiv_comp_diagram_multigridTwistedArrow _ _).trans ?_)
  change _ ≫ multiIndexCoordinate _ 1 ≫ _ = _
  rw [← Category.assoc]
  refine congrArg (· ≫ yonedaEquiv.symm e) (eq_of_forall_interval fun i j hij ↦ ?_)
  refine stdSimplex.obj₀Equiv.injective ?_
  fin_cases i <;> fin_cases j <;> rfl

/-- The first leg of the span given by an edge in a reversed direction is trivial. -/
lemma left_diagram_reversedAxisEdge (k : κ) {e : C _⦋1⦌} (he : e ∈ F k) :
    yonedaEquiv (left ≫ diagram (multigridTwistedArrow P I F)
      (cartesianMultinerve.reversedAxisEdge h (some_some_mem_reversed k) he)) =
        (corr C I).σ 0 ((objEquiv hI).symm (C.δ 0 e)) := by
  refine Subtype.ext ((yonedaEquiv_comp_diagram_multigridTwistedArrow _ _).trans ?_)
  rw [σ_objEquiv_symm_val]
  change _ ≫ multiIndexReversedCoordinate _ 1 ≫ _ = _
  rw [← Category.assoc]
  refine (congrArg (· ≫ yonedaEquiv.symm e) (eq_of_forall_interval fun i j hij ↦ ?_)).trans
    (const_comp_yonedaEquiv_symm_one 1 e)
  refine stdSimplex.obj₀Equiv.injective ?_
  fin_cases i <;> fin_cases j <;> rfl

/-- The second leg of the span given by an edge in a reversed direction. -/
lemma right_diagram_reversedAxisEdge (k : κ) {e : C _⦋1⦌} (he : e ∈ F k) :
    yonedaEquiv (right ≫ diagram (multigridTwistedArrow P I F)
      (cartesianMultinerve.reversedAxisEdge h (some_some_mem_reversed k) he)) =
        contravariantEdge hI e := by
  refine Subtype.ext ((yonedaEquiv_comp_diagram_multigridTwistedArrow _ _).trans ?_)
  change _ ≫ multiIndexReversedCoordinate _ 1 ≫ _ = _
  rw [← Category.assoc]
  refine congrArg (· ≫ yonedaEquiv.symm e) (eq_of_forall_interval fun i j hij ↦ ?_)
  refine stdSimplex.obj₀Equiv.injective ?_
  fin_cases i <;> fin_cases j <;> rfl

end Twisted

section Comparison

variable (h : ∀ i : Option (Option PUnit.{u + 1}),
    IsBaseChangeStable (i.elim P fun j ↦ j.elim I fun _ ↦ (Set.univ : Set (C _⦋1⦌))))
  (hC : IsGeometricSetup C Set.univ) (hE : IsGeometricSetup C E) (hPE : P ⊆ E) (hIE : I ⊆ E)

/-- The constant multigrid at `x` is sent to the vertex `x`. -/
lemma multinerveToCorr_vertex (i : Option (Option PUnit.{u + 1})) (x : C _⦋0⦌) :
    (multinerveToCorr hC hE hPE hIE).app _ (cartesianMultinerve.vertex h i x) =
      (objEquiv hE).symm x := rfl

/-- The correspondence given by an edge in the direction of `P`. -/
lemma multinerveToCorr_axisEdge_none {e : C _⦋1⦌} (he : e ∈ P) :
    (multinerveToCorr hC hE hPE hIE).app _
      (cartesianMultinerve.axisEdge h none_notMem_reversed he) = covariantEdge hE (hPE he) := by
  refine Subtype.ext ?_
  change (endpointDiagram ⦋1⦌ ≫ duplicateMap _ 1 ≫
    multiIndexCoordinate none_notMem_reversed 1) ≫
    yonedaEquiv.symm e = _
  refine congrArg (· ≫ yonedaEquiv.symm e) (eq_of_forall_interval fun i j hij ↦ ?_)
  refine stdSimplex.obj₀Equiv.injective ?_
  fin_cases i <;> fin_cases j <;> rfl

/-- The correspondence given by an edge in the direction of `I`. -/
lemma multinerveToCorr_axisEdge_some_none {e : C _⦋1⦌} (he : e ∈ I) :
    (multinerveToCorr hC hE hPE hIE).app _
      (cartesianMultinerve.axisEdge h some_none_notMem_reversed he) =
        covariantEdge hE (hIE he) := by
  refine Subtype.ext ?_
  change (endpointDiagram ⦋1⦌ ≫ duplicateMap _ 1 ≫
    multiIndexCoordinate some_none_notMem_reversed 1) ≫
    yonedaEquiv.symm e = _
  refine congrArg (· ≫ yonedaEquiv.symm e) (eq_of_forall_interval fun i j hij ↦ ?_)
  refine stdSimplex.obj₀Equiv.injective ?_
  fin_cases i <;> fin_cases j <;> rfl

/-- The correspondence given by an edge in the reversed direction. -/
lemma multinerveToCorr_reversedAxisEdge (e : C _⦋1⦌) :
    (multinerveToCorr hC hE hPE hIE).app _
      (cartesianMultinerve.reversedAxisEdge h (some_some_mem_reversed ⟨⟩) (Set.mem_univ e)) =
        contravariantEdge hE e := by
  refine Subtype.ext ?_
  change (endpointDiagram ⦋1⦌ ≫ duplicateMap _ 1 ≫
    multiIndexReversedCoordinate (some_some_mem_reversed ⟨⟩) 1) ≫
    yonedaEquiv.symm e = _
  refine congrArg (· ≫ yonedaEquiv.symm e) (eq_of_forall_interval fun i j hij ↦ ?_)
  refine stdSimplex.obj₀Equiv.injective ?_
  fin_cases i <;> fin_cases j <;> rfl

end Comparison

end SSet
