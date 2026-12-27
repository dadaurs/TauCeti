/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.Quasicategory
public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.SpanFamily
public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.Ordinal
import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.SubdivisionCore
import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.WeaklyContractible

/-!
# Mapping anima of correspondences

For a geometric setup `(C, E)`, maps from `X` to the mapping space of `corr C E` between two
objects are the same as maps from the twisted arrows of `X` to the anima of spans between them
with right leg in `E`. The twisted arrows of `X` are a subdivision of `X`: the projection to the
source is a weak homotopy equivalence, as can be checked on simplices, whose twisted arrows are
the nerve of a poset with a least element. Hence the anima of spans is weakly equivalent to the
mapping space of `corr C E`. On vertices the comparison sends a span to the edge it defines.

## References

* C. Heyer, L. Mann, *6-Functor Formalisms and Smooth Representations*, §2.2.
-/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace SSet.corr

variable {X Y C : SSet.{u}} {E : Set (C _⦋1⦌)}

/-- The inclusion of an ordinal in the sum with its reverse. -/
def inclusion : 𝟭 SimplexCategory ⟶ double where
  app m := SimplexCategory.Hom.mk ⟨Double.lo m, Double.lo_mono m⟩
  naturality m n f := by
    apply SimplexCategory.Hom.ext
    apply OrderHom.ext
    funext i
    exact (Double.map_lo f i).symm

/-- The projection of the twisted arrows of `X` to `X`, sending an arrow to its source. -/
def twistedArrowFst (X : SSet.{u}) : twistedArrow.obj X ⟶ X :=
  (ordinalSubdivision.projection inclusion).app X

/-- The twisted arrows of a simplex are weakly contractible. -/
instance isWeaklyContractible_twistedArrow (n : ℕ) :
    IsWeaklyContractible (twistedArrow.obj (Δ[n] : SSet.{u})) := by
  have h : IsWeaklyContractible (shape.{u}.obj ⦋n⦌) :=
    Limits.IsInitial.isWeaklyContractible_nerve (i := interval.{u} (n := ⦋n⦌) 0 (Fin.last n)
      (Fin.zero_le _)) (Limits.IsInitial.ofUniqueHom
        (fun _ ↦ homOfLE ⟨Fin.zero_le _, Fin.le_last _⟩) (fun _ _ ↦ Subsingleton.elim _ _))
  exact IsWeaklyContractible.of_iso (twistedArrowIso.app ⦋n⦌).symm

variable {x y : (corr C E) _⦋0⦌}

/-- The family of spans underlying a map out of a prism. -/
def family (f : Δ[1] ⊗ X ⟶ corr C E) : shape.obj ⦋1⦌ ⊗ twistedArrow.obj X ⟶ C :=
  (prism X).inv ≫ toTwistedArrow f

lemma prism_hom_family (f : Δ[1] ⊗ X ⟶ corr C E) :
    (prism X).hom ≫ family f = toTwistedArrow f := by
  rw [family, Iso.hom_inv_id_assoc]

lemma family_injective : Function.Injective (family (X := X) (C := C) (E := E)) := by
  intro f g h
  apply (homEquiv _ C E).injective
  apply Subtype.ext
  change toTwistedArrow f = toTwistedArrow g
  rw [← prism_hom_family, h, prism_hom_family]

lemma family_comp (i : Y ⟶ X) (f : Δ[1] ⊗ X ⟶ corr C E) :
    family (Δ[1] ◁ i ≫ f) = shape.obj ⦋1⦌ ◁ twistedArrow.map i ≫ family f := by
  rw [← cancel_epi (prism Y).hom, prism_hom_family, toTwistedArrow_precomp,
    ← Category.assoc, ← prism_naturality, Category.assoc, prism_hom_family]

lemma toTwistedArrow_const (x : (corr C E) _⦋0⦌) :
    toTwistedArrow (const x : X ⟶ corr C E) = const (obj x) := by
  ext n z
  change (shape.map _ ≫ x.val).app n _ = _
  rw [val_eq_const x, comp_const]
  rfl

/-- A map out of a prism has the given endpoints exactly when its family of spans does. -/
lemma hasEndpoints_iff (f : Δ[1] ⊗ X ⟶ corr C E) :
    mappingSpace.HasEndpoints x y f ↔
      feet ▷ twistedArrow.obj X ≫ family f =
        CartesianMonoidalCategory.fst _ _ ≫ boundary.descOne (obj x) (obj y) := by
  have key (i : Fin 2) (p : (shape.{u}.obj ⦋1⦌) _⦋0⦌) (z : (corr C E) _⦋0⦌)
      (hp : twistedArrow.map (lift (const (stdSimplex.obj₀Equiv.symm i)) (𝟙 X)) ≫ (prism X).hom =
        lift (const p) (𝟙 _)) :
      lift (const (stdSimplex.obj₀Equiv.symm i)) (𝟙 X) ≫ f = const z ↔
        lift (const p) (𝟙 _) ≫ family f = const (obj z) := by
    rw [← hp, Category.assoc, prism_hom_family, ← toTwistedArrow_precomp,
      ← toTwistedArrow_const (X := X) z]
    exact ⟨fun h ↦ by rw [h], fun h ↦ (homEquiv _ C E).injective (Subtype.ext h)⟩
  have ext (i : Fin 2) (p : (shape.{u}.obj ⦋1⦌) _⦋0⦌)
      (hp : p = ComposableArrows.mk₀ (interval i i le_rfl)) :
      twistedArrow.map (lift (const (stdSimplex.obj₀Equiv.symm i)) (𝟙 X)) ≫ (prism X).hom =
        lift (const p) (𝟙 _) := by
    subst hp
    refine NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_)
    refine Prod.ext ?_ rfl
    exact CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ Subsingleton.elim _ _)
  rw [feet, descOne_whiskerRight_iff]
  exact and_congr (key 0 source x (ext 0 _ rfl)) (key 1 target y (ext 1 _ rfl))

/-- The spans in a family with fixed endpoints vary by equivalences. It suffices to consider the
universal family over the mapping space, which is a Kan complex. -/
lemma isInvertible_family [Quasicategory C] (hE : IsGeometricSetup C E)
    (f : X ⟶ (corr C E).mappingSpace x y) :
    IsInvertible (family (mappingSpace.familyEquiv x y f).val) := by
  have := quasicategory hE
  let M : SSet.{u} := (corr C E).mappingSpace x y
  have : KanComplex M := mappingSpace.kanComplex
  let v : shape.obj ⦋1⦌ ⊗ twistedArrow.obj M ⟶ C := family (mappingSpace.familyEquiv x y (𝟙 M)).val
  have hv : family (mappingSpace.familyEquiv x y f).val =
      shape.obj ⦋1⦌ ◁ twistedArrow.map f ≫ v := by
    rw [← family_comp, ← mappingSpace.familyEquiv_comp, Category.comp_id]
  intro p k
  rw [hv]
  exact (range_le_core_iff _).mp (ordinalSubdivision.range_le_core double
    (lift (const p) (𝟙 (twistedArrow.obj M)) ≫ v)) ((twistedArrow.map f).app _ k)

/-- **Maps to the mapping space.** Maps from `X` to the mapping space of correspondences are maps
from the twisted arrows of `X` to the anima of spans. -/
noncomputable def mappingSpaceEquiv [Quasicategory C] (hE : IsGeometricSetup C E)
    (x y : (corr C E) _⦋0⦌) (X : SSet.{u}) :
    (X ⟶ (corr C E).mappingSpace x y) ≃ (twistedArrow.obj X ⟶ spanAnima E (obj x) (obj y)) :=
  (Equiv.ofBijective
    (β := {s : shape.obj ⦋1⦌ ⊗ twistedArrow.obj X ⟶ C // diagramAnima.IsFamily feet
      (boundary.descOne (obj x) (obj y)) (fun s ↦ yonedaEquiv (right ≫ s) ∈ E) s})
    (fun f ↦ ⟨family (mappingSpace.familyEquiv x y f).val,
      { fixed := (hasEndpoints_iff _).mp (mappingSpace.familyEquiv x y f).property
        objects := right_mem_of_isAdmissible (by
          rw [prism_hom_family]
          exact isAdmissible_toTwistedArrow _)
        invertible := isInvertible_family hE f }⟩)
    ⟨fun f g h ↦ (mappingSpace.familyEquiv x y).injective
      (Subtype.ext (family_injective (congrArg Subtype.val h))), fun s ↦ by
        let f := ofTwistedArrow _ (isAdmissible_of_isInvertible hE s.property.invertible
          s.property.objects)
        have hf : family f = s.val := by
          rw [family, toTwistedArrow_ofTwistedArrow, Iso.inv_hom_id_assoc]
        refine ⟨(mappingSpace.familyEquiv x y).symm ⟨f, (hasEndpoints_iff f).mpr ?_⟩,
          Subtype.ext ?_⟩
        · rw [hf]
          exact s.property.fixed
        · change family (mappingSpace.familyEquiv x y _).val = s.val
          rw [Equiv.apply_symm_apply, hf]⟩).trans
    (diagramAnima.homEquiv feet (boundary.descOne (obj x) (obj y)) _).symm

lemma homEquiv_mappingSpaceEquiv [Quasicategory C] (hE : IsGeometricSetup C E)
    (f : X ⟶ (corr C E).mappingSpace x y) :
    (diagramAnima.homEquiv feet (boundary.descOne (obj x) (obj y)) _
      (mappingSpaceEquiv hE x y X f)).val = family (mappingSpace.familyEquiv x y f).val := by
  unfold mappingSpaceEquiv
  rw [Equiv.trans_apply, Equiv.apply_symm_apply]
  rfl

lemma mappingSpaceEquiv_comp [Quasicategory C] (hE : IsGeometricSetup C E) (i : Y ⟶ X)
    (f : X ⟶ (corr C E).mappingSpace x y) :
    mappingSpaceEquiv hE x y Y (i ≫ f) = twistedArrow.map i ≫ mappingSpaceEquiv hE x y X f := by
  apply (diagramAnima.homEquiv feet (boundary.descOne (obj x) (obj y)) _).injective
  apply Subtype.ext
  rw [homEquiv_mappingSpaceEquiv, diagramAnima.homEquiv_comp, homEquiv_mappingSpaceEquiv,
    mappingSpace.familyEquiv_comp, family_comp]

/-- The comparison from the anima of spans to the mapping space of correspondences. -/
noncomputable def spanComparison [Quasicategory C] (hE : IsGeometricSetup C E)
    (x y : (corr C E) _⦋0⦌) :
    spanAnima E (obj x) (obj y) ⟶ (corr C E).mappingSpace x y :=
  (mappingSpaceEquiv hE x y _).symm (twistedArrowFst _)

/-- **The mapping anima of correspondences.** The mapping space of `corr C E` from `x` to `y` is
weakly equivalent to the anima of spans `x ⟵ w ⟶ y` with right leg in `E`. -/
theorem isWeakHomotopyEquivalence_spanComparison [Quasicategory C] (hE : IsGeometricSetup C E)
    (x y : (corr C E) _⦋0⦌) : IsWeakHomotopyEquivalence (spanComparison hE x y) :=
  ordinalSubdivision.isWeakHomotopyEquivalence_comparison inclusion
    isWeaklyContractible_twistedArrow (mappingSpaceEquiv hE x y)
    (mappingSpaceEquiv_comp hE)

/-- The interval diagram of an edge of correspondences, recovered from its twisted arrows. -/
private lemma val_yonedaEquiv {p : Δ[1] ⟶ corr C E} {g : shape.obj ⦋1⦌ ⟶ C}
    (h : toTwistedArrow p = twistedArrowIso.hom.app ⦋1⦌ ≫ g) : (yonedaEquiv p).val = g := by
  refine (diagram_toTwistedArrow p (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))).symm.trans ?_
  rw [h, diagram, yonedaEquiv_symm_stdSimplex_id, twistedArrow.map_id]
  exact (twistedArrowIso.app ⦋1⦌).inv_hom_id_assoc g

/-- On vertices, the comparison sends a span to the edge of `corr C E` which it defines. -/
theorem obj₀Equiv_spanComparison [Quasicategory C] (hE : IsGeometricSetup C E)
    (x y : (corr C E) _⦋0⦌) (z : (spanAnima E (obj x) (obj y)) _⦋0⦌) :
    (mappingSpace.obj₀Equiv ((spanComparison hE x y).app _ z)).edge.val =
      (diagramAnima.obj₀Equiv feet (boundary.descOne (obj x) (obj y)) _ z).val := by
  let S := spanAnima E (obj x) (obj y)
  let H := diagramAnima.homEquiv (K := S) feet (boundary.descOne (obj x) (obj y))
    (fun s ↦ yonedaEquiv (right ≫ s) ∈ E)
  let q := twistedArrowFst S
  let F := (mappingSpace.familyEquiv x y (spanComparison hE x y)).val
  have hF : family F = shape.obj ⦋1⦌ ◁ q ≫ (H (𝟙 S)).val := by
    rw [← homEquiv_mappingSpaceEquiv hE, spanComparison, Equiv.apply_symm_apply,
      ← diagramAnima.homEquiv_comp, Category.comp_id]
  have hz : twistedArrow.map (lift (𝟙 Δ[1]) (const z)) ≫ (prism S).hom ≫ shape.obj ⦋1⦌ ◁ q =
      twistedArrowIso.hom.app ⦋1⦌ ≫ lift (𝟙 _) (const z) := by
    refine NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun t ↦ ?_)
    refine Prod.ext rfl ?_
    refine (ConcreteCategory.congr_hom (S.map_comp _ _) z).symm.trans ?_
    exact congrArg (fun f : m.unop ⟶ ⦋0⦌ ↦ S.map f.op z) (Subsingleton.elim _ _)
  have hv : ihomObj₀Equiv _ (corr C E) ((spanComparison hE x y).app _ z).val =
      lift (𝟙 _) (const z) ≫ F := by
    rw [show F = _ from mappingSpace.familyEquiv_apply _ _ _]
    exact ihomObj₀Equiv_app (spanComparison hE x y ≫ ((corr C E).mappingSpace x y).ι) z
  rw [mappingSpace.obj₀Equiv_apply_edge, hv]
  apply val_yonedaEquiv
  rw [toTwistedArrow_precomp, ← prism_hom_family, hF]
  refine (congrArg (· ≫ (H (𝟙 S)).val) hz).trans ?_
  exact congrArg (twistedArrowIso.hom.app ⦋1⦌ ≫ ·)
    (diagramAnima.obj₀Equiv_app feet (boundary.descOne (obj x) (obj y)) _ (𝟙 S) z).symm

end SSet.corr
