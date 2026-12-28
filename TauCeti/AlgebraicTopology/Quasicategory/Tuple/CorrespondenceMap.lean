/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.SymmetricMonoidal
public import TauCeti.AlgebraicTopology.Quasicategory.Tuple.GeometricSetupHom
public import TauCeti.AlgebraicTopology.Quasicategory.Tuple.Inert
public import TauCeti.AlgebraicTopology.Quasicategory.Tuple.Product
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.OfLift
import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.CoCartesian

/-!
# Functoriality of the `∞`-operad of correspondences

A morphism `φ : (C, E) ⟶ (D, F)` of geometric setups induces a map
`SSet.corrOperad.map : Corr(C, E)^⊗ ⟶ Corr(D, F)^⊗` over `N(Fin_*)`, which applies `φ` to the
objects and to the legs of a span of tuples.

* It is a map of `∞`-operads, that is, a lax symmetric monoidal functor
  (`SSet.corrOperad.operadHom`).
* If `C` has finite products and `φ` preserves them, it is a symmetric monoidal functor
  (`SSet.corrOperad.symmetricMonoidalFunctor`).

Both constructions respect identities and composites. The coCartesian edges of `Corr(C, E)^⊗` which
we have to follow are the spans `x ⟵ w ⟶ w` whose first leg is a Cartesian map of tuples, so the
statements reduce to the fact that `φ` preserves the Cartesian maps of tuples over inert maps, or
over all maps if `φ` preserves finite products.

## References

* C. Heyer, L. Mann, *6-Functor Formalisms and Smooth Representations*, Proposition 2.3.5.
-/

public section

universe u

open CategoryTheory Opposite Simplicial TauCeti

namespace SSet.corrOperad

variable {B C D : SSet.{u}} {E : Set (C _⦋1⦌)} {F : Set (D _⦋1⦌)} {G : Set (B _⦋1⦌)}
  [Quasicategory C] [Quasicategory D] [Quasicategory B]

/-- The map from `Corr(C, E)^⊗` to `Corr(D, F)^⊗` induced by a morphism `(C, E) ⟶ (D, F)` of
geometric setups. -/
@[expose] def map (hE : IsGeometricSetup C E) {φ : C ⟶ D} (hφ : IsGeometricSetupHom E F φ) :
    corrOperad C E ⟶ corrOperad D F :=
  corr.map (tuple.isGeometricSetupHom_map hE hφ)

@[reassoc (attr := simp)]
lemma map_proj (hE : IsGeometricSetup C E) {φ : C ⟶ D} (hφ : IsGeometricSetupHom E F φ) :
    map hE hφ ≫ proj D F = proj C E := rfl

@[simp]
lemma map_id (hE : IsGeometricSetup C E) : map hE (.id E) = 𝟙 (corrOperad C E) := rfl

lemma map_comp (hE : IsGeometricSetup C E) (hF : IsGeometricSetup D F) {φ : C ⟶ D} {ψ : D ⟶ B}
    (hφ : IsGeometricSetupHom E F φ) (hψ : IsGeometricSetupHom F G ψ) :
    map hE (hφ.comp hψ) = map hE hφ ≫ map hF hψ := rfl

/-- A coCartesian edge of `Corr(C, E)^⊗` is sent to a coCartesian edge if some Cartesian map of
tuples over the same map of pointed sets, with the same target, is sent to a Cartesian map. -/
theorem isCoCartesian_map (hE : IsGeometricSetup C E) (hF : IsGeometricSetup D F) {φ : C ⟶ D}
    (hφ : IsGeometricSetupHom E F φ) {x y : (corrOperad C E) _⦋0⦌} {g : (corrOperad C E).Edge x y}
    (hg : g.IsCoCartesian (proj C E)) {w : (tuple C) _⦋0⦌} (f : (tuple C).Edge w (corr.obj x))
    (hf : f.IsCartesian (tuple.proj C))
    (hfe : (tuple.proj C).app _ f.edge = (edgeOp (g.map (proj C E))).edge)
    (hf' : (f.map (tuple.map φ)).IsCartesian (tuple.proj D)) :
    (g.map (map hE hφ)).IsCoCartesian (proj D F) := by
  have := innerFibration_proj hE
  have := innerFibration_proj hF
  obtain ⟨z, h, hh, hhe, h₁, h₂⟩ := exists_isCoCartesian_lift_of_isCartesian hE _ f hf hfe
  refine hh.map_of_map hg hhe.symm ?_
  refine corr.isCoCartesian_toNerve (tuple.proj D) (tuple.isGeometricSetup_edges hF)
    (fun _ he ↦ he.1) (h.map (map hE hφ)) (hf'.of_edge_eq ?_) ?_
  · exact congrArg ((tuple.map φ).app _) h₁.symm
  · refine (Edge.isEquivalence_iff_of_edge_eq ?_).1 ((Edge.isEquivalence_id w).map (tuple.map φ))
    exact congrArg ((tuple.map φ).app _) h₂.symm

/-- **Functoriality of the `∞`-operad of correspondences** (Heyer–Mann, Proposition 2.3.5): a
morphism of geometric setups induces a map of `∞`-operads. -/
@[expose] def operadHom (hE : IsGeometricSetup C E) (hF : IsGeometricSetup D F) {φ : C ⟶ D}
    (hφ : IsGeometricSetupHom E F φ) : InfinityOperad.Hom (proj C E) (proj D F) where
  hom := map hE hφ
  hom_comp := map_proj hE hφ
  isCoCartesian_map {x _} g hg hi := by
    obtain ⟨w, f, hf, hfe, -, hf'⟩ := tuple.exists_isCartesian_lift_of_existsUnique (corr.obj x)
      (edgeOp (g.map (proj C E))) (existsUnique_edgeAct_edgeOp _ hi)
    exact isCoCartesian_map hE hF hφ hg f hf hfe (hf' φ)

@[simp]
lemma operadHom_hom (hE : IsGeometricSetup C E) (hF : IsGeometricSetup D F) {φ : C ⟶ D}
    (hφ : IsGeometricSetupHom E F φ) : (operadHom hE hF hφ).hom = map hE hφ := rfl

@[simp]
lemma operadHom_id (hE : IsGeometricSetup C E) :
    operadHom hE hE (.id E) = InfinityOperad.Hom.id (proj C E) :=
  InfinityOperad.Hom.ext (by simp)

lemma operadHom_comp (hE : IsGeometricSetup C E) (hF : IsGeometricSetup D F)
    (hG : IsGeometricSetup B G) {φ : C ⟶ D} {ψ : D ⟶ B} (hφ : IsGeometricSetupHom E F φ)
    (hψ : IsGeometricSetupHom F G ψ) :
    operadHom hE hG (hφ.comp hψ) = (operadHom hE hF hφ).comp (operadHom hF hG hψ) :=
  InfinityOperad.Hom.ext (by simpa using map_comp hE hF hφ hψ)

/-- If `C` has finite products, a morphism of geometric setups which preserves finite products
induces a symmetric monoidal functor between the categories of correspondences. -/
@[expose] def symmetricMonoidalFunctor [HasFiniteProducts C] (hE : IsGeometricSetup C E)
    (hF : IsGeometricSetup D F) {φ : C ⟶ D} [PreservesFiniteProducts φ]
    (hφ : IsGeometricSetupHom E F φ) : SymmetricMonoidalFunctor (proj C E) (proj D F) where
  hom := map hE hφ
  hom_comp := map_proj hE hφ
  isCoCartesian_map {x _} g hg := by
    obtain ⟨w, f, hf, hfe, hf'⟩ := tuple.exists_isCartesian_lift_of_hasFiniteProducts (corr.obj x)
      (edgeOp (g.map (proj C E)))
    exact isCoCartesian_map hE hF hφ hg f hf hfe (hf' φ)

@[simp]
lemma symmetricMonoidalFunctor_hom [HasFiniteProducts C] (hE : IsGeometricSetup C E)
    (hF : IsGeometricSetup D F) {φ : C ⟶ D} [PreservesFiniteProducts φ]
    (hφ : IsGeometricSetupHom E F φ) : (symmetricMonoidalFunctor hE hF hφ).hom = map hE hφ := rfl

@[simp]
lemma toOperadHom_symmetricMonoidalFunctor [HasFiniteProducts C] (hE : IsGeometricSetup C E)
    (hF : IsGeometricSetup D F) {φ : C ⟶ D} [PreservesFiniteProducts φ]
    (hφ : IsGeometricSetupHom E F φ) :
    (symmetricMonoidalFunctor hE hF hφ).toOperadHom = operadHom hE hF hφ :=
  InfinityOperad.Hom.ext (by simp)

@[simp]
lemma symmetricMonoidalFunctor_id [HasFiniteProducts C] (hE : IsGeometricSetup C E) :
    symmetricMonoidalFunctor hE hE (.id E) = CoCartesianFunctor.id (proj C E) :=
  CoCartesianFunctor.ext (by simp)

lemma symmetricMonoidalFunctor_comp [HasFiniteProducts C] [HasFiniteProducts D]
    (hE : IsGeometricSetup C E) (hF : IsGeometricSetup D F) (hG : IsGeometricSetup B G)
    {φ : C ⟶ D} {ψ : D ⟶ B} [PreservesFiniteProducts φ] [PreservesFiniteProducts ψ]
    (hφ : IsGeometricSetupHom E F φ) (hψ : IsGeometricSetupHom F G ψ) :
    symmetricMonoidalFunctor hE hG (hφ.comp hψ) =
      (symmetricMonoidalFunctor hE hF hφ).comp (symmetricMonoidalFunctor hF hG hψ) :=
  CoCartesianFunctor.ext (by simpa using map_comp hE hF hφ hψ)

end SSet.corrOperad
