/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import TauCeti.RingTheory.Prismatic.Relative.Frobenius

/-!
# Functoriality of the canonical Čech–Alexander diagram

Use all elements of each algebra as generators. For a map `f : R →ₐ[A] S` the preferred lift
of the generator `r` is then the generator indexed by `f r`. This makes composition strict
before passing to cohomology. The construction takes values in cosimplicial prisms over
the fixed base and can be evaluated on any coefficient functor on these prisms.
-/

public noncomputable section

open CategoryTheory AlgebraicTopology

universe u v w v' u'

namespace TauCeti.Prism.Relative

variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A] [DeltaRing p A]
  {P : Prism p A} {R S T : Type v} [CommRing R] [CommRing S] [CommRing T]
  [Algebra A R] [Algebra A S] [Algebra A T]

variable (P R) in
/-- Forget the point over `R`, retaining the base map. Use its reduction as the
canonical point over `A`, so that restriction along an algebra map disappears strictly. -/
@[expose] def overBase : Relative.{u, v, w} P R ⥤ Relative.{u, u, w} P A where
  obj X := ⟨X.D, X.base, (Ideal.Quotient.mk _).comp X.base.toRingHom, fun _ ↦ rfl⟩
  map {X Y} f := ⟨f.val, f.property.1, fun a x hx ↦ by
    exact (Y.comm a).symm.trans (f.property.2 _ _ ((X.comm a).trans hx))⟩

@[simp]
theorem restrict_overBase (f : R →ₐ[A] S) :
    restrict.{u, v, w, v} P f ⋙ overBase P R = overBase P S := rfl

namespace CechDiagram

variable (hP : P.IsOrientable)

/-- On the canonical generators, lift the map of algebras using the generators
of the target presentation. -/
@[expose] def termMap (f : R →ₐ[A] S) (n : ℕ) :
    ((canonical hP R).term n).obj ⟶ (restrict P f).obj ((canonical hP S).term n).obj :=
  ((canonical hP R).term n).desc fun i ↦ ((canonical hP S).term n).gen (i.1, f i.2)

@[simp]
theorem mapLift_termMap (f : R →ₐ[A] S) (n : ℕ) (i : Fin (n + 1)) (r : R) :
    mapLift (termMap hP f n) (((canonical hP R).term n).gen (i, r)) =
      ((canonical hP S).term n).gen (i, f r) :=
  ((canonical hP R).term n).mapLift_desc _ (i, r)

@[simp]
theorem termMap_id (R : Type v) [CommRing R] [Algebra A R] (n : ℕ) :
    termMap hP (AlgHom.id A R) n = 𝟙 ((canonical hP R).term n).obj := by
  apply ((canonical hP R).term n).hom_ext
  rintro ⟨i, r⟩
  erw [mapLift_id]
  exact mapLift_termMap hP _ _ _ _

theorem termMap_comp (f : R →ₐ[A] S) (g : S →ₐ[A] T) (n : ℕ) :
    termMap hP (g.comp f) n = termMap hP f n ≫ (restrict P f).map (termMap hP g n) := by
  apply ((canonical hP R).term n).hom_ext
  rintro ⟨i, r⟩
  erw [mapLift_comp, mapLift_termMap, mapLift_termMap]
  exact (mapLift_termMap hP g n i (f r)).symm

/-- Naturality of the term maps for all cofaces and codegeneracies. -/
theorem termMap_naturality (f : R →ₐ[A] S) {m n : SimplexCategory} (α : m ⟶ n) :
    (canonical hP R).nerve.cosimplicial.map α ≫ termMap hP f n.len =
      termMap hP f m.len ≫ (restrict P f).map ((canonical hP S).nerve.cosimplicial.map α) := by
  apply ((canonical hP R).term m.len).hom_ext
  rintro ⟨i, r⟩
  erw [mapLift_comp, mapLift_comp, mapLift_map, mapLift_termMap, mapLift_termMap]
  exact ((canonical hP S).mapLift_map α i (f r)).symm

/-- The map of canonical diagrams, with the target restricted along `f`. -/
@[expose] def restrictMap (f : R →ₐ[A] S) :
    (canonical hP R).nerve.cosimplicial ⟶
      (canonical hP S).nerve.cosimplicial ⋙ restrict P f where
  app n := termMap hP f n.len
  naturality _ _ α := termMap_naturality hP f α

/-- The canonical cosimplicial prism varies functorially with the affine algebra. -/
@[expose] def canonicalDiagram :
    CommAlgCat.{v} A ⥤ CosimplicialObject (Relative.{u, u, max u v} P A) where
  obj R := (canonical hP R).nerve.cosimplicial ⋙ overBase P R
  map {R _} f := Functor.whiskerRight (restrictMap hP f.hom) (overBase P R)
  map_id R := by
    ext n : 1
    exact (congrArg ((overBase P R).map) (termMap_id hP R n.len)).trans
      ((overBase P R).map_id _)
  map_comp {R _ _} f g := by
    ext n : 1
    exact (congrArg ((overBase P R).map) (termMap_comp hP f.hom g.hom n.len)).trans
      ((overBase P R).map_comp _ _)

variable {D : Type u'} [Category.{v'} D] [Preadditive D]

/-- The canonical Čech–Alexander complex as a functor of the ring, with arbitrary
coefficients on prisms over the base. -/
@[expose] def complexFunctor (F : Relative.{u, u, max u v} P A ⥤ D) :
    CommAlgCat.{v} A ⥤ CochainComplex D ℕ :=
  canonicalDiagram hP ⋙ (Functor.whiskeringRight _ _ _).obj F ⋙ alternatingCofaceMapComplex D

/-- A change of coefficients induces a map of complexes natural in the algebra. -/
@[expose] def complexFunctorMap {F G : Relative.{u, u, max u v} P A ⥤ D} (τ : F ⟶ G) :
    complexFunctor hP F ⟶ complexFunctor hP G where
  app R := (alternatingCofaceMapComplex D).map (Functor.whiskerLeft
    ((canonicalDiagram hP).obj R) τ)
  naturality _ _ f := by
    ext n
    exact τ.naturality (((canonicalDiagram hP).map f).app (SimplexCategory.mk n))

/-- The Čech–Alexander complex with coefficients in the structure presheaf. -/
@[expose] def structureComplex :
    CommAlgCat.{v} A ⥤ CochainComplex (ModuleCat.{max u v} A) ℕ :=
  complexFunctor hP (structureModule P A)

/-- The map of structure complexes induced by a map of algebras. -/
@[expose] def algebraMapComplex (f : R →ₐ[A] S) :
    (canonical hP R).complex ⟶ (canonical hP S).complex :=
  (structureComplex hP).map (CommAlgCat.ofHom f)

@[simp]
theorem algebraMapComplex_id (R : Type v) [CommRing R] [Algebra A R] :
    algebraMapComplex hP (AlgHom.id A R) = 𝟙 (canonical hP R).complex :=
  (structureComplex hP).map_id (CommAlgCat.of A R)

theorem algebraMapComplex_comp (f : R →ₐ[A] S) (g : S →ₐ[A] T) :
    algebraMapComplex hP (g.comp f) = algebraMapComplex hP f ≫ algebraMapComplex hP g :=
  (structureComplex hP).map_comp (CommAlgCat.ofHom f) (CommAlgCat.ofHom g)

/-- The Frobenius chain map is natural with respect to algebra maps. -/
theorem frobeniusMap_algebraMapComplex (f : R →ₐ[A] S) :
    algebraMapComplex hP f ≫ (canonical hP S).frobeniusMap =
      (canonical hP R).frobeniusMap ≫
        (complexFunctor hP (frobeniusTwist P A)).map (CommAlgCat.ofHom f) :=
  (complexFunctorMap hP (semilinearFrobenius P A)).naturality (CommAlgCat.ofHom f)

/-- Linearization commutes with the same algebra maps. -/
theorem linearizedMap_algebraMapComplex (f : R →ₐ[A] S) :
    (complexFunctor hP (frobeniusPullback P A)).map (CommAlgCat.ofHom f) ≫
        (canonical hP S).linearizedMap =
      (canonical hP R).linearizedMap ≫ algebraMapComplex hP f :=
  (complexFunctorMap hP (linearizedFrobenius P A)).naturality (CommAlgCat.ofHom f)

end CechDiagram

end TauCeti.Prism.Relative
