/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.AccessibleFunctor.Objectwise
public import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.CompactObject
public import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.HomDuality

/-!
# Restricting diagrams of adjoints to compact objects

For a small family of adjunctions with accessible right adjoints, there is a
single regular cardinal above any prescribed bound at which all left adjoints
preserve compact objects. For a strict diagram indexed by an ordinary category
this gives a diagram of full subquasicategories with a natural inclusion.
-/

public section

universe w u v t

open CategoryTheory Simplicial

namespace SSet.QCat

variable {C D : QCat.{u}} {κ : Cardinal.{w}}

/-- A functor sends the compact objects at the given cardinal to compact objects. -/
def PreservesCompactObjects (F : C ⟶ D) (κ : Cardinal.{w}) : Prop :=
  ∀ x : C.obj _⦋0⦌, IsCardinalCompact x κ → IsCardinalCompact (F.hom.app _ x) κ

theorem preservesCompactObjects_iff (F : C ⟶ D) (κ : Cardinal.{w}) :
    PreservesCompactObjects F κ ↔
      ∀ x : C.obj _⦋0⦌, IsCardinalCompact x κ → IsCardinalCompact (F.hom.app _ x) κ :=
  Iff.rfl

/-- The full quasicategory of compact objects, bundled as a quasicategory. -/
abbrev compactPart (C : QCat.{u}) (κ : Cardinal.{w}) : QCat.{u} :=
  ⟨C.obj.compactObjects κ, inferInstance⟩

/-- The inclusion of the compact part. -/
abbrev compactPartι (C : QCat.{u}) (κ : Cardinal.{w}) : compactPart C κ ⟶ C :=
  ObjectProperty.homMk (C.obj.compactObjects κ).ι

/-- Restrict a functor to the compact parts. -/
noncomputable def compactPartMap (F : C ⟶ D) (h : PreservesCompactObjects F κ) :
    compactPart C κ ⟶ compactPart D κ :=
  ObjectProperty.homMk (Subcomplex.lift ((compactPartι C κ).hom ≫ F.hom) (by
    rw [compactObjects_eq]
    apply (range_le_fullEnhancedSubcategory_iff _ _).2
    exact fun x ↦ h x.val ((mem_compactObjects_obj_zero_iff _).1 x.property)))

@[simp]
lemma compactPartMap_ι (F : C ⟶ D) (h : PreservesCompactObjects F κ) :
    compactPartMap F h ≫ compactPartι D κ = compactPartι C κ ≫ F := by
  ext1
  rfl

lemma compactPart_hom_ext {X : QCat.{u}} {f g : X ⟶ compactPart C κ}
    (h : f ≫ compactPartι C κ = g ≫ compactPartι C κ) : f = g := by
  ext1
  apply (cancel_mono (C.obj.compactObjects κ).ι).1
  exact congrArg (fun p : X ⟶ C ↦ p.hom) h

section Diagram

variable {J : Type t} [Category.{v} J] (F : J ⥤ QCat.{u}) (κ : Cardinal.{w})

/-- The condition for restricting a strict diagram to compact parts. -/
def PreservesCompactParts : Prop :=
  ∀ ⦃i j : J⦄ (f : i ⟶ j), PreservesCompactObjects (F.map f) κ

/-- Restrict a strict diagram to the full subquasicategories of compact objects. -/
noncomputable def compactDiagram (h : PreservesCompactParts F κ) : J ⥤ QCat.{u} where
  obj i := compactPart (F.obj i) κ
  map f := compactPartMap (F.map f) (h f)
  map_id i := by
    apply compactPart_hom_ext
    erw [compactPartMap_ι _ (h (𝟙 i)), F.map_id, Category.comp_id]
  map_comp f g := by
    apply compactPart_hom_ext
    erw [compactPartMap_ι _ (h (f ≫ g)), F.map_comp, Category.assoc,
      compactPartMap_ι _ (h g), ← Category.assoc, compactPartMap_ι _ (h f), Category.assoc]

/-- The natural inclusion of the compact diagram. -/
noncomputable def compactDiagramι (h : PreservesCompactParts F κ) :
    compactDiagram F κ h ⟶ F where
  app i := compactPartι (F.obj i) κ
  naturality _ _ f := compactPartMap_ι (F.map f) (h f)

end Diagram

/-- A small family of functors admitting accessible right adjoints preserves
compact objects simultaneously at every sufficiently large cardinal. -/
theorem exists_common_compactness_cardinal {ι : Type*} [Small.{w} ι]
    {A B : ι → QCat.{max w u}} (F : ∀ i, A i ⟶ B i)
    (hF : ∀ i, admitsAccessibleRightAdjoint.{w} _ _ (F i))
    (hB : ∀ i, HasColimitsOfSize.{w, u} (B i).obj) (μ : Cardinal.{w}) :
    ∃ κ : Cardinal.{w}, μ < κ ∧ κ.IsRegular ∧
      ∀ ν ≥ κ, ∀ i, PreservesCompactObjects (F i) ν := by
  choose G hG h using hF
  obtain ⟨κ, hμ, hr, hp⟩ := IsAccessibleFunctor.exists_common_cardinal
    (A := fun i ↦ (B i).obj) (B := fun i ↦ (A i).obj) (fun i ↦ (G i).hom) hG μ
  refine ⟨κ, hμ, hr, fun ν hν i x hx ↦ ?_⟩
  have := hB i
  have := hp i
  have := PreservesCardinalFilteredColimits.of_le (G i).hom hν
  have := HasColimitsOfSize.hasCardinalFilteredColimits.{w, u} (B i).obj ν
  exact (h i).some.isCardinalCompact_obj x ν

/-- For a small ordinary base, a strict diagram of functors with accessible
right adjoints restricts to compact parts at every sufficiently large cardinal.
The individual adjunctions need not be chosen coherently. -/
theorem exists_preservesCompactParts {J : Type t} [Category.{v} J] [Small.{w} J]
    [CategoryTheory.LocallySmall.{w} J] (F : J ⥤ QCat.{max w u})
    (hF : ∀ ⦃i j : J⦄ (f : i ⟶ j), admitsAccessibleRightAdjoint.{w} _ _ (F.map f))
    (hc : ∀ i, HasColimitsOfSize.{w, u} (F.obj i).obj) (μ : Cardinal.{w}) :
    ∃ κ : Cardinal.{w}, μ < κ ∧ κ.IsRegular ∧ ∀ ν ≥ κ, PreservesCompactParts F ν := by
  let I := Σ i j : J, i ⟶ j
  obtain ⟨κ, hμ, hr, h⟩ := exists_common_compactness_cardinal.{w, u}
    (A := fun p : I ↦ F.obj p.1) (B := fun p ↦ F.obj p.2.1)
    (fun p ↦ F.map p.2.2) (fun p ↦ hF _) (fun p ↦ hc _) μ
  exact ⟨κ, hμ, hr, fun ν hν i j f ↦ h ν hν ⟨i, j, f⟩⟩

end SSet.QCat
