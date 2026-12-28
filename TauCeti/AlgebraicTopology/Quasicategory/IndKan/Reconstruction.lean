/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.Diagram
public import TauCeti.AlgebraicTopology.Quasicategory.IndKan.Section
import TauCeti.AlgebraicTopology.Quasicategory.CategoricalEquivalence.Presentable

/-!
# Reconstructing accessible quasicategories from their compact objects

For `κ`-accessible quasicategories, a functor preserving `κ`-filtered colimits and
`κ`-compact objects is an equivalence precisely when its restriction to compact objects is.
An equivalence between the compact parts lifts to an equivalence of the original
quasicategories, strictly agreeing with the specified functors in both directions.
This requires neither cocompleteness nor a choice of small model of the compact parts.

## References

* J. Lurie, *Higher Topos Theory*, Propositions 5.3.5.10 and 5.3.5.11.
-/

public section

universe w u

open CategoryTheory Simplicial

namespace SSet.QCat

variable {C D : QCat.{u}} {κ : Cardinal.{w}} [IsCardinalAccessible C.obj κ]
  [IsCardinalAccessible D.obj κ]

/-- Extension to the ambient quasicategories of a functor between their compact parts. -/
noncomputable def indMap (f : compactPart C κ ⟶ compactPart D κ) : C ⟶ D :=
  have := IsCardinalAccessible.hasCardinalFilteredColimits (C := D.obj) (κ := κ)
  ObjectProperty.homMk (IsCardinalAccessible.extend (f.hom ≫ (compactPartι D κ).hom))

/-- Extension commutes strictly with the inclusions of compact objects. -/
lemma compactPartι_indMap (f : compactPart C κ ⟶ compactPart D κ) :
    compactPartι C κ ≫ indMap f = f ≫ compactPartι D κ := by
  have := IsCardinalAccessible.hasCardinalFilteredColimits (C := D.obj) (κ := κ)
  ext1
  exact IsCardinalAccessible.compactObjects_ι_extend (f.hom ≫ (compactPartι D κ).hom)

/-- The extension preserves `κ`-filtered colimits. -/
instance preservesCardinalFilteredColimits_indMap (f : compactPart C κ ⟶ compactPart D κ) :
    PreservesCardinalFilteredColimits (indMap f).hom κ := by
  have := IsCardinalAccessible.hasCardinalFilteredColimits (C := D.obj) (κ := κ)
  exact IsCardinalAccessible.preservesCardinalFilteredColimits_extend
    (f.hom ≫ (compactPartι D κ).hom)

/-- The extension preserves `κ`-compact objects. -/
theorem preservesCompactObjects_indMap (f : compactPart C κ ⟶ compactPart D κ) :
    PreservesCompactObjects (indMap f) κ := by
  intro x hx
  let y : (compactPart C κ).obj _⦋0⦌ := ⟨x, (mem_compactObjects_obj_zero_iff _).2 hx⟩
  have hy : (indMap f).hom.app _ x = (f.hom.app _ y).val :=
    congr($(compactPartι_indMap f).hom.app _ y)
  rw [hy]
  exact (mem_compactObjects_obj_zero_iff _).1 (f.hom.app _ y).property

/-- Restricting the extension to the compact parts gives the original functor. -/
@[simp]
theorem compactPartMap_indMap (f : compactPart C κ ⟶ compactPart D κ) :
    compactPartMap (indMap f) (preservesCompactObjects_indMap f) = f := by
  apply compactPart_hom_ext
  rw [compactPartMap_ι, compactPartι_indMap]

/-- A comparison of functors on compact objects extends to a natural isomorphism
provided both functors preserve `κ`-filtered colimits. -/
theorem nonempty_iso_of_compactPartι {F G : C ⟶ D} [PreservesCardinalFilteredColimits F.hom κ]
    [PreservesCardinalFilteredColimits G.hom κ] (e : compactPartι C κ ≫ F ≅ compactPartι C κ ≫ G) :
    Nonempty (F ≅ G) := by
  have := IsCardinalAccessible.hasCardinalFilteredColimits (C := D.obj) (κ := κ)
  have h := IsCardinalAccessible.rlp_restrictCompactObjects C.obj D.obj κ
  rw [restrictCompactObjects_def] at h
  exact nonempty_iso_of_rlp_pre_app (i := compactPartι C κ) h
    (mem_cardinalFilteredColimitFunctors_iff.2 inferInstance)
    (mem_cardinalFilteredColimitFunctors_iff.2 inferInstance) e

omit [IsCardinalAccessible D.obj κ] in
private theorem nonempty_iso_comp_id {F : C ⟶ D} {G : D ⟶ C}
    [PreservesCardinalFilteredColimits F.hom κ] [PreservesCardinalFilteredColimits G.hom κ]
    {f : compactPart C κ ⟶ compactPart D κ} {g : compactPart D κ ⟶ compactPart C κ}
    (hF : compactPartι C κ ≫ F = f ≫ compactPartι D κ)
    (hG : compactPartι D κ ≫ G = g ≫ compactPartι C κ) (e : f ≫ g ≅ 𝟙 _) :
    Nonempty (F ≫ G ≅ 𝟙 C) := by
  have : PreservesCardinalFilteredColimits (F ≫ G).hom κ :=
    PreservesCardinalFilteredColimits.comp F.hom G.hom
  have : PreservesCardinalFilteredColimits (𝟙 C : C ⟶ C).hom κ :=
    PreservesCardinalFilteredColimits.id
  refine nonempty_iso_of_compactPartι (κ := κ) ?_
  erw [← Category.assoc, hF, Category.assoc, hG, ← Category.assoc, Category.comp_id]
  exact Bicategory.whiskerRightIso e _ ≪≫ Bicategory.leftUnitor _

/-- Equivalences of compact parts lift to equivalences of the accessible quasicategories.
Both underlying functors are the prescribed extensions. -/
noncomputable def indEquivalence (e : Bicategory.Equivalence (compactPart C κ) (compactPart D κ)) :
    Bicategory.Equivalence C D :=
  have := preservesCardinalFilteredColimits_indMap e.hom
  have := preservesCardinalFilteredColimits_indMap e.inv
  .mkOfAdjointifyCounit
    (nonempty_iso_comp_id (compactPartι_indMap e.hom) (compactPartι_indMap e.inv)
      e.unit.symm).some.symm
    (nonempty_iso_comp_id (compactPartι_indMap e.inv) (compactPartι_indMap e.hom)
      e.counit).some

@[simp]
lemma indEquivalence_hom (e : Bicategory.Equivalence (compactPart C κ) (compactPart D κ)) :
    (indEquivalence e).hom = indMap e.hom := (rfl)

@[simp]
lemma indEquivalence_inv (e : Bicategory.Equivalence (compactPart C κ) (compactPart D κ)) :
    (indEquivalence e).inv = indMap e.inv := (rfl)

/-- A functor between accessible quasicategories preserving `κ`-filtered colimits
and `κ`-compact objects is an equivalence exactly when its compact part is. -/
theorem isCategoricalEquivalence_iff_compactPartMap (F : C ⟶ D)
    [PreservesCardinalFilteredColimits F.hom κ] (hF : PreservesCompactObjects F κ) :
    IsCategoricalEquivalence F ↔ IsCategoricalEquivalence (compactPartMap F hF) := by
  constructor
  · intro h
    obtain ⟨e, he⟩ := h.compactObjects κ
    refine (isCategoricalEquivalence_iff_exists_equivalence _).2 ⟨e, ?_⟩
    apply compactPart_hom_ext
    rw [compactPartMap_ι]
    exact ObjectProperty.hom_ext _ he
  · intro h
    obtain ⟨e, he⟩ := (isCategoricalEquivalence_iff_exists_equivalence _).1 h
    have hι : compactPartι C κ ≫ F = e.hom ≫ compactPartι D κ := by
      rw [he, compactPartMap_ι]
    have := preservesCardinalFilteredColimits_indMap e.inv
    exact (isCategoricalEquivalence_iff_exists_equivalence _).2
      ⟨.mkOfAdjointifyCounit
        (nonempty_iso_comp_id hι (compactPartι_indMap e.inv) e.unit.symm).some.symm
        (nonempty_iso_comp_id (compactPartι_indMap e.inv) hι e.counit).some, rfl⟩

/-- The underlying simplicial map of an extension is given by left Kan extension
after composing with the inclusion of compact objects. -/
theorem indMap_hom (f : compactPart C κ ⟶ compactPart D κ) :
    (indMap f).hom =
      have := IsCardinalAccessible.hasCardinalFilteredColimits (C := D.obj) (κ := κ)
      IsCardinalAccessible.extend (f.hom ≫ (compactPartι D κ).hom) := (rfl)

end SSet.QCat
