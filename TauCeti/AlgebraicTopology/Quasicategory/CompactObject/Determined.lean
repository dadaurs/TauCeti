/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.Extension
public import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.Diagram
public import TauCeti.AlgebraicTopology.Quasicategory.CategoricalEquivalence
import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.Density
import TauCeti.AlgebraicTopology.Quasicategory.Conservative
import TauCeti.AlgebraicTopology.Quasicategory.FullyFaithful.Equivalence

/-!
# An accessible quasicategory is determined by its compact objects

Let `C` be a `κ`-accessible quasicategory. A functor on `C` that preserves `κ`-filtered colimits is
determined up to equivalence by its restriction to the full subcategory `C^κ` of `κ`-compact objects
(`SSet.QCat.nonempty_iso_of_compactPartι_comp`), and every functor on `C^κ` extends to such a
functor on `C`. A homotopy between two such functors is a natural equivalence if its components at
the `κ`-compact objects are equivalences (`SSet.QCat.isEquivalence_component_of_isCardinalCompact`).
Hence a categorical equivalence `C^κ ≃ D^κ` between the `κ`-compact objects of two `κ`-accessible
quasicategories extends to a categorical equivalence `C ≃ D`
(`SSet.QCat.exists_isCategoricalEquivalence_of_compactPart`).

## References

* J. Lurie, *Higher Topos Theory*, Propositions 5.3.5.10 and 5.4.2.2.
-/

public section

open CategoryTheory MonoidalClosed Opposite Simplicial

universe w u

namespace SSet.QCat

open HomotopyCategory

variable {C D : QCat.{u}} {κ : Cardinal.{w}} [IsCardinalAccessible C.obj κ]

omit [IsCardinalAccessible C.obj κ] in
/-- A trivial fibration of quasicategories reflects equivalence of objects. -/
private lemma exists_isEquivalence_of_rlp {A B : SSet.{u}} [Quasicategory A] [Quasicategory B]
    {r : A ⟶ B} (hr : (MorphismProperty.monomorphisms SSet.{u}).rlp r) {x y : A _⦋0⦌}
    (h : ∃ a : Edge (r.app _ x) (r.app _ y), a.IsEquivalence) :
    ∃ b : Edge x y, b.IsEquivalence := by
  have : (mapHomotopyCategory r).IsEquivalence :=
    (IsCategoricalEquivalence.of_rlp_monomorphisms (X := ⟨A, inferInstance⟩)
      (Y := ⟨B, inferInstance⟩) (p := ObjectProperty.homMk r) hr).isEquivalence_mapHomotopyCategory
  obtain ⟨i⟩ := nonempty_iso_mk_iff.2 h
  exact nonempty_iso_mk_iff.1 ⟨(mapHomotopyCategory r).preimageIso i⟩

omit [IsCardinalAccessible C.obj κ] in
private lemma restrictCompactObjects_app (H : C ⟶ D)
    (x : (cardinalFilteredColimitFunctors C.obj D.obj κ : SSet) _⦋0⦌)
    (hx : x.val = (ihomObj₀Equiv C.obj D.obj).symm H.hom) :
    (restrictCompactObjects C.obj D.obj κ).app _ x =
      (ihomObj₀Equiv (compactPart C κ).obj D.obj).symm (compactPartι C κ ≫ H).hom := by
  rw [restrictCompactObjects_def, NatTrans.comp_app_apply]
  refine (congrArg _ hx).trans ?_
  exact pre_app_app_ihomObj₀Equiv_symm _ _

/-- Two functors on a `κ`-accessible quasicategory that preserve `κ`-filtered colimits are
equivalent if their restrictions to the `κ`-compact objects are equivalent. -/
theorem nonempty_iso_of_compactPartι_comp [HasCardinalFilteredColimits D.obj κ] {F G : C ⟶ D}
    [hF : PreservesCardinalFilteredColimits F.hom κ]
    [hG : PreservesCardinalFilteredColimits G.hom κ]
    (e : compactPartι C κ ≫ F ≅ compactPartι C κ ≫ G) : Nonempty (F ≅ G) := by
  obtain ⟨a, ha⟩ := exists_isEquivalence_of_iso e
  obtain ⟨b, hb⟩ := exists_isEquivalence_of_rlp
    (IsCardinalAccessible.rlp_restrictCompactObjects C.obj D.obj κ)
    (x := ⟨_, mem_cardinalFilteredColimitFunctors_iff.2 hF⟩)
    (y := ⟨_, mem_cardinalFilteredColimitFunctors_iff.2 hG⟩)
    ⟨a.ofEq (restrictCompactObjects_app F _ rfl).symm (restrictCompactObjects_app G _ rfl).symm,
      (Edge.isEquivalence_ofEq_iff _ _).2 ha⟩
  exact nonempty_iso_of_isEquivalence (hb.map (cardinalFilteredColimitFunctors C.obj D.obj κ).ι)

/-- A homotopy between functors on a `κ`-accessible quasicategory that preserve `κ`-filtered
colimits is a natural equivalence if its components at the `κ`-compact objects are equivalences. -/
theorem isEquivalence_component_of_isCardinalCompact [HasCardinalFilteredColimits D.obj κ]
    {F G : C.obj ⟶ D.obj} [hF : PreservesCardinalFilteredColimits F κ]
    [hG : PreservesCardinalFilteredColimits G κ] (H : Homotopy F G)
    (h : ∀ x : C.obj _⦋0⦌, IsCardinalCompact x κ → (H.component x).IsEquivalence)
    (x : C.obj _⦋0⦌) : (H.component x).IsEquivalence := by
  let S := cardinalFilteredColimitFunctors C.obj D.obj κ
  let a := (ihomEdgeEquiv F G).symm H
  -- The homotopy as an edge of the quasicategory of functors that preserve `κ`-filtered colimits.
  have ha : a.edge ∈ S.obj _ := by
    simp only [S, cardinalFilteredColimitFunctors_def]
    exact (Edge.mem_fullEnhancedSubcategory_obj_iff _ a).2 ⟨by simpa using hF, by simpa using hG⟩
  let b : Edge (X := (S : SSet)) ⟨_, mem_cardinalFilteredColimitFunctors_iff.2 hF⟩
      ⟨_, mem_cardinalFilteredColimitFunctors_iff.2 hG⟩ :=
    Edge.mk ⟨a.edge, ha⟩ (Subtype.ext a.src_eq) (Subtype.ext a.tgt_eq)
  have hb : (b.map (restrictCompactObjects C.obj D.obj κ)).IsEquivalence := by
    rw [Edge.isEquivalence_iff_forall_isEquivalence_map_evalAt]
    intro y
    refine (Edge.isEquivalence_iff_of_edge_eq ?_).2
      (h y.val ((mem_compactObjects_obj_zero_iff _).1 y.property))
    rw [Homotopy.component_eq_ofEq_map_evalAt]
    refine .trans ?_ (Edge.ofEq_edge _ _ _).symm
    rw [Edge.map_edge, Edge.map_edge, Edge.map_edge, restrictCompactObjects_def,
      NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, pre_app_comp_evalAt]
    rfl
  have : (mapHomotopyCategory (restrictCompactObjects C.obj D.obj κ)).IsEquivalence :=
    (IsCategoricalEquivalence.of_rlp_monomorphisms (X := ⟨(S : SSet), inferInstance⟩)
      (Y := ⟨_, inferInstance⟩) (p := ObjectProperty.homMk (restrictCompactObjects C.obj D.obj κ))
      (IsCardinalAccessible.rlp_restrictCompactObjects _ _ κ)).isEquivalence_mapHomotopyCategory
  have hb' : b.IsEquivalence :=
    (reflectsIsomorphisms_mapHomotopyCategory_iff _).1 inferInstance b hb
  rw [Homotopy.component_eq_ofEq_map_evalAt, Edge.isEquivalence_ofEq_iff]
  exact ((Edge.isEquivalence_iff_of_edge_eq (e := b.map S.ι) (e' := a) rfl).1
    (hb'.map S.ι)).map _

variable (κ) in
/-- A functor on the `κ`-compact objects of a `κ`-accessible quasicategory extends to a functor
that preserves `κ`-filtered colimits. -/
theorem exists_compactPartι_comp_eq [HasCardinalFilteredColimits D.obj κ]
    (f : compactPart C κ ⟶ D) : ∃ F : C ⟶ D,
      PreservesCardinalFilteredColimits F.hom κ ∧ compactPartι C κ ≫ F = f := by
  obtain ⟨⟨F, hF⟩, h⟩ := app_surjective_of_rlp_monomorphisms
    (IsCardinalAccessible.rlp_restrictCompactObjects C.obj D.obj κ) _
    ((ihomObj₀Equiv _ _).symm f.hom)
  obtain ⟨F, rfl⟩ := (ihomObj₀Equiv _ _).symm.surjective F
  refine ⟨ObjectProperty.homMk F, mem_cardinalFilteredColimitFunctors_iff.1 hF, ?_⟩
  ext1
  apply (ihomObj₀Equiv _ _).symm.injective
  rw [← h, restrictCompactObjects_def]
  exact (pre_app_app_ihomObj₀Equiv_symm _ _).symm

/-- **Accessible quasicategories are determined by their compact objects.** A categorical
equivalence between the quasicategories of `κ`-compact objects of two `κ`-accessible quasicategories
`C` and `D` extends to a categorical equivalence `C ⟶ D`. -/
theorem exists_isCategoricalEquivalence_of_compactPart [IsCardinalAccessible D.obj κ]
    {f : compactPart C κ ⟶ compactPart D κ} (hf : IsCategoricalEquivalence f) :
    ∃ F : C ⟶ D, IsCategoricalEquivalence F ∧
      compactPartι C κ ≫ F = f ≫ compactPartι D κ := by
  have := IsCardinalAccessible.hasCardinalFilteredColimits (C := C.obj) (κ := κ)
  have := IsCardinalAccessible.hasCardinalFilteredColimits (C := D.obj) (κ := κ)
  obtain ⟨⟨f, g, η, ε, _⟩, rfl⟩ := (isCategoricalEquivalence_iff_exists_equivalence f).1 hf
  dsimp only
  obtain ⟨F, hF, hF'⟩ := exists_compactPartι_comp_eq κ (f ≫ compactPartι D κ)
  obtain ⟨G, hG, hG'⟩ := exists_compactPartι_comp_eq κ (g ≫ compactPartι C κ)
  have h₁ : PreservesCardinalFilteredColimits (F ≫ G).hom κ :=
    inferInstanceAs (PreservesCardinalFilteredColimits (F.hom ≫ G.hom) κ)
  have h₂ : PreservesCardinalFilteredColimits (G ≫ F).hom κ :=
    inferInstanceAs (PreservesCardinalFilteredColimits (G.hom ≫ F.hom) κ)
  have h₃ (X : QCat.{u}) : PreservesCardinalFilteredColimits (𝟙 X : X ⟶ X).hom κ :=
    inferInstanceAs (PreservesCardinalFilteredColimits (𝟙 X.obj) κ)
  have h₁' : compactPartι C κ ≫ F ≫ G = (f ≫ g) ≫ compactPartι C κ :=
    (congrArg (· ≫ G) hF').trans (congrArg (f ≫ ·) hG')
  have h₂' : compactPartι D κ ≫ G ≫ F = (g ≫ f) ≫ compactPartι D κ :=
    (congrArg (· ≫ F) hG').trans (congrArg (g ≫ ·) hF')
  obtain ⟨η'⟩ : Nonempty (𝟙 C ≅ F ≫ G) := nonempty_iso_of_compactPartι_comp (κ := κ) (eqToIso
      ((Category.comp_id _).trans (Category.id_comp _).symm) ≪≫
      Bicategory.whiskerRightIso η (compactPartι C κ) ≪≫ eqToIso h₁'.symm)
  obtain ⟨ε'⟩ : Nonempty (G ≫ F ≅ 𝟙 D) := nonempty_iso_of_compactPartι_comp (κ := κ) (eqToIso h₂' ≪≫
      Bicategory.whiskerRightIso ε (compactPartι D κ) ≪≫ eqToIso
      ((Category.id_comp _).trans (Category.comp_id _).symm))
  exact ⟨F, (isCategoricalEquivalence_iff_exists_equivalence F).2
    ⟨.mkOfAdjointifyCounit η' ε', rfl⟩, hF'⟩

end SSet.QCat
