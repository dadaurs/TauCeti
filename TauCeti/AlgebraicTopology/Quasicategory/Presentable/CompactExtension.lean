/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.EquivalentFunctors
public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.Cardinal
import TauCeti.AlgebraicTopology.Quasicategory.CategoricalEquivalence.Presentable
import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.AdjointFunctor
import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.CardinalSmallColimit
import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.Extension
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexSmallModel

/-!
# Extension of functors from a model of the compact objects

Let `C` be a `κ`-presentable quasicategory and let `f : A ⟶ C^κ` be a categorical equivalence. A
functor `g : A ⟶ E` to a locally small quasicategory with small colimits, which preserves `κ`-small
colimits, extends to a functor `C ⟶ E` that preserves small colimits
(`SSet.QCat.exists_extension_of_compactPart`), and the extension is unique up to equivalence
(`SSet.QCat.equivalentFunctors_of_compactPart`).

## References

* J. Lurie, *Higher Topos Theory*, Propositions 5.3.5.10 and 5.5.1.9.
-/

public section

open CategoryTheory Simplicial Opposite

universe w u

namespace SSet

open HomotopyCategory

/-- The values of equivalent functors are equivalent. -/
lemma EquivalentFunctors.nonempty_iso_app {X Y : SSet.{u}} [Quasicategory Y] {f g : X ⟶ Y}
    (h : EquivalentFunctors f g) (x : X _⦋0⦌) : Nonempty (mk (f.app _ x) ≅ mk (g.app _ x)) := by
  obtain ⟨a, ha⟩ := iff_exists_edge.1 h
  have := nonempty_iso_mk_iff.2 ⟨_, ha.map (evalAt x Y)⟩
  rwa [evalAt_app_ihomObj₀Equiv_symm, evalAt_app_ihomObj₀Equiv_symm] at this

namespace QCat

/-- A trivial fibration detects equivalent vertices. -/
private lemma nonempty_iso_mk_of_rlp {X Y : SSet.{u}} [Quasicategory X] [Quasicategory Y]
    {F : X ⟶ Y} (hF : (MorphismProperty.monomorphisms SSet.{u}).rlp F) {a b : X _⦋0⦌}
    (h : Nonempty (mk (F.app _ a) ≅ mk (F.app _ b))) : Nonempty (mk a ≅ mk b) := by
  have := (IsCategoricalEquivalence.of_rlp_monomorphisms (X := ⟨X, inferInstance⟩)
    (Y := ⟨Y, inferInstance⟩) hF).isEquivalence_mapHomotopyCategory
  exact ⟨(mapHomotopyCategory F).preimageIso h.some⟩

variable {κ : Cardinal.{w}} {A C E : QCat.{max w u}} [IsCardinalAccessible C.obj κ]
  {f : A ⟶ compactPart C κ}

/-- Functors that preserve `κ`-filtered colimits are equivalent if they are equivalent on the
`κ`-compact objects. -/
theorem equivalentFunctors_of_compactPart (hf : IsCategoricalEquivalence f)
    [HasCardinalFilteredColimits E.obj κ] {G G' : C.obj ⟶ E.obj}
    [PreservesCardinalFilteredColimits G κ] [PreservesCardinalFilteredColimits G' κ]
    (h : EquivalentFunctors (f.hom ≫ (compactPartι C κ).hom ≫ G)
      (f.hom ≫ (compactPartι C κ).hom ≫ G')) : EquivalentFunctors G G' := by
  obtain ⟨l, -, hl⟩ := hf.exists_equivalentFunctors
  have hι : EquivalentFunctors ((C.obj.compactObjects κ).ι ≫ G)
      ((C.obj.compactObjects κ).ι ≫ G') := by
    have h' (G : C.obj ⟶ E.obj) : EquivalentFunctors ((C.obj.compactObjects κ).ι ≫ G)
        (l ≫ f.hom ≫ (compactPartι C κ).hom ≫ G) :=
      (EquivalentFunctors.comp_right hl.symm ((compactPartι C κ).hom ≫ G)).trans
        (.of_eq (Category.assoc _ _ _))
    exact (h' G).trans ((h.comp_left l).trans (h' G').symm)
  have hι' : Nonempty (mk ((ihomObj₀Equiv _ _).symm ((C.obj.compactObjects κ).ι ≫ G)) ≅
      mk ((ihomObj₀Equiv _ _).symm ((C.obj.compactObjects κ).ι ≫ G'))) := hι
  have hv (G : C.obj ⟶ E.obj) (hG : PreservesCardinalFilteredColimits G κ) :
      ∃ v : (cardinalFilteredColimitFunctors C.obj E.obj κ : SSet) _⦋0⦌,
        (cardinalFilteredColimitFunctors C.obj E.obj κ).ι.app _ v = (ihomObj₀Equiv _ _).symm G ∧
        (restrictCompactObjects C.obj E.obj κ).app _ v =
          (ihomObj₀Equiv _ _).symm ((C.obj.compactObjects κ).ι ≫ G) := by
    refine ⟨⟨_, mem_cardinalFilteredColimitFunctors_iff.2 hG⟩, rfl, ?_⟩
    rw [restrictCompactObjects_def, NatTrans.comp_app, ConcreteCategory.comp_apply]
    exact pre_app_app_ihomObj₀Equiv_symm (C.obj.compactObjects κ).ι G
  obtain ⟨v, hv₁, hv₂⟩ := hv G ‹_›
  obtain ⟨v', hv₁', hv₂'⟩ := hv G' ‹_›
  rw [← hv₂, ← hv₂'] at hι'
  have hj := nonempty_iso_mk_of_rlp
    (IsCardinalAccessible.rlp_restrictCompactObjects C.obj E.obj κ) hι'
  have k := (mapHomotopyCategory (cardinalFilteredColimitFunctors C.obj E.obj κ).ι).mapIso hj.some
  rw [EquivalentFunctors, ← hv₁, ← hv₁']
  exact ⟨k⟩

omit [IsCardinalAccessible C.obj κ] in
/-- The extension preserves `κ`-compact objects if the given functor has `κ`-compact values. -/
theorem isCardinalCompact_app_of_compactPart (hf : IsCategoricalEquivalence f) {g : A.obj ⟶ E.obj}
    {G : C.obj ⟶ E.obj} (h : EquivalentFunctors (f.hom ≫ (compactPartι C κ).hom ≫ G) g)
    (hg : ∀ a, IsCardinalCompact (g.app _ a) κ) (x : C.obj _⦋0⦌) (hx : IsCardinalCompact x κ) :
    IsCardinalCompact (G.app _ x) κ := by
  obtain ⟨l, -, hl⟩ := hf.exists_equivalentFunctors
  let x' : (compactPart C κ).obj _⦋0⦌ := ⟨x, (mem_compactObjects_obj_zero_iff _).2 hx⟩
  obtain ⟨i⟩ := hl.nonempty_iso_app x'
  obtain ⟨j⟩ := h.nonempty_iso_app (l.app _ x')
  obtain ⟨a, ha⟩ := nonempty_iso_mk_iff.1
    ⟨(mapHomotopyCategory ((compactPartι C κ).hom ≫ G)).mapIso i.symm ≪≫ j⟩
  exact ha.isCardinalCompact_iff.2 (hg _)

variable [HasColimitsOfSize.{w, u} C.obj] [HasColimitsOfSize.{w, u} E.obj]
  [IsLocallySmall.{w} E.obj]

/-- **Extension from the compact objects.** A functor on a model of the `κ`-compact objects of a
`κ`-presentable quasicategory extends to a functor that preserves small colimits, if it preserves
`κ`-small colimits. -/
theorem exists_extension_of_compactPart (hf : IsCategoricalEquivalence f) (g : A.obj ⟶ E.obj)
    [PreservesCardinalSmallColimits g κ] :
    ∃ G : C.obj ⟶ E.obj, PreservesColimitsOfSize.{w, u} G ∧
      EquivalentFunctors (f.hom ≫ (compactPartι C κ).hom ≫ G) g := by
  have : Fact κ.IsRegular := ⟨IsCardinalAccessible.isRegular C.obj⟩
  have := HasColimitsOfSize.hasCardinalFilteredColimits.{w, u} E.obj κ
  obtain ⟨e, rfl⟩ := (isCategoricalEquivalence_iff_exists_equivalence f).1 hf
  have he : IsCategoricalEquivalence e.inv :=
    (isCategoricalEquivalence_iff_exists_equivalence _).2 ⟨e.symm, rfl⟩
  have : PreservesCardinalSmallColimits e.inv.hom κ := he.preservesCardinalSmallColimits
  obtain ⟨⟨G, hG⟩, h⟩ := exists_app_eq_of_rlp
    (IsCardinalAccessible.rlp_restrictCompactObjects (C := C.obj) (D := E.obj) (κ := κ))
    ((ihomObj₀Equiv _ _).symm (e.inv.hom ≫ g))
  obtain ⟨G, rfl⟩ := (ihomObj₀Equiv _ _).symm.surjective G
  have hG := mem_cardinalFilteredColimitFunctors_iff.1 hG
  have h' : (C.obj.compactObjects κ).ι ≫ G = e.inv.hom ≫ g := by
    rw [restrictCompactObjects_def, NatTrans.comp_app, ConcreteCategory.comp_apply] at h
    exact (ihomObj₀Equiv _ _).symm.injective ((pre_app_app_ihomObj₀Equiv_symm _ _).symm.trans h)
  have hG' : PreservesCardinalSmallColimits ((C.obj.compactObjects κ).ι ≫ G) κ := by
    rw [h']
    exact PreservesCardinalSmallColimits.comp e.inv.hom g
  let G₁ : C ⟶ E := ObjectProperty.homMk G
  have : PreservesCardinalFilteredColimits G₁.hom κ := hG
  have : PreservesCardinalSmallColimits ((C.obj.compactObjects κ).ι ≫ G₁.hom) κ := hG'
  refine ⟨G, preservesColimitsOfSize_of_preservesCardinalSmallColimits (κ := κ) G₁, ?_⟩
  refine (EquivalentFunctors.of_eq (congrArg (e.hom.hom ≫ ·) h')).trans ?_
  exact ((EquivalentFunctors.iff_exists_edge.2 (exists_isEquivalence_of_iso e.unit)).symm.comp_right
    g).trans (.of_eq (Category.id_comp g))

end QCat

end SSet
