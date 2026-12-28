/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.HomotopyCategory
public import TauCeti.AlgebraicTopology.SimplicialSet.InternalHom.Op

/-!
# Opposite diagrams and equivalences

The self-adjunction of simplicial reversal carries equivalent diagrams
to equivalent diagrams. We pass through the opposite internal hom to
reverse an invertible natural transformation.
-/

public section

universe u

open CategoryTheory Simplicial MonoidalClosed

namespace SSet.corr

/-- Equivalent diagrams on the opposite give equivalent diagrams in the opposite. -/
lemma nonempty_iso_opHomEquiv {X C : SSet.{u}} [Quasicategory C] {f g : X.op ⟶ C}
    (h : Nonempty (HomotopyCategory.mk ((ihomObj₀Equiv X.op C).symm f) ≅
      HomotopyCategory.mk ((ihomObj₀Equiv X.op C).symm g))) :
    Nonempty (HomotopyCategory.mk ((ihomObj₀Equiv X C.op).symm
      ((opEquivalence.toAdjunction.homEquiv X C) f)) ≅
      HomotopyCategory.mk ((ihomObj₀Equiv X C.op).symm
        ((opEquivalence.toAdjunction.homEquiv X C) g))) := by
  obtain ⟨i⟩ := h
  obtain ⟨e, he⟩ := HomotopyCategory.nonempty_iso_mk_iff.1 ⟨i.symm⟩
  let j : X ⟶ X.op.op := opEquivalence.unit.app X
  let p := (ihomOpIso X.op C).hom ≫ (pre j).app C.op
  have hp (a : X.op ⟶ C) :
      p.app _ (opObjEquiv.symm ((ihomObj₀Equiv X.op C).symm a)) =
        (ihomObj₀Equiv X C.op).symm ((opEquivalence.toAdjunction.homEquiv X C) a) := by
    unfold p
    rw [NatTrans.comp_app_apply, ihomOpIso_hom_app_ihomObj₀Equiv_symm,
      pre_app_app_ihomObj₀Equiv_symm]
    rfl
  rw [← hp, ← hp]
  exact HomotopyCategory.nonempty_iso_mk_iff.2 ⟨_, ((Edge.isEquivalence_opEquiv_iff e).2 he).map p⟩

end SSet.corr
