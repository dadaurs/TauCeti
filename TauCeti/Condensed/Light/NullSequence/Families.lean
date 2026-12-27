/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Mod.CofreeComonad
public import TauCeti.Condensed.Light.InternalHom.Basic
public import TauCeti.Condensed.Light.NullSequence.Monoid
public import TauCeti.Condensed.Light.NullSequence.Sections

import TauCeti.Condensed.Light.Basic
import TauCeti.Topology.Category.LightProfinite.Cartesian

/-!
# Sections of the internal Hom out of the null-sequence module

The sections over a light profinite set `S` of the internal Hom `nullSeq R ⟶[LightCondMod R] M` are
the families of null sequences in `M` parametrized by `S`: the sections of `M` over `ℕ∪{∞} × S`
that vanish on `{∞} × S`. We call `TauCeti.nullFamily` the additive map that sends a section of the
internal Hom to its family, and describe under it

* restriction of the parameter space (`TauCeti.nullFamily_map`);
* maps of the coefficient module (`TauCeti.nullFamily_ihom_map`);
* precomposition by the endomorphism of `nullSeq R` induced by a self-map of `ℕ∪{∞}`
  (`TauCeti.nullFamily_pre_nullSeqMap`);
* the counit of the internal Hom out of the algebra `nullSeq R`, which is the evaluation at the
  index `0` (`TauCeti.ihomCounit_nullSeq_app`).
-/

public section

universe u

open CategoryTheory Category MonoidalCategory LightCondensed Opposite MonoidalClosed MonObj

namespace TauCeti

variable {R : Type u} [CommRing R] {M N : LightCondMod R} {S T : LightProfinite.{u}}

/-- The family of null sequences, a section over `ℕ∪{∞} × S` which vanishes on `{∞} × S`,
corresponding to a section over `S` of the internal Hom out of the null-sequence module. -/
noncomputable def nullFamily :
    ((ihom (nullSeq R)).obj M).obj.obj (op S) →+ M.obj.obj (op (liftedSequence ⊗ S)) :=
  (AddSubgroup.subtype _).comp ((tensorHomSectionsAddEquiv R (nullSeq R) M S).symm.trans
    (nullSeqTensorFreeHomEquiv R S M)).toAddMonoidHom

/-- The family of null sequences of a map out of `nullSeq R ⊗ R[S]`. -/
private lemma nullFamily_tensorHomSectionsAddEquiv
    (g : nullSeq R ⊗ (free R).obj S.toCondensed ⟶ M) :
    nullFamily (tensorHomSectionsAddEquiv R (nullSeq R) M S g) =
      nullSeqTensorFreeHomEquiv R S M g := by
  simp [nullFamily]

/-- Families of null sequences vanish at infinity. -/
@[simp]
lemma map_inftyPoint_nullFamily (x : ((ihom (nullSeq R)).obj M).obj.obj (op S)) :
    M.obj.map (inftyPoint ▷ S).op (nullFamily x) = 0 := by
  obtain ⟨g, rfl⟩ := (tensorHomSectionsAddEquiv R (nullSeq R) M S).surjective x
  rw [nullFamily_tensorHomSectionsAddEquiv]
  exact AddMonoidHom.mem_ker.mp (nullSeqTensorFreeHomEquiv R S M g).property

/-- A section of the internal Hom out of the null-sequence module is determined by its family of
null sequences. -/
lemma nullFamily_injective : Function.Injective (nullFamily (M := M) (S := S)) :=
  Subtype.val_injective.comp (AddEquiv.injective _)

/-- Every section over `ℕ∪{∞} × S` that vanishes on `{∞} × S` is the family of null sequences of a
section of the internal Hom out of the null-sequence module. -/
lemma exists_nullFamily_eq (y : M.obj.obj (op (liftedSequence ⊗ S)))
    (hy : M.obj.map (inftyPoint ▷ S).op y = 0) :
    ∃ x : ((ihom (nullSeq R)).obj M).obj.obj (op S), nullFamily x = y :=
  ⟨tensorHomSectionsAddEquiv R (nullSeq R) M S ((nullSeqTensorFreeHomEquiv R S M).symm
    ⟨y, AddMonoidHom.mem_ker.mpr hy⟩), by
      rw [nullFamily_tensorHomSectionsAddEquiv, AddEquiv.apply_symm_apply]⟩

/-- Restricting the parameter space restricts the family in the second coordinate. -/
lemma nullFamily_map (f : T ⟶ S) (x : ((ihom (nullSeq R)).obj M).obj.obj (op S)) :
    nullFamily (((ihom (nullSeq R)).obj M).obj.map f.op x) =
      M.obj.map (liftedSequence ◁ f).op (nullFamily x) := by
  obtain ⟨g, rfl⟩ := (tensorHomSectionsAddEquiv R (nullSeq R) M S).surjective x
  rw [← tensorHomSectionsAddEquiv_naturality, nullFamily_tensorHomSectionsAddEquiv,
    nullFamily_tensorHomSectionsAddEquiv, nullSeqTensorFreeHomEquiv_whiskerLeft_val]

/-- A map of coefficient modules is applied to the family. -/
lemma nullFamily_ihom_map (f : M ⟶ N) (x : ((ihom (nullSeq R)).obj M).obj.obj (op S)) :
    nullFamily (((ihom (nullSeq R)).map f).hom.app (op S) x) =
      f.hom.app (op (liftedSequence ⊗ S)) (nullFamily x) := by
  obtain ⟨g, rfl⟩ := (tensorHomSectionsAddEquiv R (nullSeq R) M S).surjective x
  rw [← tensorHomSectionsAddEquiv_postcomp, nullFamily_tensorHomSectionsAddEquiv,
    nullFamily_tensorHomSectionsAddEquiv, nullSeqTensorFreeHomEquiv_postcomp_val]

/-- Precomposition by the endomorphism of the null-sequence module induced by a self-map of
`ℕ∪{∞}` reindexes the family along this map. -/
lemma nullFamily_pre_nullSeqMap (φ : liftedSequence.{u} ⟶ liftedSequence.{u})
    (hφ : inftyPoint ≫ φ = inftyPoint) (x : ((ihom (nullSeq R)).obj M).obj.obj (op S)) :
    nullFamily (((pre (nullSeqMap R φ hφ)).app M).hom.app (op S) x) =
      M.obj.map (φ ▷ S).op (nullFamily x) := by
  obtain ⟨g, rfl⟩ := (tensorHomSectionsAddEquiv R (nullSeq R) M S).surjective x
  rw [← tensorHomSectionsAddEquiv_precomp, nullFamily_tensorHomSectionsAddEquiv,
    nullFamily_tensorHomSectionsAddEquiv, nullSeqTensorFreeHomEquiv_nullSeqMap_val]

/-- The inclusion of the first term into the null-sequence module, in a family. -/
private lemma map_sequenceHead_comp_nullSeqQuotient :
    (free R).map (lightProfiniteToLightCondSet.map (sequenceHead S)) ≫ nullSeqQuotient R S =
      (λ_ _).inv ≫ η[nullSeq R] ▷ (free R).obj S.toCondensed := by
  let F := lightProfiniteToLightCondSet ⋙ free R
  have h : (λ_ (F.obj S)).inv ≫ Functor.LaxMonoidal.ε F ▷ F.obj S =
      F.map (λ_ S).inv ≫ Functor.OplaxMonoidal.δ F (𝟙_ LightProfinite) S := by
    rw [Functor.OplaxMonoidal.left_unitality, Category.assoc, Category.assoc, ← comp_whiskerRight,
      Functor.Monoidal.η_ε, id_whiskerRight, Category.comp_id]
  have h' := Functor.OplaxMonoidal.δ_natural_left F sequenceZero S
  rw [← leftUnitor_inv_comp_sequenceZero_whiskerRight, nullSeqQuotient_def, nullSeq_one_def,
    comp_whiskerRight, comp_whiskerRight, Category.assoc]
  refine Eq.trans ?_ ((reassoc_of% h) _).symm
  refine Eq.trans ?_ (congrArg (F.map (λ_ S).inv ≫ ·) ((reassoc_of% h') _)).symm
  exact (congrArg (· ≫ _) (F.map_comp (λ_ S).inv (sequenceZero ▷ S))).trans
    (Category.assoc _ _ _)

/-- **The counit is the evaluation at the first index**: the counit of the internal Hom out of the
null-sequence algebra sends a section to the restriction of its family of null sequences along
`{0} × S`. -/
lemma ihomCounit_nullSeq_app (x : ((ihom (nullSeq R)).obj M).obj.obj (op S)) :
    ((ihomCounit (nullSeq R)).app M).hom.app (op S) x =
      M.obj.map (sequenceHead S).op (nullFamily x) := by
  obtain ⟨g, rfl⟩ := (tensorHomSectionsAddEquiv R (nullSeq R) M S).surjective x
  rw [nullFamily_tensorHomSectionsAddEquiv, nullSeqTensorFreeHomEquiv_apply_val,
    ← LightProfinite.freeModuleHomEquiv_comp, reassoc_of% map_sequenceHead_comp_nullSeqQuotient,
    tensorHomSectionsAddEquiv_apply, ihomCounit_app]
  refine (LightProfinite.freeModuleHomEquiv_postcomp _ _).symm.trans (congrArg _ ?_)
  refine (comp_cofreeModπ _ _).trans ?_
  rw [uncurry_curry, freeModι_def, Category.assoc]

end TauCeti
