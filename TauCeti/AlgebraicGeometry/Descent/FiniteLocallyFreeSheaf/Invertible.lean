/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Descent.FiniteLocallyFreeSheaf.Basic
public import TauCeti.AlgebraicGeometry.Descent.FiniteLocallyFreeSheaf.Pseudofunctor
public import TauCeti.AlgebraicGeometry.Descent.QuasicoherentSheaf.PullHom
import TauCeti.AlgebraicGeometry.Descent.FiniteLocallyFreeSheaf.FixedRank
import TauCeti.AlgebraicGeometry.LineBundle.Endomorphisms
import TauCeti.CategoryTheory.Bicategory.Functor.Cat.ObjectProperty
import TauCeti.CategoryTheory.Sites.Descent.StrongTrans

/-!
# Descent of invertible modules from descent of finite locally free modules

Let `f i : X i ⟶ Y` be a family of morphisms of schemes along which morphisms of finite locally
free modules on `Y` are determined by their pullbacks. A finite locally free module on `Y` is then
invertible if and only if its pullbacks to the `X i` are invertible. No flatness, finiteness or
surjectivity of the family is needed. Consequently invertible modules and their morphisms have
effective descent along every presieve along which finite locally free modules have effective
descent.

A finite locally free module is invertible if and only if its rank is one at every point, so this is
the case of rank one of
`TauCeti.AlgebraicGeometry.Descent.isConstantRank_iff_forall_pullback_of_faithful_toDescentData`.

For quasi-coherent modules that are not known to be finite locally free, invertibility can be
checked on fpqc coverings: see `TauCeti.AlgebraicGeometry.Descent.FiniteLocallyFreeSheaf.Fpqc`.

## Main results

* `TauCeti.AlgebraicGeometry.Descent.isInvertible_iff_forall_pullback_of_faithful_toDescentData`:
  a finite locally free module on `Y` is invertible if and only if its pullbacks to the `X i` are.
* `TauCeti.AlgebraicGeometry.Descent.isStackFor_invertiblePseudofunctor_of_vectPseudofunctor`:
  effective descent of finite locally free modules along a presieve implies effective descent of
  invertible modules.
* `TauCeti.AlgebraicGeometry.Descent.bijective_homMk_qcohSmul`: the endomorphisms of an invertible
  module in the fibre of `invertiblePseudofunctor` are the multiplications by global functions.
-/

public section

open CategoryTheory Opposite AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.Descent

universe u v

section

variable {ι : Type v} {Y : Scheme.{u}} {X : ι → Scheme.{u}} (f : ∀ i, X i ⟶ Y)
  [(vectPseudofunctor.toDescentData f).Faithful]

/-- If morphisms of finite locally free modules on `Y` are determined by their pullbacks along a
family `f i : X i ⟶ Y`, then a finite locally free module on `Y` is invertible if and only if its
pullbacks to the `X i` are invertible. -/
theorem isInvertible_iff_forall_pullback_of_faithful_toDescentData
    (E : FiniteLocallyFreeSheaf Y) :
    SheafOfModules.isInvertible Y E.obj ↔
      ∀ i, SheafOfModules.isInvertible (X i) ((Scheme.Modules.pullback (f i)).obj E.obj) := by
  -- Invertible modules are the finite locally free modules of constant rank `1`.
  simp only [← FiniteLocallyFreeSheaf.pullback_obj_obj,
    FiniteLocallyFreeSheaf.isInvertible_iff_forall_rank_eq_one,
    ← FiniteLocallyFreeSheaf.isConstantRank_iff _ 1]
  exact isConstantRank_iff_forall_pullback_of_faithful_toDescentData f E 1

end

/-- If finite locally free modules have effective descent relative to a presieve, then so do
invertible modules. -/
theorem isStackFor_invertiblePseudofunctor_of_vectPseudofunctor {Y : Scheme.{u}} {R : Presieve Y}
    (h : vectPseudofunctor.IsStackFor R) : invertiblePseudofunctor.IsStackFor R := by
  rw [Pseudofunctor.isStackFor_iff] at h ⊢
  have hle (T) : isInvertible.{u}.prop T ≤ isFiniteLocallyFree.prop T := fun M hM ↦
    ((InvertibleSheaf.toFiniteLocallyFree T.as.unop).obj ⟨M.obj, hM⟩).property
  -- Instance search does not unfold `vectPseudofunctor`.
  have : (isFiniteLocallyFree.fullsubcategory.toDescentData
      fun f : R.category ↦ f.obj.hom).IsEquivalence := h
  refine (Pseudofunctor.ObjectProperty.ιOfLE hle).isEquivalence_toDescentData_of_essImage _
    (fun U ↦ ObjectProperty.fullyFaithfulιOfLE (hle (.mk (op U)))) fun M hM ↦
      ⟨⟨M.obj, (isInvertible_prop_iff _ _).2 ?_⟩, ⟨Iso.refl _⟩⟩
  refine (isInvertible_iff_forall_pullback_of_faithful_toDescentData
    (fun f : R.category ↦ f.obj.hom)
    ⟨M.obj.obj, (isFiniteLocallyFree_prop_iff _ _).1 M.property⟩).2 fun f ↦ ?_
  obtain ⟨N, ⟨e⟩⟩ := hM f
  have hp := qcohPseudofunctor_map_toFunctor_obj_obj f.obj.hom.op.toLoc M.obj
  refine (congrArg (SheafOfModules.isInvertible f.obj.left) hp).mp
    ((isInvertible_prop_iff _ _).1 ?_)
  exact (isInvertible.prop _).prop_of_iso
    ((isFiniteLocallyFree.prop (.mk (op f.obj.left))).ι.mapIso e) N.property

/-- The endomorphisms of an invertible module `M` on `Z`, viewed as an object of the fibre of
`invertiblePseudofunctor` over `Z`, are the multiplications by global functions on `Z`, and distinct
functions give distinct endomorphisms. -/
theorem bijective_homMk_qcohSmul {Z : Scheme.{u}} (M : invertiblePseudofunctor.obj (.mk (op Z))) :
    Function.Bijective fun r : Γ(Z, ⊤) ↦ (ObjectProperty.homMk (qcohSmul M.obj r) : M ⟶ M) := by
  have hM : SheafOfModules.isInvertible Z M.obj.obj := (isInvertible_prop_iff _ _).1 M.property
  refine ⟨fun r s h ↦ Scheme.Modules.globalSectionsSmul_injective M.obj.obj
    congr(($h).hom.hom), fun φ ↦ ?_⟩
  obtain ⟨r, hr, -⟩ := Scheme.Modules.existsUnique_globalSectionsSmul_eq M.obj.obj φ.hom.hom
  exact ⟨r, ObjectProperty.hom_ext _ (ObjectProperty.hom_ext _ hr)⟩

end TauCeti.AlgebraicGeometry.Descent
