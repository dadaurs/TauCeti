/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Descent.FiniteLocallyFreeSheaf.Pseudofunctor
public import TauCeti.AlgebraicGeometry.Sites.VTopology.Basic
import TauCeti.AlgebraicGeometry.Descent.Perfection.Limit
import TauCeti.AlgebraicGeometry.Descent.Perfection.Noetherian
import TauCeti.AlgebraicGeometry.Descent.Perfection.Prestack
import TauCeti.AlgebraicGeometry.Limits.Affine.CharPSpec
import TauCeti.AlgebraicGeometry.Limits.Affine.VCover.Presentation
import TauCeti.AlgebraicGeometry.Sites.VTopology.Affine

/-!
# Vector bundles on perfections form a stack for the v-topology

Let `p` be a prime and let `C_p` be the category of quasi-compact quasi-separated schemes over
`𝔽_p` (`AlgebraicGeometry.QCQSCharPScheme`). This file proves the theorem of Bhatt and Scholze
that the pseudofunctor `U ↦ Vect(U^perf)` of finite locally free modules on the perfection is a
stack for the v-topology of `C_p`
(`AlgebraicGeometry.QCQSCharPScheme.isStack_perfection_comp_vectPseudofunctor_vTopology`): for a
v-covering of `U`, a finite locally free module on `U^perf` is the same as a family of finite
locally free modules on the perfections of the members of the covering together with a descent
datum. No finiteness condition is imposed on the schemes or on the morphisms of the covering
beyond those in the definition of `C_p`.

By `AlgebraicGeometry.QCQSCharPScheme.isStack_vTopology_iff` it suffices to treat Zariski
coverings, which is done in `TauCeti.AlgebraicGeometry.Descent.Perfection.Fppf`, and a single
morphism `Spec B ⟶ Spec A` of `C_p` induced by a v-cover `A ⟶ B`
(`AlgebraicGeometry.QCQSCharPScheme.isStackFor_perfection_comp_vectPseudofunctor_of_isVCover`). The
latter is reduced to v-covers of finite type of Noetherian rings
(`AlgebraicGeometry.QCQSCharPScheme.isStackFor_perfection_comp_vectPseudofunctor_of_finiteType`)
by two passages to a cofiltered limit of covers, both of which use that `U ↦ Vect(U^perf)` is a
prestack for the v-topology and is continuous along inverse systems with affine transition maps
(`isStackFor_perfection_comp_vectPseudofunctor_singleton_of_isLimit`):

1. If `A ⟶ B` is of finite presentation, then it is a filtered colimit of v-covers `A i ⟶ B i`
   of finite presentation between rings of finite type over `ℤ`
   (`RingHom.IsVCover.exists_isColimit_finiteType_of_finitePresentation`), and these rings are
   Noetherian.
2. In general `B` is a filtered colimit of rings `B i` such that `A ⟶ B i` is a v-cover of
   finite presentation (`RingHom.IsVCover.ind_finitePresentation`).

## Main results

* `AlgebraicGeometry.QCQSCharPScheme.isStackFor_perfection_comp_vectPseudofunctor_of_isVCover`:
  effective descent for `U ↦ Vect(U^perf)` along `Spec B ⟶ Spec A` for a v-cover `A ⟶ B` of
  rings in which `p` vanishes.
* `AlgebraicGeometry.QCQSCharPScheme.isStack_perfection_comp_vectPseudofunctor_vTopology`:
  `U ↦ Vect(U^perf)` is a stack for the v-topology of `C_p`.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Theorem 4.1 (ii), for Witt vectors of length one.
-/

public section

universe u

open CategoryTheory Limits Opposite TauCeti.AlgebraicGeometry.Descent

namespace AlgebraicGeometry.QCQSCharPScheme

variable {p : ℕ} [Fact p.Prime] {A B : CommRingCat.{u}}

/-- The case of a v-cover of finite presentation in
`isStackFor_perfection_comp_vectPseudofunctor_of_isVCover`: the cover is the limit of v-covers of
finite type of Noetherian rings. -/
private theorem isStackFor_perfection_comp_vectPseudofunctor_of_finitePresentation (φ : A ⟶ B)
    (hA : (p : A) = 0) (hB : (p : B) = 0) (hφ : φ.hom.IsVCover)
    (hfp : φ.hom.FinitePresentation) :
    ((perfection p).op.toPseudofunctor.comp vectPseudofunctor).IsStackFor
      (.singleton (specMap φ hA hB)) := by
  obtain ⟨I, _, _, DA, DB, g, a, b, ⟨ha⟩, ⟨hb⟩, h⟩ :=
    hφ.exists_isColimit_finiteType_of_finitePresentation ℤ hfp
  -- `p` vanishes at the stages, since `DA.obj i` is a subring of `A` and maps to `DB.obj i`
  have hDA (i : I) : (p : DA.obj i) = 0 := (h i).2.1 (by simp [hA])
  have hDB (i : I) : (p : DB.obj i) = 0 := by simpa using congr((g.app i).hom $(hDA i))
  refine isStackFor_perfection_comp_vectPseudofunctor_singleton_of_isLimit
    (cS := specCone hDA ⟨A, a⟩ hA) (cX := specCone hDB ⟨B, b⟩ hB)
    (isLimitSpecCone hDA hA ha) (isLimitSpecCone hDB hB hb) (specNatTrans hDA hDB g)
    (specMap φ hA hB)
    (fun j ↦ specCone_π_app_comp_specNatTrans_app hDA hDB ⟨A, a⟩ hA ⟨B, b⟩ hB g φ j
      (h j.unop).1.w)
    (isPrestackFor_perfection_comp_vectPseudofunctor_specMap φ hA hB hφ) fun j ↦ ⟨j, 𝟙 j, ?_⟩
  obtain ⟨-, -, ⟨r, hr, -⟩, hv, hfp'⟩ := h j.unop
  obtain rfl : r = algebraMap ℤ (DA.obj j.unop) := Subsingleton.elim _ _
  have : Algebra.FiniteType ℤ (DA.obj j.unop) := RingHom.finiteType_algebraMap.1 hr
  have : IsNoetherianRing (DA.obj j.unop) := Algebra.FiniteType.isNoetherianRing ℤ _
  exact isStackFor_perfection_comp_vectPseudofunctor_of_finiteType (g.app j.unop) (hDA _) (hDB _)
    hv (.of_finitePresentation hfp')

/-- **Effective descent of vector bundles on the perfection along affine v-covers.** For a
v-cover `φ : A ⟶ B` of rings in which the prime `p` vanishes, the pseudofunctor `U ↦ Vect(U^perf)`
of finite locally free modules on the perfection has effective descent along
`Spec B ⟶ Spec A`. -/
theorem isStackFor_perfection_comp_vectPseudofunctor_of_isVCover (φ : A ⟶ B) (hA : (p : A) = 0)
    (hB : (p : B) = 0) (hφ : φ.hom.IsVCover) :
    ((perfection p).op.toPseudofunctor.comp vectPseudofunctor).IsStackFor
      (.singleton (specMap φ hA hB)) := by
  obtain ⟨I, _, _, D, t, s, hs, h⟩ := hφ.ind_finitePresentation
  have hD (i : I) : (p : D.obj i) = 0 := by simpa using congr((t.app i).hom $hA)
  have := IsFiltered.isConnected I
  exact isStackFor_perfection_comp_vectPseudofunctor_singleton_of_isLimit
    (cS := specCone (fun _ ↦ hA) (constCocone I A) hA) (cX := specCone hD ⟨B, s⟩ hB)
    (isLimitSpecCone _ hA (isColimitConstCocone I A)) (isLimitSpecCone hD hB hs)
    (specNatTrans (fun _ ↦ hA) hD t) (specMap φ hA hB)
    (fun j ↦ specCone_π_app_comp_specNatTrans_app (fun _ ↦ hA) hD (constCocone I A) hA ⟨B, s⟩ hB
      t φ j ((Category.id_comp _).trans (h j.unop).2.symm))
    (isPrestackFor_perfection_comp_vectPseudofunctor_specMap φ hA hB hφ)
    fun j ↦ ⟨j, 𝟙 j, isStackFor_perfection_comp_vectPseudofunctor_of_finitePresentation
      (t.app j.unop) hA (hD _) (h j.unop).1.2 (h j.unop).1.1⟩

/-- **Vector bundles on the perfection form a stack for the v-topology** (Bhatt–Scholze 2017,
Theorem 4.1 (ii), for Witt vectors of length one). The pseudofunctor `U ↦ Vect(U^perf)` on the
category `C_p` of quasi-compact quasi-separated schemes over `𝔽_p` is a stack for the v-topology:
finite locally free modules on the perfection of `U`, and morphisms between them, descend
effectively along v-coverings of `U`. -/
instance isStack_perfection_comp_vectPseudofunctor_vTopology :
    ((perfection.{u} p).op.toPseudofunctor.comp vectPseudofunctor).IsStack (vTopology p) :=
  (isStack_vTopology_iff _).2
    ⟨inferInstance, isStackFor_perfection_comp_vectPseudofunctor_of_isVCover⟩

end AlgebraicGeometry.QCQSCharPScheme
