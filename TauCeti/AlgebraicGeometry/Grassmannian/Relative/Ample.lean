/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Grassmannian.Relative.Classified
public import TauCeti.AlgebraicGeometry.LineBundle.RelativelyAmple
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.VeryAmple
public import TauCeti.AlgebraicGeometry.VectorBundle.Determinant.LocallyConstantRank
import TauCeti.AlgebraicGeometry.Grassmannian.Relative.Functor
import TauCeti.AlgebraicGeometry.Grassmannian.Relative.Plucker
import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.FiniteType
import TauCeti.AlgebraicGeometry.ProjectiveBundle.QuotientOfMap.ClassifyingMap
import TauCeti.AlgebraicGeometry.ProjectiveBundle.TwistingSheaf

/-!
# The determinant of the universal quotient is relatively ample

Let `E` be a quasi-coherent module on a scheme `X`, `k` a natural number, `π : G(k, E) ⟶ X` the
relative Grassmannian and `π^* E ⟶ Q` its universal quotient, of rank `k`. We prove that the line
bundle `det Q` is relatively very ample for `π`: the quotient `π^* ⋀ᵏ E ⟶ ⋀ᵏ Q` defines a closed
immersion of `G(k, E)` into the projective bundle `P(⋀ᵏ E)` over `X` that pulls `𝒪(1)` back to
`det Q`. If `E` is of finite type, then so is `⋀ᵏ E`, so `𝒪(1)` is relatively ample on `P(⋀ᵏ E)`,
and `det Q` is relatively ample for `π`.

The closed immersion comes from the relative Plücker morphism `G(k, E) ⟶ G(1, ⋀ᵏ E)`
(`AlgebraicGeometry.Scheme.Modules.grassmannianPlucker`), which classifies the same quotient. By
the universal properties, the Plücker morphism is the composite of the morphism to `P(⋀ᵏ E)` with
the morphism `P(⋀ᵏ E) ⟶ G(1, ⋀ᵏ E)` classifying the tautological quotient of `P(⋀ᵏ E)`. The latter
is separated, so the former is a closed immersion because the Plücker morphism is one.

## Main results

* `AlgebraicGeometry.Scheme.Modules.isRelativelyVeryAmple_det_grassmannianUniversalQuotient`: the
  determinant of the universal quotient is relatively very ample, for every quasi-coherent `E`.
* `AlgebraicGeometry.Scheme.Modules.isRelativelyAmple_det_grassmannianUniversalQuotient`: it is
  relatively ample if `E` is of finite type.

## References

* A. Grothendieck, J. Dieudonné, *Éléments de géométrie algébrique I* (Springer, 1971), 9.7 and
  9.8, for the Grassmannian and its Plücker embedding (Proposition 9.8.4).
* [The Stacks Project, Section 27.21, Projective bundles](https://stacks.math.columbia.edu/tag/01OA)
-/

public section

noncomputable section

universe u

open CategoryTheory TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.ProjectiveBundles

namespace AlgebraicGeometry.Scheme.Modules

section RankOne

variable {X T : Scheme.{u}} (E : X.Modules) [E.IsQuasicoherent]

/-- The morphism `P(E) ⟶ G(1, E)` classifying the tautological quotient of `P(E)`. -/
private def projectiveBundleToGrassmannian : projectiveBundle X E ⟶ grassmannian E 1 :=
  Hom.grassmannianClassifyingHom
    (Q := (InvertibleSheaf.toFiniteLocallyFree _).obj (projectiveBundle.twistingSheaf X E 1))
    (projectiveBundle.universalQuotient X E)
    (InvertibleSheaf.rank_toFiniteLocallyFree_apply _)

private instance isSeparated_projectiveBundleToGrassmannian :
    IsSeparated (projectiveBundleToGrassmannian E) := by
  have h : projectiveBundleToGrassmannian E ≫ grassmannianToBase E 1 =
    projectiveBundle.projection X E := Hom.grassmannianClassifyingHom_toBase _ _
  have : IsSeparated (projectiveBundleToGrassmannian E ≫ grassmannianToBase E 1) :=
    h ▸ inferInstance
  exact .of_comp _ (grassmannianToBase E 1)

variable {E} {g : T ⟶ X} {Q : FiniteLocallyFreeSheaf T} (q : (pullback g).obj E ⟶ Q.obj) [Epi q]
  (hk : ∀ x, Q.rank x = 1)

/-- Let `q : g^* E ⟶ Q` be a rank-one quotient on `T`, for `g : T ⟶ X`. If the morphism
`T ⟶ G(1, E)` classifying `q` is a closed immersion, then so is the morphism `T ⟶ P(E)`
classifying `q`, which pulls `𝒪(1)` back to `Q`. -/
private theorem exists_isClosedImmersion_projectiveBundle
    [IsClosedImmersion (q.grassmannianClassifyingHom hk)] :
    ∃ i : T ⟶ projectiveBundle X E, IsClosedImmersion i ∧
      i ≫ projectiveBundle.projection X E = g ∧
        Nonempty ((pullback i).obj (projectiveBundle.twistingSheaf X E 1).obj ≅ Q.obj) := by
  let F : QuasicoherentSheaf X := ⟨E, inferInstance⟩
  let L : InvertibleSheaf T := ⟨Q.obj, (Q.isInvertible_iff_forall_rank_eq_one).2 hk⟩
  -- `classifyingMap` takes the quotient with source the quasi-coherent pullback of `F`
  let c : Iso (C := T.Modules) ((QuasicoherentSheaf.pullback g).obj F).obj ((pullback g).obj E) :=
    (QuasicoherentSheaf.pullbackCompιIso g).app F
  let q' : ((QuasicoherentSheaf.pullback g).obj F).obj ⟶ L.obj := c.hom ≫ q
  have : IsIso (C := T.Modules) c.hom := c.isIso_hom
  have : Epi q' := epi_comp' (C := T.Modules) (IsIso.epi_of_iso _) ‹_›
  let i := projectiveBundle.classifyingMap g F L q'
  let e := projectiveBundle.classifyingMapTwistIso g F L q'
  have hi : i ≫ projectiveBundle.projection X E = g :=
    projectiveBundle.classifyingMap_projection g F L q'
  have hcomp : i ≫ projectiveBundleToGrassmannian E = q.grassmannianClassifyingHom hk := by
    refine Hom.comp_grassmannianClassifyingHom _ _ i hi q hk e (Eq.trans ?_
      ((projectiveBundle.quotientOfMap_classifyingMap g F L q').trans (c.inv_hom_id_assoc q)))
    rw [projectiveBundle.quotientOfMap_def]
    simp only [Category.assoc]
    -- the two sides differ in `(pullbackCongr h.symm).hom` for `(pullbackCongr h).inv`
    rfl
  have : IsClosedImmersion (i ≫ projectiveBundleToGrassmannian E) := hcomp ▸ inferInstance
  exact ⟨i, .of_comp i (projectiveBundleToGrassmannian E), hi, ⟨e⟩⟩

end RankOne

variable {X : Scheme.{u}} (E : X.Modules) [E.IsQuasicoherent] (k : ℕ)

/-- The **Plücker embedding** of `G(k, E)` into the projective bundle `P(⋀ᵏ E)`: a closed immersion
over `X` that pulls `𝒪(1)` back to the determinant of the universal quotient. -/
private theorem exists_isClosedImmersion_projectiveBundle_exteriorPower :
    ∃ i : grassmannian E k ⟶ projectiveBundle X ((exteriorPower k).obj E), IsClosedImmersion i ∧
      i ≫ projectiveBundle.projection X _ = grassmannianToBase E k ∧
        Nonempty ((pullback i).obj
          (projectiveBundle.twistingSheaf X ((exteriorPower k).obj E) 1).obj ≅
            (grassmannianUniversalQuotient E k).det.obj) := by
  let Q : FiniteLocallyFreeSheaf.FixedRank _ k := ⟨grassmannianUniversalQuotient E k,
    (FiniteLocallyFreeSheaf.isConstantRank_iff _ _).2 (rank_grassmannianUniversalQuotient E k)⟩
  let q := (E.pullbackExteriorPowerIso (grassmannianToBase E k) k).hom ≫
    (grassmannianUniversalQuotientπ E k).exteriorPowerFiniteLocallyFree k
  have hq := FiniteLocallyFreeSheaf.rank_exteriorPower_eq_one
    (rank_grassmannianUniversalQuotient E k)
  have : IsClosedImmersion (Hom.grassmannianClassifyingHom q hq) :=
    grassmannianPlucker_eq_grassmannianClassifyingHom E k ▸ inferInstance
  obtain ⟨i, h, hi, ⟨e⟩⟩ := exists_isClosedImmersion_projectiveBundle q hq
  exact ⟨i, h, hi, ⟨e ≪≫ eqToIso ((FiniteLocallyFreeSheaf.exteriorPower_obj_obj k _).trans
    (FiniteLocallyFreeSheaf.determinant_obj_obj Q).symm) ≪≫
      (SheafOfModules.isInvertible _).ι.mapIso (FiniteLocallyFreeSheaf.detIsoDeterminant Q).symm⟩⟩

/-- **The determinant of the universal quotient is relatively very ample** for the relative
Grassmannian `G(k, E) ⟶ X` of a quasi-coherent module `E`. -/
theorem isRelativelyVeryAmple_det_grassmannianUniversalQuotient :
    IsRelativelyVeryAmple (grassmannianToBase E k) (grassmannianUniversalQuotient E k).det := by
  obtain ⟨i, _, hi, ⟨e⟩⟩ := exists_isClosedImmersion_projectiveBundle_exteriorPower E k
  exact .of_isImmersion i hi e

/-- **The determinant of the universal quotient is relatively ample** for the relative
Grassmannian `G(k, E) ⟶ X` of a quasi-coherent module `E` of finite type. -/
theorem isRelativelyAmple_det_grassmannianUniversalQuotient [E.IsFiniteType] :
    (LineBundleClass.mk (grassmannianUniversalQuotient E k).det).IsRelativelyAmple
      (grassmannianToBase E k) := by
  obtain ⟨i, _, hi, ⟨e⟩⟩ := exists_isClosedImmersion_projectiveBundle_exteriorPower E k
  have he : LineBundleClass.pullback i
      (LineBundleClass.mk (projectiveBundle.twistingSheaf X ((exteriorPower k).obj E) 1)) =
        LineBundleClass.mk (grassmannianUniversalQuotient E k).det := by
    rw [LineBundleClass.pullback_mk, LineBundleClass.mk_eq_mk_iff]
    exact ⟨eqToIso (InvertibleSheaf.pullback_obj_obj _ _) ≪≫ e⟩
  rw [← he, ← hi]
  exact (projectiveBundle.isRelativelyAmple_twistingSheaf X _ one_pos).pullback i

end AlgebraicGeometry.Scheme.Modules
