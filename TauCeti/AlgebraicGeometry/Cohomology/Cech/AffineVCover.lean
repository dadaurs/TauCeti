/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Frobenius.Perfect
public import TauCeti.AlgebraicGeometry.Morphisms.VSurjective
public import TauCeti.AlgebraicGeometry.Sites.Big.Module
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Basic

import TauCeti.AlgebraicGeometry.Cohomology.Cech.BigSheaf
import TauCeti.AlgebraicGeometry.Modules.Pullback.BaseChange
import TauCeti.AlgebraicGeometry.Sites.Big.Sheaf.Pullback
import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Functor
import TauCeti.RingTheory.Flat.Amitsur.VCover

/-!
# The Čech complex of an affine v-cover of perfect schemes

Let `T ⟶ S` be a v-surjective morphism of affine perfect schemes over `𝔽_p`, and let `E` be a
quasi-coherent module on `S` whose module of global sections is flat, for instance a finite locally
free module. Then the Čech complex of the presheaf `(h : V ⟶ S) ↦ Γ(V, h^* E)` for the covering
`T ⟶ S` is exact in positive degrees
(`AlgebraicGeometry.exactAt_succ_cechComplexFunctor_bigPresheaf_of_isVSurjective`).

For spectra of rings this Čech complex is the Amitsur complex of `Γ(S, 𝒪) →+* Γ(T, 𝒪)` with
coefficients in `Γ(S, E)` (`AlgebraicGeometry.singletonBigPresheafCechAmitsurIso`), which is exact
by `TauCeti.Amitsur.exactAt_amitsur_succ_of_isVCover`. The general case follows by transport along
`S ≅ Spec Γ(S, 𝒪)` and `T ≅ Spec Γ(T, 𝒪)`.

Both schemes have to be affine. For `S` the perfection of an ordinary elliptic curve and `T` the
disjoint union of the members of a finite affine open covering, the first cohomology of the Čech
complex of `𝒪` is `H¹(S, 𝒪)`, which is not zero. For `S` the perfection of the affine plane and `T`
the disjoint union of the complement `U` of the origin and of the perfections of the two affine
charts of the blowup of the origin, the second cohomology is not zero: it contains `H¹(U, 𝒪)`, since
the parts of the two charts which lie over `U` are affine.

Flatness cannot be omitted. Let `Y` be the product of two ordinary elliptic curves, `S` the
perfection of the affine cone over `Y` for a sufficiently ample line bundle, `T` the disjoint union
of the perfections of the members of a finite affine open covering of the blowup of the vertex, and
`x` a nonzero section of the line bundle. The `x`-torsion of the Čech complex of `𝒪` consists of the
functions on the fibre powers of the induced covering of the exceptional divisor `Y` over the vertex
which vanish on the fibre powers over `Y`. Its third cohomology is `H²` of `𝒪` on the perfection of
`Y`, which is not zero, and is isomorphic to the first cohomology of the Čech complex of `𝒪 / x`.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Theorem 4.1 (i), for Witt vectors of length one.
-/

public section

open CategoryTheory Limits Opposite

universe u

namespace AlgebraicGeometry

/-- On affine schemes, the pullback of a quasi-coherent module with flat global sections has flat
global sections. -/
private theorem flat_pullback {X S : Scheme.{u}} [IsAffine X] [IsAffine S] (g : X ⟶ S)
    (E : S.Modules) [E.IsQuasicoherent] [Module.Flat Γ(S, ⊤) Γ(E, ⊤)] :
    Module.Flat Γ(X, ⊤) Γ((Scheme.Modules.pullback g).obj E, ⊤) := by
  algebraize [g.appTop.hom]
  let e : TensorProduct Γ(S, ⊤) Γ(X, ⊤) Γ(E, ⊤) ≃ₗ[Γ(X, ⊤)]
      Γ((Scheme.Modules.pullback g).obj E, ⊤) :=
    g.pullbackSectionsEquiv E (isAffineOpen_top S) (isAffineOpen_top X)
  exact .of_linearEquiv e.symm

section Spec

variable (R : CommRingCat.{u}) (F : (Spec R).Modules) [F.IsQuasicoherent]

/-- The coefficients of the Amitsur complex of a quasi-coherent module on `Spec R` with flat global
sections are flat over `R`. -/
private theorem flat_bigTopModule [Module.Flat Γ(Spec R, ⊤) Γ(F, ⊤)] :
    Module.Flat R (Scheme.Modules.bigTopModule F) := by
  let F₁ := (Scheme.Modules.pullback (𝟙 (Spec R))).obj F
  have : Module.Flat Γ(Spec R, ⊤) Γ(F₁, ⊤) := flat_pullback (𝟙 (Spec R)) F
  have : Module.Flat R Γ(Spec R, ⊤) :=
    .of_linearEquiv (AlgEquiv.ofBijective (Algebra.ofId R Γ(Spec R, ⊤))
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso R).inv)).symm.toLinearEquiv
  let : Module R Γ(F₁, ⊤) := .compHom _ (Scheme.ΓSpecIso R).inv.hom
  have : IsScalarTower R Γ(Spec R, ⊤) Γ(F₁, ⊤) := .of_compHom _ _ _
  have : Module.Flat R Γ(F₁, ⊤) := .trans _ Γ(Spec R, ⊤) _
  exact .of_linearEquiv { Scheme.Modules.bigTopModuleEquiv F with
    map_smul' := Scheme.Modules.bigTopModuleEquiv_smul F }

/-- For a v-cover `R →+* B` of perfect rings in which `p = 0`, the Čech complex of a quasi-coherent
module with flat global sections for the morphism `Spec B ⟶ Spec R` is exact in positive degrees: it
is the Amitsur complex. -/
private theorem exactAt_cech_algSpec (B : CommAlgCat.{u} R) [Module.Flat Γ(Spec R, ⊤) Γ(F, ⊤)]
    {p : ℕ} [Fact p.Prime] [PerfectRing R p] [PerfectRing B p] (hR : (p : R) = 0)
    (h : (algebraMap R B).IsVCover) (n : ℕ) :
    ((cechComplexFunctor fun _ : PUnit.{u + 1} ↦ (algSpec R).obj (op B)).obj
      F.bigPresheaf.presheaf).ExactAt (n + 1) := by
  have := flat_bigTopModule R F
  refine .of_iso ?_ (singletonBigPresheafCechAmitsurIso R F B)
  exact (TauCeti.Amitsur.exactAt_amitsur_succ_of_isVCover _ p h hR n).map
    (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u})

end Spec

/-- **Čech exactness for affine v-covers of perfect schemes.** Let `T ⟶ S` be a v-surjective
morphism of affine perfect schemes over `𝔽_p` and `E` a quasi-coherent module on `S` whose module of
global sections is flat. Then the Čech complex of `(h : V ⟶ S) ↦ Γ(V, h^* E)` for the covering
`T ⟶ S` is exact in positive degrees. -/
theorem exactAt_succ_cechComplexFunctor_bigPresheaf_of_isVSurjective {S : Scheme.{u}} [IsAffine S]
    (T : Over S) [IsAffine T.left] (p : ℕ) [Fact p.Prime] [S.IsPerfect p] [T.left.IsPerfect p]
    (hT : IsVSurjective fun _ : PUnit.{1} ↦ T.hom) (E : S.Modules) [E.IsQuasicoherent]
    [Module.Flat Γ(S, ⊤) Γ(E, ⊤)] (n : ℕ) :
    ((cechComplexFunctor fun _ : PUnit.{u + 1} ↦ T).obj E.bigPresheaf.presheaf).ExactAt
      (n + 1) := by
  -- Transport the case of spectra along `S ≅ Spec Γ(S, 𝒪)` and `T ≅ Spec Γ(T, 𝒪)`.
  algebraize [T.hom.appTop.hom]
  let R := Γ(S, ⊤)
  let B : CommAlgCat.{u} R := .of R Γ(T.left, ⊤)
  let U : PUnit.{u + 1} → Over (Spec R) := fun _ ↦ (algSpec R).obj (op B)
  let G : Over (Spec R) ⥤ Over S := Over.map S.isoSpec.inv
  have : G.IsEquivalence := (Over.mapIso S.isoSpec.symm).isEquivalence_functor
  have := flat_pullback S.isoSpec.inv E
  have hU : ((cechComplexFunctor U).obj (G.op ⋙ E.bigPresheaf.presheaf)).ExactAt (n + 1) :=
    (exactAt_cech_algSpec R ((Scheme.Modules.pullback S.isoSpec.inv).obj E) B (p := p)
      Scheme.IsPerfect.natCast_eq_zero ((isVSurjective_iff_isVCover_appTop T.hom).mp hT) n).of_iso
        ((cechComplexFunctor U).mapIso ((PresheafOfModules.toPresheaf _).mapIso
          (Scheme.Modules.bigPresheafPullbackIso S.isoSpec.inv E)).symm)
  have hGU := (G.exactAt_cechComplexFunctor_obj_comp_iff U E.bigPresheaf.presheaf
    (fun _ _ ↦ inferInstance) (n + 1)).mp hU
  let e : G.obj (U ⟨⟩) ≅ T :=
    Over.isoMk T.left.isoSpec.symm (Scheme.isoSpec_inv_naturality T.hom).symm
  let α : FormalCoproduct.mk _ (fun _ : PUnit.{u + 1} ↦ T) ⟶
    FormalCoproduct.mk _ (fun i ↦ G.obj (U i)) := ⟨id, fun _ ↦ e.inv⟩
  have : IsIso (TauCeti.CategoryTheory.cechComplexMap E.bigPresheaf.presheaf α) :=
    TauCeti.CategoryTheory.isIso_cechComplexMap _ (fun _ : PUnit.{u + 1} ↦ e.inv)
      fun _ _ ↦ inferInstance
  exact hGU.of_iso (asIso (TauCeti.CategoryTheory.cechComplexMap E.bigPresheaf.presheaf α))

end AlgebraicGeometry
