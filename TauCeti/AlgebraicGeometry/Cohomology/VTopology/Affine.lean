/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import TauCeti.AlgebraicGeometry.Descent.Perfection.VStack.Sections

import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
import TauCeti.AlgebraicGeometry.Cohomology.Cech.AffineVCover
import TauCeti.AlgebraicGeometry.Limits.Affine.Basic
import TauCeti.AlgebraicGeometry.Sites.Big.Sheaf.Pullback
import TauCeti.AlgebraicGeometry.Sites.VTopology.Sigma
import TauCeti.AlgebraicGeometry.Sites.VTopology.Slice
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic
import TauCeti.CategoryTheory.Sites.DisjointCover
import TauCeti.CategoryTheory.Sites.Over.Basic
import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Cartan
import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Coefficients
import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Functor
import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Reindex
import TauCeti.CategoryTheory.Sites.SheafCohomology.Terminal

/-!
# Vanishing of the v-cohomology of vector bundles on affine perfect schemes

Let `X` be a perfect quasi-compact quasi-separated scheme over `𝔽_p` and `E` a finite locally free
module on `X`. On the site of perfect quasi-compact quasi-separated schemes over `X` with the
v-topology, the presheaf `(h : T ⟶ X) ↦ Γ(T, h^* E)` is a sheaf
(`AlgebraicGeometry.PerfectQCQSScheme.bundleSheaf`). This file proves that its cohomology vanishes
in positive degrees on every affine `T`, in particular on `X` if `X` is affine. For the structure
sheaf and the h-topology this is a result of Gabber.

The proof is Cartan's criterion on the site of schemes over `X`
(`TauCeti.CategoryTheory.subsingleton_H'_succ_of_forall_cech_exactAt`), for the class of affine
schemes. A covering sieve of an affine scheme `Y` contains a finite v-surjective family of affine
schemes `V k ⟶ Y`. For the induced morphism from the disjoint union `T` of the `V k`:

* the sections of a sheaf over `T` are the product of its sections over the `V k`;
* the fibre powers of `T` over `Y` are affine;
* the Čech complex of `T ⟶ Y` with coefficients in `E` is exact in positive degrees
  (`AlgebraicGeometry.exactAt_succ_cechComplexFunctor_bigPresheaf_of_isVSurjective`).

The site of perfect schemes over `X` has no cofinal set of small coverings, so that cohomology is
taken on the site `ULiftHom (PerfectQCQSScheme p)`, with values in `Type (u + 1)`, as for
`bundleSheaf`.

## Main results

* `AlgebraicGeometry.PerfectQCQSScheme.subsingleton_H'_succ_bundleSheaf`: vanishing on the affine
  schemes over a perfect scheme `X`.
* `AlgebraicGeometry.PerfectQCQSScheme.subsingleton_H_succ_bundleSheaf`: vanishing on an affine
  perfect scheme.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Theorem 4.1 (i), for Witt vectors of length one.
-/

public section

open CategoryTheory Limits Opposite TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.PerfectQCQSScheme

variable {p : ℕ} [Fact p.Prime] {X : ULiftHom.{u + 1} (PerfectQCQSScheme.{u} p)}

/-! ### The coefficient sheaf on a slice -/

/-- An object over an object `Y` of the slice over `X`, regarded as a scheme over `X`, has the
composite structure morphism `T ⟶ Y ⟶ X`. -/
private noncomputable def forgetCompPostIso (Y : Over X) :
    Over.forget Y ⋙ Over.post (X := X) ULiftHom.down ⋙ Over.post (Scheme.isPerfectQCQS p).ι ≅
      iteratedSliceToScheme Y ⋙ Over.map (ULiftHom.down.map Y.hom).hom :=
  NatIso.ofComponents (fun Z ↦ Over.isoMk (Iso.refl _) (by
    have h : Z.hom.left ≫ Y.hom = Z.left.hom := Over.w Z.hom
    refine (Category.id_comp _).trans ?_
    exact congrArg (fun g : Z.left.left ⟶ X ↦ (ULiftHom.down.map g).hom) h)) fun f ↦
      Over.OverMorphism.ext ((Category.comp_id _).trans (Category.id_comp _).symm)

/-- For an object `Y` of the slice over `X`, the restriction of the sheaf of sections of `E` to the
objects over `Y` is the presheaf `T ↦ Γ(T, h^* E_Y)`, where `E_Y` is the pullback of `E` to the
scheme `Y`. -/
private noncomputable def bundleSheafOverIso (E : FiniteLocallyFreeSheaf (ULiftHom.down.obj X).obj)
    (Y : Over X) :
    (((bundleSheaf X).obj E).over Y).obj ≅ (iteratedSliceToScheme Y).op ⋙
      ((Scheme.Modules.pullback (ULiftHom.down.map Y.hom).hom).obj E.obj).bigPresheaf.presheaf ⋙
        AddCommGrpCat.uliftFunctor.{u + 1} :=
  Functor.isoWhiskerRight (Functor.isoWhiskerRight (NatIso.op (forgetCompPostIso Y).symm)
      E.obj.bigPresheaf.presheaf ≪≫ Functor.isoWhiskerLeft (iteratedSliceToScheme Y).op
        ((PresheafOfModules.toPresheaf _).mapIso
          (Scheme.Modules.bigPresheafPullbackIso (ULiftHom.down.map Y.hom).hom E.obj)))
    AddCommGrpCat.uliftFunctor.{u + 1}

/-! ### Affine coverings on a slice -/

/-- A family of morphisms of the slice over `X` is a covering if and only if the underlying family
of morphisms of perfect schemes is. -/
private theorem ofArrows_mem_uliftHom_over_iff {κ : Type*} {Y : Over X} {V : κ → Over X}
    (g : ∀ k, V k ⟶ Y) : Sieve.ofArrows V g ∈ (vTopology p).uliftHom.over X Y ↔
      Sieve.ofArrows (fun k ↦ ULiftHom.down.obj (V k).left) (fun k ↦ ULiftHom.down.map (g k).left) ∈
        vTopology p (ULiftHom.down.obj Y.left) := by
  rw [GrothendieckTopology.ofArrows_mem_over_iff, GrothendieckTopology.mem_uliftHom_iff,
    Sieve.functorPushforward_ofArrows]

variable (p) in
/-- The functor `ULiftHom.up` for perfect schemes, with its universes fixed. -/
private abbrev up : PerfectQCQSScheme.{u} p ⥤ ULiftHom.{u + 1} (PerfectQCQSScheme.{u} p) :=
  ULiftHom.up

/-- A morphism `t : T ⟶ X` of perfect schemes, as an object of the slice over `X` with lifted
morphisms. -/
private abbrev overMk {T : PerfectQCQSScheme.{u} p} (t : T ⟶ ULiftHom.down.obj X) : Over X :=
  Over.mk ((up p).map t)

/-- A morphism `a : T' ⟶ T` of perfect schemes over `X`, as a morphism of the slice over `X` with
lifted morphisms. -/
private abbrev overHomMk {T T' : PerfectQCQSScheme.{u} p} (a : T' ⟶ T)
    (t : T ⟶ ULiftHom.down.obj X) : overMk (a ≫ t) ⟶ overMk t :=
  Over.homMk ((up p).map a) rfl

/-- The sections of a sheaf over a finite coproduct of perfect schemes over `X` are the product of
its sections over the members. -/
private theorem nonempty_isLimit_sigma {n : ℕ} (V : Fin n → PerfectQCQSScheme.{u} p)
    (t : sigma V ⟶ ULiftHom.down.obj X)
    (G : Sheaf ((vTopology p).uliftHom.over X) AddCommGrpCat.{u + 1}) :
    Nonempty (IsLimit (Fan.mk (G.obj.obj (op (overMk t)))
      fun k ↦ G.obj.map (overHomMk (sigmaι V k) t).op)) := by
  have (k : Fin n) : Mono (overHomMk (sigmaι V k) t) := by
    have : Mono (overHomMk (sigmaι V k) t).left := ULiftHom.down.mono_of_mono_map
      (inferInstanceAs (Mono (sigmaι V k)))
    exact Over.mono_of_mono_left _
  refine ⟨G.isLimitSectionsOfDisjoint _
    ((ofArrows_mem_uliftHom_over_iff _).mpr (ofArrows_sigmaι_mem_vTopology V))
    fun i j hij W a b h ↦ ?_⟩
  rw [GrothendieckTopology.mem_over_iff, map_bot, GrothendieckTopology.mem_uliftHom_iff,
    Sieve.functorPushforward_bot]
  exact bot_mem_vTopology_of_comp_sigmaι_eq hij (ULiftHom.down.map a.left)
    (ULiftHom.down.map b.left) (congrArg (fun q : W ⟶ overMk t ↦ ULiftHom.down.map q.left) h)

/-- Every covering sieve `S` of an object `Y` over `X` admits a v-surjective morphism `f : T ⟶ Y`
from an affine scheme `T` which is a finite disjoint union of schemes `V k` with `V k ⟶ Y` in
`S`. -/
private theorem exists_isAffine_isVSurjective {Y : Over X} {S : Sieve Y}
    (hS : S ∈ (vTopology p).uliftHom.over X Y) :
    ∃ (T : Over X) (f : T ⟶ Y), IsAffine (ULiftHom.down.obj T.left).obj ∧
      (IsVSurjective fun _ : PUnit.{1} ↦ (ULiftHom.down.map f.left).hom) ∧
      ∃ (n : ℕ) (V : Fin n → Over X) (g : ∀ k, V k ⟶ T), (∀ k, S (g k ≫ f)) ∧
        ∀ G : Sheaf ((vTopology p).uliftHom.over X) AddCommGrpCat.{u + 1},
          Nonempty (IsLimit (Fan.mk (G.obj.obj (op T)) fun k ↦ G.obj.map (g k).op)) := by
  rw [GrothendieckTopology.mem_over_iff, GrothendieckTopology.mem_uliftHom_iff] at hS
  obtain ⟨n, V, f, hV, hfS, hf⟩ := exists_isAffine_of_mem_vTopology hS
  let t : sigma V ⟶ ULiftHom.down.obj X := sigmaDesc f ≫ ULiftHom.down.map Y.hom
  refine ⟨overMk t, Over.homMk ((up p).map (sigmaDesc f)) rfl,
    inferInstanceAs (IsAffine (sigma V).obj), isVSurjective_sigmaDesc_iff.mpr hf, n, _, _,
    fun k ↦ ?_, nonempty_isLimit_sigma V t⟩
  -- `V k ⟶ Y` factors through a morphism `q : Z ⟶ Y` in `S`, by definition of the direct image.
  obtain ⟨Z, q, h, hq, hfq⟩ := hfS k
  have e : sigmaι V k ≫ sigmaDesc f = h ≫ ULiftHom.down.map q := (sigmaι_sigmaDesc f k).trans hfq
  let h' : (up p).obj (V k) ⟶ Z := ⟨h⟩
  convert S.downward_closed ((Sieve.overEquiv_iff S q).mp hq)
    (Over.homMk (U := overMk (sigmaι V k ≫ t)) h'
      (ULift.ext ((reassoc_of% e) (ULiftHom.down.map Y.hom)).symm)) using 1
  exact Over.OverMorphism.ext (ULift.ext e)

/-! ### The Čech complex of an affine covering -/

/-- Let `f : T ⟶ Y` be a v-surjective morphism of affine perfect schemes over `X`. Then the Čech
complex of the sheaf of sections of `E` for this covering is exact in positive degrees. -/
private theorem exactAt_cech_bundleSheaf (E : FiniteLocallyFreeSheaf (ULiftHom.down.obj X).obj)
    {T Y : Over X} [HasFiniteProducts (Over Y)] [IsAffine (ULiftHom.down.obj Y.left).obj]
    [IsAffine (ULiftHom.down.obj T.left).obj] (f : T ⟶ Y)
    (hf : IsVSurjective fun _ : PUnit.{1} ↦ (ULiftHom.down.map f.left).hom) (n : ℕ) :
    ((cechComplexFunctor fun _ : PUnit.{u + 2} ↦ Over.mk f).obj
      (((bundleSheaf X).obj E).over Y).obj).ExactAt (n + 1) := by
  let G := iteratedSliceToScheme Y
  let E' := (Scheme.Modules.pullback (ULiftHom.down.map Y.hom).hom).obj E.obj
  let U : PUnit.{u + 1} → Over (ULiftHom.down.obj Y.left).obj := fun _ ↦ G.obj (Over.mk f)
  have : IsAffine (G.obj (Over.mk f)).left := ‹IsAffine (ULiftHom.down.obj T.left).obj›
  -- `E'` is finite locally free, so its global sections are projective and hence flat.
  have hE' : Scheme.Modules.isFiniteLocallyFree _ E' :=
    Scheme.Modules.isFiniteLocallyFree_pullback _ E.property
  have : E'.IsQuasicoherent := E'.isQuasicoherent_of_isFiniteLocallyFree hE'
  have : Module.Projective Γ((ULiftHom.down.obj Y.left).obj, ⊤) Γ(E', ⊤) :=
    (E'.isFiniteLocallyFree_iff_forall_isAffineOpen.mp hE' ⊤ (isAffineOpen_top _)).2
  -- The complex for `E'` on the big site of the scheme `Y`, then with values in a larger universe.
  have h₁ : ((cechComplexFunctor U).obj E'.bigPresheaf.presheaf).ExactAt (n + 1) :=
    have : (G.obj (Over.mk f)).left.IsPerfect p :=
      inferInstanceAs ((ULiftHom.down.obj T.left).obj.IsPerfect p)
    exactAt_succ_cechComplexFunctor_bigPresheaf_of_isVSurjective _ p hf E' n
  have h₂ : ((cechComplexFunctor U).obj
      (E'.bigPresheaf.presheaf ⋙ AddCommGrpCat.uliftFunctor.{u + 1})).ExactAt (n + 1) := by
    rw [HomologicalComplex.exactAt_iff_isZero_homology] at h₁ ⊢
    exact (TauCeti.CategoryTheory.isZero_homology_cechComplex_comp_iff _ _ _ _).mpr h₁
  -- Pass to the index type of the criterion, to the slice over `Y`, and to the sheaf itself.
  have h₃ := h₂.of_iso ((Equiv.punitEquivPUnit.{u + 2, u + 1}.cechComplexReindexIso U).symm.app _)
  exact ((G.exactAt_cechComplexFunctor_obj_comp_iff (fun _ : PUnit.{u + 2} ↦ Over.mk f) _
    (fun _ _ ↦ inferInstance) (n + 1)).mpr h₃).of_iso
      ((cechComplexFunctor _).mapIso (bundleSheafOverIso E Y).symm)

/-! ### Vanishing -/

/-- **Vanishing of v-cohomology on affine schemes.** Let `E` be a finite locally free module on a
perfect quasi-compact quasi-separated scheme `X` over `𝔽_p`, and `Y` an affine perfect scheme over
`X`. Then the cohomology of the v-sheaf `(h : T ⟶ X) ↦ Γ(T, h^* E)` on `Y` vanishes in positive
degrees. -/
theorem subsingleton_H'_succ_bundleSheaf
    [HasExt.{u + 1} (Sheaf ((vTopology p).uliftHom.over X) AddCommGrpCat.{u + 1})]
    (E : FiniteLocallyFreeSheaf (ULiftHom.down.obj X).obj) (n : ℕ) (Y : Over X)
    [IsAffine (ULiftHom.down.obj Y.left).obj] :
    Subsingleton (((bundleSheaf X).obj E).H' (n + 1) Y) := by
  have (Y : Over X) : HasFiniteProducts (Over Y) := Over.hasFiniteProducts_of_hasPullbacks Y
  refine TauCeti.CategoryTheory.subsingleton_H'_succ_of_forall_cech_exactAt.{0}
    (fun Y : Over X ↦ IsAffine (ULiftHom.down.obj Y.left).obj) _ (fun Y _ S hS ↦ ?_) n Y ‹_›
  obtain ⟨T, f, hT, hf, m, V, g, hg, hG⟩ := exists_isAffine_isVSurjective hS
  refine ⟨PUnit, fun _ ↦ T, fun _ ↦ f, (ofArrows_mem_uliftHom_over_iff _).mpr
    (ofArrows_mem_vTopology _
      (hf.of_refinement fun _ ↦ ⟨⟨⟩, 𝟙 _, Category.id_comp _⟩)),
    fun _ ↦ ⟨Fin m, V, g, hg, hG⟩, fun k _ ↦ ?_, exactAt_cech_bundleSheaf E f hf⟩
  -- The fibre power of `T` over `Y` is computed in schemes over the affine scheme `Y`.
  let K : Discrete (Fin (k + 1)) ⥤ Over Y := Discrete.functor fun _ ↦ Over.mk f
  have (j : Discrete (Fin (k + 1))) : IsAffine ((K ⋙ iteratedSliceToScheme Y).obj j).left := hT
  exact Cone.isAffine_left_of_isLimit _
    (isLimitOfPreserves (iteratedSliceToScheme Y) (limit.isLimit K))

/-- **Vector bundles on affine perfect schemes are acyclic for the v-topology.** Let `E` be a finite
locally free module on an affine perfect scheme `X` over `𝔽_p`. Then the cohomology of the v-sheaf
`(h : T ⟶ X) ↦ Γ(T, h^* E)`, on the site of perfect quasi-compact quasi-separated schemes over `X`,
vanishes in positive degrees. -/
theorem subsingleton_H_succ_bundleSheaf [IsAffine (ULiftHom.down.obj X).obj]
    [HasExt.{u + 1} (Sheaf ((vTopology p).uliftHom.over X) AddCommGrpCat.{u + 1})]
    (E : FiniteLocallyFreeSheaf (ULiftHom.down.obj X).obj) (n : ℕ) :
    Subsingleton (((bundleSheaf X).obj E).H (n + 1)) :=
  have : IsAffine (ULiftHom.down.obj (Over.mk (𝟙 X)).left).obj := ‹_›
  (Sheaf.subsingleton_H_iff_subsingleton_H' _ _ Over.mkIdTerminal).mpr
    (subsingleton_H'_succ_bundleSheaf E n (Over.mk (𝟙 X)))

end AlgebraicGeometry.PerfectQCQSScheme
