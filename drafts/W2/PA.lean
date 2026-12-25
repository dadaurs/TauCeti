module

public import Mathlib.Algebra.Category.ModuleCat.Pseudofunctor
public import Mathlib.CategoryTheory.Bicategory.Functor.Cat.ObjectProperty
public import TauCeti.Algebra.Category.ModuleCat.Projective.Basic
public import TauCeti.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import Mathlib.CategoryTheory.Bicategory.Strict.Pseudofunctor

import Mathlib.LinearAlgebra.TensorProduct.Projective
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.RingTheory.Finiteness.Projective
import Mathlib.LinearAlgebra.TensorProduct.Tower

public section

open CategoryTheory ModuleCat Bicategory
open scoped ChangeOfRings TensorProduct

universe u v w

namespace TauCeti

/-- Being finitely generated projective, as a property of the values of the pseudofunctor of
modules over commutative rings. -/
@[expose]
def isFiniteProjective : CommRingCat.moduleCatExtendScalarsPseudofunctor.{u}.ObjectProperty where
  prop R := finiteProjectiveModules R.as

theorem isFiniteProjective_prop_iff (R : LocallyDiscrete CommRingCat.{u})
    (M : CommRingCat.moduleCatExtendScalarsPseudofunctor.obj R) :
    isFiniteProjective.prop R M ↔ finiteProjectiveModules R.as M := Iff.rfl

instance : isFiniteProjective.{u}.IsClosedUnderIsomorphisms where
  isClosedUnderIsomorphisms R :=
    inferInstanceAs (finiteProjectiveModules R.as).IsClosedUnderIsomorphisms

/-- ext scalars -/
theorem finiteProjectiveModules_extendScalars {R S : CommRingCat.{u}} (f : R ⟶ S)
    {M : ModuleCat.{u} R} (hM : finiteProjectiveModules R M) :
    finiteProjectiveModules S ((extendScalars f.hom).obj M) := by
  obtain ⟨_, _⟩ := finiteProjectiveModules_iff.mp hM
  let _ := f.hom.toAlgebra
  exact finiteProjectiveModules_iff.mpr
    ⟨inferInstanceAs (Module.Finite S (S ⊗[R] M)),
      inferInstanceAs (Module.Projective S (S ⊗[R] M))⟩

instance : isFiniteProjective.{u}.IsClosedUnderMapObj where
  map_obj hM f := finiteProjectiveModules_extendScalars f.as hM

/-- A semilinear map as a morphism to the restriction of scalars. -/
noncomputable def toRestrictScalars {R S : CommRingCat.{u}} (f : R ⟶ S) {M : ModuleCat.{u} R}
    {N : ModuleCat.{u} S} (φ : M →ₛₗ[f.hom] N) : M ⟶ (restrictScalars f.hom).obj N :=
  ofHom (Y := (restrictScalars f.hom).obj N)
    { toFun := φ, map_add' := map_add φ, map_smul' := φ.map_smulₛₗ }

/-- The morphism from `S ⊗[R] M` defined by a semilinear map on `M`. -/
noncomputable def extendScalarsDesc {R S : CommRingCat.{u}} (f : R ⟶ S) {M : ModuleCat.{u} R}
    {N : ModuleCat.{u} S} (φ : M →ₛₗ[f.hom] N) : (extendScalars f.hom).obj M ⟶ N :=
  ((extendRestrictScalarsAdj f.hom).homEquiv M N).symm (toRestrictScalars f φ)

theorem extendScalarsDesc_one_tmul {R S : CommRingCat.{u}} (f : R ⟶ S) {M : ModuleCat.{u} R}
    {N : ModuleCat.{u} S} (φ : M →ₛₗ[f.hom] N) (x : M) :
    extendScalarsDesc f φ ((1 : S) ⊗ₜ[R, f.hom] x) = φ x :=
  (extendRestrictScalarsAdj_homEquiv_apply (extendScalarsDesc f φ) x).symm.trans <|
    congrArg (fun g ↦ g.hom x)
      (((extendRestrictScalarsAdj f.hom).homEquiv M N).apply_symm_apply (toRestrictScalars f φ))

/-- fg proj pseudofunctor -/
@[expose]
noncomputable def finiteProjectivePseudofunctor :
    LocallyDiscrete CommRingCat.{u} ⥤ᵖ Cat.{u, u + 1} :=
  isFiniteProjective.fullsubcategory

namespace finiteProjectivePseudofunctor

variable {R S T : LocallyDiscrete CommRingCat.{u}}

/-- The underlying module. -/
abbrev module (M : finiteProjectivePseudofunctor.obj R) : ModuleCat.{u} R.as :=
  ObjectProperty.FullSubcategory.obj M

/-- The underlying map. -/
abbrev linearMap {M N : finiteProjectivePseudofunctor.obj R} (φ : M ⟶ N) :
    module M →ₗ[R.as] module N :=
  (show module M ⟶ module N from InducedCategory.Hom.hom φ).hom

instance (M : finiteProjectivePseudofunctor.obj R) : Module.Finite R.as (module M) :=
  (finiteProjectiveModules_iff.mp (ObjectProperty.FullSubcategory.property M)).1
instance (M : finiteProjectivePseudofunctor.obj R) : Module.Projective R.as (module M) :=
  (finiteProjectiveModules_iff.mp (ObjectProperty.FullSubcategory.property M)).2

/-- `x ↦ 1 ⊗ x` -/
@[expose]
noncomputable def pull (f : R ⟶ S) (M : finiteProjectivePseudofunctor.obj R) :
    module M →ₛₗ[f.as.hom] module ((finiteProjectivePseudofunctor.map f).toFunctor.obj M) where
  toFun x := ((1 : S.as) ⊗ₜ[R.as, f.as.hom] x : (extendScalars f.as.hom).obj (module M))
  map_add' _ _ := TensorProduct.tmul_add _ _ _
  map_smul' r x := ((extendRestrictScalarsAdj f.as.hom).unit.app (module M)).hom.map_smul r x

/-- The morphism from `S ⊗[R] M` defined by a semilinear map on `M`. -/
noncomputable def desc {f : R ⟶ S} {M : finiteProjectivePseudofunctor.{u}.obj R}
    {N : finiteProjectivePseudofunctor.{u}.obj S} (φ : module M →ₛₗ[f.as.hom] module N) :
    (finiteProjectivePseudofunctor.map f).toFunctor.obj M ⟶ N :=
  ObjectProperty.homMk (extendScalarsDesc f.as φ)

theorem linearMap_desc_pull {f : R ⟶ S} {M : finiteProjectivePseudofunctor.{u}.obj R}
    {N : finiteProjectivePseudofunctor.{u}.obj S} (φ : module M →ₛₗ[f.as.hom] module N)
    (x : module M) : linearMap (desc φ) (pull f M x) = φ x :=
  extendScalarsDesc_one_tmul f.as φ x

theorem linearMap_ext {f : R ⟶ S} {M : finiteProjectivePseudofunctor.obj R}
    {N : finiteProjectivePseudofunctor.obj S}
    {φ ψ : (finiteProjectivePseudofunctor.map f).toFunctor.obj M ⟶ N}
    (h : ∀ x, linearMap φ (pull f M x) = linearMap ψ (pull f M x)) : φ = ψ :=
  ObjectProperty.hom_ext _ (ExtendScalars.hom_ext h)

theorem linearMap_map_pull (f : R ⟶ S) {M N : finiteProjectivePseudofunctor.obj R} (φ : M ⟶ N)
    (x : module M) : linearMap ((finiteProjectivePseudofunctor.map f).toFunctor.map φ) (pull f M x) =
      pull f N (linearMap φ x) :=
  ExtendScalars.map_tmul f.as.hom _ 1 x

theorem linearMap_mapComp_hom_pull (f : R ⟶ S) (g : S ⟶ T)
    (M : finiteProjectivePseudofunctor.{u}.obj R) (x : module M) :
    linearMap ((finiteProjectivePseudofunctor.{u}.mapComp f g).hom.toNatTrans.app M)
      (pull (f ≫ g) M x) = pull g ((finiteProjectivePseudofunctor.{u}.map f).toFunctor.obj M) (pull f M x) :=
  extendScalarsComp_hom_app_one_tmul f.as.hom g.as.hom (module M) x

theorem linearMap_mapComp'_hom_pull (f : R ⟶ S) (g : S ⟶ T) (fg : R ⟶ T) (h : f ≫ g = fg)
    (M : finiteProjectivePseudofunctor.obj R) (x : module M) :
    linearMap ((finiteProjectivePseudofunctor.mapComp' f g fg h).hom.toNatTrans.app M)
      (pull fg M x) = pull g _ (pull f M x) := by
  subst h
  rw [Pseudofunctor.mapComp'_eq_mapComp]
  exact linearMap_mapComp_hom_pull f g M x

theorem linearMap_mapId'_hom_pull (f : R ⟶ R) (hf : f = 𝟙 R)
    (M : finiteProjectivePseudofunctor.{u}.obj R) (x : module M)
    (e : (finiteProjectivePseudofunctor.{u}.map f).toFunctor.obj M ⟶ M)
    (he : e = (finiteProjectivePseudofunctor.{u}.mapId' f hf).hom.toNatTrans.app M) :
    linearMap e (pull f M x) = x := by
  subst hf he
  rw [Pseudofunctor.mapId'_eq_mapId]
  exact extendScalarsId_hom_app_one_tmul.{u, u} (module M) x

theorem linearMap_comp {M N P : finiteProjectivePseudofunctor.{u}.obj R} (φ : M ⟶ N) (ψ : N ⟶ P) :
    linearMap (φ ≫ ψ) = linearMap ψ ∘ₗ linearMap φ := rfl

theorem linearMap_id (M : finiteProjectivePseudofunctor.{u}.obj R) :
    linearMap (𝟙 M) = LinearMap.id := rfl

theorem linearMap_comp_mapComp'_hom_pull {B : Type*} [Category B]
    (P : LocallyDiscrete B ⥤ᵖ LocallyDiscrete CommRingCat.{u}) {a b c : LocallyDiscrete B}
    (f : a ⟶ b) (g : b ⟶ c) (fg : a ⟶ c) (h : f ≫ g = fg)
    (M : finiteProjectivePseudofunctor.{u}.obj (P.obj a)) (x : module M) :
    linearMap (((P.comp finiteProjectivePseudofunctor).mapComp' f g fg h).hom.toNatTrans.app M)
      (pull (P.map fg) M x) = pull (P.map g) _ (pull (P.map f) M x) := by
  rw [Pseudofunctor.comp_mapComp'_eq_mapComp']
  exact linearMap_mapComp'_hom_pull (P.map f) (P.map g) _ _ M x

theorem linearMap_isoMapOfCommSq_hom_pull {R' S' : LocallyDiscrete CommRingCat.{u}} {t : R ⟶ S}
    {l : R ⟶ R'} {r : S ⟶ S'} {b : R' ⟶ S'} (sq : CommSq t l r b)
    (M : finiteProjectivePseudofunctor.{u}.obj R) (x : module M) :
    linearMap ((finiteProjectivePseudofunctor.isoMapOfCommSq sq).hom.toNatTrans.app M)
      (pull r _ (pull t M x)) = pull b _ (pull l M x) := by
  have h := congrArg (fun φ ↦ linearMap φ (pull (t ≫ r) M x))
    (Cat.Hom.hom_inv_id_toNatTrans_app (finiteProjectivePseudofunctor.mapComp' t r _ rfl) M)
  rw [linearMap_comp, linearMap_id, LinearMap.comp_apply, linearMap_mapComp'_hom_pull] at h
  rw [finiteProjectivePseudofunctor.isoMapOfCommSq_eq sq _ rfl]
  exact (congrArg _ h).trans (linearMap_mapComp'_hom_pull l b _ sq.w.symm M x)

theorem span_range_pull (f : R ⟶ S) (M : finiteProjectivePseudofunctor.{u}.obj R) :
    Submodule.span S.as (Set.range (pull f M)) = ⊤ := by
  let _ := f.as.hom.toAlgebra
  have h := Submodule.baseChange_eq_span S.as (⊤ : Submodule R.as (module M))
  rw [Submodule.baseChange_top, Submodule.map_top] at h
  exact h.symm

/-- Extension of functionals. -/
noncomputable def functional (f : R ⟶ S) {M : finiteProjectivePseudofunctor.{u}.obj R}
    (l : module M →ₗ[R.as] R.as) :
    module ((finiteProjectivePseudofunctor.map f).toFunctor.obj M) →ₗ[S.as] S.as :=
  let _ := f.as.hom.toAlgebra
  (TensorProduct.AlgebraTensorModule.rid R.as S.as S.as).toLinearMap ∘ₗ l.baseChange S.as

theorem functional_pull (f : R ⟶ S) {M : finiteProjectivePseudofunctor.{u}.obj R}
    (l : module M →ₗ[R.as] R.as) (x : module M) :
    functional f l (pull f M x) = f.as.hom (l x) := by
  let _ := f.as.hom.toAlgebra
  exact (Algebra.smul_def (l x) (1 : S.as)).trans (mul_one _)

theorem semilinear_ext {f : R ⟶ S} {M : finiteProjectivePseudofunctor.{u}.obj R}
    {A : Type*} [CommRing A] {N : Type*} [AddCommGroup N] [Module A N] {σ : S.as →+* A}
    {φ ψ : module ((finiteProjectivePseudofunctor.map f).toFunctor.obj M) →ₛₗ[σ] N}
    (h : ∀ x, φ (pull f M x) = ψ (pull f M x)) : φ = ψ :=
  LinearMap.ext_on (span_range_pull f M) <| by rintro _ ⟨x, rfl⟩; exact h x

theorem exists_dualBasis (M : finiteProjectivePseudofunctor.{u}.obj R) :
    ∃ (n : ℕ) (e : Fin n → module M) (l : Fin n → module M →ₗ[R.as] R.as),
      (∀ x, ∑ i, l i x • e i = x) ∧
        ∀ ⦃S : LocallyDiscrete CommRingCat.{u}⦄ (f : R ⟶ S) (y), 
          ∑ i, functional f (l i) y • pull f M (e i) = y := by
  obtain ⟨n, p, s, -, -, hs⟩ := Module.Finite.exists_comp_eq_id_of_projective R.as (module M)
  have h (x : module M) : ∑ i, s x i • p (fun j ↦ if i = j then 1 else 0) = x := by
    rw [← LinearMap.pi_apply_eq_sum_univ]
    exact LinearMap.congr_fun hs x
  refine ⟨n, fun i ↦ p fun j ↦ if i = j then 1 else 0, fun i ↦ LinearMap.proj i ∘ₗ s, h, fun S f y ↦ ?_⟩
  let F : module ((finiteProjectivePseudofunctor.map f).toFunctor.obj M) →ₗ[S.as] 
      module ((finiteProjectivePseudofunctor.map f).toFunctor.obj M) :=
    ∑ i, (functional f (LinearMap.proj i ∘ₗ s)).smulRight (pull f M (p fun j ↦ if i = j then 1 else 0))
  have : F = LinearMap.id := semilinear_ext fun x ↦ by
    conv_rhs => rw [LinearMap.id_apply, ← h x, map_sum]
    simp [F, functional_pull]
  simpa [F] using LinearMap.congr_fun this y

theorem pull_surjective {f : R ⟶ S} (hf : Function.Surjective f.as.hom)
    (M : finiteProjectivePseudofunctor.{u}.obj R) : Function.Surjective (pull f M) := by
  obtain ⟨n, e, l, -, h⟩ := exists_dualBasis M
  intro y
  choose c hc using fun i ↦ hf (functional f (l i) y)
  exact ⟨∑ i, c i • e i, by simp only [map_sum, LinearMap.map_smulₛₗ, hc, h]⟩

theorem exists_eq_smul_of_pull_eq_zero {f : R ⟶ S} {r : R.as}
    (hr : ∀ a, f.as.hom a = 0 → r ∣ a) {M : finiteProjectivePseudofunctor.{u}.obj R}
    {x : module M} (hx : pull f M x = 0) : ∃ y, x = r • y := by
  obtain ⟨n, e, l, h, -⟩ := exists_dualBasis M
  choose c hc using fun i ↦ hr (l i x) (by rw [← functional_pull, hx, map_zero])
  refine ⟨∑ i, c i • e i, ?_⟩
  simp only [Finset.smul_sum, smul_smul, ← hc, h]

end finiteProjectivePseudofunctor

end TauCeti
