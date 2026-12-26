/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Frobenius.Perfect.PointModule.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Ample
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.Coordinate.Section

import TauCeti.AlgebraicGeometry.Frobenius.Perfect.PointModule.VectorBundle
import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveMap.AffinePoints
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Proper
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Ample
import TauCeti.AlgebraicGeometry.Scheme.ToSpecZMod
import TauCeti.RingTheory.Perfect.PointModule.Hom
import TauCeti.RingTheory.Perfect.PointModule.HomGluing
import TauCeti.RingTheory.Perfect.PointModule.Span
import TauCeti.RingTheory.PicardGroup.Proportional

/-!
# Maps from functors of perfect rings to projective space

Let `F` be a functor from perfect rings in which `p = 0` to types, `M` a line bundle on `F`
(`TauCeti.PointModule.IsVectorBundle`) and `s i` a family of sections of `M`, such that at every
point of `F` over a perfect field some `s i` is not zero. Let `F` lie over `Spec R` for a ring `R`,
that is, be equipped with a map to the functor of points of `Spec R`. There is a unique map `Φ` over
`Spec R` from `F` to the functor of points of the projective space `Proj R[Xᵢ]` with an isomorphism
`Φ^* 𝒪(1) ≅ M` that carries the coordinates `Xᵢ` to the sections `s i`. No representability of `F`
is needed: at a point `x ∈ F(A)` the values `s i (x)` generate the invertible `A`-module `M_x`, so
they define a morphism from `Spec A` to projective space, which is natural in `x`.

Two points `x`, `x'` of `F` over the same ring and the same point of `Spec R` have the same image
under `Φ` if and only if the families `s i (x)` and `s i (x')` are proportional, that is
`s i (x) ⊗ s j (x') = s j (x) ⊗ s i (x')` for all `i` and `j`.

For `R = 𝔽_p` every `F` lies over `Spec R` in a unique way. Bhatt and Scholze use this case for the
determinant line on the Witt vector affine Grassmannian, whose powers have enough sections to embed
the Schubert varieties into the perfection of a projective space.

## Main declarations

* `TauCeti.pointModuleCoordinate R p i`: the coordinate `Xᵢ` as a section of the module of points of
  `𝒪(1)` on projective space.
* `TauCeti.PointModule.IsVectorBundle.existsUnique_hom_perfectPoints_proj`: the map to projective
  space defined by sections of a line bundle.
* `TauCeti.PointModule.app_eq_app_iff_tmul_eval_eq`: the points with the same image.
* `TauCeti.PointModule.IsVectorBundle.exists_hom_perfectPoints_proj_isAmple`: the case of finitely
  many sections and `R = 𝔽_p`, where `M` is the pullback of an ample line bundle.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Section 8.
* [The Stacks Project, Lemma 27.13.1](https://stacks.math.columbia.edu/tag/01NE).
-/

public section

open CategoryTheory AlgebraicGeometry TensorProduct TauCeti.AlgebraicGeometry

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

namespace TauCeti

variable {p : ℕ} {R I : Type u} [CommRing R]

local notation "𝒜" => MvPolynomial.homogeneousSubmodule I R
local notation "ℙ" => Proj 𝒜
local notation "𝒯" => Proj.twistingSheaf 𝒜 1
local notation "coord" => Proj.polynomialCoordinateSection (R := R) (I := I)

variable (R) in
/-- The homogeneous coordinate `Xᵢ` of the projective space `Proj R[Xᵢ]`, as a section of the module
of points of `𝒪(1)`: its value at `g : Spec A ⟶ Proj R[Xᵢ]` is `g^* Xᵢ`. -/
noncomputable def pointModuleCoordinate (p : ℕ) (i : I) :
    ((pointModuleFunctor p ℙ).obj 𝒯).sections :=
  PointModule.mkSection
    (fun _ (g : Spec _ ⟶ ℙ) ↦
      Scheme.Modules.pointModuleValue 𝒯 g (g.pullbackSectionsLE 𝒯 ⊤ ⊤ le_top (coord ⊤ i)))
    fun _ _ f _ _ h ↦ Scheme.Modules.restrict_pointModuleValue_pullbackSectionsLE 𝒯 f h _ _ _

/-- The value of the coordinate `Xᵢ` at a point `g` is `g^* Xᵢ`. -/
@[simp]
theorem eval_pointModuleCoordinate {A : PerfAlg.{u} p} (g : Spec A.obj ⟶ ℙ) (i : I) :
    PointModule.eval (pointModuleCoordinate R p i) g =
      Scheme.Modules.pointModuleValue 𝒯 g (g.pullbackSectionsLE 𝒯 ⊤ ⊤ le_top (coord ⊤ i)) :=
  PointModule.eval_mkSection _ _ _

namespace PointModule

variable {F : PerfAlg.{u} p ⥤ Type u} {M : PointModule F} {A B : PerfAlg.{u} p}

local notation "𝒪₁" => Functor.obj (pointModuleFunctor p ℙ) 𝒯
local notation "X[" i "]" => pointModuleCoordinate R p i

/-! ### Points of projective space -/

/-- The module of points of `𝒪(1)` on projective space is a line bundle. -/
private theorem isVectorBundle_twistingSheaf : (𝒪₁).IsVectorBundle 1 :=
  isVectorBundle_pointModuleFunctor
    ((InvertibleSheaf.toFiniteLocallyFree ℙ).obj ⟨𝒯, inferInstance⟩)
      (InvertibleSheaf.rank_toFiniteLocallyFree_apply _)

/-- The value at `g` of the module of points of `𝒪(1)` is the `A`-module `Γ(Spec A, g^* 𝒪(1))`. -/
private noncomputable def twistingSheafValueEquiv (g : Spec A.obj ⟶ ℙ) :
    Γ((Scheme.Modules.pullback g).obj 𝒯, ⊤) ≃ₗ[A.obj] (𝒪₁).value g :=
  (Scheme.Modules.pointModuleValue 𝒯 g).toLinearEquiv fun r a ↦ by
    have h : (Spec A.obj).presheaf.map (TopologicalSpace.Opens.leTop ⊤).op = 𝟙 _ :=
      (Spec A.obj).presheaf.map_id _
    rw [Scheme.Modules.smul_pointModuleValue, Scheme.Modules.smul_Spec_def, h,
      ConcreteCategory.id_apply]

variable {c : F ⟶ perfectPoints p (Spec (.of R))} {s : I → M.sections}

variable (c s) in
/-- The morphism `g : Spec A ⟶ ℙ` lies over the point of `Spec R` given by `x`, and
`Γ(Spec A, g^* 𝒪(1))` is isomorphic to the value of `M` at `x`, by an isomorphism which carries the
coordinates to the values of the sections `s i`. -/
private def IsProjectivePoint (x : F.obj A) (g : Spec A.obj ⟶ ℙ) : Prop :=
  g ≫ Proj.toSpecCoeff 𝒜 = c.app A x ∧
    ∃ e : (𝒪₁).value g ≃ₗ[A.obj] M.value x, ∀ i, e (eval X[i] g) = eval (s i) x

/-- A generating family of values at `x` defines a unique morphism to `ℙ`. -/
private theorem existsUnique_isProjectivePoint {x : F.obj A} [Module.Invertible A.obj (M.value x)]
    (hx : Submodule.span A.obj (Set.range fun i ↦ eval (s i) x) = ⊤) :
    ∃! g : Spec A.obj ⟶ ℙ, IsProjectivePoint c s x g := by
  refine (existsUnique_congr fun g ↦ and_congr_right fun _ ↦ ?_).mp
    (existsUnique_specHom_proj_of_span_eq_top (A := A.obj) (c.app A x) hx)
  refine ⟨fun ⟨e, he⟩ ↦ ?_, fun ⟨e, he⟩ ↦ ?_⟩
  · refine ⟨(twistingSheafValueEquiv g).symm ≪≫ₗ e, fun i ↦ ?_⟩
    rw [eval_pointModuleCoordinate]
    exact (congrArg e ((twistingSheafValueEquiv g).symm_apply_apply _)).trans (he i)
  · exact ⟨twistingSheafValueEquiv g ≪≫ₗ e, fun i ↦
      (congrArg e (eval_pointModuleCoordinate g i).symm).trans (he i)⟩

/-- The morphisms defined by the values of the sections are natural in the point. -/
private theorem IsProjectivePoint.map {x : F.obj A} {g : Spec A.obj ⟶ ℙ}
    (h : IsProjectivePoint c s x g) (f : A ⟶ B) {y : F.obj B} (hf : F.map f x = y)
    [Module.Invertible B.obj (M.value y)]
    (hy : Submodule.span B.obj (Set.range fun i ↦ eval (s i) y) = ⊤) :
    IsProjectivePoint c s y (Spec.map f.hom ≫ g) := by
  obtain ⟨hg, e, he⟩ := h
  let l : (𝒪₁).value g →ₛₗ[f.hom.hom] M.value y :=
    { toFun a := M.restrict f hf (e a)
      map_add' a b := by
        rw [map_add]
        exact map_add (M.restrict f hf).hom _ _
      map_smul' r a := by
        rw [map_smul]
        exact M.restrict_smul f hf r _ }
  obtain ⟨φ, hφ, -⟩ := (isCartesian_pointModuleFunctor (p := p) 𝒯).existsUnique_linearMap f
    (x := g) rfl l
  have hφ' (i : I) : φ (eval X[i] (Spec.map f.hom ≫ g)) = eval (s i) y :=
    (congrArg φ (restrict_eval X[i] f rfl)).symm.trans
      ((hφ _).trans ((congrArg (M.restrict f hf) (he i)).trans (restrict_eval (s i) f hf)))
  have : Module.Invertible B.obj ((𝒪₁).value ((perfectPoints p ℙ).map f g)) :=
    isVectorBundle_twistingSheaf.invertible _
  have hsurj : Function.Surjective φ := by
    rw [← LinearMap.range_eq_top, ← top_le_iff, ← hy, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact ⟨_, hφ' i⟩
  refine ⟨?_, .ofBijective φ (Module.Invertible.bijective_of_surjective hsurj), hφ'⟩
  rw [Category.assoc, hg, ← hf]
  exact (c.naturality_apply f x).symm

/-- An isomorphism `Φ^* 𝒪(1) ≅ M` which carries the coordinates to the sections `s i` describes the
images of the points under `Φ`. -/
private theorem isProjectivePoint_app {Φ : F ⟶ perfectPoints p ℙ}
    (hΦ : Φ ≫ perfectPointsMap p (Proj.toSpecCoeff 𝒜) = c) (θ : (pullback Φ).obj 𝒪₁ ≅ M)
    (hθ : ∀ i, mapSection θ.hom (pullbackSection Φ X[i]) = s i) (x : F.obj A) :
    IsProjectivePoint c s x (Φ.app A x) := by
  refine ⟨congr(($hΦ).app A x), .ofBijective (appAt θ.hom x).hom (bijective_appAt_hom θ x),
    fun i ↦ ?_⟩
  rw [← hθ, eval_mapSection, eval_pullbackSection]
  rfl

variable [Fact p.Prime]

/-- The coordinates generate the values of `𝒪(1)`. -/
private theorem span_range_eval_pointModuleCoordinate (g : Spec A.obj ⟶ ℙ) :
    Submodule.span A.obj (Set.range fun i ↦ eval X[i] g) = ⊤ := by
  refine isVectorBundle_twistingSheaf.span_range_eval_eq_top (fun K hK (y : Spec K.obj ⟶ ℙ) ↦ ?_) g
  by_contra! h
  -- If all coordinates vanish at `y`, then the identity of `y^* 𝒪(1)` is zero.
  have h0 : 𝟙 ((Scheme.Modules.pullback y).obj 𝒯) = 0 :=
    y.pullbackPolynomialTwistingSheaf_hom_ext _ _ fun i ↦ by
      rw [(Scheme.Modules.pointModuleValue 𝒯 y).injective
        ((eval_pointModuleCoordinate y i).symm.trans ((h i).trans (map_zero _).symm)),
        map_zero, map_zero]
  let := hK.toField
  have := isVectorBundle_twistingSheaf.invertible (F := perfectPoints p ℙ) y
  have : Subsingleton ((𝒪₁).value y) := subsingleton_of_forall_eq 0 fun a ↦ by
    obtain ⟨a, rfl⟩ := (Scheme.Modules.pointModuleValue 𝒯 y).surjective a
    exact (congrArg _ congr($(h0).app ⊤ a)).trans (map_zero _)
  exact zero_ne_one ((Module.finrank_zero_of_subsingleton (R := K.obj)).symm.trans
    (Module.Invertible.finrank_eq_one (R := K.obj) (M := (𝒪₁).value y)))

/-- The isomorphisms in `TauCeti.PointModule.IsProjectivePoint` are compatible with the transition
maps. -/
private theorem restrict_linearEquiv {f : A ⟶ B} {x : F.obj A} {y : F.obj B} (hf : F.map f x = y)
    {g : Spec A.obj ⟶ ℙ} {g' : Spec B.obj ⟶ ℙ} (hg : Spec.map f.hom ≫ g = g')
    {e : (𝒪₁).value g ≃ₗ[A.obj] M.value x} (he : ∀ i, e (eval X[i] g) = eval (s i) x)
    {e' : (𝒪₁).value g' ≃ₗ[B.obj] M.value y} (he' : ∀ i, e' (eval X[i] g') = eval (s i) y)
    (a : (𝒪₁).value g) : e' ((𝒪₁).restrict f hg a) = M.restrict f hf (e a) := by
  have h : (𝒪₁).restrict f hg ≫
      (ModuleCat.restrictScalars f.hom.hom).map (ModuleCat.ofHom e'.toLinearMap) =
        ModuleCat.ofHom e.toLinearMap ≫ M.restrict f hf :=
    ModuleCat.hom_ext <| LinearMap.ext_on_range (span_range_eval_pointModuleCoordinate g) fun i ↦
      (congrArg e' (restrict_eval X[i] f hg)).trans ((he' i).trans
        ((congrArg (M.restrict f hf) (he i)).trans (restrict_eval (s i) f hf)).symm)
  exact congr($h a)

/-! ### Maps to projective space -/

/-- **Maps to projective space.** Let `F` lie over `Spec R` by a map `c` to its functor of points,
let `M` be a line bundle on `F` and `s i` sections of `M`, such that at every point of `F` over a
perfect field one of them is not zero. There is a unique map `Φ` over `Spec R` from `F` to the
functor of points of `Proj R[Xᵢ]` with an isomorphism `Φ^* 𝒪(1) ≅ M` which carries the coordinates
`Xᵢ` to the sections `s i`. -/
theorem IsVectorBundle.existsUnique_hom_perfectPoints_proj (hM : M.IsVectorBundle 1)
    (c : F ⟶ perfectPoints p (Spec (.of R)))
    (hs : ∀ (K : PerfAlg.{u} p) (_ : IsField K.obj) (y : F.obj K), ∃ i, eval (s i) y ≠ 0) :
    ∃! Φ : F ⟶ perfectPoints p ℙ, Φ ≫ perfectPointsMap p (Proj.toSpecCoeff 𝒜) = c ∧
      ∃ θ : (PointModule.pullback Φ).obj 𝒪₁ ≅ M,
        ∀ i, mapSection θ.hom (pullbackSection Φ (pointModuleCoordinate R p i)) = s i := by
  have (A : PerfAlg.{u} p) (x : F.obj A) := hM.invertible x
  have hspan {A : PerfAlg.{u} p} (x : F.obj A) := hM.span_range_eval_eq_top hs x
  choose g hg hg' using fun (A : PerfAlg.{u} p) (x : F.obj A) ↦
    existsUnique_isProjectivePoint (c := c) (hspan x)
  have hmap {A B : PerfAlg.{u} p} (f : A ⟶ B) {x : F.obj A} {y : F.obj B} (hf : F.map f x = y) :
      Spec.map f.hom ≫ g A x = g B y := hg' B y _ ((hg A x).map f hf (hspan y))
  let Φ : F ⟶ perfectPoints p ℙ :=
    { app A := ↾(g A)
      naturality A B f := by ext x; exact (hmap f rfl).symm }
  choose hc e he using hg
  refine ⟨Φ, ⟨by ext A x; exact hc A x, isoMk (M := (PointModule.pullback Φ).obj 𝒪₁) e
    fun A B f x y hf a ↦ (congrArg (e B y) (restrict_pullback Φ 𝒪₁ f hf a)).trans
      (restrict_linearEquiv hf (hmap f hf) (he A x) (he B y) a),
      fun i ↦ sections_ext fun A x ↦ ?_⟩, ?_⟩
  · rw [eval_mapSection, eval_pullbackSection]
    exact (appAt_isoMk_hom (M := (PointModule.pullback Φ).obj 𝒪₁) e _ x _).trans (he A x i)
  · rintro Φ' ⟨hΦ', θ, hθ⟩
    ext A x
    exact hg' A x _ (isProjectivePoint_app hΦ' θ hθ x)

/-- **Points with the same image in projective space.** Let `Φ` be a map from `F` to the functor of
points of `Proj R[Xᵢ]`, with an isomorphism `Φ^* 𝒪(1) ≅ M` which carries the coordinates `Xᵢ` to the
sections `s i`. Two points `x`, `x'` of `F` over the same ring have the same image if and only if
they have the same image in `Spec R` and the families of the values of the `s i` at `x` and `x'` are
proportional. -/
theorem app_eq_app_iff_tmul_eval_eq {Φ : F ⟶ perfectPoints p ℙ}
    (θ : (pullback Φ).obj 𝒪₁ ≅ M)
    (hθ : ∀ i, mapSection θ.hom (pullbackSection Φ (pointModuleCoordinate R p i)) = s i)
    (x x' : F.obj A) :
    Φ.app A x = Φ.app A x' ↔
      (Φ ≫ perfectPointsMap p (Proj.toSpecCoeff 𝒜)).app A x =
        (Φ ≫ perfectPointsMap p (Proj.toSpecCoeff 𝒜)).app A x' ∧
      ∀ i j, (eval (s i) x ⊗ₜ[A.obj] eval (s j) x' : M.value x ⊗[A.obj] M.value x') =
        eval (s j) x ⊗ₜ eval (s i) x' := by
  have h (y : F.obj A) := isProjectivePoint_app rfl θ hθ y
  have hinv (y : F.obj A) : Module.Invertible A.obj (M.value y) := by
    obtain ⟨-, e, -⟩ := h y
    have := isVectorBundle_twistingSheaf.invertible (F := perfectPoints p ℙ) (Φ.app A y)
    exact .congr e
  have hspan (y : F.obj A) : Submodule.span A.obj (Set.range fun i ↦ eval (s i) y) = ⊤ := by
    obtain ⟨-, e, he⟩ := h y
    simp_rw [← he]
    rw [Set.range_comp', ← LinearEquiv.coe_toLinearMap, ← Submodule.map_span,
      span_range_eval_pointModuleCoordinate, Submodule.map_top, LinearEquiv.range]
  rw [← Module.Invertible.exists_linearEquiv_apply_eq_iff_tmul_eq (hspan x) (hspan x')]
  constructor
  · intro hxx'
    obtain ⟨hc, e, he⟩ := h x
    obtain ⟨hc', e', he'⟩ := hxx' ▸ h x'
    exact ⟨hc.symm.trans hc', e.symm ≪≫ₗ e', fun i ↦ by
      rw [← he, LinearEquiv.trans_apply, e.symm_apply_apply, he']⟩
  · rintro ⟨hc, e, he⟩
    obtain ⟨hc', e', he'⟩ := h x
    exact (existsUnique_isProjectivePoint (hspan x')).unique
      ⟨hc'.trans hc, e' ≪≫ₗ e, fun i ↦ by rw [LinearEquiv.trans_apply, he', he]⟩ (h x')

/-! ### Projective space over the prime field -/

/-- **Maps to projective space over `𝔽_p`.** Let `M` be a line bundle on `F` and `s i` finitely many
sections of `M`, such that at every point of `F` over a perfect field one of them is not zero. They
define a map `Φ` from `F` to the functor of points of `Proj 𝔽_p[Xᵢ]`, which has the same value at
two points over the same ring if and only if the values of the `s i` at these points are
proportional, and `M` is the pullback of an ample line bundle. -/
theorem IsVectorBundle.exists_hom_perfectPoints_proj_isAmple [Finite I] (hM : M.IsVectorBundle 1)
    (s : I → M.sections)
    (hs : ∀ (K : PerfAlg.{u} p) (_ : IsField K.obj) (y : F.obj K), ∃ i, eval (s i) y ≠ 0) :
    ∃ Φ : F ⟶ perfectPoints p (Proj (MvPolynomial.homogeneousSubmodule I (Fp.{u} p))),
      (∀ (A : PerfAlg.{u} p) (x x' : F.obj A), Φ.app A x = Φ.app A x' ↔
        ∀ i j, (eval (s i) x ⊗ₜ[A.obj] eval (s j) x' : M.value x ⊗[A.obj] M.value x') =
          eval (s j) x ⊗ₜ eval (s i) x') ∧
      ∃ L : InvertibleSheaf (Proj (MvPolynomial.homogeneousSubmodule I (Fp.{u} p))),
        (LineBundleClass.mk L).IsAmple ∧
          Nonempty ((PointModule.pullback Φ).obj ((pointModuleFunctor p _).obj L.obj) ≅ M) := by
  -- There is a unique map from `F` to the functor of points of `Spec 𝔽_p`.
  have (A : PerfAlg.{u} p) : Subsingleton ((perfectPoints p (Spec (.of (Fp.{u} p)))).obj A) :=
    Scheme.subsingleton_hom_spec_zmod _
  have h0 (A : PerfAlg.{u} p) : (p : Γ(Spec A.obj, ⊤)) = 0 := A.isPerfect_Spec.natCast_eq_zero
  let c : F ⟶ perfectPoints p (Spec (.of (Fp.{u} p))) :=
    { app A := ↾fun _ ↦ (Spec A.obj).toSpecZMod (h0 A)
      naturality _ _ _ := by ext; apply Subsingleton.elim }
  obtain ⟨Φ, ⟨-, θ, hθ⟩, -⟩ := hM.existsUnique_hom_perfectPoints_proj c hs
  refine ⟨Φ, fun A x x' ↦ (app_eq_app_iff_tmul_eval_eq θ hθ x x').trans
    (and_iff_right (Subsingleton.elim _ _)), ⟨Proj.twistingSheaf _ 1,
      Proj.isInvertible_twistingSheaf_polynomial 1⟩, ?_, ⟨θ⟩⟩
  have := QuasiCompact.compactSpace_of_compactSpace
    (Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule I (Fp.{u} p)))
  exact Proj.isAmple_twistingSheaf MvPolynomial.X MvPolynomial.X_mem_homogeneousSubmodule
    (Proj.iSup_basicOpen_X_eq_top _ I) Nat.one_pos

end PointModule

end TauCeti
