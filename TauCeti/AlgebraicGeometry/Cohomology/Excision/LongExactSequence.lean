/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.ClosedImmersion.Restriction
public import TauCeti.AlgebraicGeometry.Cohomology.Excision.Basic
import TauCeti.Algebra.Exact.MayerVietoris
import TauCeti.AlgebraicGeometry.Cohomology.Pullback.Square
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Kernels

/-!
# The long exact sequence of an excisive square

Let `e ≫ f = q ≫ i` be a commutative square of schemes in which `e : E ⟶ X` and `i : Z ⟶ Y` are
closed immersions, and `P` a sheaf of modules on `Y` for which the square is excisive
(`AlgebraicGeometry.Scheme.Modules.IsExcisive`). This file constructs the long exact sequence

`0 ⟶ H⁰(Y, P) ⟶ ⋯ ⟶ Hⁿ(Y, P) ⟶ Hⁿ(X, f^* P) × Hⁿ(Z, i^* P) ⟶ Hⁿ(E, e^* f^* P) ⟶ Hⁿ⁺¹(Y, P) ⟶ ⋯`

whose maps are the pullbacks `(f^*, i^*)`, the difference `e^* - q^*` (through
`q^* i^* P ≅ e^* f^* P`), and an explicit connecting map, all natural in `P`. For the perfection of
an abstract blowup square in characteristic `p` and a vector bundle `P` this is
[BS17, Lemma 4.6 (i)] on cohomology groups.

Let `K` and `K'` be the kernels of `P ⟶ i_* i^* P` and `f^* P ⟶ e_* e^* f^* P`. Pullback along `f`
followed by `f^* K ⟶ K'` identifies `Hⁿ(Y, K)` with `Hⁿ(X, K')`
(`AlgebraicGeometry.Scheme.Modules.kernelComparison_bijective`). So the long exact sequences of
restriction to `Z` and to `E` (`AlgebraicGeometry.Scheme.Hom.restrictionδ`) form a ladder with one
isomorphism in every three maps, and the sequence above is its Mayer–Vietoris sequence
(`Function.Exact.prod_coprod_neg_of_ladder`).

## Main declarations

* `AlgebraicGeometry.Scheme.Modules.cohomologyRes`,
  `AlgebraicGeometry.Scheme.Modules.cohomologyDiff` and
  `AlgebraicGeometry.Scheme.Modules.excisionδ`: the maps of the sequence;
* `AlgebraicGeometry.Scheme.Modules.cohomologyMap_kernelComparison_restrictionδ`: the ladder of the
  long exact sequences of restriction to `Z` and to `E`;
* `AlgebraicGeometry.Scheme.Modules.IsExcisive.cohomologyRes_zero_injective`,
  `AlgebraicGeometry.Scheme.Modules.IsExcisive.exact_cohomologyRes_cohomologyDiff`,
  `AlgebraicGeometry.Scheme.Modules.IsExcisive.exact_cohomologyDiff_excisionδ` and
  `AlgebraicGeometry.Scheme.Modules.IsExcisive.exact_excisionδ_cohomologyRes`: exactness;
* `AlgebraicGeometry.Scheme.Modules.cohomologyRes_naturality`,
  `AlgebraicGeometry.Scheme.Modules.cohomologyDiff_naturality` and
  `AlgebraicGeometry.Scheme.Modules.excisionδ_naturality`: naturality in `P`.

## References

* [BS17] B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*,
  Invent. Math. 209 (2017), Lemma 4.6.
-/

public section

open CategoryTheory Limits
open TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

variable {E X Z Y : Scheme.{u}} {e : E ⟶ X} {q : E ⟶ Z} {f : X ⟶ Y} {i : Z ⟶ Y}

/-! ### The maps of the sequence -/

/-- The map `(f^*, i^*) : Hⁿ(Y, P) →+ Hⁿ(X, f^* P) × Hⁿ(Z, i^* P)`. -/
def cohomologyRes (f : X ⟶ Y) (i : Z ⟶ Y) (P : Y.Modules) (n : ℕ) :
    Cohomology P n →+ Cohomology ((pullback f).obj P) n × Cohomology ((pullback i).obj P) n :=
  (f.cohomologyPullback P n).prod (i.cohomologyPullback P n)

/-- The components of `(f^*, i^*)` are pullback along `f` and along `i`. -/
@[simp]
lemma cohomologyRes_apply (f : X ⟶ Y) (i : Z ⟶ Y) (P : Y.Modules) (n : ℕ) (x : Cohomology P n) :
    cohomologyRes f i P n x = (f.cohomologyPullback P n x, i.cohomologyPullback P n x) :=
  (rfl)

/-- For a commutative square `e ≫ f = q ≫ i`, the difference
`e^* - q^* : Hⁿ(X, f^* P) × Hⁿ(Z, i^* P) →+ Hⁿ(E, e^* f^* P)`, where `q^*` is read through the
isomorphism `q^* i^* P ≅ e^* f^* P`. -/
def cohomologyDiff (w : e ≫ f = q ≫ i) (P : Y.Modules) (n : ℕ) :
    Cohomology ((pullback f).obj P) n × Cohomology ((pullback i).obj P) n →+
      Cohomology ((pullback e).obj ((pullback f).obj P)) n :=
  (e.cohomologyPullback _ n).coprod
    (-(cohomologyMap (squareIso w P).hom n).comp (q.cohomologyPullback _ n))

/-- The value of the difference `e^* - q^*` on a pair of classes. -/
@[simp]
lemma cohomologyDiff_apply (w : e ≫ f = q ≫ i) (P : Y.Modules) (n : ℕ)
    (x : Cohomology ((pullback f).obj P) n × Cohomology ((pullback i).obj P) n) :
    cohomologyDiff w P n x = e.cohomologyPullback _ n x.1 -
      cohomologyMap (squareIso w P).hom n (q.cohomologyPullback _ n x.2) :=
  (sub_eq_add_neg _ _).symm

/-- The map `(f^*, i^*)` is natural in the sheaf of modules. -/
theorem cohomologyRes_naturality {P P' : Y.Modules} (a : P ⟶ P') (n : ℕ) (x : Cohomology P n) :
    cohomologyRes f i P' n (cohomologyMap a n x) =
      (cohomologyMap ((pullback f).map a) n).prodMap (cohomologyMap ((pullback i).map a) n)
        (cohomologyRes f i P n x) := by
  simp [Scheme.Hom.cohomologyPullback_cohomologyMap]

/-- The difference `e^* - q^*` is natural in the sheaf of modules. -/
theorem cohomologyDiff_naturality (w : e ≫ f = q ≫ i) {P P' : Y.Modules} (a : P ⟶ P') (n : ℕ)
    (x : Cohomology ((pullback f).obj P) n × Cohomology ((pullback i).obj P) n) :
    cohomologyDiff w P' n ((cohomologyMap ((pullback f).map a) n).prodMap
        (cohomologyMap ((pullback i).map a) n) x) =
      cohomologyMap ((pullback e).map ((pullback f).map a)) n (cohomologyDiff w P n x) := by
  rw [cohomologyDiff_apply, cohomologyDiff_apply, map_sub, AddMonoidHom.coe_prodMap,
    Prod.map_fst, Prod.map_snd, e.cohomologyPullback_cohomologyMap,
    q.cohomologyPullback_cohomologyMap, ← cohomologyMap_comp_apply, squareIso_naturality,
    cohomologyMap_comp_apply]

/-! ### Comparison of the kernels -/

/-- A section of `P` that vanishes on `Z` pulls back to a section of `f^* P` that vanishes on
`E`. -/
private lemma pullback_map_ι_comp_res (w : e ≫ f = q ≫ i) (P : Y.Modules) :
    (pullback f).map (kernel.ι (res i P)) ≫ res e ((pullback f).obj P) = 0 := by
  refine ((pullbackPushforwardAdjunction f).homEquiv _ _).injective ?_
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_unit, Adjunction.homEquiv_unit,
    Functor.map_zero, comp_zero]
  exact (congrArg (kernel.ι (res i P) ≫ ·) (res_comp_map_res w P)).trans (by
    rw [kernel.condition_assoc, zero_comp])

/-- For a commutative square `e ≫ f = q ≫ i`, the map from the pullback of the kernel of
`P ⟶ i_* i^* P` to the kernel of `f^* P ⟶ e_* e^* f^* P`: a section of `P` that vanishes on `Z`
pulls back to a section of `f^* P` that vanishes on `E`. -/
def kernelComparison (w : e ≫ f = q ≫ i) (P : Y.Modules) :
    (pullback f).obj (kernel (res i P)) ⟶ kernel (res e ((pullback f).obj P)) :=
  kernel.lift _ ((pullback f).map (kernel.ι (res i P))) (pullback_map_ι_comp_res w P)

/-- The comparison of kernels is compatible with the inclusions into `f^* P`. -/
@[reassoc (attr := simp)]
lemma kernelComparison_ι (w : e ≫ f = q ≫ i) (P : Y.Modules) :
    kernelComparison w P ≫ kernel.ι (res e ((pullback f).obj P)) =
      (pullback f).map (kernel.ι (res i P)) :=
  kernel.lift_ι _ _ _

/-- The comparison of kernels is natural in the sheaf of modules. -/
@[reassoc]
lemma kernelComparison_naturality (w : e ≫ f = q ≫ i) {P P' : Y.Modules} (a : P ⟶ P') :
    (pullback f).map (kernel.map (res i P) (res i P') a _ (res_naturality i a).symm) ≫
        kernelComparison w P' =
      kernelComparison w P ≫ kernel.map (res e ((pullback f).obj P))
        (res e ((pullback f).obj P')) ((pullback f).map a) _ (res_naturality e _).symm := by
  rw [← cancel_mono (kernel.ι _), Category.assoc, Category.assoc, kernelComparison_ι,
    ← Functor.map_comp, kernel.lift_ι, kernel.lift_ι, kernelComparison_ι_assoc, Functor.map_comp]

/-- **Excision for the kernels.** If the square is excisive for `P`, then the adjoint
`ker(P ⟶ i_* i^* P) ⟶ f_* ker(f^* P ⟶ e_* e^* f^* P)` of the comparison of kernels is an
isomorphism, since the square of restrictions is cartesian and `f_*` is left exact. -/
private lemma isIso_homEquiv_kernelComparison {w : e ≫ f = q ≫ i} {P : Y.Modules}
    (h : IsExcisive w P) :
    IsIso ((pullbackPushforwardAdjunction f).homEquiv _ _ (kernelComparison w P)) := by
  have := isIso_kernel_map_of_isPullback h.isPullback.flip
  have hc : (pullbackPushforwardAdjunction f).homEquiv _ _ (kernelComparison w P) =
      kernel.map _ _ _ _ h.isPullback.flip.w ≫
        (PreservesKernel.iso (pushforward f) (res e ((pullback f).obj P))).inv := by
    rw [Iso.eq_comp_inv, ← cancel_mono (kernel.ι _), Category.assoc, PreservesKernel.iso_hom,
      kernelComparison_comp_ι, kernel.lift_ι, ← Adjunction.homEquiv_naturality_right,
      kernelComparison_ι, Adjunction.homEquiv_unit]
    exact (res_naturality f _).symm
  rw [hc]
  infer_instance

/-- If the square is excisive for `P`, then pullback along `f` identifies the cohomology of the
kernel of `P ⟶ i_* i^* P` with the cohomology of the kernel of `f^* P ⟶ e_* e^* f^* P`. -/
theorem kernelComparison_bijective {w : e ≫ f = q ≫ i} {P : Y.Modules} (h : IsExcisive w P)
    (n : ℕ) : Function.Bijective ((cohomologyMap (kernelComparison w P) n).comp
      (f.cohomologyPullback (kernel (res i P)) n)) := by
  let c := (pullbackPushforwardAdjunction f).homEquiv _ _ (kernelComparison w P)
  have := isIso_homEquiv_kernelComparison h
  have hc : Function.Bijective (cohomologyMap c n) := by
    have := ConcreteCategory.bijective_of_isIso ((cohomologyFunctor Y n).map c)
    rwa [cohomologyFunctor_map] at this
  convert (f.cohomologyEdge_bijective _ h.isZero_higherDirectImage n).comp hc using 1
  funext x
  rw [AddMonoidHom.comp_apply, Function.comp_apply, f.cohomologyEdge_cohomologyMap,
    Equiv.symm_apply_apply]

/-! ### The connecting map -/

section

variable [IsClosedImmersion e] {w : e ≫ f = q ≫ i} {P : Y.Modules}

/-- The connecting map `Hⁿ(E, e^* f^* P) →+ Hⁿ⁺¹(Y, P)` of an excisive square: the connecting map of
the restriction of `f^* P` to `E`, followed by the inverse of
`Hⁿ⁺¹(Y, ker(P ⟶ i_* i^* P)) ≃ Hⁿ⁺¹(X, ker(f^* P ⟶ e_* e^* f^* P))` and by the map to
`Hⁿ⁺¹(Y, P)`. -/
def excisionδ (h : IsExcisive w P) (n : ℕ) :
    Cohomology ((pullback e).obj ((pullback f).obj P)) n →+ Cohomology P (n + 1) :=
  (cohomologyMap (kernel.ι (res i P)) (n + 1)).comp
    ((AddEquiv.ofBijective _ (kernelComparison_bijective h (n + 1))).symm.toAddMonoidHom.comp
      (e.restrictionδ ((pullback f).obj P) n))

/-- The characterization of the connecting map of an excisive square: if a class `y` of the kernel
of `P ⟶ i_* i^* P` corresponds to the image of `x` under the connecting map of the restriction of
`f^* P` to `E`, then the connecting map of the square takes `x` to the image of `y`. -/
lemma excisionδ_eq_of_kernelComparison_eq (h : IsExcisive w P) {n : ℕ}
    {x : Cohomology ((pullback e).obj ((pullback f).obj P)) n}
    {y : Cohomology (kernel (res i P)) (n + 1)}
    (hy : cohomologyMap (kernelComparison w P) (n + 1) (f.cohomologyPullback _ (n + 1) y) =
      e.restrictionδ _ n x) :
    excisionδ h n x = cohomologyMap (kernel.ι (res i P)) (n + 1) y :=
  congrArg (cohomologyMap (kernel.ι (res i P)) (n + 1)) ((AddEquiv.symm_apply_eq
    (AddEquiv.ofBijective _ (kernelComparison_bijective h (n + 1)))).2 hy.symm)

/-- The connecting map of an excisive square is natural in the sheaf of modules. -/
theorem excisionδ_naturality (h : IsExcisive w P) {P' : Y.Modules} (h' : IsExcisive w P')
    (a : P ⟶ P') (n : ℕ) (x : Cohomology ((pullback e).obj ((pullback f).obj P)) n) :
    excisionδ h' n (cohomologyMap ((pullback e).map ((pullback f).map a)) n x) =
      cohomologyMap a (n + 1) (excisionδ h n x) := by
  obtain ⟨y, hy⟩ := (kernelComparison_bijective h (n + 1)).2 (e.restrictionδ _ n x)
  have ha : kernel.map (res i P) (res i P') a _ (res_naturality i a).symm ≫ kernel.ι (res i P') =
      kernel.ι (res i P) ≫ a := kernel.lift_ι _ _ _
  rw [excisionδ_eq_of_kernelComparison_eq h hy, ← cohomologyMap_comp_apply, ← ha,
    cohomologyMap_comp_apply]
  refine excisionδ_eq_of_kernelComparison_eq h' ?_
  rw [e.restrictionδ_naturality, ← hy, f.cohomologyPullback_cohomologyMap,
    ← cohomologyMap_comp_apply, AddMonoidHom.comp_apply, ← cohomologyMap_comp_apply]
  exact congrArg (cohomologyMap · (n + 1) _) (kernelComparison_naturality w a)

end

/-! ### Exactness -/

/-- For a commutative square `e ≫ f = q ≫ i`, pullback along `q` is compatible, through the edge
maps of `i` and `e`, with pullback along `f` followed by the adjoint of `resSquare`. -/
theorem cohomologyMap_squareIso_cohomologyEdge (w : e ≫ f = q ≫ i) (P : Y.Modules) (n : ℕ)
    (x : Cohomology ((pushforward i).obj ((pullback i).obj P)) n) :
    cohomologyMap (squareIso w P).hom n (q.cohomologyPullback _ n (i.cohomologyEdge _ n x)) =
      e.cohomologyEdge _ n (cohomologyMap
        (((pullbackPushforwardAdjunction f).homEquiv _ _).symm (resSquare w P)) n
          (f.cohomologyPullback _ n x)) := by
  have hq : ((pullbackPushforwardAdjunction q).homEquiv _ _).symm
      (res q ((pullback i).obj P) ≫ (pushforward q).map (squareIso w P).hom) =
        (squareIso w P).hom :=
    (Equiv.symm_apply_eq _).2 (Adjunction.homEquiv_unit _ _ _ _).symm
  have h := pullbackPushforwardAdjunction_homEquiv_symm_homEquiv_symm_of_comm w
    (𝟙 ((pushforward i).obj ((pullback i).obj P)))
    (res q ((pullback i).obj P) ≫ (pushforward q).map (squareIso w P).hom)
  rw [Category.id_comp, ← resSquare_def, hq, Adjunction.homEquiv_symm_id] at h
  replace h : ((pullbackPushforwardAdjunction e).homEquiv _ _).symm
      (((pullbackPushforwardAdjunction f).homEquiv _ _).symm (resSquare w P)) =
      (squareIso w _).inv ≫ (pullback q).map ((pullbackPushforwardAdjunction i).counit.app _) ≫
        (squareIso w P).hom :=
    h.trans (by simp only [Iso.app_inv, pullbackCompIsoOfCommSq_inv_app, Category.assoc])
  rw [Scheme.Hom.cohomologyEdge_cohomologyMap, h,
    ← CommSq.cohomologyMap_pullbackCompIsoOfCommSq_cohomologyPullback ⟨w.symm⟩,
    ← cohomologyMap_comp_apply, ← Iso.app_hom, Iso.hom_inv_id_assoc, cohomologyMap_comp_apply,
    Scheme.Hom.cohomologyEdge_apply, q.cohomologyPullback_cohomologyMap]
  -- The two sides agree up to writing `i^* i_* i^* P` as a value of the functor `i_* ⋙ i^*`.
  rfl

/-- For a commutative square `e ≫ f = q ≫ i`, the connecting maps of the restriction of `P` to `Z`
and of the restriction of `f^* P` to `E` are compatible with pullback. -/
theorem cohomologyMap_kernelComparison_restrictionδ [IsClosedImmersion e] [IsClosedImmersion i]
    (w : e ≫ f = q ≫ i) (P : Y.Modules) (n : ℕ)
    (x : Cohomology ((pullback i).obj P) n) :
    cohomologyMap (kernelComparison w P) (n + 1)
        (f.cohomologyPullback _ (n + 1) (i.restrictionδ P n x)) =
      e.restrictionδ ((pullback f).obj P) n
        (cohomologyMap (squareIso w P).hom n (q.cohomologyPullback _ n x)) := by
  obtain ⟨x, rfl⟩ := (i.cohomologyEdge_bijective_of_isClosedImmersion _ n).2 x
  have h : (pullback f).map (res i P) ≫
      ((pullbackPushforwardAdjunction f).homEquiv _ _).symm (resSquare w P) =
        res e ((pullback f).obj P) := by
    rw [← Adjunction.homEquiv_naturality_left_symm, Equiv.symm_apply_eq, Adjunction.homEquiv_unit]
    exact (res_comp_map_res w P).symm
  rw [cohomologyMap_squareIso_cohomologyEdge, Scheme.Hom.restrictionδ_cohomologyEdge,
    Scheme.Hom.restrictionδ_cohomologyEdge]
  exact f.cohomologyMap_cohomologyPullback_cohomologyδ
    (TauCeti.kernelSequence_shortExact (res i P))
    (TauCeti.kernelSequence_shortExact (res e ((pullback f).obj P)))
    { τ₁ := kernelComparison w P
      τ₂ := 𝟙 _
      τ₃ := ((pullbackPushforwardAdjunction f).homEquiv _ _).symm (resSquare w P)
      comm₁₂ := (kernelComparison_ι w P).trans (Category.comp_id _).symm
      comm₂₃ := (Category.id_comp _).trans h.symm } rfl x

/-- The inclusions of the kernels are compatible with pullback along `f`. -/
private lemma cohomologyPullback_cohomologyMap_ι (w : e ≫ f = q ≫ i) (P : Y.Modules) (n : ℕ)
    (x : Cohomology (kernel (res i P)) n) :
    f.cohomologyPullback P n (cohomologyMap (kernel.ι (res i P)) n x) =
      cohomologyMap (kernel.ι (res e ((pullback f).obj P))) n
        (cohomologyMap (kernelComparison w P) n (f.cohomologyPullback _ n x)) := by
  rw [f.cohomologyPullback_cohomologyMap, ← cohomologyMap_comp_apply, kernelComparison_ι]

namespace IsExcisive

variable {w : e ≫ f = q ≫ i} {P : Y.Modules} (h : IsExcisive w P)

include h

/-- **The long exact sequence of an excisive square** starts with an injection
`H⁰(Y, P) ⟶ H⁰(X, f^* P) × H⁰(Z, i^* P)`. -/
theorem cohomologyRes_zero_injective : Function.Injective (cohomologyRes f i P 0) := by
  intro x y hxy
  obtain ⟨hf, hi⟩ := Prod.mk.inj hxy
  -- Read the global sections `x` and `y` of `P` as morphisms `𝒪_Y ⟶ P`.
  let φ (z : Cohomology P 0) := P.unitHomEquivTop.symm (cohomologyZeroEquiv P z)
  have hφ {T : Scheme.{u}} (g : T ⟶ Y)
      (hg : g.cohomologyPullback P 0 x = g.cohomologyPullback P 0 y) :
      φ x ≫ res g P = φ y ≫ res g P := by
    refine (unitHomEquivTop _).injective ?_
    rw [unitHomEquivTop_comp, unitHomEquivTop_comp, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply, res_app_apply, res_app_apply,
      ← Scheme.Hom.cohomologyZeroEquiv_cohomologyPullback, hg,
      Scheme.Hom.cohomologyZeroEquiv_cohomologyPullback]
  exact (cohomologyZeroEquiv P).injective
    (P.unitHomEquivTop.symm.injective (h.isPullback.hom_ext (hφ f hf) (hφ i hi)))

variable [IsClosedImmersion e] [IsClosedImmersion i]

/-- **The long exact sequence of an excisive square** is exact at
`Hⁿ(X, f^* P) × Hⁿ(Z, i^* P)`. -/
theorem exact_cohomologyRes_cohomologyDiff (n : ℕ) :
    Function.Exact (cohomologyRes f i P n) (cohomologyDiff w P n) :=
  Function.Exact.prod_coprod_neg_of_ladder
    (i.exact_cohomologyMap_ι_cohomologyPullback P n).apply_apply_eq_zero
    (i.exact_cohomologyPullback_restrictionδ P n)
    (e.exact_cohomologyMap_ι_cohomologyPullback ((pullback f).obj P) n)
    (e.exact_cohomologyPullback_restrictionδ ((pullback f).obj P) n).apply_apply_eq_zero
    (kernelComparison_bijective h n).2 (kernelComparison_bijective h (n + 1)).1
    (cohomologyPullback_cohomologyMap_ι w P n)
    (CommSq.cohomologyMap_pullbackCompIsoOfCommSq_cohomologyPullback ⟨w.symm⟩ P n)
    (cohomologyMap_kernelComparison_restrictionδ w P n)

/-- **The long exact sequence of an excisive square** is exact at `Hⁿ(E, e^* f^* P)`. -/
theorem exact_cohomologyDiff_excisionδ (n : ℕ) :
    Function.Exact (cohomologyDiff w P n) (excisionδ h n) :=
  Function.Exact.coprod_neg_comp_symm_of_ladder (i.exact_restrictionδ_cohomologyMap_ι P n)
    (e.exact_cohomologyPullback_restrictionδ ((pullback f).obj P) n)
    (cohomologyMap_kernelComparison_restrictionδ w P n)

/-- **The long exact sequence of an excisive square** is exact at `Hⁿ⁺¹(Y, P)`. -/
theorem exact_excisionδ_cohomologyRes (n : ℕ) :
    Function.Exact (excisionδ h n) (cohomologyRes f i P (n + 1)) :=
  Function.Exact.comp_symm_prod_of_ladder
    (i.exact_cohomologyMap_ι_cohomologyPullback P (n + 1))
    (e.exact_restrictionδ_cohomologyMap_ι ((pullback f).obj P) n)
    (cohomologyPullback_cohomologyMap_ι w P (n + 1))

end IsExcisive

end AlgebraicGeometry.Scheme.Modules
