/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Ample
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.TensorProduct
public import TauCeti.AlgebraicGeometry.IdealSheaf.TensorSequence
import Mathlib.Algebra.Category.Grp.Zero
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Free.Tensor
import TauCeti.AlgebraicGeometry.Modules.FiniteType

/-!
# Uniform Serre vanishing for an ample effective Cartier ideal sheaf

Let `X` be proper over a Noetherian ring and `J` an effective Cartier ideal sheaf on `X` whose
class is ample, with `D = V(J)` the divisor it cuts out. The ample object is the ideal sheaf
`J = 𝒪(-D)` itself, not `𝒪(D)`: with `𝒪(D)` ample the vanishing below fails, already for a point
on the projective line. Serre vanishing gives, for each vector bundle `G`, a bound `n₀(G)` with
`H^q(X, G ⊗ Jⁿ) = 0` for `q > 0` and `n ≥ n₀(G)`. This file shows that one bound serves all
vector bundles whose restriction to `D` is free
(`AlgebraicGeometry.Scheme.IdealSheafData.exists_forall_subsingleton_cohomology_tensor_pow`).

The bound is the one of Serre vanishing for the single sheaf `𝒪_D`. For a vector bundle `G` with
`G|_D ≅ 𝒪_D^I`, tensoring the ideal sequence of `D` with `G ⊗ Jⁿ` gives the short exact sequence

`0 → G ⊗ Jⁿ⁺¹ → G ⊗ Jⁿ → (𝒪_D ⊗ Jⁿ)^I → 0`,

so that `H^q(X, G ⊗ Jⁿ⁺¹) = 0` implies `H^q(X, G ⊗ Jⁿ) = 0` as soon as `n` is past the bound for
`𝒪_D`. Serre vanishing for `G` starts a descending induction.

## Main declarations

* `AlgebraicGeometry.Scheme.Modules.subsingleton_cohomology_biproduct` and
  `AlgebraicGeometry.Scheme.Modules.subsingleton_cohomology_tensor_free`: vanishing of cohomology
  passes to finite direct sums and to tensor products with finite free sheaves;
* `AlgebraicGeometry.Scheme.IdealSheafData.tensorPushforwardSubschemeIsoTensorFree`: a vector
  bundle whose restriction to a closed subscheme `Z` is free satisfies `G ⊗ 𝒪_Z ≅ 𝒪_Z ⊗ 𝒪_X^I`;
* `AlgebraicGeometry.Scheme.IdealSheafData.subsingleton_cohomology_tensor_pow_of_succ`: the
  descending step;
* `AlgebraicGeometry.Scheme.IdealSheafData.exists_forall_subsingleton_cohomology_tensor_pow`:
  uniform Serre vanishing in all positive degrees, and
  `AlgebraicGeometry.Scheme.IdealSheafData.exists_forall_subsingleton_cohomology_one_tensor_pow`,
  its case of first cohomology.
-/

public section

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

/-- A finite direct sum of sheaves of modules with no cohomology in degree `q` has no cohomology
in degree `q`. -/
theorem subsingleton_cohomology_biproduct {ι : Type*} [Finite ι] (F : ι → X.Modules)
    [HasBiproduct F] (q : ℕ) (h : ∀ j, Subsingleton (Cohomology (F j) q)) :
    Subsingleton (Cohomology (⨁ F) q) := by
  have := Fintype.ofFinite ι
  refine AddCommGrpCat.isZero_iff_subsingleton.mp
    ((IsZero.iff_id_eq_zero ((cohomologyFunctor X q).obj (⨁ F))).mpr ?_)
  rw [← (cohomologyFunctor X q).map_id, ← biproduct.total, Functor.map_sum]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [Functor.map_comp, (AddCommGrpCat.isZero_iff_subsingleton.mpr (h j)).eq_of_tgt
    ((cohomologyFunctor X q).map (biproduct.π F j)) 0, zero_comp]

/-- If `M` has no cohomology in degree `q`, neither does its tensor product `M ⊗ 𝒪_X^I` with a
finite free sheaf. -/
theorem subsingleton_cohomology_tensor_free (M : X.Modules) (I : Type u) [Finite I] (q : ℕ)
    (h : Subsingleton (Cohomology M q)) :
    Subsingleton (Cohomology (M ⊗ (FiniteLocallyFreeSheaf.free X I).obj) q) := by
  have : HasBiproduct (C := X.Modules) fun _ : I ↦ M := HasBiproduct.of_hasCoproduct _
  exact (subsingleton_cohomology_congr (M.biproductConstIsoTensorFree (R := X.sheaf) I) q).mp
    (subsingleton_cohomology_biproduct (fun _ : I ↦ M) q fun _ ↦ h)

end AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X : Scheme.{u}} (J : X.IdealSheafData)

/-- The direct image `ι_* 𝒪_{V(J)}` of the structure sheaf of a closed subscheme is of finite
type, being a quotient of `𝒪_X`. -/
instance isFiniteType_pushforwardSubscheme : J.pushforwardSubscheme.IsFiniteType :=
  have : (Scheme.Modules.unit X).IsFiniteType := inferInstanceAs (𝟙_ X.Modules).IsFiniteType
  Scheme.Modules.isFiniteType_of_epi J.toPushforwardSubscheme

/-- The direct image `ι_* 𝒪_{V(J)}` of the structure sheaf of a closed subscheme is
quasi-coherent, as `ι` is affine. -/
instance isQuasicoherent_pushforwardSubscheme : J.pushforwardSubscheme.IsQuasicoherent :=
  Scheme.Modules.isQuasicoherent_pushforward _ J.subschemeι

variable (G : FiniteLocallyFreeSheaf X) (I : Type u) [Finite I]
  (e : (FiniteLocallyFreeSheaf.pullback J.subschemeι).obj G ≅
    FiniteLocallyFreeSheaf.free J.subscheme I)

/-- A vector bundle `G` whose restriction to the closed subscheme `Z = V(J)` is free on `I`
satisfies `G ⊗ ι_* 𝒪_Z ≅ ι_* 𝒪_Z ⊗ 𝒪_X^I`: by the projection formula both sides are the direct
image of `𝒪_Z^I`. -/
def tensorPushforwardSubschemeIsoTensorFree :
    G.obj ⊗ J.pushforwardSubscheme ≅
      J.pushforwardSubscheme ⊗ (FiniteLocallyFreeSheaf.free X I).obj :=
  J.tensorPushforwardSubschemeIso G ≪≫
    (pushforward J.subschemeι).mapIso ((ObjectProperty.ι _).mapIso
      (e ≪≫ (FiniteLocallyFreeSheaf.pullbackFreeIso J.subschemeι I).symm)) ≪≫
    (J.tensorPushforwardSubschemeIso (FiniteLocallyFreeSheaf.free X I)).symm ≪≫ β_ _ _

include e in
/-- Let `G` be a vector bundle whose restriction to the closed subscheme `Z = V(J)` is free. If
`ι_* 𝒪_Z ⊗ P` has no cohomology in degree `q`, neither does `(G ⊗ P) ⊗ ι_* 𝒪_Z`, which is a
finite direct sum of copies of it. -/
theorem subsingleton_cohomology_tensor_tensor_pushforwardSubscheme (P : X.Modules) (q : ℕ)
    (h : Subsingleton (Cohomology (J.pushforwardSubscheme ⊗ P) q)) :
    Subsingleton (Cohomology ((G.obj ⊗ P) ⊗ J.pushforwardSubscheme) q) := by
  let Q := J.pushforwardSubscheme
  let F := (FiniteLocallyFreeSheaf.free X I).obj
  let φ : (G.obj ⊗ P) ⊗ Q ≅ (Q ⊗ P) ⊗ F :=
    α_ G.obj P Q ≪≫ whiskerLeftIso G.obj (β_ P Q) ≪≫ (α_ G.obj Q P).symm ≪≫
      whiskerRightIso (J.tensorPushforwardSubschemeIsoTensorFree G I e) P ≪≫
      α_ Q F P ≪≫ whiskerLeftIso Q (β_ F P) ≪≫ (α_ Q P F).symm
  exact (subsingleton_cohomology_congr φ q).mpr (subsingleton_cohomology_tensor_free _ I q h)

variable {J}

include e in
/-- **The descending step of uniform Serre vanishing.** Let `J` be the ideal sheaf of an effective
Cartier divisor `D` and `G` a vector bundle whose restriction to `D` is free. If `𝒪_D ⊗ Jⁿ` has
no cohomology in degree `q`, then `H^q(X, G ⊗ Jⁿ⁺¹) = 0` implies `H^q(X, G ⊗ Jⁿ) = 0`. -/
theorem subsingleton_cohomology_tensor_pow_of_succ (hJ : J.IsEffectiveCartier) (n q : ℕ)
    (hD : Subsingleton (Cohomology (J.pushforwardSubscheme ⊗ (J ^ n).sheaf) q))
    (h : Subsingleton (Cohomology (G.obj ⊗ (J ^ (n + 1)).sheaf) q)) :
    Subsingleton (Cohomology (G.obj ⊗ (J ^ n).sheaf) q) := by
  -- `G ⊗ Jⁿ` is a vector bundle.
  let E : X.Modules := G.obj ⊗ (J ^ n).sheaf
  have hE : Scheme.Modules.isFiniteLocallyFree X E :=
    ObjectProperty.prop_tensor G.property
      ((InvertibleSheaf.toFiniteLocallyFree X).obj
        ⟨(J ^ n).sheaf, (isEffectiveCartier_pow hJ n).isInvertible_sheaf⟩).property
  have : E.IsLocallyFree := hE.1
  have : E.IsFiniteType :=
    ((Scheme.Modules.isFiniteLocallyFree_iff_isLocallyFree_and_isFiniteType E).mp hE).2
  -- Tensor the ideal sequence of `D` with `G ⊗ Jⁿ`; its outer terms are `G ⊗ Jⁿ⁺¹` and a finite
  -- direct sum of copies of `𝒪_D ⊗ Jⁿ`.
  have : IsIso (sheafMul (J ^ n) J) := isIso_sheafMul (J ^ n) hJ
  have h₁ : Subsingleton (Cohomology (E ⊗ J.sheaf) q) :=
    (subsingleton_cohomology_congr (α_ G.obj (J ^ n).sheaf J.sheaf ≪≫ whiskerLeftIso G.obj
      (asIso (sheafMul (J ^ n) J) ≪≫ eqToIso (congrArg sheaf (pow_succ J n).symm))) q).mpr h
  have h₃ : Subsingleton (Cohomology (E ⊗ J.pushforwardSubscheme) q) :=
    J.subsingleton_cohomology_tensor_tensor_pushforwardSubscheme G I e (J ^ n).sheaf q hD
  exact (subsingleton_cohomology_congr (ρ_ E) q).mp
    (subsingleton_cohomology_X₂ (J.shortExact_tensor_toPushforwardSubscheme E) q h₁ h₃)

/-- The `n`-th power of the ideal sheaf of an effective Cartier divisor is the `n`-th tensor
power of that ideal sheaf. -/
theorem nonempty_sheaf_pow_iso_tensorPow (hJ : J.IsEffectiveCartier) (n : ℕ) :
    Nonempty ((J ^ n).sheaf ≅ tensorPow J.sheaf n) :=
  (LineBundleClass.mk_eq_mk_iff.mp ((LineBundleClass.mk_toInvertibleSheaf_pow hJ n).trans
    (LineBundleClass.mk_objTensorPow hJ.toInvertibleSheaf n).symm)).map fun e ↦
      eqToIso (isEffectiveCartier_pow hJ n).toInvertibleSheaf_obj.symm ≪≫ e ≪≫
        eqToIso ((InvertibleSheaf.objTensorPow_obj hJ.toInvertibleSheaf n).trans
          (congrArg (tensorPow · n) hJ.toInvertibleSheaf_obj))

variable {R : Type u} [CommRing R] [IsNoetherianRing R] (f : X ⟶ Spec (.of R)) [IsProper f]

include f in
/-- **Uniform Serre vanishing.** Let `X` be proper over a Noetherian ring and `J` an effective
Cartier ideal sheaf on `X` whose class is ample (the ideal sheaf `J = 𝒪(-D)` itself, not `𝒪(D)`),
with `D = V(J)`. There is `n₀` such that `H^q(X, G ⊗ Jⁿ) = 0` for all `q > 0`, all `n ≥ n₀` and
all vector bundles `G` on `X` whose restriction to `D` is free: the bound does not depend on
`G`. -/
theorem exists_forall_subsingleton_cohomology_tensor_pow (hJ : J.IsEffectiveCartier)
    (hA : (LineBundleClass.mk hJ.toInvertibleSheaf).IsAmple) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (G : FiniteLocallyFreeSheaf X) (I : Type u) [Finite I],
      Nonempty ((FiniteLocallyFreeSheaf.pullback J.subschemeι).obj G ≅
        FiniteLocallyFreeSheaf.free J.subscheme I) →
      ∀ q > 0, Subsingleton (Cohomology (G.obj ⊗ (J ^ n).sheaf) q) := by
  -- Serre vanishing for `F`, with the tensor powers of `J` replaced by its powers.
  have hserre (F : X.Modules) [F.IsQuasicoherent] [F.IsFiniteType] :
      ∃ N : ℕ, ∀ n ≥ N, ∀ q > 0, Subsingleton (Cohomology (F ⊗ (J ^ n).sheaf) q) := by
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      (hJ.toInvertibleSheaf.eventually_subsingleton_cohomology_tensor_tensorPow_of_isAmple
        hA f F)
    rw [hJ.toInvertibleSheaf_obj] at hN
    refine ⟨N, fun n hn q hq ↦ ?_⟩
    obtain ⟨e⟩ := nonempty_sheaf_pow_iso_tensorPow hJ n
    exact (subsingleton_cohomology_congr (whiskerLeftIso F e) q).mpr (hN n hn q hq)
  obtain ⟨n₀, hn₀⟩ := hserre J.pushforwardSubscheme
  refine ⟨n₀, fun n hn G I _ ⟨e⟩ q hq ↦ ?_⟩
  obtain ⟨N, hN⟩ := hserre G.obj
  exact Nat.decreasingInduction'
    (motive := fun m ↦ Subsingleton (Cohomology (G.obj ⊗ (J ^ m).sheaf) q))
    (fun m _ hm ↦ subsingleton_cohomology_tensor_pow_of_succ G I e hJ m q
      (hn₀ m (hn.trans hm) q hq))
    (le_max_left n N) (hN (max n N) (le_max_right n N) q hq)

include f in
/-- **Uniform Serre vanishing for first cohomology.** Let `X` be proper over a Noetherian ring and
`J` an effective Cartier ideal sheaf on `X` whose class is ample (the ideal sheaf `J = 𝒪(-D)`
itself, not `𝒪(D)`), with `D = V(J)`. There is `n₀` such that `H¹(X, G ⊗ Jⁿ) = 0` for all
`n ≥ n₀` and all vector bundles `G` on `X` whose restriction to `D` is free. -/
theorem exists_forall_subsingleton_cohomology_one_tensor_pow (hJ : J.IsEffectiveCartier)
    (hA : (LineBundleClass.mk hJ.toInvertibleSheaf).IsAmple) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (G : FiniteLocallyFreeSheaf X) (I : Type u) [Finite I],
      Nonempty ((FiniteLocallyFreeSheaf.pullback J.subschemeι).obj G ≅
        FiniteLocallyFreeSheaf.free J.subscheme I) →
      Subsingleton (Cohomology (G.obj ⊗ (J ^ n).sheaf) 1) := by
  obtain ⟨n₀, hn₀⟩ := exists_forall_subsingleton_cohomology_tensor_pow f hJ hA
  exact ⟨n₀, fun n hn G I _ hG ↦ hn₀ n hn G I hG 1 Nat.one_pos⟩

end AlgebraicGeometry.Scheme.IdealSheafData
