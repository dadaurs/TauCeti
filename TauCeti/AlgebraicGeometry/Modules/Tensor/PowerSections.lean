/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Basic
public import TauCeti.AlgebraicGeometry.Modules.Pullback.TensorSections
public import TauCeti.CategoryTheory.Monoidal.TensorPow.MonoidalFunctor

/-!
# Functoriality of tensor powers of sections

A section `e` of a sheaf of modules `L` on a scheme has tensor powers `eⁿ`, which are sections of
`L^{⊗n}` (`AlgebraicGeometry.Scheme.Modules.tensorPowSection`). This file shows that they are
functorial: a morphism `φ : L ⟶ M` sends `eⁿ` to `(φ e)ⁿ` under `φ^{⊗n}`, and pull-back along a
morphism of schemes `g` sends `eⁿ` to `(g^* e)ⁿ` under the canonical comparison
`g^* (L^{⊗n}) ≅ (g^* L)^{⊗n}`.

For a line bundle `L` the powers `eⁿ` of local sections generate `L^{⊗n}`. So these formulas let one
compute with morphisms between tensor powers of line bundles, and between their pull-backs, through
their values on powers of sections.

## Main results

* `AlgebraicGeometry.Scheme.Modules.tensorPowMap_app_tensorPowSection`: `φ^{⊗n} (eⁿ) = (φ e)ⁿ`.
* `AlgebraicGeometry.Scheme.Hom.mapTensorPowIso_hom_app_pullbackSectionsLE`: the comparison
  `g^* (L^{⊗n}) ≅ (g^* L)^{⊗n}` sends the pull-back of `eⁿ` to `(g^* e)ⁿ`.
* `AlgebraicGeometry.Scheme.Modules.tensorPowSection_eq_of_dvd`: if `sᵃ = tᵃ` and `a ∣ b`, then
  `sᵇ = tᵇ`.
* `AlgebraicGeometry.Scheme.Modules.bijective_smul_map_tensorPowSection_trivializationGenerator`: if
  `e` is a basis section of a line bundle `L`, then `eⁿ` is a basis section of `L^{⊗n}`.
* `AlgebraicGeometry.Scheme.Modules.pullback_tensorPow_hom_ext`: for a line bundle `L`, a morphism
  out of `g^* (L^{⊗n})` is determined by its values on the pull-backs of the powers `eⁿ`.

## References

* R. Hartshorne, *Algebraic Geometry*, II.5, for inverse images and tensor products of sheaves of
  modules.
-/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} {L M : X.Modules} {U : X.Opens}

/-- Restricting a section over `U` along a morphism `U ⟶ U` does not change it. -/
lemma presheaf_map_self (i : U ⟶ U) (s : Γ(L, U)) : L.presheaf.map i.op s = s := by
  -- Between two opens there is at most one morphism, so `i` is the identity.
  rw [Subsingleton.elim i (𝟙 U), op_id, L.presheaf.map_id, ConcreteCategory.id_apply]

/-- If the `a`-th tensor powers of two sections of a sheaf of modules agree, then so do their `b`-th
tensor powers for every multiple `b` of `a`. -/
theorem tensorPowSection_eq_of_dvd {a b : ℕ} (hab : a ∣ b) {s t : Γ(L, U)}
    (h : tensorPowSection s a = tensorPowSection t a) :
    tensorPowSection s b = tensorPowSection t b := by
  obtain ⟨k, rfl⟩ := hab
  induction k with
  | zero => rw [Nat.mul_zero, tensorPowSection_zero, tensorPowSection_zero]
  | succ k ih =>
    rw [Nat.mul_succ, ← tensorPowAddIso_hom_app_tmulRight_tensorPowSection,
      ← tensorPowAddIso_hom_app_tmulRight_tensorPowSection, ih, h]

/-- **Tensor powers of sections are functorial.** The `n`-th tensor power of a morphism `φ : L ⟶ M`
of modules sends the `n`-th tensor power of a section `e` to the `n`-th tensor power of `φ e`. -/
@[simp]
theorem tensorPowMap_app_tensorPowSection (φ : L ⟶ M) (e : Γ(L, U)) (n : ℕ) :
    Hom.app (TauCeti.tensorPowMap φ n) U (tensorPowSection e n) =
      tensorPowSection (φ.app U e) n := by
  induction n with
  | zero =>
    rw [TauCeti.tensorPowMap_zero, tensorPowSection_zero, tensorPowSection_zero, Hom.id_app]
    -- The identity of the group of sections acts as the identity function.
    rfl
  | succ n ih =>
    rw [TauCeti.tensorPowMap_succ, tensorHom_def, tensorPowSection_succ, tensorPowSection_succ,
      ← ih, ← whiskerLeft_app_tmulRight, ← whiskerRight_app_tmulRight]
    -- `tensorPow L (n + 1)` is `L ⊗ tensorPow L n` by definition, and the value of a composite of
    -- morphisms of modules on a section is the iterated value.
    rfl

end AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.Scheme.Hom

open Scheme.Modules

variable {X Y : Scheme.{u}} (g : Y ⟶ X) (L : X.Modules) {U : X.Opens}

/-- **Pull-back of sections commutes with tensor powers.** The comparison
`g^* (L^{⊗n}) ≅ (g^* L)^{⊗n}` sends the pull-back of the `n`-th tensor power of a section `e` of `L`
over `U`, restricted to an open `V ≤ g ⁻¹ᵁ U`, to the `n`-th tensor power of the pull-back of `e`
restricted to `V`. -/
theorem mapTensorPowIso_hom_app_pullbackSectionsLE (V : Y.Opens) (hV : V ≤ g ⁻¹ᵁ U)
    (e : Γ(L, U)) (n : ℕ) :
    ((pullback g).mapTensorPowIso L n).hom.app V
        (g.pullbackSectionsLE (TauCeti.tensorPow L n) U V hV (tensorPowSection e n)) =
      tensorPowSection (g.pullbackSectionsLE L U V hV e) n := by
  induction n with
  | zero =>
    -- The zeroth power is the section `1` of the structure sheaf, whose pull-back is `1`.
    have h := g.pullbackObjUnitIso_hom_app_pullbackSections U (1 : Γ(X, U))
    rw [map_one] at h
    have hn := (pullbackObjUnitIso g).hom.naturality_apply (homOfLE hV)
      (g.pullbackSections (𝟙_ X.Modules) U (1 : Γ(X, U)))
    rw [Functor.mapTensorPowIso_zero, Iso.symm_hom, Functor.Monoidal.εIso_inv, pullback_η,
      tensorPowSection_zero, tensorPowSection_zero]
    refine (congrArg _ (g.pullbackSectionsLE_apply _ _ _ _ _)).trans (hn.trans ?_)
    rw [h]
    exact map_one (Y.presheaf.map (homOfLE hV).op).hom
  | succ n ih =>
    rw [Functor.mapTensorPowIso_succ_hom, tensorPowSection_succ, tensorPowSection_succ, ← ih,
      ← whiskerLeft_app_tmulRight, ← δ_app_pullbackSectionsLE_tmulRight]
    -- `tensorPow L (n + 1)` is `L ⊗ tensorPow L n` by definition, and the value of a composite of
    -- morphisms of modules on a section is the iterated value.
    rfl

end AlgebraicGeometry.Scheme.Hom

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{u}}

/-- **Powers of a basis section are basis sections.** Let `e` be the basis section over `V` given by
a trivialization of `L` over `V`. On every open `W ≤ V`, each section of `L^{⊗n}` is a unique
multiple of the restriction of `eⁿ`. -/
theorem bijective_smul_map_tensorPowSection_trivializationGenerator (L : X.Modules)
    {V W : X.Opens} (t : SheafOfModules.free (R := X.ringCatSheaf.over V) PUnit ≅ L.over V)
    (n : ℕ) (i : W ⟶ V) :
    Function.Bijective fun r : Γ(X, W) ↦
      r • (TauCeti.tensorPow L n).presheaf.map i.op
        (tensorPowSection (trivializationGenerator L t) n) :=
  bijective_smul_tensorPowSection _ (fun W j ↦ (Function.bijective_iff_existsUnique _).mpr
    fun s ↦ by simpa only [eq_comm] using
      existsUnique_eq_smul_map_trivializationGenerator L t j s) n W i

/-- **Powers of sections detect morphisms out of a power of a line bundle.** For a morphism of
schemes `g` and a line bundle `L`, a morphism out of the pull-back `g^* (L^{⊗n})` is determined by
its values on the pull-backs of the powers `sⁿ` of sections `s` of `L`. -/
theorem pullback_tensorPow_hom_ext {g : Y ⟶ X} {L : X.Modules}
    [SheafOfModules.isInvertible X L] {n : ℕ} {N : Y.Modules}
    {φ ψ : (pullback g).obj (TauCeti.tensorPow L n) ⟶ N}
    (H : ∀ (U : X.Opens) (s : Γ(L, U)),
      φ.app (g ⁻¹ᵁ U) (g.pullbackSections _ U (tensorPowSection s n)) =
        ψ.app (g ⁻¹ᵁ U) (g.pullbackSections _ U (tensorPowSection s n))) : φ = ψ := by
  -- Compare the adjoint morphisms `L^{⊗n} ⟶ g_* N` locally, where `L` has a basis section.
  refine ((pullbackPushforwardAdjunction g).homEquiv _ _).injective ?_
  choose V e hxV using exists_mem_trivialization L
  have hV : ⨆ x, V x = ⊤ :=
    top_unique fun x _ ↦ TopologicalSpace.Opens.mem_iSup.mpr ⟨x, hxV x⟩
  refine hom_ext _ _ fun U ↦ ?_
  ext s
  refine sections_ext_of_iSup_eq_top hV fun W _ x hWx hWU ↦ ?_
  rw [← Hom.naturality_apply, ← Hom.naturality_apply]
  obtain ⟨r, hr⟩ := (bijective_smul_map_tensorPowSection_trivializationGenerator L (e x) n
    (homOfLE hWx)).surjective ((TauCeti.tensorPow L n).presheaf.map (homOfLE hWU).op s)
  dsimp only at hr
  rw [← hr, map_tensorPowSection, Hom.app_smul, Hom.app_smul,
    pullbackPushforwardAdjunction_homEquiv_app_apply,
    pullbackPushforwardAdjunction_homEquiv_app_apply, H]

end AlgebraicGeometry.Scheme.Modules
