/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Frobenius.IdealPower
public import TauCeti.AlgebraicGeometry.LineBundle.Power
public import TauCeti.AlgebraicGeometry.Modules.Tensor.PowerSections
import TauCeti.AlgebraicGeometry.LineBundle.LocalBasis

/-!
# Frobenius pullback of line bundles

Let `X` be a scheme over `𝔽_p`, with absolute Frobenius `F`, and `L` a line bundle on `X`. This file
constructs the canonical isomorphism `(F^n)^* L ≅ L^{⊗ p ^ n}`. It sends the pullback of a section
`s` of `L` to its tensor power `s ^ (p ^ n)` and is natural in `L`. In particular the absolute
Frobenius acts on the Picard group by `a ↦ a ^ p`.

The isomorphism comes by adjunction from the morphism `L ⟶ F^n_* (L^{⊗ p ^ n})`, `s ↦ s ^ (p ^ n)`,
which is linear because `L` has rank one and `p` is zero on `X`: locally `s = a • e` for a basis
section `e`, and `s ^ (p ^ n) = a ^ (p ^ n) • e ^ (p ^ n)`.

This is the geometric form of `CommRing.Pic.mapRingHom_frobenius`, on the level of line bundles and
their sections.

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.pullbackIterateFrobeniusIso`: the isomorphism
  `(F^n)^* L ≅ L^{⊗ p ^ n}` for a line bundle `L`.

## Main results

* `AlgebraicGeometry.Scheme.Modules.tensorPowSection_add_char_pow`: the map `s ↦ s ^ (p ^ n)` on
  sections of a line bundle is additive.
* `AlgebraicGeometry.Scheme.Modules.pullbackIterateFrobeniusIso_hom_app_pullbackSectionsLE`: the
  isomorphism `(F^n)^* L ≅ L^{⊗ p ^ n}` sends the pullback of `s` to `s ^ (p ^ n)`.
* `AlgebraicGeometry.Scheme.Modules.pullbackIterateFrobeniusIso_hom_naturality`: it is natural in
  `L`.
* `AlgebraicGeometry.Scheme.Modules.tensorPowMap_eq_tensorPowMap_iff`: two morphisms of line bundles
  have equal `p ^ n`-th tensor powers exactly when their pullbacks along `F^n` agree.
* `TauCeti.AlgebraicGeometry.LineBundleClass.pullback_iterateFrobenius`: pullback along `F^n` is
  `a ↦ a ^ (p ^ n)` on the Picard group.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), proof of Lemma 3.5.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules

noncomputable section

variable {X : Scheme.{u}} {p : ℕ} [Fact p.Prime] (hX : (p : Γ(X, ⊤)) = 0) (L : X.Modules)
  [SheafOfModules.isInvertible X L]

include hX in
variable {L} in
/-- **The `p ^ n`-th tensor power of sections of a line bundle is additive in characteristic `p`.**
Locally the two sections are multiples `a • e` and `b • e` of a basis section `e`, and
`(a + b) ^ p ^ n = a ^ p ^ n + b ^ p ^ n`. -/
theorem tensorPowSection_add_char_pow (n : ℕ) {U : X.Opens} (s t : Γ(L, U)) :
    tensorPowSection (s + t) (p ^ n) = tensorPowSection s (p ^ n) + tensorPowSection t (p ^ n) := by
  choose V e hxV using exists_mem_trivialization L
  have hV : ⨆ x, V x = ⊤ :=
    top_unique fun x _ ↦ TopologicalSpace.Opens.mem_iSup.mpr ⟨x, hxV x⟩
  refine sections_ext_of_iSup_eq_top hV fun W _ x hWx hWU ↦ ?_
  obtain ⟨a, ha, -⟩ := existsUnique_eq_smul_map_trivializationGenerator L (e x) (homOfLE hWx)
    (L.presheaf.map (homOfLE hWU).op s)
  obtain ⟨b, hb, -⟩ := existsUnique_eq_smul_map_trivializationGenerator L (e x) (homOfLE hWx)
    (L.presheaf.map (homOfLE hWU).op t)
  have h : (a + b) ^ p ^ n = a ^ p ^ n + b ^ p ^ n := by
    simpa only [TauCeti.iterate_powRingHom] using
      iterate_map_add (TauCeti.powRingHom Γ(X, W) p (natCast_app_eq_zero hX W)) n a b
  simp only [map_add, map_tensorPowSection]
  rw [ha, hb, ← add_smul, tensorPowSection_smul, tensorPowSection_smul, tensorPowSection_smul, h,
    add_smul]

/-- The map `s ↦ s ^ (p ^ n)` from the sections of `L` over `U` to the sections of `L^{⊗ p ^ n}`
over the preimage of `U` under the `n`-fold Frobenius, which is `U` itself. -/
private def powApp (n : ℕ) (U : X.Opens) :
    Γ(L, U) →+ Γ(TauCeti.tensorPow L (p ^ n), X.iterateFrobenius p hX n ⁻¹ᵁ U) :=
  AddMonoidHom.mk' (fun s ↦ tensorPowSection
      (L.presheaf.map (homOfLE (iterateFrobenius_preimage hX n U).le).op s) (p ^ n))
    fun s t ↦ by rw [map_add, tensorPowSection_add_char_pow hX]

private lemma powApp_apply (n : ℕ) (U : X.Opens) (s : Γ(L, U)) :
    powApp hX L n U s = tensorPowSection
      (L.presheaf.map (homOfLE (iterateFrobenius_preimage hX n U).le).op s) (p ^ n) := rfl

private lemma powApp_smul (n : ℕ) (U : X.Opens) (r : Γ(X, U)) (s : Γ(L, U)) :
    powApp hX L n U (r • s) = (X.iterateFrobenius p hX n).app U r • powApp hX L n U s := by
  have h := iterateFrobenius_appLE_apply hX n U _ le_rfl r
  rw [Scheme.Hom.appLE_eq_app] at h
  rw [powApp_apply, powApp_apply, Modules.map_smul, tensorPowSection_smul, h]

private lemma powApp_map (n : ℕ) {U V : X.Opens} (i : V ⟶ U) (s : Γ(L, U)) :
    powApp hX L n V (L.presheaf.map i.op s) = (TauCeti.tensorPow L (p ^ n)).presheaf.map
      ((TopologicalSpace.Opens.map (X.iterateFrobenius p hX n).base).map i).op
        (powApp hX L n U s) := by
  rw [powApp_apply, powApp_apply, map_tensorPowSection, ← ConcreteCategory.comp_apply,
    ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← Functor.map_comp]
  -- Both sides restrict along a morphism of opens with the same source and target.
  congr 3

/-- The morphism `L ⟶ F^n_* (L^{⊗ p ^ n})`, `s ↦ s ^ (p ^ n)`. It is linear since the `n`-fold
Frobenius `F^n` is the `p ^ n`-th power map on functions. -/
private def powHom (n : ℕ) :
    L ⟶ (pushforward (X.iterateFrobenius p hX n)).obj (TauCeti.tensorPow L (p ^ n)) where
  val := PresheafOfModules.homMk
    { app U := AddCommGrpCat.ofHom (powApp hX L n U.unop)
      naturality U V i := by
        ext s
        exact powApp_map hX L n i.unop s }
    fun U r s ↦ powApp_smul hX L n U.unop r s

private lemma powHom_app (n : ℕ) (U : X.Opens) (s : Γ(L, U)) :
    (powHom hX L n).app U s = powApp hX L n U s := rfl

/-- The morphism `(F^n)^* L ⟶ L^{⊗ p ^ n}` that corresponds by adjunction to `powHom`. -/
private def pullbackIterateFrobeniusHom (n : ℕ) :
    (pullback (X.iterateFrobenius p hX n)).obj L ⟶ TauCeti.tensorPow L (p ^ n) :=
  ((pullbackPushforwardAdjunction _).homEquiv _ _).symm (powHom hX L n)

private lemma pullbackIterateFrobeniusHom_app (n : ℕ) (U V : X.Opens)
    (hV : V ≤ X.iterateFrobenius p hX n ⁻¹ᵁ U) (s : Γ(L, U)) :
    (pullbackIterateFrobeniusHom hX L n).app V
        ((X.iterateFrobenius p hX n).pullbackSectionsLE L U V hV s) =
      tensorPowSection (L.presheaf.map
        (homOfLE (hV.trans (iterateFrobenius_preimage hX n U).le)).op s) (p ^ n) := by
  have h := pullbackPushforwardAdjunction_homEquiv_app_apply (X.iterateFrobenius p hX n)
    (pullbackIterateFrobeniusHom hX L n) U s
  rw [pullbackIterateFrobeniusHom, Equiv.apply_symm_apply, powHom_app, powApp_apply] at h
  have hn := (pullbackIterateFrobeniusHom hX L n).naturality_apply (homOfLE hV)
    ((X.iterateFrobenius p hX n).pullbackSections L U s)
  rw [Scheme.Hom.pullbackSectionsLE_apply]
  refine hn.trans ?_
  rw [pullbackIterateFrobeniusHom, ← h, map_tensorPowSection, ← ConcreteCategory.comp_apply,
    ← Functor.map_comp]
  -- Both sides restrict along a morphism of opens with the same source and target.
  congr 3

/-- The morphism `(F^n)^* L ⟶ L^{⊗ p ^ n}` is an isomorphism, as it sends the pullback of a basis
section `e` of `L` to the basis section `e ^ (p ^ n)`. -/
private instance (n : ℕ) : IsIso (pullbackIterateFrobeniusHom hX L n) := by
  refine isIso_of_forall_exists_bijective_smul _ fun x ↦ ?_
  obtain ⟨V, e, hxV⟩ := exists_mem_trivialization L x
  have hV : V ≤ X.iterateFrobenius p hX n ⁻¹ᵁ V := (iterateFrobenius_preimage hX n V).ge
  refine ⟨V, hxV, (X.iterateFrobenius p hX n).pullbackSectionsLE L V V hV
    (trivializationGenerator L e), fun W i ↦ ?_⟩
  rw [pullbackIterateFrobeniusHom_app, presheaf_map_self]
  exact bijective_smul_map_tensorPowSection_trivializationGenerator L e (p ^ n) i

/-- **Frobenius pullback of a line bundle is its `p`-th power.** On a scheme `X` over `𝔽_p`, the
pullback of a line bundle `L` along the `n`-fold absolute Frobenius `F^n` is `L^{⊗ p ^ n}`, by the
isomorphism that sends the pullback of a section `s` to `s ^ (p ^ n)`
(`pullbackIterateFrobeniusIso_hom_app_pullbackSectionsLE`). -/
def pullbackIterateFrobeniusIso (n : ℕ) :
    (pullback (X.iterateFrobenius p hX n)).obj L ≅ TauCeti.tensorPow L (p ^ n) :=
  asIso (pullbackIterateFrobeniusHom hX L n)

/-- The isomorphism `(F^n)^* L ≅ L^{⊗ p ^ n}` sends the pullback of a section `s` of `L` over `U`,
restricted to an open `V ≤ U`, to the `p ^ n`-th tensor power of `s` restricted to `V`. -/
theorem pullbackIterateFrobeniusIso_hom_app_pullbackSectionsLE (n : ℕ) (U V : X.Opens)
    (hV : V ≤ X.iterateFrobenius p hX n ⁻¹ᵁ U) (s : Γ(L, U)) :
    (pullbackIterateFrobeniusIso hX L n).hom.app V
        ((X.iterateFrobenius p hX n).pullbackSectionsLE L U V hV s) =
      tensorPowSection (L.presheaf.map
        (homOfLE (hV.trans (iterateFrobenius_preimage hX n U).le)).op s) (p ^ n) :=
  pullbackIterateFrobeniusHom_app hX L n U V hV s

/-- The isomorphism `(F^n)^* L ≅ L^{⊗ p ^ n}` sends the pullback of a global section `s` of `L` to
its `p ^ n`-th tensor power. -/
theorem pullbackIterateFrobeniusIso_hom_app_top (n : ℕ) (s : Γ(L, ⊤)) :
    (pullbackIterateFrobeniusIso hX L n).hom.app ⊤
        ((X.iterateFrobenius p hX n).pullbackSections L ⊤ s) = tensorPowSection s (p ^ n) := by
  rw [← Scheme.Hom.pullbackSectionsLE_top]
  refine (pullbackIterateFrobeniusIso_hom_app_pullbackSectionsLE hX L n _ _ _ s).trans ?_
  rw [presheaf_map_self]

/-- The inverse of the isomorphism `(F^n)^* L ≅ L^{⊗ p ^ n}` sends the `p ^ n`-th tensor power of a
section `s` of `L` to the pullback of `s`. -/
@[simp]
theorem pullbackIterateFrobeniusIso_inv_app_tensorPowSection (n : ℕ) (U : X.Opens) (s : Γ(L, U)) :
    (pullbackIterateFrobeniusIso hX L n).inv.app U (tensorPowSection s (p ^ n)) =
      (X.iterateFrobenius p hX n).pullbackSectionsLE L U U (iterateFrobenius_preimage hX n U).ge
        s := by
  have h := pullbackIterateFrobeniusIso_hom_app_pullbackSectionsLE hX L n U U
    (iterateFrobenius_preimage hX n U).ge s
  rw [presheaf_map_self] at h
  rw [← h]
  exact Iso.modules_hom_inv_id_app_apply _ _ _

variable {L} in
/-- The isomorphism `(F^n)^* L ≅ L^{⊗ p ^ n}` is natural in the line bundle `L`. -/
@[reassoc]
theorem pullbackIterateFrobeniusIso_hom_naturality {M : X.Modules}
    [SheafOfModules.isInvertible X M] (φ : L ⟶ M) (n : ℕ) :
    (pullback (X.iterateFrobenius p hX n)).map φ ≫ (pullbackIterateFrobeniusIso hX M n).hom =
      (pullbackIterateFrobeniusIso hX L n).hom ≫ TauCeti.tensorPowMap φ (p ^ n) := by
  refine pullback_hom_ext fun U s ↦ ?_
  have h := pullbackIterateFrobeniusIso_hom_app_pullbackSectionsLE hX L n U _ le_rfl s
  have h' := pullbackIterateFrobeniusIso_hom_app_pullbackSectionsLE hX M n U _ le_rfl (φ.app U s)
  rw [Scheme.Hom.pullbackSectionsLE_self] at h h'
  rw [Hom.comp_app, Hom.comp_app, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
    Scheme.Hom.pullbackSections_naturality, h, h', ← Hom.naturality_apply]
  exact (tensorPowMap_app_tensorPowSection φ _ _).symm

include hX in
variable {L} in
/-- Two morphisms of line bundles have equal `p ^ n`-th tensor powers exactly when they have equal
pullbacks along the `n`-fold absolute Frobenius. -/
theorem tensorPowMap_eq_tensorPowMap_iff {M : X.Modules} [SheafOfModules.isInvertible X M]
    {φ ψ : L ⟶ M} {n : ℕ} :
    TauCeti.tensorPowMap φ (p ^ n) = TauCeti.tensorPowMap ψ (p ^ n) ↔
      (pullback (X.iterateFrobenius p hX n)).map φ =
        (pullback (X.iterateFrobenius p hX n)).map ψ := by
  rw [← cancel_epi (pullbackIterateFrobeniusIso hX L n).hom,
    ← pullbackIterateFrobeniusIso_hom_naturality, ← pullbackIterateFrobeniusIso_hom_naturality,
    cancel_mono]

end

end AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry.LineBundleClass

variable {X : Scheme.{u}} {p : ℕ} [Fact p.Prime]

/-- **Frobenius acts on the Picard group by the `p`-th power**: pullback along the `n`-fold absolute
Frobenius sends the class of a line bundle to its `p ^ n`-th power. -/
@[simp]
theorem pullback_iterateFrobenius (hX : (p : Γ(X, ⊤)) = 0) (n : ℕ) (a : LineBundleClass X) :
    pullback (X.iterateFrobenius p hX n) a = a ^ p ^ n := by
  obtain ⟨L, rfl⟩ := mk_surjective a
  rw [pullback_mk, ← mk_objTensorPow, mk_eq_mk_iff, InvertibleSheaf.pullback_obj_obj]
  exact ⟨Scheme.Modules.pullbackIterateFrobeniusIso hX L.obj n⟩

/-- Pullback along the absolute Frobenius sends the class of a line bundle to its `p`-th power. -/
@[simp]
theorem pullback_frobenius (hX : (p : Γ(X, ⊤)) = 0) (a : LineBundleClass X) :
    pullback (X.frobenius p hX) a = a ^ p := by
  rw [← Scheme.iterateFrobenius_one, pullback_iterateFrobenius, pow_one]

end TauCeti.AlgebraicGeometry.LineBundleClass
