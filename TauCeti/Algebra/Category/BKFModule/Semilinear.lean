/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.BKFModule.Basic
public import TauCeti.Algebra.Category.ModuleCat.ExtendScalars.Comp
public import TauCeti.Algebra.Category.ModuleCat.ExtendScalars.SemilinearEquiv

/-!
# The semilinear presentation of Breuil–Kisin–Fargues modules

Let `φ` be an automorphism of a commutative ring `A` and let `ξ ∈ A`. Bhatt, Morrow and Scholze
(*Integral `p`-adic Hodge theory*, Definition 4.22) define a Breuil–Kisin–Fargues module through a
`φ`-semilinear isomorphism `M[1/ξ] ≅ M[1/φ(ξ)]`. The definition in
`TauCeti.Algebra.Category.BKFModule.Basic` uses an `A[1/φ(ξ)]`-linear isomorphism
`(φ^* M)[1/φ(ξ)] ≅ M[1/φ(ξ)]`. This file shows that the two data are equivalent.

The reason is the transport of `ξ` to `φ(ξ)`: the automorphism `φ` extends to a ring isomorphism
`ψ : A[1/ξ] ≅ A[1/φ(ξ)]` (`TauCeti.BKFModule.awayEquiv`), and `ψ ∘ (A → A[1/ξ])` is the map
`a ↦ φ(a)` from `A` to `A[1/φ(ξ)]`. So `(φ^* M)[1/φ(ξ)] = A[1/φ(ξ)] ⊗_{A,φ} M` is the extension of
scalars of `M[1/ξ]` along `ψ`, and linear maps out of an extension of scalars along the ring
isomorphism `ψ` are the `ψ`-semilinear maps out of `M[1/ξ]`. Only `ψ` matters for this argument, so
it is carried out for any ring isomorphism `ψ : L₁ ≅ L` of `A`-algebras lying over an endomorphism
`φ` of `A`.

## Main definitions

* `TauCeti.BKFModule.awayEquiv φ ξ L₁ L`: the isomorphism `ψ : A[1/ξ] ≅ A[1/φ(ξ)]` induced by `φ`.
* `ModuleCat.semilinearEquivEquivIsoOfComp`: `ψ`-semilinear isomorphisms `L₁ ⊗_A M ≅ N` are the
  same as `L`-linear isomorphisms `L ⊗_{A,φ} M ≅ N`.
* `TauCeti.BKFModule.semilinearFrobenius`: the `ψ`-semilinear isomorphism
  `L₁ ⊗_A M ≅ L ⊗_A M` of a Breuil–Kisin–Fargues module.
* `TauCeti.BKFModule.ofSemilinear`: the Breuil–Kisin–Fargues module of such an isomorphism.
* `TauCeti.BKFModule.localizedFrobenius`, `TauCeti.BKFModule.ofLocalizedFrobenius`: the same on
  localized modules, a `φ`-semilinear isomorphism `M[1/ξ] ≅ M[1/φ(ξ)]`.
* `TauCeti.BKFModule.pullbackLinearization`: the linearized Frobenius with source written as
  `L ⊗_A (φ^* M)`.

## Main results

* `TauCeti.BKFModule.semilinearFrobenius_ofSemilinear`,
  `TauCeti.BKFModule.ofSemilinear_semilinearFrobenius`,
  `TauCeti.BKFModule.localizedFrobenius_ofLocalizedFrobenius` and
  `TauCeti.BKFModule.ofLocalizedFrobenius_localizedFrobenius`: the presentations agree.
* `TauCeti.BKFModule.map_comp_linearization_hom_iff_semilinear` and
  `TauCeti.BKFModule.map_comp_linearization_hom_iff_localized`: a module map is a morphism of
  Breuil–Kisin–Fargues modules exactly when it commutes with the semilinear isomorphisms.

## References

* B. Bhatt, M. Morrow and P. Scholze, *Integral `p`-adic Hodge theory*, arXiv:1602.03148v3,
  Definition 4.22.
-/

public section

noncomputable section

open CategoryTheory
open scoped ChangeOfRings

universe u

-- As in `TauCeti.Algebra.Category.ModuleCat.ExtendScalars.SemilinearEquiv`: semilinear equivalences
-- along a ring isomorphism `e` need `e` and `e.symm` to be known as mutually inverse.
attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

namespace ModuleCat

variable {R₁ R₂ R₃ : Type u} [CommRing R₁] [CommRing R₂] [CommRing R₃] (f₁₂ : R₁ →+* R₂)
  (e : R₂ ≃+* R₃) (f₁₃ : R₁ →+* R₃) (h : f₁₃ = (e : R₂ →+* R₃).comp f₁₂)

/-- For a ring isomorphism `e : R₂ ≃+* R₃` and `f₁₃ = e ∘ f₁₂`, the `e`-semilinear isomorphisms
`R₂ ⊗_{R₁} M ≅ N` are the same as the `R₃`-linear isomorphisms `R₃ ⊗_{R₁} M ≅ N`. -/
def semilinearEquivEquivIsoOfComp (M : ModuleCat.{u} R₁) (N : ModuleCat.{u} R₃) :
    ((extendScalars f₁₂).obj M ≃ₛₗ[(e : R₂ →+* R₃)] N) ≃ ((extendScalars f₁₃).obj M ≅ N) :=
  (extendScalarsIsoEquivSemilinearEquiv e ((extendScalars f₁₂).obj M) N).symm.trans
    ((extendScalarsComp' f₁₂ (e : R₂ →+* R₃) f₁₃ h).app M).symm.isoCongrLeft

variable {M : ModuleCat.{u} R₁} {N : ModuleCat.{u} R₃}

/-- The linear isomorphism of a semilinear isomorphism `g` sends `s ⊗ m` to `s • g (1 ⊗ m)`. -/
theorem semilinearEquivEquivIsoOfComp_hom_tmul
    (g : (extendScalars f₁₂).obj M ≃ₛₗ[(e : R₂ →+* R₃)] N) (s : R₃) (m : M) :
    (semilinearEquivEquivIsoOfComp f₁₂ e f₁₃ h M N g).hom (s ⊗ₜ[R₁,f₁₃] m) =
      s • g ((1 : R₂) ⊗ₜ[R₁,f₁₂] m) :=
  (congrArg ((extendScalarsIsoEquivSemilinearEquiv e ((extendScalars f₁₂).obj M) N).symm g).hom
    (extendScalarsComp'_hom_app_tmul f₁₂ (e : R₂ →+* R₃) f₁₃ h M s m)).trans
      (extendScalarsIsoEquivSemilinearEquiv_symm_hom_tmul e g s _)

/-- The semilinear isomorphism of a linear isomorphism `i` sends `s ⊗ m` to `e s • i (1 ⊗ m)`. -/
theorem semilinearEquivEquivIsoOfComp_symm_apply_tmul
    (i : (extendScalars f₁₃).obj M ≅ N) (s : R₂) (m : M) :
    (semilinearEquivEquivIsoOfComp f₁₂ e f₁₃ h M N).symm i (s ⊗ₜ[R₁,f₁₂] m) =
      e s • i.hom ((1 : R₃) ⊗ₜ[R₁,f₁₃] m) := by
  obtain ⟨g, rfl⟩ := (semilinearEquivEquivIsoOfComp f₁₂ e f₁₃ h M N).surjective i
  rw [Equiv.symm_apply_apply]
  refine (congrArg g (ExtendScalars.smul_one_tmul f₁₂ s m).symm).trans
    ((map_smulₛₗ g s _).trans (congrArg (e s • ·) ?_))
  exact ((semilinearEquivEquivIsoOfComp_hom_tmul f₁₂ e f₁₃ h g 1 m).trans (one_smul _ _)).symm

end ModuleCat

namespace TauCeti.BKFModule

variable {A : Type u} [CommRing A]

section AwayEquiv

variable (φ : A ≃+* A) {ξ ζ : A} (hζ : φ ξ = ζ) (L₁ L : Type*) [CommRing L₁] [CommRing L]
  [Algebra A L₁] [Algebra A L] [IsLocalization.Away ξ L₁] [IsLocalization.Away ζ L]

/-- The transport of `ξ` to `ζ = φ(ξ)`: the ring isomorphism `A[1/ξ] ≅ A[1/ζ]` induced by an
automorphism `φ` of `A`. -/
def awayEquiv : L₁ ≃+* L :=
  IsLocalization.ringEquivOfRingEquiv (M := .powers ξ) (T := .powers ζ) L₁ L φ <| by
    subst hζ
    exact Submonoid.map_powers φ.toMonoidHom ξ

@[simp]
theorem awayEquiv_algebraMap (a : A) :
    awayEquiv φ hζ L₁ L (algebraMap A L₁ a) = algebraMap A L (φ a) :=
  IsLocalization.ringEquivOfRingEquiv_eq _ a

/-- `A[1/ξ] ≅ A[1/φ(ξ)]` lies over `φ`. -/
theorem comp_algebraMap_eq_awayEquiv_comp :
    (algebraMap A L).comp (φ : A →+* A) =
      (awayEquiv φ hζ L₁ L : L₁ →+* L).comp (algebraMap A L₁) :=
  RingHom.ext fun a ↦ (awayEquiv_algebraMap φ hζ L₁ L a).symm

end AwayEquiv

section Semilinear

variable {φ : A →+* A} {L₁ L : Type u} [CommRing L₁] [CommRing L] [Algebra A L₁] [Algebra A L]
  {ϖ : A} (ψ : L₁ ≃+* L)
  (hψ : (algebraMap A L).comp φ = (ψ : L₁ →+* L).comp (algebraMap A L₁))

/-- The **semilinear Frobenius** of a Breuil–Kisin–Fargues module, along a ring isomorphism
`ψ : L₁ ≅ L` lying over `φ`: the `ψ`-semilinear isomorphism `L₁ ⊗_A M ≅ L ⊗_A M` with
`s ⊗ m ↦ ψ(s) • F m`. For `L₁ = A[1/ξ]` and `L = A[1/φ(ξ)]` it is the isomorphism
`M[1/ξ] ≅ M[1/φ(ξ)]` of Definition 4.22 of Bhatt, Morrow and Scholze. -/
def semilinearFrobenius (M : BKFModule φ L ϖ) :
    (ModuleCat.extendScalars (algebraMap A L₁)).obj M.carrier ≃ₛₗ[(ψ : L₁ →+* L)]
      (ModuleCat.extendScalars (algebraMap A L)).obj M.carrier :=
  (ModuleCat.semilinearEquivEquivIsoOfComp _ ψ _ hψ _ _).symm M.linearization

@[simp]
theorem semilinearFrobenius_tmul (M : BKFModule φ L ϖ) (s : L₁) (m : M.carrier) :
    M.semilinearFrobenius ψ hψ (s ⊗ₜ[A,algebraMap A L₁] m) = ψ s • M.frobenius m :=
  (ModuleCat.semilinearEquivEquivIsoOfComp_symm_apply_tmul _ ψ _ hψ M.linearization s m).trans
    (congrArg (ψ s • ·) (M.frobenius_apply m).symm)

/-- The semilinear Frobenius extends the Frobenius: it sends `1 ⊗ m` to `F m`. -/
@[simp]
theorem semilinearFrobenius_oneTmul (M : BKFModule φ L ϖ) (m : M.carrier) :
    M.semilinearFrobenius ψ hψ (ModuleCat.ExtendScalars.oneTmul _ _ m) = M.frobenius m :=
  (congrArg _ (ModuleCat.ExtendScalars.oneTmul_apply _ _ m)).trans
    ((M.semilinearFrobenius_tmul ψ hψ 1 m).trans (by rw [map_one, one_smul]))

section OfSemilinear

variable (M : ModuleCat.{u} A) [Module.FinitePresentation A M]
  (hM : Module.Free (Localization.Away ϖ) (LocalizedModule (Submonoid.powers ϖ) M))

/-- The Breuil–Kisin–Fargues module of a finitely presented module `M` with `M[1/ϖ]` free and a
`ψ`-semilinear isomorphism `L₁ ⊗_A M ≅ L ⊗_A M`. -/
@[expose] def ofSemilinear
    (g : (ModuleCat.extendScalars (algebraMap A L₁)).obj M ≃ₛₗ[(ψ : L₁ →+* L)]
      (ModuleCat.extendScalars (algebraMap A L)).obj M) : BKFModule φ L ϖ :=
  of M hM (ModuleCat.semilinearEquivEquivIsoOfComp _ ψ _ hψ _ _ g)

variable (g : (ModuleCat.extendScalars (algebraMap A L₁)).obj M ≃ₛₗ[(ψ : L₁ →+* L)]
      (ModuleCat.extendScalars (algebraMap A L)).obj M)

@[simp] theorem ofSemilinear_carrier : (ofSemilinear ψ hψ M hM g).carrier = M := (rfl)

/-- The semilinear Frobenius of the module defined by a semilinear isomorphism is that
isomorphism. -/
@[simp]
theorem semilinearFrobenius_ofSemilinear :
    (ofSemilinear ψ hψ M hM g).semilinearFrobenius ψ hψ = g :=
  (congrArg (ModuleCat.semilinearEquivEquivIsoOfComp _ ψ _ hψ M _).symm
    (of_linearization M hM _)).trans (Equiv.symm_apply_apply _ g)

end OfSemilinear

/-- A Breuil–Kisin–Fargues module is the one defined by its semilinear Frobenius. -/
@[simp]
theorem ofSemilinear_semilinearFrobenius (M : BKFModule φ L ϖ) :
    ofSemilinear ψ hψ M.carrier M.property.2.1 (M.semilinearFrobenius ψ hψ) = M :=
  (congrArg (of M.carrier M.property.2.1) (Equiv.apply_symm_apply _ M.linearization)).trans
    M.of_linearization_self

/-- A module map commutes with the linearized Frobenii exactly when its extensions of scalars
commute with the semilinear Frobenii. -/
theorem map_comp_linearization_hom_iff_semilinear {M N : BKFModule φ L ϖ}
    (f : M.carrier ⟶ N.carrier) :
    (ModuleCat.extendScalars ((algebraMap A L).comp φ)).map f ≫ N.linearization.hom =
        M.linearization.hom ≫ (ModuleCat.extendScalars (algebraMap A L)).map f ↔
      ∀ x, (ModuleCat.extendScalars (algebraMap A L)).map f (M.semilinearFrobenius ψ hψ x) =
        N.semilinearFrobenius ψ hψ ((ModuleCat.extendScalars (algebraMap A L₁)).map f x) := by
  rw [map_comp_linearization_hom_iff]
  refine ⟨fun h ↦ LinearMap.congr_fun
    (f := (ModuleCat.Hom.hom ((ModuleCat.extendScalars (algebraMap A L)).map f)).comp
      (M.semilinearFrobenius ψ hψ).toLinearMap)
    (g := (N.semilinearFrobenius ψ hψ).toLinearMap.comp
      (ModuleCat.Hom.hom ((ModuleCat.extendScalars (algebraMap A L₁)).map f)))
    (LinearMap.ext_on_range (ModuleCat.ExtendScalars.span_range_oneTmul _ _) fun m ↦ ?_),
    fun h m ↦ ?_⟩
  · simpa using h m
  · simpa using h (ModuleCat.ExtendScalars.oneTmul _ _ m)

end Semilinear

/-! ### Localized modules -/

section Localized

variable {φ : A →+* A} {ξ ζ ϖ : A} (ψ : Localization.Away ξ ≃+* Localization.Away ζ)
  (hψ : (algebraMap A (Localization.Away ζ)).comp φ =
    (ψ : Localization.Away ξ →+* Localization.Away ζ).comp (algebraMap A (Localization.Away ξ)))

/-- Semilinear isomorphisms `A[1/ξ] ⊗_A M ≅ A[1/ζ] ⊗_A M` are the same as semilinear isomorphisms
`M[1/ξ] ≅ M[1/ζ]` of localized modules. -/
def semilinearEquivLocalizedEquiv (M : ModuleCat.{u} A) :
    ((ModuleCat.extendScalars (algebraMap A (Localization.Away ξ))).obj M
        ≃ₛₗ[(ψ : Localization.Away ξ →+* Localization.Away ζ)]
      (ModuleCat.extendScalars (algebraMap A (Localization.Away ζ))).obj M) ≃
    (LocalizedModule (.powers ξ) M ≃ₛₗ[(ψ : Localization.Away ξ →+* Localization.Away ζ)]
      LocalizedModule (.powers ζ) M) :=
  let i (x : A) := (M.extendScalarsLocalizationIso (.powers x)).toLinearEquiv
  { toFun g := ((i ξ).symm.trans g).trans (i ζ)
    invFun g := ((i ξ).trans g).trans (i ζ).symm
    left_inv g := LinearEquiv.ext fun x ↦ by simp
    right_inv g := LinearEquiv.ext fun x ↦ by simp }

theorem semilinearEquivLocalizedEquiv_apply (M : ModuleCat.{u} A)
    (g : (ModuleCat.extendScalars (algebraMap A (Localization.Away ξ))).obj M
        ≃ₛₗ[(ψ : Localization.Away ξ →+* Localization.Away ζ)]
      (ModuleCat.extendScalars (algebraMap A (Localization.Away ζ))).obj M)
    (x : LocalizedModule (.powers ξ) M) :
    semilinearEquivLocalizedEquiv ψ M g x =
      (M.extendScalarsLocalizationIso (.powers ζ)).hom
        (g ((M.extendScalarsLocalizationIso (.powers ξ)).inv x)) := (rfl)

/-- Extension of scalars of `f` to `A[1/x]` is the localization of `f`, under the identification
`A[1/x] ⊗_A M ≅ M[1/x]`. -/
private theorem extendScalarsLocalizationIso_hom_map (x : A) {M N : ModuleCat.{u} A} (f : M ⟶ N)
    (y : (ModuleCat.extendScalars (algebraMap A (Localization.Away x))).obj M) :
    (N.extendScalarsLocalizationIso (.powers x)).hom
        ((ModuleCat.extendScalars (algebraMap A (Localization.Away x))).map f y) =
      LocalizedModule.map (.powers x) f.hom
        ((M.extendScalarsLocalizationIso (.powers x)).hom y) := by
  have h : (ModuleCat.extendScalars (algebraMap A (Localization.Away x))).map f ≫
        (N.extendScalarsLocalizationIso (.powers x)).hom =
      (M.extendScalarsLocalizationIso (.powers x)).hom ≫
        ModuleCat.ofHom (LocalizedModule.map (.powers x) f.hom) :=
    ModuleCat.ExtendScalars.hom_ext fun m ↦ by
      refine (congrArg _ (ModuleCat.ExtendScalars.map_tmul _ f 1 m)).trans
        ((N.extendScalarsLocalizationIso_hom_one_tmul _ (f m)).trans
          (.trans ?_ (congrArg (LocalizedModule.map (.powers x) f.hom)
            (M.extendScalarsLocalizationIso_hom_one_tmul _ m)).symm))
      exact (LocalizedModule.map_mk (S := .powers x) f.hom m 1).symm
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h) y

/-- The **localized Frobenius** of a Breuil–Kisin–Fargues module, the semilinear isomorphism
`M[1/ξ] ≅ M[1/ζ]` along an isomorphism `ψ : A[1/ξ] ≅ A[1/ζ]` lying over `φ`. For `ζ = φ(ξ)` this is
the datum of Definition 4.22 of Bhatt, Morrow and Scholze. -/
def localizedFrobenius (M : BKFModule φ (Localization.Away ζ) ϖ) :
    LocalizedModule (.powers ξ) M.carrier
        ≃ₛₗ[(ψ : Localization.Away ξ →+* Localization.Away ζ)]
      LocalizedModule (.powers ζ) M.carrier :=
  semilinearEquivLocalizedEquiv ψ M.carrier (M.semilinearFrobenius ψ hψ)

/-- The localized Frobenius is the semilinear Frobenius under the identifications
`A[1/ξ] ⊗_A M ≅ M[1/ξ]` and `A[1/ζ] ⊗_A M ≅ M[1/ζ]`. -/
theorem localizedFrobenius_extendScalarsLocalizationIso_hom
    (M : BKFModule φ (Localization.Away ζ) ϖ)
    (x : (ModuleCat.extendScalars (algebraMap A (Localization.Away ξ))).obj M.carrier) :
    M.localizedFrobenius ψ hψ ((M.carrier.extendScalarsLocalizationIso (.powers ξ)).hom x) =
      (M.carrier.extendScalarsLocalizationIso (.powers ζ)).hom
        (M.semilinearFrobenius ψ hψ x) := by
  rw [localizedFrobenius, semilinearEquivLocalizedEquiv_apply, Iso.hom_inv_id_apply]

/-- The localized Frobenius sends `m / 1` to the Frobenius of `m`. -/
@[simp]
theorem localizedFrobenius_mk_one (M : BKFModule φ (Localization.Away ζ) ϖ) (m : M.carrier) :
    M.localizedFrobenius ψ hψ (LocalizedModule.mk m 1) =
      (M.carrier.extendScalarsLocalizationIso (.powers ζ)).hom (M.frobenius m) := by
  rw [localizedFrobenius, semilinearEquivLocalizedEquiv_apply,
    ModuleCat.extendScalarsLocalizationIso_inv_mk_one]
  exact congrArg _ ((M.semilinearFrobenius_tmul ψ hψ 1 m).trans (by rw [map_one, one_smul]))

section OfLocalizedFrobenius

variable (M : ModuleCat.{u} A) [Module.FinitePresentation A M]
  (hM : Module.Free (Localization.Away ϖ) (LocalizedModule (Submonoid.powers ϖ) M))
  (g : LocalizedModule (.powers ξ) M ≃ₛₗ[(ψ : Localization.Away ξ →+* Localization.Away ζ)]
      LocalizedModule (.powers ζ) M)

/-- The Breuil–Kisin–Fargues module of a finitely presented module `M` with `M[1/ϖ]` free and a
semilinear isomorphism `M[1/ξ] ≅ M[1/ζ]` along an isomorphism `A[1/ξ] ≅ A[1/ζ]` lying over `φ`. -/
@[expose] def ofLocalizedFrobenius : BKFModule φ (Localization.Away ζ) ϖ :=
  ofSemilinear ψ hψ M hM ((semilinearEquivLocalizedEquiv ψ M).symm g)

@[simp] theorem ofLocalizedFrobenius_carrier :
    (ofLocalizedFrobenius ψ hψ M hM g).carrier = M := (rfl)

/-- The localized Frobenius of the module defined by an isomorphism `M[1/ξ] ≅ M[1/ζ]` is that
isomorphism. -/
@[simp]
theorem localizedFrobenius_ofLocalizedFrobenius :
    (ofLocalizedFrobenius ψ hψ M hM g).localizedFrobenius ψ hψ = g :=
  (congrArg (semilinearEquivLocalizedEquiv ψ M)
    (semilinearFrobenius_ofSemilinear ψ hψ M hM _)).trans (Equiv.apply_symm_apply _ g)

end OfLocalizedFrobenius

/-- A Breuil–Kisin–Fargues module is the one defined by its localized Frobenius. -/
@[simp]
theorem ofLocalizedFrobenius_localizedFrobenius (M : BKFModule φ (Localization.Away ζ) ϖ) :
    ofLocalizedFrobenius ψ hψ M.carrier M.property.2.1 (M.localizedFrobenius ψ hψ) = M :=
  (congrArg (ofSemilinear ψ hψ M.carrier M.property.2.1) (Equiv.symm_apply_apply _ _)).trans
    (M.ofSemilinear_semilinearFrobenius ψ hψ)

/-- A module map is compatible with the linearized Frobenii exactly when its localizations
`f[1/ξ]` and `f[1/ζ]` are compatible with the localized Frobenii. -/
theorem map_comp_linearization_hom_iff_localized {M N : BKFModule φ (Localization.Away ζ) ϖ}
    (f : M.carrier ⟶ N.carrier) :
    (ModuleCat.extendScalars ((algebraMap A (Localization.Away ζ)).comp φ)).map f ≫
          N.linearization.hom =
        M.linearization.hom ≫
          (ModuleCat.extendScalars (algebraMap A (Localization.Away ζ))).map f ↔
      ∀ x, LocalizedModule.map (.powers ζ) f.hom (M.localizedFrobenius ψ hψ x) =
        N.localizedFrobenius ψ hψ (LocalizedModule.map (.powers ξ) f.hom x) := by
  rw [map_comp_linearization_hom_iff_semilinear ψ hψ, (ConcreteCategory.bijective_of_isIso
    (M.carrier.extendScalarsLocalizationIso (.powers ξ)).hom).surjective.forall]
  refine forall_congr' fun x ↦ ?_
  rw [localizedFrobenius_extendScalarsLocalizationIso_hom, ← extendScalarsLocalizationIso_hom_map,
    ← extendScalarsLocalizationIso_hom_map, localizedFrobenius_extendScalarsLocalizationIso_hom,
    (ConcreteCategory.bijective_of_isIso
      (N.carrier.extendScalarsLocalizationIso (.powers ζ)).hom).injective.eq_iff]

end Localized

/-! ### The pullback along the Frobenius -/

section Pullback

variable {φ : A →+* A} {L : Type u} [CommRing L] [Algebra A L] {ϖ : A}

/-- The linearized Frobenius with its source written as the extension of scalars to `L` of the
pullback `φ^* M = A ⊗_{A,φ} M`. For `L = A[1/ζ]` it is an isomorphism
`(φ^* M)[1/ζ] ≅ M[1/ζ]`. -/
def pullbackLinearization (M : BKFModule φ L ϖ) :
    (ModuleCat.extendScalars (algebraMap A L)).obj ((ModuleCat.extendScalars φ).obj M.carrier) ≅
      (ModuleCat.extendScalars (algebraMap A L)).obj M.carrier :=
  ((ModuleCat.extendScalarsComp φ (algebraMap A L)).app M.carrier).symm ≪≫ M.linearization

/-- The pulled back linearization sends `1 ⊗ (1 ⊗ m)` to the Frobenius of `m`. -/
@[simp]
theorem pullbackLinearization_hom_oneTmul (M : BKFModule φ L ϖ) (m : M.carrier) :
    M.pullbackLinearization.hom (ModuleCat.ExtendScalars.oneTmul (algebraMap A L) _
      (ModuleCat.ExtendScalars.oneTmul φ M.carrier m)) = M.frobenius m := by
  rw [← ModuleCat.extendScalarsComp_hom_app_oneTmul φ (algebraMap A L) M.carrier m]
  refine (congrArg M.linearization.hom
    (((ModuleCat.extendScalarsComp φ (algebraMap A L)).app M.carrier).hom_inv_id_apply _)).trans ?_
  exact M.linearization_hom_oneTmul m

end Pullback

end TauCeti.BKFModule
