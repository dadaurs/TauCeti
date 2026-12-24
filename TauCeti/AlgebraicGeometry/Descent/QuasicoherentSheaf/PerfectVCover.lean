/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Descent.QuasicoherentSheaf.Sections
public import TauCeti.AlgebraicGeometry.Frobenius.Perfect
public import TauCeti.AlgebraicGeometry.Sites.Big.FaithfullyFlat
public import TauCeti.RingTheory.Flat.Amitsur.Basic
public import TauCeti.RingTheory.RingHom.VCover
import TauCeti.AlgebraicGeometry.AffineScheme.Basic
import TauCeti.AlgebraicGeometry.Modules.Sheaf
import TauCeti.RingTheory.Perfect.VCoverDescent

/-!
# Descent of quasi-coherent modules with flat sections along v-covers of perfect rings

Let `p` be a prime, `A` a perfect ring in which `p = 0`, and `φ : A ⟶ B` a v-cover with `B`
reduced. No flatness of `φ` is assumed. This file proves that sections of a quasi-coherent module
on `Spec A` whose module of global sections is flat, and morphisms into such a module, descend
along `Spec φ : Spec B ⟶ Spec A`.

For a quasi-coherent module `F` on a scheme `S`, write `F^a` for the presheaf
`(T, h) ↦ Γ(T, h^* F)` on `Over S` (`AlgebraicGeometry.Scheme.Modules.bigPresheaf`).

* Let `f : T' ⟶ T` be a morphism of affine `S`-schemes, and write `R = Γ(T, 𝒪)`, `R' = Γ(T', 𝒪)`
  and `P = Γ(T, h^* F)`, so that the sections of `F^a` over `T'` are `R' ⊗[R] P`. If
  `P → R' ⊗[R] P` is injective and the Amitsur sequence `P → R' ⊗[R] P → R' ⊗[R] (R' ⊗[R] P)` is
  exact, then `F^a` satisfies the sheaf condition for `f`
  (`AlgebraicGeometry.Scheme.Modules.isSheafFor_bigPresheaf_singleton_of_injective_of_exact`). The
  sheaf condition is compared with the sequence through an affine scheme `Z` with global functions
  `R' ⊗[R] R'`; neither `f` nor `P` is assumed flat. This criterion contains the faithfully flat
  case `AlgebraicGeometry.Scheme.Modules.isSheafFor_bigPresheaf_singleton_of_flat_of_surjective`.
* If `f` induces a v-cover on global functions, `T` is perfect, `T'` is reduced and `P` is flat,
  the Amitsur sequence is exact (`RingHom.IsVCover.exact_mk_one_amitsur_d₀_of_perfectRing`), so
  `F^a` satisfies the sheaf condition for `f`
  (`AlgebraicGeometry.Scheme.Modules.isSheafFor_bigPresheaf_singleton_of_isVCover`).
* For quasi-coherent modules `M` and `N` on `Spec A` with the global sections of `N` flat, a
  morphism between the pullbacks of `M` and `N` to `Spec B` whose two pullbacks to every
  `Spec A`-scheme over `Spec B` agree is the pullback of a unique morphism `M ⟶ N`
  (`AlgebraicGeometry.Scheme.Modules.existsUnique_pullback_map_eq_of_isVCover`). This follows
  from the second point by `TauCeti.AlgebraicGeometry.Descent.QuasicoherentSheaf.Sections`.

The flatness hypothesis cannot be dropped: for a module `N` that is not flat the unit
`N → N ⊗[A] B` need not be injective, so the pseudofunctor of quasi-coherent modules does not
satisfy descent of morphisms along v-covers of perfect rings.

## Main results

* `AlgebraicGeometry.Scheme.Modules.isSheafFor_bigPresheaf_singleton_of_injective_of_exact`:
  descent of sections along a morphism of affine schemes from the exactness of the Amitsur
  sequence.
* `AlgebraicGeometry.Scheme.Modules.isSheafFor_bigPresheaf_singleton_of_isVCover`: descent of
  sections along a v-cover of a perfect affine scheme by a reduced affine scheme.
* `AlgebraicGeometry.Scheme.Modules.isSheafFor_bigPresheaf_singleton_specMap_of_isVCover`: the
  case of a module on `Spec A` and the morphism `Spec B ⟶ Spec A`.
* `AlgebraicGeometry.Scheme.Modules.existsUnique_pullback_map_eq_of_isVCover`: descent of
  morphisms into a quasi-coherent module with flat global sections.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Theorem 4.1 (i), in degree zero.
* The Stacks Project, Lemma 35.8.1 (023M), for the comparison of the sheaf condition with the
  Amitsur sequence.
-/

public section

universe u

open CategoryTheory Limits Opposite TensorProduct
open scoped ChangeOfRings

namespace AlgebraicGeometry.Scheme.Modules

open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Descent
  Pseudofunctor.LocallyDiscreteOpToCat

/-! ### Descent of sections from exactness of the Amitsur sequence -/

/-- Let `q : R →+* C` be a ring homomorphism, `D` an `R`-algebra and `κ : C →+* D` a ring
homomorphism with `κ ∘ q` the structure map of `D`. Then `c ⊗ m ↦ κ c ⊗ m` is a well defined
additive map from the extension of scalars of an `R`-module `M` along `q` to `D ⊗[R] M`. -/
private theorem exists_addMonoidHom_extendScalars_tmul {R C D M : Type u} [CommRing R]
    [CommRing C] [CommRing D] [Algebra R D] [AddCommGroup M] [Module R M] (q : R →+* C)
    (κ : C →+* D) (hκ : ∀ r, κ (q r) = algebraMap R D r) :
    ∃ J : (ModuleCat.extendScalars q).obj (.of R M) →+ D ⊗[R] M,
      ∀ (c : C) (m : M), J (c ⊗ₜ[R, q] m) = κ c ⊗ₜ[R] m := by
  algebraize [q]
  let κ' : C →ₐ[R] D := { κ with commutes' := hκ }
  -- The carrier of `(ModuleCat.extendScalars q).obj (.of R M)` is by definition `C ⊗[R] M`, where
  -- `R` acts on `C` through `q` (`ModuleCat.restrictScalars q`). This is the `R`-module structure
  -- that `algebraize [q]` installs on `C`, so `κ' ⊗ M` is a map out of this carrier.
  exact ⟨(κ'.toLinearMap.rTensor M).toAddMonoidHom, fun c m ↦
    LinearMap.rTensor_tmul M κ'.toLinearMap m c⟩

section Amitsur

variable {S : Scheme.{u}} (F : S.Modules) [F.IsQuasicoherent]

/-- If two maps `g₁`, `g₂ : Z ⟶ T'` of affine `S`-schemes agree after composing with
`f : T' ⟶ T`, and the global sections of `Z` are identified by `κ` with
`Γ(T', 𝒪) ⊗[Γ(T, 𝒪)] Γ(T', 𝒪)` so that `g₁`, `g₂` induce the two inclusions, then sections `y`
of `Γ(T', 𝒪) ⊗[Γ(T, 𝒪)] Γ(T, h^* F)` with equal restrictions along `g₁` and `g₂` lie in the
kernel of the Amitsur differential. No flatness is assumed. -/
private theorem amitsur_d₀_eq_zero_of_bigSectionsRestrict_eq {T T' Z : Over S}
    (f : T' ⟶ T) [IsAffine T.left] [IsAffine T'.left] [IsAffine Z.left] (g₁ g₂ : Z ⟶ T')
    (hg : g₁ ≫ f = g₂ ≫ f) :
    letI := f.left.appTop.hom.toAlgebra
    ∀ (κ : Γ(Z.left, ⊤) →+* Γ(T'.left, ⊤) ⊗[Γ(T.left, ⊤)] Γ(T'.left, ⊤)),
      (∀ a, κ (g₁.left.appTop a) = a ⊗ₜ 1) → (∀ a, κ (g₂.left.appTop a) = 1 ⊗ₜ a) →
      ∀ y : (ModuleCat.extendScalars f.left.appTop.hom).obj
          (.of Γ(T.left, ⊤) Γ((pullback T.hom).obj F, ⊤)),
        bigSectionsRestrict F g₁ (bigSectionsBaseChange F f y) =
          bigSectionsRestrict F g₂ (bigSectionsBaseChange F f y) →
        (TauCeti.Amitsur.d₀ Γ(T'.left, ⊤) Γ((pullback T.hom).obj F, ⊤))
          (y : Γ(T'.left, ⊤) ⊗[Γ(T.left, ⊤)] Γ((pullback T.hom).obj F, ⊤)) = 0 := by
  algebraize [f.left.appTop.hom]
  intro κ hκ₁ hκ₂ y₀ hy₀
  let A := Γ(T.left, ⊤)
  let A' := Γ(T'.left, ⊤)
  let M := Γ((pullback T.hom).obj F, ⊤)
  -- Sections over `T'` and over `Z` are scalar extensions of `M`. The map `J` reads sections over
  -- `Z`, that is `Γ(Z, 𝒪) ⊗_A M`, in `(A' ⊗_A A') ⊗_A M`, and `α` reads those in the last term
  -- `A' ⊗_A (A' ⊗_A M)` of the Amitsur sequence.
  let e := bigSectionsBaseChange F f
  let eZ := bigSectionsBaseChange F (g₁ ≫ f)
  let α := TensorProduct.assoc A A' A' M
  obtain ⟨J, hJ⟩ := exists_addMonoidHom_extendScalars_tmul (M := M) (g₁ ≫ f).left.appTop.hom κ
    fun r ↦ (hκ₁ (f.left.appTop r)).trans
      (Algebra.TensorProduct.algebraMap_apply (R := A) (A := A') (B := A') r).symm
  -- Restriction along `g ∈ {g₁, g₂}`, read through `e`, `eZ`, `J` and `α`, is the corresponding
  -- map `L` of the Amitsur sequence.
  have key (g : Z ⟶ T') (hgf : g ≫ f = g₁ ≫ f) (L : A' ⊗[A] M →ₗ[A] A' ⊗[A] (A' ⊗[A] M))
      (hL : ∀ (a : A') (m : M), α (κ (g.left.appTop a) ⊗ₜ m) = L (a ⊗ₜ m))
      (y : (ModuleCat.extendScalars f.left.appTop.hom).obj (.of A M)) :
      α (J (eZ.symm (bigSectionsRestrict F g (e y)))) = L y := by
    induction y using TensorProduct.inductionOn with
    | tmul a m =>
      have h := (bigSectionsRestrict_bigSectionsBaseChange_tmul F g f a m).trans
        ((congrArg (_ • bigSectionsRestrict F · m) hgf).trans
          (bigSectionsBaseChange_tmul F (g₁ ≫ f) _ m).symm)
      exact ((congrArg (fun x ↦ α (J (eZ.symm x))) h).trans
        ((congrArg (fun x ↦ α (J x)) (eZ.symm_apply_apply _)).trans
          (congrArg α (hJ _ m)))).trans (hL a m)
    | add y y' hy hy' =>
      refine ((congrArg (fun x ↦ α (J (eZ.symm (bigSectionsRestrict F g x))))
        (e.map_add y y')).trans ?_).trans (L.map_add y y').symm
      rw [map_add, map_add, map_add, map_add, hy, hy']
  have key₁ := key g₁ rfl ((TensorProduct.mk A A' M 1).lTensor A') fun a m ↦
    (congrArg (fun c ↦ α (c ⊗ₜ m)) (hκ₁ a)).trans (TensorProduct.assoc_tmul a 1 m)
  have key₂ := key g₂ hg.symm (TensorProduct.mk A A' (A' ⊗[A] M) 1) fun a m ↦
    (congrArg (fun c ↦ α (c ⊗ₜ m)) (hκ₂ a)).trans (TensorProduct.assoc_tmul 1 a m)
  let y' : A' ⊗[A] M := y₀
  rw [TauCeti.Amitsur.d₀_def]
  exact (LinearMap.sub_apply _ _ y').trans (sub_eq_zero.mpr ((key₁ y₀).symm.trans
    ((congrArg (fun x ↦ α (J (eZ.symm x))) hy₀).trans (key₂ y₀))))

/-- **Descent of sections from exactness of the Amitsur sequence.** Let `F` be a quasi-coherent
`𝒪_S`-module and `f : T' ⟶ T` a morphism of affine `S`-schemes. Write `A = Γ(T, 𝒪)`,
`A' = Γ(T', 𝒪)` and `M = Γ(T, h^* F)`. If `m ↦ 1 ⊗ m : M → A' ⊗[A] M` is injective and the
Amitsur sequence `M → A' ⊗[A] M → A' ⊗[A] (A' ⊗[A] M)` is exact, then the presheaf
`(T, h) ↦ Γ(T, h^* F)` underlying `bigPresheaf F` satisfies the sheaf condition for the single
morphism `f`. No flatness of `f` is assumed. -/
theorem isSheafFor_bigPresheaf_singleton_of_injective_of_exact {T T' : Over S} (f : T' ⟶ T)
    [IsAffine T.left] [IsAffine T'.left] :
    letI := f.left.appTop.hom.toAlgebra
    Function.Injective
        (TensorProduct.mk Γ(T.left, ⊤) Γ(T'.left, ⊤) Γ((pullback T.hom).obj F, ⊤) 1) →
      Function.Exact
        (TensorProduct.mk Γ(T.left, ⊤) Γ(T'.left, ⊤) Γ((pullback T.hom).obj F, ⊤) 1)
        (TauCeti.Amitsur.d₀ Γ(T'.left, ⊤) Γ((pullback T.hom).obj F, ⊤)) →
      Presieve.IsSheafFor (F.bigPresheaf.presheaf ⋙ CategoryTheory.forget AddCommGrpCat)
        (.singleton f) := by
  algebraize [f.left.appTop.hom]
  intro hinj hex
  let A := Γ(T.left, ⊤)
  let A' := Γ(T'.left, ⊤)
  let M := Γ((pullback T.hom).obj F, ⊤)
  obtain ⟨Z, _, g₁, g₂, κ, hg, hκ₁, hκ₂⟩ := exists_affine_pair_comp_eq f
  have hamitsur := amitsur_d₀_eq_zero_of_bigSectionsRestrict_eq F f g₁ g₂ hg κ hκ₁ hκ₂
  let e := bigSectionsBaseChange F f
  have he (m : M) : e ((1 : A') ⊗ₜ[A] m) = bigSectionsRestrict F f m :=
    bigSectionsBaseChange_one_tmul F f m
  rw [Presieve.isSheafFor_singleton]
  intro x hx
  obtain ⟨y, rfl⟩ := e.surjective x
  -- Compatibility on `Z` places `y` in the kernel of the Amitsur differential, so `y = 1 ⊗ m`.
  let y' : A' ⊗[A] M := y
  obtain ⟨m, hm⟩ := (hex y').mp (hamitsur y (hx g₁ g₂ hg))
  have hxm : bigSectionsRestrict F f m = e y := (he m).symm.trans (congrArg e hm)
  exact ⟨m, hxm, fun (m' : M) hm' ↦
    hinj (e.injective ((he m').trans ((hm'.trans hxm.symm).trans (he m).symm)))⟩

end Amitsur

/-! ### V-covers of perfect affine schemes -/

section VCover

variable {S : Scheme.{u}} (F : S.Modules) [F.IsQuasicoherent]

/-- **Descent of sections along a v-cover of a perfect affine scheme.** Let `F` be a
quasi-coherent `𝒪_S`-module and `f : T' ⟶ T` a morphism of affine `S`-schemes, with `T` perfect
and `T'` reduced, which induces a v-cover `Γ(T, 𝒪) ⟶ Γ(T', 𝒪)`. If the sections of the pullback of
`F` to `T` are flat over `Γ(T, 𝒪)`, then the presheaf `(T, h) ↦ Γ(T, h^* F)` underlying
`bigPresheaf F` satisfies the sheaf condition for the single morphism `f`. -/
theorem isSheafFor_bigPresheaf_singleton_of_isVCover {T T' : Over S} (f : T' ⟶ T)
    [IsAffine T.left] [IsAffine T'.left] (p : ℕ) [Fact p.Prime] [IsPerfect T.left p]
    [IsReduced T'.left] (hf : f.left.appTop.hom.IsVCover)
    [Module.Flat Γ(T.left, ⊤) Γ((pullback T.hom).obj F, ⊤)] :
    Presieve.IsSheafFor (F.bigPresheaf.presheaf ⋙ CategoryTheory.forget AddCommGrpCat)
      (.singleton f) := by
  algebraize [f.left.appTop.hom]
  let A := Γ(T.left, ⊤)
  let A' := Γ(T'.left, ⊤)
  let M := Γ((pullback T.hom).obj F, ⊤)
  have hf' : (algebraMap A A').IsVCover := hf
  have hp : (p : A) = 0 := IsPerfect.natCast_eq_zero
  refine isSheafFor_bigPresheaf_singleton_of_injective_of_exact F f (fun m m' h ↦ ?_)
    (hf'.exact_mk_one_amitsur_d₀_of_perfectRing p M hp)
  exact hf'.injective_mk_flip_one_of_perfectRing p M hp
    (congrArg (TensorProduct.comm A A' M) h)

end VCover

/-- **Descent of sections along the spectrum of a v-cover of a perfect ring.** Let `φ : A ⟶ B`
be a v-cover of rings with `A` perfect of characteristic `p` and `B` reduced, and let `N` be a
quasi-coherent module on `Spec A` whose module of global sections is flat. Then the presheaf
`(T, h) ↦ Γ(T, h^* N)` on `Over (Spec A)` satisfies the sheaf condition for
`Spec φ : Spec B ⟶ Spec A`. -/
theorem isSheafFor_bigPresheaf_singleton_specMap_of_isVCover {A B : CommRingCat.{u}} (φ : A ⟶ B)
    (p : ℕ) [Fact p.Prime] [PerfectRing A p] (hA : (p : A) = 0) [_root_.IsReduced B]
    (hφ : φ.hom.IsVCover) (N : (Spec A).Modules) [N.IsQuasicoherent]
    [Module.Flat Γ(Spec A, ⊤) Γ(N, ⊤)] :
    Presieve.IsSheafFor (N.bigPresheaf.presheaf ⋙ CategoryTheory.forget AddCommGrpCat)
      (.singleton (Over.homMk (Spec.map φ) : Over.mk (Spec.map φ) ⟶ Over.mk (𝟙 (Spec A)))) := by
  let T₀ : Over (Spec A) := Over.mk (𝟙 (Spec A))
  let T₁ : Over (Spec A) := Over.mk (Spec.map φ)
  let π : T₁ ⟶ T₀ := Over.homMk (Spec.map φ)
  have : IsAffine T₀.left := inferInstanceAs (IsAffine (Spec A))
  have : IsAffine T₁.left := inferInstanceAs (IsAffine (Spec B))
  have : IsPerfect T₀.left p := (isPerfect_Spec_iff A).2 ⟨hA, inferInstance⟩
  have : IsReduced T₁.left := inferInstanceAs (IsReduced (Spec B))
  -- The ring map induced by `Spec φ` on global functions is `φ` up to isomorphisms.
  have hφ' : ((Spec.map φ).appTop ≫ (ΓSpecIso B).hom).hom.IsVCover := by
    rw [ΓSpecIso_naturality]
    exact (RingHom.IsVCover.respectsIso.cancel_left_isIso (ΓSpecIso A).hom φ).2 hφ
  have hπ : π.left.appTop.hom.IsVCover :=
    (RingHom.IsVCover.respectsIso.cancel_right_isIso (Spec.map φ).appTop (ΓSpecIso B).hom).1 hφ'
  -- The sections of the pullback of `N` along the identity are those of `N`.
  let e : Γ((pullback T₀.hom).obj N, ⊤) ≃ₗ[Γ(Spec A, ⊤)] Γ(N, ⊤) :=
    sectionsLinearEquiv ((pullbackId (Spec A)).app N) ⊤
  have : Module.Flat Γ(T₀.left, ⊤) Γ((pullback T₀.hom).obj N, ⊤) :=
    (Module.Flat.of_linearEquiv e :)
  exact isSheafFor_bigPresheaf_singleton_of_isVCover N π p hπ

/-- **Morphisms into a quasi-coherent module with flat sections descend along v-covers of perfect
rings.** Let `φ : A ⟶ B` be a v-cover of rings with `A` perfect of characteristic `p` and `B`
reduced, and let `M`, `N` be quasi-coherent modules on `Spec A` with the module of global sections
of `N` flat. Then a morphism `h` between the pullbacks of `M` and `N` to `Spec B` whose pullbacks
along any two morphisms `Z ⟶ Spec B` of `Spec A`-schemes agree is the pullback of a unique
morphism `M ⟶ N`. -/
theorem existsUnique_pullback_map_eq_of_isVCover {A B : CommRingCat.{u}} (φ : A ⟶ B)
    (p : ℕ) [Fact p.Prime] [PerfectRing A p] (hA : (p : A) = 0) [_root_.IsReduced B]
    (hφ : φ.hom.IsVCover) {M N : (Spec A).Modules} [M.IsQuasicoherent] [N.IsQuasicoherent]
    [Module.Flat Γ(Spec A, ⊤) Γ(N, ⊤)]
    (h : (pullback (Spec.map φ)).obj M ⟶ (pullback (Spec.map φ)).obj N)
    (hh : ∀ ⦃Z : Over (Spec A)⦄ (g₁ g₂ : Z ⟶ Over.mk (Spec.map φ)),
      pullHom (F := modulesPseudofunctor) (M₁ := M) (M₂ := N) (f₁ := Spec.map φ)
          (f₂ := Spec.map φ) h g₁.left Z.hom Z.hom (Over.w g₁) (Over.w g₁) =
        pullHom (F := modulesPseudofunctor) (M₁ := M) (M₂ := N) (f₁ := Spec.map φ)
          (f₂ := Spec.map φ) h g₂.left Z.hom Z.hom (Over.w g₂) (Over.w g₂)) :
    ∃! ψ : M ⟶ N, (pullback (Spec.map φ)).map ψ = h :=
  existsUnique_pullback_map_eq_of_isSheafFor_singleton (Spec.map φ)
    (isSheafFor_bigPresheaf_singleton_specMap_of_isVCover φ p hA hφ N) h hh

end AlgebraicGeometry.Scheme.Modules
