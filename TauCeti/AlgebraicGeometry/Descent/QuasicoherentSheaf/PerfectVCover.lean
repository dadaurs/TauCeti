/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Descent.QuasicoherentSheaf.Sections
public import TauCeti.AlgebraicGeometry.Frobenius.Perfect
public import TauCeti.AlgebraicGeometry.Sites.Big.FaithfullyFlat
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

* Let `f : T' ⟶ T` be a morphism of affine `S`-schemes that induces a v-cover on global
  functions, with `T` perfect and `T'` reduced. If the sections of the pullback of `F` to `T`
  are flat, then `F^a` satisfies the sheaf condition for `f`
  (`AlgebraicGeometry.Scheme.Modules.isSheafFor_bigPresheaf_singleton_of_isVCover`). With
  `R = Γ(T, 𝒪)`, `R' = Γ(T', 𝒪)` and `P = Γ(T, h^* F)`, the sections of `F^a` over `T'` are
  `R' ⊗[R] P`, and the sheaf condition is the exactness of
  `0 → P → P ⊗[R] R' → P ⊗[R] (R' ⊗[R] R')`, proved in
  `TauCeti.RingTheory.Perfect.VCoverDescent`. The comparison of the sheaf condition with this
  sequence, through an affine scheme `Z` with global functions `R' ⊗[R] R'`, follows the
  faithfully flat case
  `AlgebraicGeometry.Scheme.Modules.isSheafFor_bigPresheaf_singleton_of_flat_of_surjective`.
* For quasi-coherent modules `M` and `N` on `Spec A` with the global sections of `N` flat, a
  morphism between the pullbacks of `M` and `N` to `Spec B` whose two pullbacks to every
  `Spec A`-scheme over `Spec B` agree is the pullback of a unique morphism `M ⟶ N`
  (`AlgebraicGeometry.Scheme.Modules.existsUnique_pullback_map_eq_of_isVCover`). This follows
  from the first point by `TauCeti.AlgebraicGeometry.Descent.QuasicoherentSheaf.Sections`.

The flatness hypothesis cannot be dropped: for a module `N` that is not flat the unit
`N → N ⊗[A] B` need not be injective, so the pseudofunctor of quasi-coherent modules does not
satisfy descent of morphisms along v-covers of perfect rings.

## Main results

* `AlgebraicGeometry.Scheme.Modules.isSheafFor_bigPresheaf_singleton_of_isVCover`: descent of
  sections along a v-cover of a perfect affine scheme by a reduced affine scheme.
* `AlgebraicGeometry.Scheme.Modules.isSheafFor_bigPresheaf_singleton_specMap_of_isVCover`: the
  case of a module on `Spec A` and the morphism `Spec B ⟶ Spec A`.
* `AlgebraicGeometry.Scheme.Modules.existsUnique_pullback_map_eq_of_isVCover`: descent of
  morphisms into a quasi-coherent module with flat global sections.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Theorem 4.1 (i), in degree zero.
-/

public section

universe u

open CategoryTheory Limits Opposite TensorProduct
open scoped ChangeOfRings

namespace AlgebraicGeometry.Scheme.Modules

open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Descent
  Pseudofunctor.LocallyDiscreteOpToCat

/-- Let `q : R →+* C` be a ring homomorphism, `D` an `R`-algebra and `κ : C →+* D` a ring
homomorphism with `κ ∘ q` the structure map of `D`. Then `c ⊗ m ↦ m ⊗ κ c` is a well defined
additive map from the extension of scalars of an `R`-module `M` along `q` to `M ⊗[R] D`. -/
private theorem exists_addMonoidHom_extendScalars_tmul {R C D M : Type u} [CommRing R]
    [CommRing C] [CommRing D] [Algebra R D] [AddCommGroup M] [Module R M] (q : R →+* C)
    (κ : C →+* D) (hκ : ∀ r, κ (q r) = algebraMap R D r) :
    ∃ J : (ModuleCat.extendScalars q).obj (.of R M) →+ M ⊗[R] D,
      ∀ (c : C) (m : M), J (c ⊗ₜ[R, q] m) = m ⊗ₜ[R] κ c := by
  algebraize [q]
  let κ' : C →ₐ[R] D := { κ with commutes' := hκ }
  exact ⟨((TensorProduct.comm R D M).toLinearMap ∘ₗ κ'.toLinearMap.rTensor M).toAddMonoidHom,
    fun _ _ ↦ rfl⟩

section Sections

variable {S : Scheme.{u}} (F : S.Modules) [F.IsQuasicoherent]

/-- If two maps `g₁`, `g₂ : Z ⟶ T'` of affine `S`-schemes agree after composing with
`f : T' ⟶ T`, and the global sections of `Z` are identified by `κ` with
`Γ(T', 𝒪) ⊗[Γ(T, 𝒪)] Γ(T', 𝒪)` so that `g₁`, `g₂` induce the two inclusions, then a section `y`
of `Γ(T', 𝒪) ⊗[Γ(T, 𝒪)] Γ(T, h^* F)` with equal restrictions along `g₁` and `g₂` has the same
image under the two coprojections to `Γ(T, h^* F) ⊗[Γ(T, 𝒪)] (Γ(T', 𝒪) ⊗[Γ(T, 𝒪)] Γ(T', 𝒪))`. -/
private theorem lTensor_includeLeft_eq_of_bigSectionsRestrict_eq {T T' Z : Over S}
    (f : T' ⟶ T) [IsAffine T.left] [IsAffine T'.left] [IsAffine Z.left] (g₁ g₂ : Z ⟶ T')
    (hg : g₁ ≫ f = g₂ ≫ f) :
    letI := f.left.appTop.hom.toAlgebra
    ∀ (κ : Γ(Z.left, ⊤) →+* Γ(T'.left, ⊤) ⊗[Γ(T.left, ⊤)] Γ(T'.left, ⊤)),
      (∀ a, κ (g₁.left.appTop a) = a ⊗ₜ 1) → (∀ a, κ (g₂.left.appTop a) = 1 ⊗ₜ a) →
      ∀ y : (ModuleCat.extendScalars f.left.appTop.hom).obj
          (.of Γ(T.left, ⊤) Γ((pullback T.hom).obj F, ⊤)),
        bigSectionsRestrict F g₁ (bigSectionsBaseChange F f y) =
          bigSectionsRestrict F g₂ (bigSectionsBaseChange F f y) →
        (Algebra.TensorProduct.includeLeft :
              Γ(T'.left, ⊤) →ₐ[Γ(T.left, ⊤)] _).toLinearMap.lTensor Γ((pullback T.hom).obj F, ⊤)
            (TensorProduct.comm Γ(T.left, ⊤) Γ(T'.left, ⊤) Γ((pullback T.hom).obj F, ⊤) y) =
          (Algebra.TensorProduct.includeRight :
              Γ(T'.left, ⊤) →ₐ[Γ(T.left, ⊤)] _).toLinearMap.lTensor Γ((pullback T.hom).obj F, ⊤)
            (TensorProduct.comm Γ(T.left, ⊤) Γ(T'.left, ⊤) Γ((pullback T.hom).obj F, ⊤) y) := by
  algebraize [f.left.appTop.hom]
  intro κ hκ₁ hκ₂ y₀ hy₀
  let A := Γ(T.left, ⊤)
  let A' := Γ(T'.left, ⊤)
  let M := Γ((pullback T.hom).obj F, ⊤)
  -- Sections over `T'` and over `Z` are scalar extensions of `M`. The map `J` reads sections over
  -- `Z`, that is `Γ(Z, 𝒪) ⊗_A M`, in `M ⊗_A (A' ⊗_A A')`.
  let e := bigSectionsBaseChange F f
  let eZ := bigSectionsBaseChange F (g₁ ≫ f)
  obtain ⟨J, hJ⟩ := exists_addMonoidHom_extendScalars_tmul (M := M) (g₁ ≫ f).left.appTop.hom κ
    fun r ↦ (hκ₁ (f.left.appTop r)).trans
      (Algebra.TensorProduct.algebraMap_apply (R := A) (A := A') (B := A') r).symm
  -- Restriction along `g ∈ {g₁, g₂}`, read through `e`, `eZ` and `J`, is the corresponding
  -- coprojection `L`.
  have key (g : Z ⟶ T') (hgf : g ≫ f = g₁ ≫ f) (L : A' →ₗ[A] A' ⊗[A] A')
      (hL : ∀ a : A', κ (g.left.appTop a) = L a)
      (y : (ModuleCat.extendScalars f.left.appTop.hom).obj (.of A M)) :
      J (eZ.symm (bigSectionsRestrict F g (e y))) =
        L.lTensor M (TensorProduct.comm A A' M y) := by
    induction y using TensorProduct.inductionOn with
    | tmul a m =>
      have h := (bigSectionsRestrict_bigSectionsBaseChange_tmul F g f a m).trans
        ((congrArg (_ • bigSectionsRestrict F · m) hgf).trans
          (bigSectionsBaseChange_tmul F (g₁ ≫ f) _ m).symm)
      exact ((congrArg (fun x ↦ J (eZ.symm x)) h).trans
        ((congrArg J (eZ.symm_apply_apply _)).trans (hJ _ m))).trans
          (congrArg (m ⊗ₜ[A] ·) (hL a))
    | add y y' hy hy' =>
      refine ((congrArg (fun x ↦ J (eZ.symm (bigSectionsRestrict F g x))) (e.map_add y y')).trans
        ?_).trans (congrArg (L.lTensor M) (map_add _ y y')).symm
      rw [map_add, map_add, map_add, hy, hy']
      exact (map_add _ _ _).symm
  have key₁ := key g₁ rfl Algebra.TensorProduct.includeLeft.toLinearMap hκ₁ y₀
  have key₂ := key g₂ hg.symm Algebra.TensorProduct.includeRight.toLinearMap hκ₂ y₀
  exact key₁.symm.trans ((congrArg (fun x ↦ J (eZ.symm x)) hy₀).trans key₂)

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
  obtain ⟨Z, _, g₁, g₂, κ, hg, hκ₁, hκ₂⟩ := exists_affine_pair_comp_eq f
  have hkey := lTensor_includeLeft_eq_of_bigSectionsRestrict_eq F f g₁ g₂ hg κ hκ₁ hκ₂
  let e := bigSectionsBaseChange F f
  have he (m : M) : bigSectionsRestrict F f m =
      e ((TensorProduct.comm A A' M).symm (m ⊗ₜ[A] (1 : A'))) :=
    (bigSectionsBaseChange_one_tmul F f m).symm
  rw [Presieve.isSheafFor_singleton]
  intro x hx
  obtain ⟨y, rfl⟩ := e.surjective x
  -- Compatibility on `Z` makes the two coprojections agree on `y`, so `y` comes from `M`.
  obtain ⟨m, hm⟩ := (hf'.lTensor_includeLeft_eq_lTensor_includeRight_iff p M hp).1
    (hkey y (hx g₁ g₂ hg))
  have hxm : bigSectionsRestrict F f m = e y :=
    (he m).trans (congrArg e ((LinearEquiv.symm_apply_eq _).2 hm))
  refine ⟨m, hxm, fun (m' : M) hm' ↦ ?_⟩
  have h₁ : e ((TensorProduct.comm A A' M).symm (m' ⊗ₜ[A] (1 : A'))) =
      e ((TensorProduct.comm A A' M).symm (m ⊗ₜ[A] (1 : A'))) :=
    (he m').symm.trans ((hm'.trans hxm.symm).trans (he m))
  exact hf'.injective_mk_flip_one_of_perfectRing p M hp
    ((TensorProduct.comm A A' M).symm.injective (e.injective h₁))

end Sections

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
