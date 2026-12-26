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
  (`AlgebraicGeometry.Scheme.Modules.isSheafFor_bigPresheaf_singleton_of_injective_of_exact`).
  Neither `f` nor `P` is assumed flat.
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

open CategoryTheory Limits Opposite

namespace AlgebraicGeometry.Scheme.Modules

open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Descent
  Pseudofunctor.LocallyDiscreteOpToCat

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
  refine isSheafFor_bigPresheaf_singleton_of_injective_of_exact F f (fun m m' h ↦ ?_)
    (hf'.exact_mk_one_amitsur_d₀_of_perfectRing p M)
  exact hf'.injective_mk_flip_one_of_perfectRing p M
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
