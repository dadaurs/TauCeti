/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

import Batteries.Linter
import TauCeti.AlgebraicGeometry.Grassmannian.Relative.Classified

/-!
# Points of the relative Grassmannian on affine schemes

Let `E` be a quasi-coherent sheaf on a scheme `X` and `G(k, E)` the relative Grassmannian of finite
locally free quotients of `E` of rank `k`. For a morphism `g : T ⟶ X` with `T` affine, a morphism
`T ⟶ G(k, E)` over `g` classifies a quotient of `g^* E`, which is determined by the kernel on global
sections. This file shows that every submodule of `Γ(g^* E, T)` whose quotient is finite projective
of constant rank `k` arises from a unique such morphism. So the points of `G(k, E)` on affine
schemes are described by modules, without a choice of quotient sheaves.

## Main declarations

* `AlgebraicGeometry.Scheme.Modules.existsUnique_grassmannianSectionPoint_top_eq`: sections of
  `G(k, E) ⟶ X` for affine `X`.
* `AlgebraicGeometry.Scheme.Hom.existsUnique_ker_appₗ_grassmannianClassifiedQuotientπ_eq`:
  morphisms `T ⟶ G(k, E)` over `g : T ⟶ X` for affine `T`.

## References

* A. Grothendieck, J. Dieudonné, *Éléments de géométrie algébrique I* (Springer, 1971), 9.7.
* [The Stacks Project, Tag 089R](https://stacks.math.columbia.edu/tag/089R), for the quotient
  convention for Grassmannians.
-/

section

universe u

open CategoryTheory

namespace AlgebraicGeometry.Scheme

variable {X T : Scheme.{u}} (E : X.Modules) [E.IsQuasicoherent] {k : ℕ}

/-- For an affine scheme `X`, every point `P` of the Grassmannian of the `Γ(X, ⊤)`-module `Γ(E, ⊤)`
is the point over the affine open `⊤` classified by a unique section of `G(k, E) ⟶ X`. -/
theorem Modules.existsUnique_grassmannianSectionPoint_top_eq [IsAffine X]
    (P : Module.Grassmannian Γ(X, ⊤) Γ(E, ⊤) k) :
    ∃! s : X ⟶ Modules.grassmannian E k, ∃ hs : s ≫ Modules.grassmannianToBase E k = 𝟙 X,
      Modules.grassmannianSectionPoint s hs ⟨⊤, isAffineOpen_top X⟩ = P := by
  let U : X.affineOpens := ⟨⊤, isAffineOpen_top X⟩
  have : IsIso U.property.fromSpec := by
    rw [IsAffineOpen.fromSpec_top]
    infer_instance
  -- The section is the inverse of `Spec Γ(X, ⊤) ⟶ X` followed by the morphism classifying `P`.
  let c := Module.Grassmannian.toSchemeHom (P.baseChange Γ(X, U.val)) ≫ Modules.grassmannianι E k U
  have hc : c ≫ Modules.grassmannianToBase E k = U.property.fromSpec := by
    rw [Category.assoc, Modules.grassmannianι_toBase,
      Module.Grassmannian.toSchemeHom_toSpec_assoc]
    exact (congrArg (· ≫ U.property.fromSpec) (Spec.map_id _)).trans (Category.id_comp _)
  refine ⟨inv U.property.fromSpec ≫ c, ⟨?_, ?_⟩, ?_⟩
  · rw [Category.assoc, hc, IsIso.inv_hom_id]
  · rw [Modules.grassmannianSectionPoint_eq_iff, IsIso.hom_inv_id_assoc]
  · rintro s ⟨hs, h⟩
    exact (IsIso.eq_inv_comp _).mpr ((Modules.grassmannianSectionPoint_eq_iff s hs U P).mp h).symm

/-- **Points of the relative Grassmannian on affine schemes.** Let `g : T ⟶ X` be a morphism with
`T` affine. Every point `P` of the Grassmannian of the `Γ(T, ⊤)`-module `Γ(g^* E, ⊤)` is the kernel
on global sections of the quotient of `g^* E` classified by a unique morphism `T ⟶ G(k, E)` over
`g`. -/
theorem Hom.existsUnique_ker_appₗ_grassmannianClassifiedQuotientπ_eq [IsAffine T] (g : T ⟶ X)
    (P : Module.Grassmannian Γ(T, ⊤) Γ((Modules.pullback g).obj E, ⊤) k) :
    ∃! f : T ⟶ Modules.grassmannian E k, ∃ hf : f ≫ Modules.grassmannianToBase E k = g,
      LinearMap.ker ((g.grassmannianClassifiedQuotientπ f hf).appₗ ⊤) = P.toSubmodule := by
  -- Morphisms `T ⟶ G(k, E)` over `g` are the sections of `G(k, g^* E) ⟶ T`.
  obtain ⟨s, ⟨hs, hP⟩, h⟩ := Modules.existsUnique_grassmannianSectionPoint_top_eq _ P
  have key (f : T ⟶ Modules.grassmannian E k) (hf : f ≫ Modules.grassmannianToBase E k = g) :
      LinearMap.ker ((g.grassmannianClassifiedQuotientπ f hf).appₗ ⊤) =
        (Modules.grassmannianSectionPoint (g.grassmannianPullbackSection f hf)
          (g.grassmannianPullbackSection_toBase f hf) ⟨⊤, isAffineOpen_top T⟩).toSubmodule :=
    g.ker_appₗ_grassmannianClassifiedQuotientπ f hf ⟨⊤, isAffineOpen_top T⟩
  have hs' : (s ≫ g.pullbackGrassmannianHom E k) ≫ Modules.grassmannianToBase E k = g := by
    rw [Category.assoc, ← (g.isPullback_pullbackGrassmannianHom E k).w, reassoc_of% hs]
  refine ⟨s ≫ g.pullbackGrassmannianHom E k, ⟨hs', ?_⟩, ?_⟩
  · have : g.grassmannianPullbackSection (s ≫ g.pullbackGrassmannianHom E k) hs' = s :=
      (g.isPullback_pullbackGrassmannianHom E k).hom_ext (by simp [hs]) (by simp)
    rw [key, ← hP]
    simp only [this]
  · rintro f ⟨hf, H⟩
    rw [← h (g.grassmannianPullbackSection f hf) ⟨g.grassmannianPullbackSection_toBase f hf,
      Module.Grassmannian.ext ((key f hf).symm.trans H)⟩,
      grassmannianPullbackSection_pullbackGrassmannianHom]

end AlgebraicGeometry.Scheme

#lint-
