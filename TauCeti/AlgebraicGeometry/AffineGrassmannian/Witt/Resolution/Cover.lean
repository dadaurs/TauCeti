/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.TypeUnion
public import TauCeti.AlgebraicGeometry.Frobenius.Perfect.Points
public import TauCeti.AlgebraicGeometry.Frobenius.Perfection.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Basic

import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Resolution.Local
import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Resolution.Projective

/-!
# Covers of unions of Schubert varieties by perfections of projective schemes

Let `S` be a set of types and `Gr_S` the union of the Witt vector Schubert varieties `Gr_{≤μ}` for
`μ ∈ S` (`TauCeti.AffineGrassmannian.wittTypeSubfunctor`). Its points over perfect fields are the
last lattices of the points of the Demazure resolutions of the types `μ ∈ S`, and the resolutions
are perfections of projective schemes over `𝔽_p`. So `Gr_S` is covered, at the points over perfect
fields, by perfections of projective schemes
(`TauCeti.AffineGrassmannian.exists_isProjectiveOver_cover_wittTypeSubfunctor`). This does not use
that `Gr_S` is a scheme itself, and is used in the proof that it is one for finite `S`.

## Main result

* `TauCeti.AffineGrassmannian.exists_isProjectiveOver_cover_wittTypeSubfunctor`: the cover.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Section 8.
-/

public section

open AlgebraicGeometry CategoryTheory

universe u

namespace TauCeti.AffineGrassmannian

variable (p : ℕ) [Fact p.Prime] {n : ℕ}

/-- **The union `Gr_S` of Schubert bounds is covered by perfections of projective schemes**, one for
each member of `S`: there are projective schemes `X μ` over `𝔽_p` and maps `η μ` from the functors
of points of their perfections to `Gr_S`, such that every point of `Gr_S` over a perfect field is in
the image of some `η μ`. -/
theorem exists_isProjectiveOver_cover_wittTypeSubfunctor (S : Set (Fin n → ℕ)) :
    ∃ (X : S → Scheme.{u}) (_ : ∀ μ, (X μ).Over (Spec (.of (Fp.{u} p))))
      (_ : ∀ μ, (X μ).IsProjectiveOver (Fp.{u} p)) (hX : ∀ μ, (p : Γ(X μ, ⊤)) = 0)
      (η : ∀ μ, perfectPoints p ((X μ).perfection p (hX μ)) ⟶ (wittTypeSubfunctor p n S).toFunctor),
      ∀ (K : PerfAlg.{u} p) (_ : IsField K.obj) (Λ : (wittTypeSubfunctor p n S).toFunctor.obj K),
        ∃ (μ : S) (x : (perfectPoints p ((X μ).perfection p (hX μ))).obj K),
          (η μ).app K x = Λ := by
  choose X hO hP hX e _ using exists_isProjectiveOver_iso_demazureResolution.{u} (n := n) p
  refine ⟨fun μ ↦ X μ, fun μ ↦ hO μ, fun μ ↦ hP μ, fun μ ↦ hX μ, fun μ ↦
    (e μ).inv ≫ Subfunctor.lift (demazureResolutionEnd μ.val) ?_, fun K hK Λ ↦ ?_⟩
  · rintro A _ ⟨c, rfl⟩
    exact wittTypeSubfunctor_mono (Set.singleton_subset_iff.mpr μ.property) A
      (demazureResolutionEnd_mem c)
  · obtain ⟨μ, hμ, c, hc⟩ := (mem_wittTypeSubfunctor_iff_exists_demazureResolutionEnd_eq hK).mp
      Λ.property
    refine ⟨⟨μ, hμ⟩, (e μ).hom.app K c, Subtype.ext (.trans ?_ hc)⟩
    exact congrArg ((demazureResolutionEnd μ).app K) ((e μ).hom_inv_id_app_apply K c)

end TauCeti.AffineGrassmannian
