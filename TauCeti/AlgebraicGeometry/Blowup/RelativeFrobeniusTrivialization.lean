/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Blowup.FrobeniusTrivialization
public import TauCeti.AlgebraicGeometry.LineBundle.RelativelyAmple
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Pullback

/-!
# Trivializing a vector bundle on the perfection near a relatively ample divisor

Let `S` be a locally Noetherian scheme, `f : X ⟶ S` a proper morphism, and `J` an effective
Cartier ideal sheaf on `X` whose class is relatively ample for `f`, with `D = V(J)` the divisor
it cuts out. The model case is the blowup of `S` in an ideal sheaf `𝓘`, with `J` the ideal of
the exceptional divisor: the blowup is proper
(`AlgebraicGeometry.Scheme.IdealSheafData.isProper_blowupToBase_of_isLocallyNoetherian`), the
exceptional ideal is effective Cartier
(`AlgebraicGeometry.Scheme.IdealSheafData.isEffectiveCartier_comap_blowupToBase`) with relatively
ample class
(`AlgebraicGeometry.Scheme.IdealSheafData.isRelativelyAmple_comap_blowupToBase_iff`), and the
fibre of every point of the centre `V(𝓘)` lies in the exceptional divisor.

Suppose that `X` has characteristic `p`, and let `E'` be a vector bundle on the perfection of `X`
with a trivialization `φ'` on the perfection of `D`. When `S` is the spectrum of a Noetherian
ring, `φ'⁻¹` is the restriction of a morphism `σ' : 𝒪^I ⟶ E'` out of a free sheaf, and `σ'` is an
isomorphism over an open subset of `S` containing every point whose fibre in `X` lies in `D`
(`AlgebraicGeometry.Scheme.IdealSheafData.exists_pullbackFreeHom_perfection_eq_and_isIso`). Over
a general base such a `σ'` need not exist on all of `X`. This file proves the relative form: the
same statement over every affine open `V` of `S`, for vector bundles on the perfection of
`f⁻¹(V)` and points of `V`. It is the form used to descend vector bundles on perfections along a
blowup: a bundle on the perfection of the blowup that is glued to a bundle on the perfection of
the centre is trivialized on the exceptional divisor only over the opens of the base where the
bundle on the centre is trivial.

The restriction `f⁻¹(V) ⟶ V ≅ Spec Γ(S, V)` of `f` is proper over a Noetherian ring. The
restriction of `J` to `f⁻¹(V)` is an effective Cartier ideal sheaf, since open immersions are
flat, and its class is ample by the definition of relative ampleness. The fibres of the
restriction are fibres of `f`. So the statement over `Spec Γ(S, V)` applies, and the open subset
of `Spec Γ(S, V)` it provides is an open subset of `V`.

## Main statement

* `exists_pullbackFreeHom_perfection_eq_and_isIso_of_isAffineOpen`, in the namespace
  `AlgebraicGeometry.Scheme.IdealSheafData`: the extension of a trivialization over an affine
  open of the base.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*,
  Invent. Math. 209 (2017), Section 4, for descent of vector bundles on perfect schemes.
-/

public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf Scheme.Modules

/-- **Trivializing a bundle on the perfection near a relatively ample divisor.** Let `S` be a
locally Noetherian scheme, `f : X ⟶ S` a proper morphism, `J` an effective Cartier ideal sheaf on
`X` whose class is relatively ample for `f`, and `V` an affine open of `S` over which `X` has
characteristic `p`. Write `J_V` for the restriction of `J` to `f⁻¹(V)` and `D_V = V(J_V)`. Let
`E'` be a finite locally free sheaf on the perfection of `f⁻¹(V)` and `φ'` a trivialization of
its restriction to the perfection of `D_V`. Then there are a morphism `σ' : 𝒪^I ⟶ E'` on the
perfection of `f⁻¹(V)` and an open subset `U` of `S` such that

* the restriction of `σ'` to the perfection of `D_V` is `φ'⁻¹`;
* `U` contains every point of `V` whose fibre in `X` lies in `V(J)`;
* the pullback of `σ'` along every morphism to the perfection of `f⁻¹(V)` lying over `U` is an
  isomorphism. -/
theorem exists_pullbackFreeHom_perfection_eq_and_isIso_of_isAffineOpen {X S : Scheme.{u}}
    (f : X ⟶ S) [IsProper f] [IsLocallyNoetherian S] {J : X.IdealSheafData}
    (hJ : J.IsEffectiveCartier)
    (hA : (LineBundleClass.mk hJ.toInvertibleSheaf).IsRelativelyAmple f)
    {V : S.Opens} (hV : IsAffineOpen V) {p : ℕ} [Fact p.Prime]
    (hX : (p : Γ((f ⁻¹ᵁ V).toScheme, ⊤)) = 0)
    (E' : FiniteLocallyFreeSheaf ((f ⁻¹ᵁ V).toScheme.perfection p hX)) (I : Type u) [Finite I]
    (φ' : (Scheme.Modules.pullback ((J.comap (f ⁻¹ᵁ V).ι).subschemeι.perfection p
        (natCast_eq_zero_of_hom (J.comap (f ⁻¹ᵁ V).ι).subschemeι hX) hX)).obj E'.obj ≅
      (free ((J.comap (f ⁻¹ᵁ V).ι).subscheme.perfection p
        (natCast_eq_zero_of_hom (J.comap (f ⁻¹ᵁ V).ι).subschemeι hX)) I).obj) :
    ∃ (σ' : (free ((f ⁻¹ᵁ V).toScheme.perfection p hX) I).obj ⟶ E'.obj) (U : S.Opens),
      pullbackFreeHom ((J.comap (f ⁻¹ᵁ V).ι).subschemeι.perfection p
        (natCast_eq_zero_of_hom (J.comap (f ⁻¹ᵁ V).ι).subschemeι hX) hX) σ' = φ'.inv ∧
      (∀ s ∈ V, f ⁻¹' {s} ⊆ J.support → s ∈ U) ∧
      ∀ (T : Scheme.{u}) (g : T ⟶ (f ⁻¹ᵁ V).toScheme.perfection p hX),
        Set.range (g ≫ (f ⁻¹ᵁ V).toScheme.fromPerfection p hX ≫ (f ⁻¹ᵁ V).ι ≫ f) ⊆ U →
          IsIso ((Scheme.Modules.pullback g).map σ') := by
  have : IsNoetherianRing Γ(S, V) := IsLocallyNoetherian.component_noetherian ⟨V, hV⟩
  have hJV : (J.comap (f ⁻¹ᵁ V).ι).IsEffectiveCartier := hJ.comap (f ⁻¹ᵁ V).ι
  -- The statement over `Spec Γ(S, V)`, for the restriction of `f` over `V`.
  obtain ⟨σ', U', hσ', hU', hiso⟩ := exists_pullbackFreeHom_perfection_eq_and_isIso
    (f ∣_ V ≫ hV.isoSpec.hom) hJV
    (hJ.pullback_mk_toInvertibleSheaf hJV ▸ hA.isAmple_pullback V hV) hX E' I φ'
  refine ⟨σ', V.ι ''ᵁ (hV.isoSpec.hom ⁻¹ᵁ U'), hσ', fun s hs hfib ↦ ?_, fun T g hg ↦ ?_⟩
  · -- A fibre of the restriction of `f` over `V` is a fibre of `f`.
    rw [← SetLike.mem_coe, Scheme.Hom.coe_image]
    refine ⟨⟨s, hs⟩, hU' _ fun x hx ↦ ?_, V.ι_apply ⟨s, hs⟩⟩
    have hfx : (f ∣_ V) x = ⟨s, hs⟩ :=
      hV.isoSpec.hom.injective (by rw [← Scheme.Hom.comp_apply]; exact hx)
    rw [support_comap, Closeds.coe_preimage, Set.mem_preimage]
    refine hfib ?_
    rw [Set.mem_preimage, ← Scheme.Hom.comp_apply, ← morphismRestrict_ι, Scheme.Hom.comp_apply,
      hfx]
    exact Set.mem_singleton_iff.mpr (V.ι_apply ⟨s, hs⟩)
  · -- A morphism lying over the open subset of `S` lies over the open subset of `Spec Γ(S, V)`.
    rw [Scheme.Hom.coe_image] at hg
    refine hiso T g ?_
    rintro _ ⟨t, rfl⟩
    obtain ⟨v, hv, hvt⟩ := hg ⟨t, rfl⟩
    have hv' : v = (f ∣_ V) ((f ⁻¹ᵁ V).toScheme.fromPerfection p hX (g t)) :=
      V.ι.injective (by
        rw [← Scheme.Hom.comp_apply, morphismRestrict_ι]
        simpa only [Scheme.Hom.comp_apply] using hvt)
    simp only [Scheme.Hom.comp_apply]
    exact hv' ▸ hv

end AlgebraicGeometry.Scheme.IdealSheafData
