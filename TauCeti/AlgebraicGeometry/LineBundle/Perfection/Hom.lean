/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Frobenius.Perfection.Lift
public import TauCeti.AlgebraicGeometry.LineBundle.Frobenius.Root
import TauCeti.AlgebraicGeometry.VectorBundle.IsoLocus
import TauCeti.AlgebraicGeometry.VectorBundle.Limit

/-!
# Morphisms of line bundles on the perfection

Let `X` be a quasi-compact quasi-separated scheme over `𝔽_p`, with structure morphism
`π : X^perf ⟶ X` of its perfection, and `L` and `M` line bundles on `X`. Morphisms `π^* L ⟶ π^* M`
come from `X` after a `p`-power: for every such `a` there are `n` and a morphism
`φ : L^{⊗ p ^ n} ⟶ M^{⊗ p ^ n}` with `π^* φ = a ^ (p ^ n)`, and `φ` can be chosen an isomorphism if
`a` is one. Two morphisms `L ⟶ M` agree on `X^perf` exactly when some of their `p ^ n`-th powers
agree.

This is the statement on the level of groupoids of line bundles behind the isomorphism
`Pic(X)[1/p] ≅ Pic(X^perf)`: it descends trivializations and isomorphisms themselves, and not only
the equality of classes of line bundles. In terms of pullbacks along the Frobenius instead of
powers, and for all finite locally free sheaves, it is
`AlgebraicGeometry.Scheme.exists_modulesPullHom_fromPerfectionStage_eq` and the results next to it;
the two forms are related by the isomorphism `(F^n)^* L ≅ L^{⊗ p ^ n}`.

The equality `π^* φ = a ^ (p ^ n)` is read through the canonical comparison
`π^* (L^{⊗ p ^ n}) ≅ (π^* L)^{⊗ p ^ n}`, `CategoryTheory.Functor.mapTensorPowIso`.

## Main results

* `AlgebraicGeometry.Scheme.Modules.exists_pullback_fromPerfection_map_comp_eq`: a `p ^ n`-th power
  of every morphism `π^* L ⟶ π^* M` comes from `X`.
* `AlgebraicGeometry.Scheme.Modules.exists_pullback_fromPerfection_mapIso_trans_eq`: the same for
  isomorphisms.
* `AlgebraicGeometry.Scheme.Modules.pullback_fromPerfection_map_eq_iff`: two morphisms agree on the
  perfection exactly when some of their `p ^ n`-th powers agree.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Lemma 3.5.
* The Stacks Project, [Tag 0EXB](https://stacks.math.columbia.edu/tag/0EXB).
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite

universe u

namespace AlgebraicGeometry.Scheme.Modules

noncomputable section

variable {X P : Scheme.{u}} {p : ℕ} [Fact p.Prime] {hX : (p : Γ(X, ⊤)) = 0} {L M : X.Modules}
  [SheafOfModules.isInvertible X L] [SheafOfModules.isInvertible X M]

/-- Let `f = g ≫ F^n` for the `n`-fold absolute Frobenius `F^n` of `X`. A morphism
`b : (F^n)^* L ⟶ (F^n)^* M` corresponds to a morphism `L^{⊗ p ^ n} ⟶ M^{⊗ p ^ n}`, whose pullback
along `f` is the `p ^ n`-th tensor power of the pullback `f^* L ⟶ f^* M` of `b` along `g`. -/
private lemma exists_pullback_map_comp_mapTensorPowIso_hom_eq {n : ℕ} {f g : P ⟶ X}
    (h : g ≫ X.iterateFrobenius p hX n = f)
    (b : (pullback (X.iterateFrobenius p hX n)).obj L ⟶
      (pullback (X.iterateFrobenius p hX n)).obj M) :
    let e := pullbackComp g (X.iterateFrobenius p hX n) ≪≫ pullbackCongr h
    ∃ φ : TauCeti.tensorPow L (p ^ n) ⟶ TauCeti.tensorPow M (p ^ n),
      (pullback f).map φ ≫ ((pullback f).mapTensorPowIso M (p ^ n)).hom =
        ((pullback f).mapTensorPowIso L (p ^ n)).hom ≫
          TauCeti.tensorPowMap (e.inv.app L ≫ (pullback g).map b ≫ e.hom.app M) (p ^ n) := by
  intro e
  refine ⟨(pullbackIterateFrobeniusIso hX L n).inv ≫ b ≫ (pullbackIterateFrobeniusIso hX M n).hom,
    (pullback_map_comp_mapTensorPowIso_hom hX L h _).trans ?_⟩
  have hL := pullback_map_pullbackIterateFrobeniusIso_hom_comp_pullbackFrobeniusRootIso_hom hX L h
  have hM := pullback_map_pullbackIterateFrobeniusIso_hom_comp_pullbackFrobeniusRootIso_hom hX M h
  have hL' : (pullbackFrobeniusRootIso hX L h).inv ≫
      (pullback g).map (pullbackIterateFrobeniusIso hX L n).inv = e.inv.app L := by
    rw [← cancel_epi (e.hom.app L), Iso.hom_inv_id_app, ← hL, Category.assoc,
      Iso.hom_inv_id_assoc, ← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id]
    -- The values of a composite of pullback functors are iterated pullbacks by definition.
    rfl
  rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc, hM, reassoc_of% hL']

/-- **Morphisms of line bundles on the perfection descend after a `p`-power.** Let `L` and `M` be
line bundles on a quasi-compact quasi-separated scheme `X` over `𝔽_p`. For every morphism `a`
between their pullbacks to `X^perf`, some tensor power `a ^ (p ^ n)` is the pullback of a morphism
`L^{⊗ p ^ n} ⟶ M^{⊗ p ^ n}`. -/
theorem exists_pullback_fromPerfection_map_comp_eq [CompactSpace X] [QuasiSeparatedSpace X]
    (a : (pullback (X.fromPerfection p hX)).obj L ⟶ (pullback (X.fromPerfection p hX)).obj M) :
    ∃ (n : ℕ) (φ : TauCeti.tensorPow L (p ^ n) ⟶ TauCeti.tensorPow M (p ^ n)),
      (pullback (X.fromPerfection p hX)).map φ ≫
          ((pullback (X.fromPerfection p hX)).mapTensorPowIso M (p ^ n)).hom =
        ((pullback (X.fromPerfection p hX)).mapTensorPowIso L (p ^ n)).hom ≫
          TauCeti.tensorPowMap a (p ^ n) := by
  revert a
  rw [← X.fromPerfectionStage_zero p hX]
  intro a
  -- The morphism comes from a morphism `b` of pullbacks along an iterate of the Frobenius.
  obtain ⟨j, f, b, rfl⟩ := (X.isLimitPerfectionConeWhisker p hX)
    |>.exists_pullback_map_eq_of_finiteLocallyFree (i := op (AsSmall.up.obj 0))
    ((InvertibleSheaf.toFiniteLocallyFree X).obj ⟨L, inferInstance⟩)
    ((InvertibleSheaf.toFiniteLocallyFree X).obj ⟨M, inferInstance⟩) a
  exact ⟨(frobeniusTowerIndexEquiv.functor.obj j).unop,
    exists_pullback_map_comp_mapTensorPowIso_hom_eq (hX := hX) (L := L) (M := M)
    (((X.perfectionCone p hX).whisker frobeniusTowerIndexEquiv.functor).w f) b⟩

/-- **Isomorphisms of line bundles on the perfection descend after a `p`-power.** Let `L` and `M` be
line bundles on a quasi-compact quasi-separated scheme `X` over `𝔽_p`. For every isomorphism `a`
between their pullbacks to `X^perf`, some tensor power `a ^ (p ^ n)` is the pullback of an
isomorphism `L^{⊗ p ^ n} ≅ M^{⊗ p ^ n}`. For `M = 𝒪_X` this descends trivializations. -/
theorem exists_pullback_fromPerfection_mapIso_trans_eq [CompactSpace X] [QuasiSeparatedSpace X]
    (a : (pullback (X.fromPerfection p hX)).obj L ≅ (pullback (X.fromPerfection p hX)).obj M) :
    ∃ (n : ℕ) (φ : TauCeti.tensorPow L (p ^ n) ≅ TauCeti.tensorPow M (p ^ n)),
      (pullback (X.fromPerfection p hX)).mapIso φ ≪≫
          (pullback (X.fromPerfection p hX)).mapTensorPowIso M (p ^ n) =
        (pullback (X.fromPerfection p hX)).mapTensorPowIso L (p ^ n) ≪≫
          TauCeti.tensorPowMapIso a (p ^ n) := by
  obtain ⟨n, φ, hφ⟩ := exists_pullback_fromPerfection_map_comp_eq a.hom
  have : IsIso ((pullback (X.fromPerfection p hX)).map φ) := by
    rw [← isIso_comp_right_iff _ ((pullback (X.fromPerfection p hX)).mapTensorPowIso M (p ^ n)).hom,
      hφ, ← TauCeti.tensorPowMapIso_hom]
    infer_instance
  -- A morphism of line bundles whose pullback along a surjection is an isomorphism is one itself.
  have : IsIso φ := FiniteLocallyFreeSheaf.isIso_of_isIso_pullback_map_of_surjective
    (E := (InvertibleSheaf.toFiniteLocallyFree X).obj ⟨_, inferInstance⟩)
    (F := (InvertibleSheaf.toFiniteLocallyFree X).obj ⟨_, inferInstance⟩) φ (X.fromPerfection p hX)
  exact ⟨n, asIso φ, Iso.ext (by simpa using hφ)⟩

/-- Two morphisms of line bundles on a quasi-compact scheme `X` over `𝔽_p` have the same pullback to
`X^perf` exactly when some of their `p ^ n`-th tensor powers agree. -/
theorem pullback_fromPerfection_map_eq_iff [CompactSpace X] {φ ψ : L ⟶ M} :
    (pullback (X.fromPerfection p hX)).map φ = (pullback (X.fromPerfection p hX)).map ψ ↔
      ∃ n : ℕ, TauCeti.tensorPowMap φ (p ^ n) = TauCeti.tensorPowMap ψ (p ^ n) := by
  refine ⟨fun h ↦ ?_, fun ⟨n, h⟩ ↦ ?_⟩
  · rw [← X.fromPerfectionStage_zero p hX] at h
    obtain ⟨j, _, hf⟩ := (X.isLimitPerfectionConeWhisker p hX)
      |>.exists_pullback_map_eq_of_finiteLocallyFree_of_pullback_map_eq (i := op (AsSmall.up.obj 0))
        (E := (InvertibleSheaf.toFiniteLocallyFree X).obj ⟨L, inferInstance⟩)
        (F := (InvertibleSheaf.toFiniteLocallyFree X).obj ⟨M, inferInstance⟩) h
    -- The transition map from `j` to the bottom stage is an iterate of the absolute Frobenius.
    let r := (frobeniusTowerIndexEquiv.functor.obj j).unop
    have hf' : (pullback (X.iterateFrobenius p hX r)).map φ =
      (pullback (X.iterateFrobenius p hX r)).map ψ := hf
    exact ⟨_, (tensorPowMap_eq_tensorPowMap_iff hX).mpr hf'⟩
  · have hP := X.natCast_perfection_eq_zero p hX
    apply (pullback ((X.perfection p hX).iterateFrobenius p hP n)).map_injective
    rw [← tensorPowMap_eq_tensorPowMap_iff hP,
      ← cancel_epi ((pullback (X.fromPerfection p hX)).mapTensorPowIso L (p ^ n)).hom,
      ← Functor.mapTensorPowIso_hom_naturality, ← Functor.mapTensorPowIso_hom_naturality, h]

end

end AlgebraicGeometry.Scheme.Modules
