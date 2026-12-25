/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.AmpleUniform
public import TauCeti.AlgebraicGeometry.Frobenius.IdealPower
public import TauCeti.AlgebraicGeometry.Frobenius.Perfection.Lift
public import TauCeti.AlgebraicGeometry.IdealSheaf.Power
public import TauCeti.AlgebraicGeometry.VectorBundle.Free.Pullback
public import TauCeti.AlgebraicGeometry.VectorBundle.IsoLocus
public import TauCeti.AlgebraicGeometry.VectorBundle.Limit.Object
public import TauCeti.AlgebraicGeometry.VectorBundle.Perfection
import TauCeti.AlgebraicGeometry.Modules.Pullback.Free

/-!
# Trivializing a vector bundle near an ample divisor after a Frobenius twist

Let `X` be proper over a Noetherian ring `R`, with structure morphism `f : X ⟶ Spec R`, and let
`J` be an effective Cartier ideal sheaf on `X` whose class is ample, with `D = V(J)` the divisor
it cuts out. The model case is the blowup of `Spec R` in an ideal, or its restriction over an
open subset of `Spec R`, with `D` the exceptional divisor. A vector bundle `E` on `X` with a
trivialization `φ` on `D` need not be trivial on a neighbourhood of `D`. In characteristic `p` it
becomes so after a Frobenius twist, compatibly with `φ`; this file proves that, in three forms.

A trivialization is handled through its inverse, a morphism `𝒪^I ⟶ E` out of a free sheaf. The
pullback of such a morphism `σ` along `g`, read as a morphism out of the free sheaf on the source
of `g`, is `AlgebraicGeometry.Scheme.Modules.pullbackFreeHom g σ`.

* *Lifting from a thickening*
  (`AlgebraicGeometry.Scheme.IdealSheafData.exists_forall_pullbackFreeHom_pow_eq`).
  There is `n₀ > 0` such that for `n ≥ n₀`, every vector bundle `G` on `X` and every
  trivialization `τ` of `G` on the thickening `V(Jⁿ)`, the inverse of `τ` is the restriction of a
  morphism `σ : 𝒪_X^I ⟶ G`. No characteristic is assumed. The restriction of `G` to `D` is free,
  so `H¹(X, G ⊗ Jⁿ) = 0` by uniform Serre vanishing, with a bound independent of `G`, and the
  sections of `G` on `V(Jⁿ)` lift to `X`.
* *Frobenius form*
  (`AlgebraicGeometry.Scheme.IdealSheafData.exists_forall_pullbackFreeHom_iterateFrobenius_eq`).
  In characteristic `p`, for `p ^ e ≥ n₀`, every vector bundle `E` on `X` and every trivialization
  `φ` of `E` on `D`, there is a morphism `σ : 𝒪_X^I ⟶ F^{e,*} E` to the `e`-fold Frobenius twist
  of `E` whose restriction to `D` is the pullback of `φ⁻¹` along the `e`-fold Frobenius of `D`.
  The `e`-fold Frobenius of `X` maps the thickening `V(J ^ p ^ e)` to `D`, so the pullback of `φ`
  trivializes `F^{e,*} E` on that thickening, where the first form applies. The uniformity of
  `n₀` is what makes a single `e` serve all `E`.
* *On perfections*
  (`AlgebraicGeometry.Scheme.IdealSheafData.exists_pullbackFreeHom_perfection_eq_and_isIso`).
  For every vector bundle `E'` on the perfection of `X` and every trivialization `φ'` of `E'` on
  the perfection of `D`, the inverse of `φ'` is the restriction of a morphism `σ' : 𝒪^I ⟶ E'`,
  and `σ'` is an isomorphism over an open subset of `Spec R` containing every point whose fibre
  in `X` lies in `D`. The perfections are the limits of the Frobenius towers, so `E'` comes from
  a vector bundle on a stage of the tower of `X`, and `φ'` from a trivialization on a later stage
  of the tower of `D`; the Frobenius form applies there.

In all three forms the isomorphism locus of the morphism out of the free sheaf contains `D`,
since its restriction to `D` is an isomorphism. As `f` is closed, the points of `Spec R` whose
fibre lies in that isomorphism locus form an open subset
(`AlgebraicGeometry.Scheme.Hom.fiberSubsetOpen`), over which the morphism is an isomorphism
(`AlgebraicGeometry.Scheme.Modules.Hom.isIso_pullback_map_of_range_comp_subset_fiberSubsetOpen`),
and which contains every point whose fibre lies in `D`.

## Main results

* `AlgebraicGeometry.Scheme.IdealSheafData.exists_pullbackFreeHom_subschemeι_eq`: morphisms from
  free sheaves to a vector bundle `G` lift from a closed subscheme `V(K)` when `H¹(X, G ⊗ K) = 0`;
* the three forms of the trivialization theorem above.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*,
  Invent. Math. 209 (2017), Section 4, for descent of vector bundles on perfect schemes.
-/

public section

open CategoryTheory Limits MonoidalCategory

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
  TauCeti.AlgebraicGeometry.Scheme.Modules Scheme.Modules

variable {X : Scheme.{u}} {I : Type u} [Finite I]

/-- **Lifting a morphism out of a free sheaf from a closed subscheme.** Let `G` be a finite
locally free sheaf on `X` and `K` an ideal sheaf with `H¹(X, G ⊗ K) = 0`. Then every morphism
`𝒪^I ⟶ G|_{V(K)}` on the closed subscheme `V(K)` is the restriction of a morphism `𝒪_X^I ⟶ G`. -/
theorem exists_pullbackFreeHom_subschemeι_eq (K : X.IdealSheafData)
    (G : FiniteLocallyFreeSheaf X) (h : Subsingleton (Cohomology (G.obj ⊗ K.sheaf) 1))
    (a : (free K.subscheme I).obj ⟶ (Scheme.Modules.pullback K.subschemeι).obj G.obj) :
    ∃ σ : (free X I).obj ⟶ G.obj, pullbackFreeHom K.subschemeι σ = a :=
  exists_pullbackFreeHom_eq_of_surjective_pullbackSections _ _ (fun t ↦
    let ⟨s, hs⟩ := K.surjective_pullbackSectionsLE_of_subsingleton_cohomology_one G h t
    ⟨s, (K.subschemeι.pullbackSectionsLE_top G.obj s).symm.trans hs⟩) a

/-! ### Lifting a trivialization from a thickening of an ample divisor -/

variable {J : X.IdealSheafData} {R : Type u} [CommRing R] [IsNoetherianRing R]
  (f : X ⟶ Spec (.of R)) [IsProper f]

include f in
/-- **Lifting a trivialization from a thickening of an ample divisor.** Let `X` be proper over a
Noetherian ring and `J` an effective Cartier ideal sheaf on `X` whose class is ample. There is
`n₀ > 0` such that for all `n ≥ n₀`, every finite locally free sheaf `G` on `X` and every
trivialization `τ` of the restriction of `G` to the thickening `V(Jⁿ)`, there is a morphism
`σ : 𝒪_X^I ⟶ G` whose restriction to `V(Jⁿ)` is `τ⁻¹`. Its isomorphism locus contains `V(J)`,
so `σ` is an isomorphism over the open subset `f.fiberSubsetOpen σ.isoLocus` of the base, which
contains every point whose fibre lies in `V(J)`. The bound `n₀` does not depend on `G`. -/
theorem exists_forall_pullbackFreeHom_pow_eq (hJ : J.IsEffectiveCartier)
    (hA : (LineBundleClass.mk hJ.toInvertibleSheaf).IsAmple) :
    ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ n ≥ n₀, ∀ (G : FiniteLocallyFreeSheaf X) (I : Type u) [Finite I]
      (τ : (Scheme.Modules.pullback (J ^ n).subschemeι).obj G.obj ≅
        (free (J ^ n).subscheme I).obj),
      ∃ σ : (free X I).obj ⟶ G.obj,
        pullbackFreeHom (J ^ n).subschemeι σ = τ.inv ∧ (J.support : Set X) ⊆ σ.isoLocus := by
  obtain ⟨n₀, hn₀⟩ := exists_forall_subsingleton_cohomology_tensor_pow f hJ hA
  refine ⟨max n₀ 1, by simp, fun n hn G I _ τ ↦ ?_⟩
  have hle : J ^ n ≤ J := J.pow_le_self (Nat.one_le_iff_ne_zero.mp ((le_max_right _ _).trans hn))
  -- The restriction of `G` to `V(J)` is free, being the restriction of that to `V(Jⁿ)`.
  have hfree : Nonempty ((FiniteLocallyFreeSheaf.pullback J.subschemeι).obj G ≅
      free J.subscheme I) :=
    ⟨ObjectProperty.isoMk _ (eqToIso (pullback_obj_obj J.subschemeι G) ≪≫
      pullbackIsoFreeOfCompEq τ (inclusion_subschemeι hle))⟩
  obtain ⟨σ, hσ⟩ := (J ^ n).exists_pullbackFreeHom_subschemeι_eq G
    (hn₀ n ((le_max_left _ _).trans hn) G I hfree 1 Nat.one_pos) τ.inv
  have : IsIso ((Scheme.Modules.pullback (J ^ n).subschemeι).map σ) :=
    (isIso_pullbackFreeHom_iff _ σ).mp (hσ ▸ inferInstance)
  refine ⟨σ, hσ, ?_⟩
  rw [← J.range_subschemeι]
  rintro _ ⟨x, rfl⟩
  exact range_subset_isoLocus_of_isIso_pullback_map σ (J ^ n).subschemeι
    ⟨inclusion hle x, by rw [← Scheme.Hom.comp_apply, inclusion_subschemeι]⟩

/-! ### The Frobenius twist of a bundle trivialized on an ample divisor -/

variable {p : ℕ} [Fact p.Prime]

include f in
/-- **Trivializing a Frobenius twist near an ample divisor.** Let `X` be proper over a
Noetherian ring, of characteristic `p`, and `J` an effective Cartier ideal sheaf on `X` whose
class is ample. There is `n₀ > 0` such that for every `e` with `n₀ ≤ p ^ e`, every finite
locally free sheaf `E` on `X` and every trivialization `φ` of the restriction of `E` to `V(J)`,
there is a morphism `σ : 𝒪_X^I ⟶ F^{e,*} E` to the `e`-fold Frobenius twist of `E` whose
restriction to `V(J)` is the pullback of `φ⁻¹` along the `e`-fold Frobenius of `V(J)`. Its
isomorphism locus contains `V(J)`.

The Frobenius twist is what makes the trivialization extend to the thickening `V(J ^ p ^ e)`,
through which the Frobenius of `X` factors over `V(J)`; the bound `n₀` does not depend on `E`. -/
theorem exists_forall_pullbackFreeHom_iterateFrobenius_eq (hJ : J.IsEffectiveCartier)
    (hA : (LineBundleClass.mk hJ.toInvertibleSheaf).IsAmple) (hX : (p : Γ(X, ⊤)) = 0) :
    ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ e : ℕ, n₀ ≤ p ^ e → ∀ (E : FiniteLocallyFreeSheaf X) (I : Type u)
      [Finite I] (φ : (Scheme.Modules.pullback J.subschemeι).obj E.obj ≅ (free J.subscheme I).obj),
      ∃ σ : (free X I).obj ⟶ (Scheme.Modules.pullback (X.iterateFrobenius p hX e)).obj E.obj,
        pullbackFreeHom J.subschemeι σ ≫ (Modules.pullbackCompIsoOfCommSq (commSq_iterateFrobenius
            J.subschemeι (natCast_eq_zero_of_hom J.subschemeι hX) hX e)).hom.app E.obj =
          pullbackFreeHom (J.subscheme.iterateFrobenius p
            (natCast_eq_zero_of_hom J.subschemeι hX) e) φ.inv ∧
        (J.support : Set X) ⊆ σ.isoLocus := by
  obtain ⟨n₀, h₀, H⟩ := exists_forall_pullbackFreeHom_pow_eq f hJ hA
  refine ⟨n₀, h₀, fun e he E I _ φ ↦ ?_⟩
  have hle : J ^ p ^ e ≤ J := J.pow_le_self (pow_ne_zero e (Fact.out : p.Prime).ne_zero)
  -- The Frobenius of `X` maps the thickening `V(J ^ p ^ e)` to `V(J)`, by `ρ`.
  let ρ : (J ^ p ^ e).subscheme ⟶ J.subscheme := J.subschemePowFrobenius hX le_rfl
  have sq : CommSq (J ^ p ^ e).subschemeι ρ (X.iterateFrobenius p hX e) J.subschemeι :=
    ⟨(J.subschemePowFrobenius_subschemeι hX le_rfl).symm⟩
  -- So the pullback of `φ` along `ρ` trivializes the Frobenius twist of `E` on the thickening.
  have : IsIso (pullbackFreeHom ρ φ.inv) := (isIso_pullbackFreeHom_iff ρ φ.inv).mpr inferInstance
  obtain ⟨σ, hσ, hsupp⟩ := H (p ^ e) he
    ⟨(Scheme.Modules.pullback (X.iterateFrobenius p hX e)).obj E.obj,
      isFiniteLocallyFree_pullback _ E.property⟩ I
    (asIso (pullbackFreeHom ρ φ.inv ≫ (Modules.pullbackCompIsoOfCommSq sq).inv.app E.obj)).symm
  refine ⟨σ, ?_, hsupp⟩
  exact pullbackFreeHom_comp_pullbackCompIsoOfCommSq_of_comp (inclusion_subschemeι hle)
    (J.inclusion_subschemePowFrobenius hX le_rfl hle) sq _ σ φ.inv (by
      rw [hσ, Iso.symm_inv, asIso_hom, Category.assoc, Iso.inv_hom_id_app]
      exact Category.comp_id _)

/-! ### Trivializations on the perfection -/

section Perfection

variable {D : Scheme.{u}} (i : D ⟶ X) (hD : (p : Γ(D, ⊤)) = 0) (hX : (p : Γ(X, ⊤)) = 0)

/-- Let `π : P ⟶ S` be a surjective morphism, `φ : S ⟶ T` a morphism with `π ≫ φ = q`, and `β` a
morphism from a free sheaf to `φ^* E` for a finite locally free sheaf `E`. If the pullback of `β`
to `P`, regarded as a morphism to `q^* E`, is an isomorphism, then so is `β`. -/
private lemma isIso_of_pullbackFreeHom_comp_eq {P S T : Scheme.{u}} (π : P ⟶ S) [Surjective π]
    (φ : S ⟶ T) {q : P ⟶ T} (w : π ≫ φ = q) (E : FiniteLocallyFreeSheaf T)
    (β : (free S I).obj ⟶ (Scheme.Modules.pullback φ).obj E.obj)
    {a : (free P I).obj ⟶ (Scheme.Modules.pullback q).obj E.obj} (ha : IsIso a)
    (h : pullbackFreeHom π β ≫ (Scheme.Modules.pullbackComp π φ).hom.app E.obj ≫
      (pullbackCongr w).hom.app E.obj = a) : IsIso β := by
  have : IsIso (pullbackFreeHom π β) := by
    rw [← h] at ha
    exact (isIso_comp_right_iff _ _).1 ha
  have : IsIso ((Scheme.Modules.pullback π).map β) := (isIso_pullbackFreeHom_iff _ β).mp this
  exact isIso_of_isIso_pullback_map_of_surjective (E := free S I)
    (F := ⟨(Scheme.Modules.pullback φ).obj E.obj, isFiniteLocallyFree_pullback _ E.property⟩) β π

/-- Let `i : D ⟶ X` be a morphism of quasi-compact quasi-separated schemes over `𝔽_p`. An
isomorphism `a` from a free sheaf to the pullback along `i^perf` of a finite locally free sheaf
`E'` on the perfection of `X` comes from a stage of the Frobenius towers: up to an isomorphism
`θ`, the sheaf `E'` is the pullback of a finite locally free sheaf `E₀` on the stage `l` of `X`,
and `a`, read through `θ`, is the pullback of an isomorphism `β` over a stage `m` of `D` which
the `d`-fold Frobenius maps to the stage `l`. -/
private lemma exists_isIso_fromPerfectionStage_eq [CompactSpace X] [QuasiSeparatedSpace X]
    [CompactSpace D] [QuasiSeparatedSpace D] (E' : FiniteLocallyFreeSheaf (X.perfection p hX))
    (a : (free (D.perfection p hD) I).obj ⟶
      (Scheme.Modules.pullback (i.perfection p hD hX)).obj E'.obj) [IsIso a] :
    ∃ (l m d : ℕ) (hDd : D.fromPerfectionStage p hD m ≫ D.iterateFrobenius p hD d =
        D.fromPerfectionStage p hD l)
      (_ : X.fromPerfectionStage p hX m ≫ X.iterateFrobenius p hX d =
        X.fromPerfectionStage p hX l)
      (E₀ : FiniteLocallyFreeSheaf X)
      (θ : (Scheme.Modules.pullback (X.fromPerfectionStage p hX l)).obj E₀.obj ≅ E'.obj)
      (β : (free D I).obj ⟶ (Scheme.Modules.pullback (D.iterateFrobenius p hD d)).obj
        ((Scheme.Modules.pullback i).obj E₀.obj)), IsIso β ∧
      pullbackFreeHom (D.fromPerfectionStage p hD m) β ≫
          (Scheme.Modules.pullbackComp _ _).hom.app _ ≫ (pullbackCongr hDd).hom.app _ =
        a ≫ (Scheme.Modules.pullback (i.perfection p hD hX)).map θ.inv ≫
          (Modules.pullbackCompIsoOfCommSq
            (commSq_perfection_fromPerfectionStage i hD hX l)).hom.app E₀.obj := by
  obtain ⟨l, E₀, ⟨θ⟩⟩ := exists_pullback_fromPerfectionStage_iso_of_finiteLocallyFree E'
  let E₀D : FiniteLocallyFreeSheaf D :=
    ⟨(Scheme.Modules.pullback i).obj E₀.obj, isFiniteLocallyFree_pullback i E₀.property⟩
  let a' : (free (D.perfection p hD) I).obj ⟶
      (Scheme.Modules.pullback (D.fromPerfectionStage p hD l)).obj E₀D.obj :=
    a ≫ (Scheme.Modules.pullback (i.perfection p hD hX)).map θ.inv ≫
      (Modules.pullbackCompIsoOfCommSq
        (commSq_perfection_fromPerfectionStage i hD hX l)).hom.app E₀.obj
  obtain ⟨k, g, β, hβ⟩ := (D.isLimitPerfectionConeWhisker p hD)
    |>.exists_pullbackFreeHom_eq_of_finiteLocallyFree (i := .op (AsSmall.up.obj l)) E₀D a'
  have ha : IsIso a' := by dsimp only [a']; infer_instance
  exact ⟨l, (frobeniusTowerIndexEquiv.functor.obj k).unop, _,
    ((D.perfectionCone p hD).whisker frobeniusTowerIndexEquiv.functor).w g,
    ((X.perfectionCone p hX).whisker frobeniusTowerIndexEquiv.functor).w g, E₀, θ, β,
    isIso_of_pullbackFreeHom_comp_eq (D.fromPerfectionStage p hD _) _ _ E₀D β ha hβ, hβ⟩

/-- Let `i : D ⟶ X` be a morphism of schemes over `𝔽_p`, and let the restriction to `D` of a
morphism `σ` from a free sheaf to the `n`-fold Frobenius twist of `M` be the Frobenius pullback of
`ψ`. Then the restriction to the perfection of `D` of the pullback of `σ` to the perfection of `X`
is the pullback of `ψ`. -/
private lemma pullbackFreeHom_perfection_of_pullbackFreeHom_iterateFrobenius (m n : ℕ)
    {M : X.Modules}
    (σ : (free X I).obj ⟶ (Scheme.Modules.pullback (X.iterateFrobenius p hX n)).obj M)
    (ψ : (free D I).obj ⟶ (Scheme.Modules.pullback i).obj M)
    (h : pullbackFreeHom i σ ≫
        (Modules.pullbackCompIsoOfCommSq (commSq_iterateFrobenius i hD hX n)).hom.app M =
      pullbackFreeHom (D.iterateFrobenius p hD n) ψ) :
    pullbackFreeHom (i.perfection p hD hX)
          (pullbackFreeHom (X.fromPerfectionStage p hX (m + n)) σ ≫
            (Scheme.Modules.pullbackComp _ _).hom.app M ≫
              (pullbackCongr (X.fromPerfectionStage_comp_iterateFrobenius p hX m n)).hom.app M) ≫
        (Modules.pullbackCompIsoOfCommSq
          (commSq_perfection_fromPerfectionStage i hD hX m)).hom.app M =
      pullbackFreeHom (D.fromPerfectionStage p hD m) ψ := by
  have hDm := D.fromPerfectionStage_comp_iterateFrobenius p hD m n
  have h' := pullbackFreeHom_comp_pullbackCompIsoOfCommSq_of_commSq
    (commSq_perfection_fromPerfectionStage i hD hX (m + n)) (commSq_iterateFrobenius i hD hX n)
    (commSq_perfection_fromPerfectionStage i hD hX m) hDm
    (X.fromPerfectionStage_comp_iterateFrobenius p hX m n) _ (pullbackFreeHom i σ)
    (pullbackFreeHom_pullbackFreeHom_of_commSq
      (commSq_perfection_fromPerfectionStage i hD hX (m + n)) σ)
  rwa [h, pullbackFreeHom_pullbackFreeHom _ _ hDm] at h'

end Perfection

include f in
/-- **Extending a trivialization on the perfection of an ample divisor.** Let `X` be proper over
a Noetherian ring, of characteristic `p`, and `J` an effective Cartier ideal sheaf on `X` whose
class is ample, with `D = V(J)`. Let `E'` be a finite locally free sheaf on the perfection of `X`
and `φ'` a trivialization of its restriction to the perfection of `D`. Then `φ'⁻¹` is the
restriction of a morphism `σ' : 𝒪^I ⟶ E'` on the perfection of `X`. -/
theorem exists_pullbackFreeHom_perfection_eq (hJ : J.IsEffectiveCartier)
    (hA : (LineBundleClass.mk hJ.toInvertibleSheaf).IsAmple) (hX : (p : Γ(X, ⊤)) = 0)
    (E' : FiniteLocallyFreeSheaf (X.perfection p hX)) (I : Type u) [Finite I]
    (φ' : (Scheme.Modules.pullback (J.subschemeι.perfection p
        (natCast_eq_zero_of_hom J.subschemeι hX) hX)).obj E'.obj ≅
      (free (J.subscheme.perfection p (natCast_eq_zero_of_hom J.subschemeι hX)) I).obj) :
    ∃ σ' : (free (X.perfection p hX) I).obj ⟶ E'.obj,
      pullbackFreeHom (J.subschemeι.perfection p (natCast_eq_zero_of_hom J.subschemeι hX) hX)
        σ' = φ'.inv := by
  let i : J.subscheme ⟶ X := J.subschemeι
  have hD : (p : Γ(J.subscheme, ⊤)) = 0 := natCast_eq_zero_of_hom i hX
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated f
  have : CompactSpace J.subscheme := QuasiCompact.compactSpace_of_compactSpace i
  have : QuasiSeparatedSpace J.subscheme := quasiSeparatedSpace_of_quasiSeparated i
  -- The sheaf `E'` comes from a sheaf `E₀` on the stage `l` of the Frobenius tower of `X`, and the
  -- inverse of `φ'` from an isomorphism `β` on a later stage `m` of the tower of `J.subscheme`.
  obtain ⟨l, m, d, hDd, hXd, E₀, θ, β, _, hβ⟩ :=
    exists_isIso_fromPerfectionStage_eq i hD hX E' φ'.inv
  -- So the Frobenius twist `E` of `E₀` is trivialized on `J.subscheme`, by the inverse of `ψ`.
  let E : FiniteLocallyFreeSheaf X :=
    ⟨(Scheme.Modules.pullback (X.iterateFrobenius p hX d)).obj E₀.obj,
      isFiniteLocallyFree_pullback _ E₀.property⟩
  let ψ : (free J.subscheme I).obj ⟶ (Scheme.Modules.pullback i).obj E.obj :=
    β ≫ (Modules.pullbackCompIsoOfCommSq (commSq_iterateFrobenius i hD hX d)).inv.app E₀.obj
  have hψ : ψ ≫
      (Modules.pullbackCompIsoOfCommSq (commSq_iterateFrobenius i hD hX d)).hom.app E₀.obj =
      β := by
    dsimp only [ψ]
    rw [Category.assoc, Iso.inv_hom_id_app]
    exact Category.comp_id _
  have : IsIso ψ := by dsimp only [ψ]; infer_instance
  -- A further Frobenius twist of `E` has a morphism `σ` from a free sheaf restricting to `ψ`.
  obtain ⟨n₀, -, H⟩ := exists_forall_pullbackFreeHom_iterateFrobenius_eq f hJ hA hX
  obtain ⟨σ, hσ, -⟩ := H n₀ (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le E I (asIso ψ).symm
  -- Pull `σ` back to the perfection of `X`, read it in the pullback of `E₀` from the stage `l`, and
  -- compare the restrictions to the perfection of `J.subscheme`.
  have h := pullbackFreeHom_comp_pullbackCompIsoOfCommSq_of_commSq
    (commSq_perfection_fromPerfectionStage i hD hX m) (commSq_iterateFrobenius i hD hX d)
    (commSq_perfection_fromPerfectionStage i hD hX l) hDd hXd _ ψ
    (pullbackFreeHom_perfection_of_pullbackFreeHom_iterateFrobenius i hD hX m n₀ σ ψ hσ)
  rw [hψ, hβ, ← Category.assoc φ'.inv, cancel_mono] at h
  refine ⟨_, (pullbackFreeHom_comp _ _ θ.hom).trans ((congrArg (· ≫ _) h).trans ?_)⟩
  rw [Category.assoc, ← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
    Category.comp_id]

include f in
/-- **Trivializing a bundle on the perfection near an ample divisor.** Let `X` be proper over a
Noetherian ring `R`, of characteristic `p`, and `J` an effective Cartier ideal sheaf on `X` whose
class is ample, with `D = V(J)`. Let `E'` be a finite locally free sheaf on the perfection of `X`
and `φ'` a trivialization of its restriction to the perfection of `D`. Then there are a morphism
`σ' : 𝒪^I ⟶ E'` on the perfection of `X` and an open subset `U` of `Spec R` such that

* the restriction of `σ'` to the perfection of `D` is `φ'⁻¹`;
* `U` contains every point whose fibre in `X` lies in `D`;
* the pullback of `σ'` along every morphism to the perfection of `X` lying over `U` is an
  isomorphism. -/
theorem exists_pullbackFreeHom_perfection_eq_and_isIso
    (hJ : J.IsEffectiveCartier) (hA : (LineBundleClass.mk hJ.toInvertibleSheaf).IsAmple)
    (hX : (p : Γ(X, ⊤)) = 0)
    (E' : FiniteLocallyFreeSheaf (X.perfection p hX)) (I : Type u) [Finite I]
    (φ' : (Scheme.Modules.pullback (J.subschemeι.perfection p
        (natCast_eq_zero_of_hom J.subschemeι hX) hX)).obj E'.obj ≅
      (free (J.subscheme.perfection p (natCast_eq_zero_of_hom J.subschemeι hX)) I).obj) :
    ∃ (σ' : (free (X.perfection p hX) I).obj ⟶ E'.obj) (U : (Spec (.of R)).Opens),
      pullbackFreeHom (J.subschemeι.perfection p (natCast_eq_zero_of_hom J.subschemeι hX) hX)
        σ' = φ'.inv ∧
      (∀ s, f ⁻¹' {s} ⊆ J.support → s ∈ U) ∧
      ∀ (T : Scheme.{u}) (g : T ⟶ X.perfection p hX),
        Set.range (g ≫ X.fromPerfection p hX ≫ f) ⊆ U →
          IsIso ((Scheme.Modules.pullback g).map σ') := by
  obtain ⟨σ', hσ'⟩ := exists_pullbackFreeHom_perfection_eq f hJ hA hX E' I φ'
  have hD := natCast_eq_zero_of_hom J.subschemeι hX
  have : IsIso ((Scheme.Modules.pullback (J.subschemeι.perfection p hD hX)).map σ') :=
    (isIso_pullbackFreeHom_iff _ σ').mp (hσ' ▸ inferInstance)
  refine ⟨σ', (X.fromPerfection p hX ≫ f).fiberSubsetOpen σ'.isoLocus, hσ', fun s hs ↦ ?_,
    fun T g hg ↦ Hom.isIso_pullback_map_of_range_comp_subset_fiberSubsetOpen σ' _ g hg⟩
  -- The fibre of `s` in the perfection of `X` lies in the perfection of `D`, where `σ'` is an
  -- isomorphism.
  refine mem_fiberSubsetOpen_isoLocus_of_isIso_pullback_map (E := free _ I) (F := E') σ' _
    (J.subschemeι.perfection p hD hX) fun x hx ↦ ?_
  obtain ⟨y, hy⟩ : X.fromPerfection p hX x ∈ Set.range J.subschemeι :=
    J.range_subschemeι ▸ hs hx
  obtain ⟨y, rfl⟩ := (J.subscheme.fromPerfection p hD).surjective y
  refine ⟨y, (X.fromPerfection p hX).injective ?_⟩
  rw [← Scheme.Hom.comp_apply, Hom.perfection_fromPerfection, Scheme.Hom.comp_apply, hy]

end AlgebraicGeometry.Scheme.IdealSheafData
