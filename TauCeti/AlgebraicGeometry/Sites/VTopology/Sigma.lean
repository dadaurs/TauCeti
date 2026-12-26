/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Sites.VTopology.Perfect

/-!
# Finite coproducts of perfect schemes and affine coverings for the v-topology

A finite coproduct of perfect quasi-compact quasi-separated schemes over `𝔽_p` is such a scheme
(`AlgebraicGeometry.PerfectQCQSScheme.sigma`), and its members form a disjoint covering of it for
the v-topology. A finite family of morphisms to a perfect scheme is v-surjective if and only if the
induced morphism from the coproduct is
(`AlgebraicGeometry.PerfectQCQSScheme.isVSurjective_sigmaDesc_iff`).

Every covering sieve of a perfect scheme contains a finite v-surjective family of affine perfect
schemes (`AlgebraicGeometry.PerfectQCQSScheme.exists_isAffine_of_mem_vTopology`). The coproduct of
such a family is affine. So for questions about sheaves one may replace a covering of an affine
perfect scheme by a single morphism of affine perfect schemes. In general this morphism does not
belong to the given sieve.

The corresponding definitions for all quasi-compact quasi-separated schemes over `𝔽_p` are
`AlgebraicGeometry.QCQSCharPScheme.sigma` and the declarations following it.

## Main declarations

* `AlgebraicGeometry.PerfectQCQSScheme.sigma`, `AlgebraicGeometry.PerfectQCQSScheme.sigmaι`,
  `AlgebraicGeometry.PerfectQCQSScheme.sigmaDesc`: the coproduct of a finite family of perfect
  schemes, its inclusions, and the morphism induced by a family of morphisms, which is unique by
  `AlgebraicGeometry.PerfectQCQSScheme.sigma_hom_ext`.
* `AlgebraicGeometry.PerfectQCQSScheme.ofArrows_sigmaι_mem_vTopology`: the inclusions form a
  covering.
* `AlgebraicGeometry.PerfectQCQSScheme.bot_mem_vTopology_of_comp_sigmaι_eq`: this covering is
  disjoint.
* `AlgebraicGeometry.PerfectQCQSScheme.exists_isAffine_of_mem_vTopology`: affine refinements.
-/

public section

universe w u

open CategoryTheory Limits

namespace AlgebraicGeometry.PerfectQCQSScheme

variable {p : ℕ} [Fact p.Prime] {S : PerfectQCQSScheme.{u} p}

/-- The empty sieve covers a perfect scheme with empty underlying space for the v-topology. -/
theorem bot_mem_vTopology (S : PerfectQCQSScheme.{u} p) [IsEmpty S.obj] : ⊥ ∈ vTopology p S := by
  rw [Functor.mem_inducedTopology_iff_of_isCoverDense, Sieve.functorPushforward_bot]
  have : IsEmpty ((toQCQSCharPScheme p).obj S).obj := ‹_›
  exact QCQSCharPScheme.bot_mem_vTopology _

section Sigma

variable {ι : Type w} [Finite ι] (V : ι → PerfectQCQSScheme.{u} p)

/-- The coproduct of a finite family of perfect quasi-compact quasi-separated schemes: the coproduct
of the underlying schemes. It is affine if the members of the family are. -/
@[expose, simps]
noncomputable def sigma : PerfectQCQSScheme.{u} p :=
  ⟨∐ fun i ↦ (V i).obj,
    have h := Scheme.isQCQSCharP_iff.1 <| Scheme.isQCQSCharP_sigma fun i ↦
      Scheme.isPerfectQCQS_le_isQCQSCharP _ (V i).property
    Scheme.isPerfectQCQS_iff.2 ⟨h.1, h.2.1,
      .of_openCover (sigmaOpenCover fun i ↦ (V i).obj) fun i ↦
        inferInstanceAs ((V i).obj.IsPerfect p)⟩⟩

/-- The inclusion of a member of a finite family of perfect schemes into the coproduct. -/
@[expose, simps!]
noncomputable def sigmaι (i : ι) : V i ⟶ sigma V :=
  ObjectProperty.homMk (Sigma.ι (fun i ↦ (V i).obj) i)

instance [∀ i, IsAffine (V i).obj] : IsAffine (sigma V).obj :=
  inferInstanceAs (IsAffine (∐ fun i ↦ (V i).obj))

instance (i : ι) : Mono (sigmaι V i) :=
  (Scheme.isPerfectQCQS p).ι.mono_of_mono_map
    (inferInstanceAs (Mono (Sigma.ι (fun i ↦ (V i).obj) i)))

/-- The inclusions of the members of a finite family into the coproduct are v-surjective. -/
private theorem isVSurjective_sigmaι : IsVSurjective fun i ↦ (sigmaι V i).hom :=
  QCQSCharPScheme.ofArrows_mem_vPrecoverage_iff.1 <|
    QCQSCharPScheme.zariskiPrecoverage_le_vPrecoverage _ <|
      QCQSCharPScheme.ofArrows_sigmaι_mem_zariskiPrecoverage fun i ↦
        (toQCQSCharPScheme p).obj (V i)

/-- The inclusions of the members of a finite family into the coproduct form a covering for the
v-topology. -/
theorem ofArrows_sigmaι_mem_vTopology : Sieve.ofArrows V (sigmaι V) ∈ vTopology p (sigma V) :=
  ofArrows_mem_vTopology _ (isVSurjective_sigmaι V)

variable {V}

/-- The members of a finite family are disjoint in the coproduct: a perfect scheme with morphisms to
two different members which agree in the coproduct is covered by the empty sieve. -/
theorem bot_mem_vTopology_of_comp_sigmaι_eq {i j : ι} (hij : i ≠ j) {W : PerfectQCQSScheme.{u} p}
    (a : W ⟶ V i) (b : W ⟶ V j) (h : a ≫ sigmaι V i = b ≫ sigmaι V j) : ⊥ ∈ vTopology p W := by
  have : IsEmpty W.obj := isEmpty_of_commSq_sigmaι_of_ne (g := fun i ↦ (V i).obj)
    ⟨congrArg InducedCategory.Hom.hom h⟩ hij
  exact bot_mem_vTopology W

/-- The morphism from the coproduct of a finite family of perfect schemes induced by a family of
morphisms. -/
@[expose, simps!]
noncomputable def sigmaDesc (f : ∀ i, V i ⟶ S) : sigma V ⟶ S :=
  ObjectProperty.homMk (Sigma.desc fun i ↦ (f i).hom)

@[reassoc (attr := simp)]
theorem sigmaι_sigmaDesc (f : ∀ i, V i ⟶ S) (i : ι) : sigmaι V i ≫ sigmaDesc f = f i :=
  ObjectProperty.hom_ext _ (Sigma.ι_comp_desc _ _)

/-- Two morphisms from the coproduct of a finite family of perfect schemes that agree on every
member of the family are equal. -/
theorem sigma_hom_ext {f g : sigma V ⟶ S} (h : ∀ i, sigmaι V i ≫ f = sigmaι V i ≫ g) : f = g :=
  ObjectProperty.hom_ext _ (Sigma.hom_ext _ _ fun i ↦ congrArg InducedCategory.Hom.hom (h i))

/-- The morphism from the coproduct of a finite family of perfect schemes induced by a family of
morphisms is v-surjective if and only if the family is v-surjective. -/
theorem isVSurjective_sigmaDesc_iff {f : ∀ i, V i ⟶ S} :
    (IsVSurjective fun _ : PUnit.{1} ↦ (sigmaDesc f).hom) ↔ IsVSurjective fun i ↦ (f i).hom :=
  QCQSCharPScheme.singleton_mem_vPrecoverage_iff.symm.trans <|
    (QCQSCharPScheme.singleton_sigmaDesc_mem_vPrecoverage_iff
      (f := fun i ↦ (toQCQSCharPScheme p).map (f i))).trans
        QCQSCharPScheme.ofArrows_mem_vPrecoverage_iff

end Sigma

/-- **Affine refinements.** Every covering sieve of a perfect scheme for the v-topology contains a
finite v-surjective family of affine perfect schemes. -/
theorem exists_isAffine_of_mem_vTopology {R : Sieve S} (hR : R ∈ vTopology p S) :
    ∃ (n : ℕ) (V : Fin n → PerfectQCQSScheme.{u} p) (f : ∀ k, V k ⟶ S),
      (∀ k, IsAffine (V k).obj) ∧ (∀ k, R (f k)) ∧ IsVSurjective fun k ↦ (f k).hom := by
  obtain ⟨n, X, f, hfR, hf⟩ := mem_vTopology_iff.1 hR
  let 𝒰 (i : Fin n) := ((toQCQSCharPScheme p).obj (X i)).affineCover
  let V (q : Σ i, (𝒰 i).I₀) : PerfectQCQSScheme.{u} p :=
    ⟨((𝒰 q.1).X q.2).obj, Scheme.isPerfectQCQS_iff.2
      ⟨inferInstance, inferInstance, .of_etale (Y := (X q.1).obj) ((𝒰 q.1).f q.2).hom⟩⟩
  let g (q : Σ i, (𝒰 i).I₀) : V q ⟶ X q.1 := ObjectProperty.homMk ((𝒰 q.1).f q.2).hom
  have hg (i : Fin n) : IsVSurjective fun b ↦ ((𝒰 i).f b).hom :=
    QCQSCharPScheme.ofArrows_mem_vPrecoverage_iff.1
      (QCQSCharPScheme.zariskiPrecoverage_le_vPrecoverage _ (𝒰 i).mem₀)
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin (Σ i, (𝒰 i).I₀)
  exact ⟨m, fun k ↦ V (e.symm k), fun k ↦ g (e.symm k) ≫ f (e.symm k).1,
    fun k ↦ inferInstanceAs (IsAffine ((𝒰 (e.symm k).1).X (e.symm k).2).obj),
    fun k ↦ R.downward_closed (hfR _) _,
    (isVSurjective_reindex_iff e.symm.surjective).2 (hf.comp hg)⟩

end AlgebraicGeometry.PerfectQCQSScheme
