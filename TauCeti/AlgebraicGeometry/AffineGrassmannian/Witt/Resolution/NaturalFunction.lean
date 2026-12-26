/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Resolution.Basic
import TauCeti.Algebra.Module.ProjectiveLattice.DemazureChain.BaseChange
import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Demazure.Connected

/-!
# Functions on the fibres of the Demazure resolution are constant

Let `K` be a perfect field of characteristic `p`, let `Λ ⊆ W(K)ⁿ` be a lattice and `μ : Fin n → ℕ`.
The fibre over `Λ` of the map from the Demazure resolution of type `μ` to the Witt vector affine
Grassmannian has as points over a perfect `K`-algebra `T` the Demazure chains of type `μ` from
`W(T)ⁿ` to the base change of `Λ`. A natural function on the fibre is a rule that assigns an element
of `T` to every point over `T` and that commutes with maps of `K`-algebras. This file shows that all
natural functions on the fibre are constants from `K`, if the fibre has a point over `K`. So
functions on the Demazure resolution are constant along the fibres of the resolution.

By `TauCeti.ProjectiveLattice.demazureChainEquiv` the points of the fibre over `T` are the Demazure
filtrations of the quotient of `W(T)ⁿ` by the base change of `Λ`. This quotient is
`W(T) ⊗ (W(K)ⁿ ⧸ Λ)`. So the fibre is the functor `Dem_μ(W(K)ⁿ ⧸ Λ)`
(`TauCeti.AffineGrassmannian.wittDemazureFunctor`), whose regular functions are constant by
`TauCeti.AffineGrassmannian.existsUnique_wittDemazureFunctor_app_eq_algebraMap`.

## Main results

* `TauCeti.AffineGrassmannian.exists_forall_apply_eq_of_demazureResolutionEnd_eq`: a natural
  function on the fibre of the Demazure resolution over a lattice over a perfect field is constant.

## References

* [BS17] B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent.
  Math. 209 (2017), Lemma 7.13 and Remark 8.5, in degree zero.
-/

public section

open CategoryTheory Finset TensorProduct
open TauCeti.CommAlgCat (PerfectFpAlgCat)

namespace TauCeti.AffineGrassmannian

open ProjectiveLattice

universe u

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {μ : Fin n → ℕ} {K : PerfAlg.{u} p}

local notation "𝕎" => WittVector p

/-! ### Base change in two steps -/

/-- Let `φ : B → C` be a map of `A`-algebras and `Q` an `A`-module, and let `e`, `e'` and `d`
identify `B ⊗ Q` with `M`, `C ⊗ Q` with `M'` and `C ⊗ M` with `M'`, compatibly with the maps from
`Q`. Then the base change to `C` of a submodule `N` of `M`, read in `C ⊗ Q`, is the span of the
image of `N`, read in `B ⊗ Q`. -/
private theorem span_rTensor_image_map_symm {A B C Q M M' : Type*} [CommRing A] [CommRing B]
    [CommRing C] [Algebra A B] [Algebra A C] [Algebra B C] [AddCommGroup Q] [Module A Q]
    [AddCommGroup M] [Module B M] [AddCommGroup M'] [Module C M'] {φ : B →ₐ[A] C}
    (hφ : ∀ b, algebraMap B C b = φ b) (e : B ⊗[A] Q ≃ₗ[B] M) (e' : C ⊗[A] Q ≃ₗ[C] M')
    (d : C ⊗[B] M ≃ₗ[C] M') (h : ∀ q, d (1 ⊗ₜ e (1 ⊗ₜ q)) = e' (1 ⊗ₜ q)) (N : Submodule B M) :
    Submodule.span C (φ.toLinearMap.rTensor Q '' (N.map e.symm.toLinearMap)) =
      ((N.baseChange C).map d.toLinearMap).map e'.symm.toLinearMap := by
  have key (z : B ⊗[A] Q) : φ.toLinearMap.rTensor Q z = e'.symm (d (1 ⊗ₜ e z)) := by
    induction z with
    | add x y hx hy => simp only [map_add, hx, hy, tmul_add]
    | tmul b q =>
      have hb : b ⊗ₜ[A] q = b • 1 ⊗ₜ q := by rw [smul_tmul', smul_eq_mul, mul_one]
      have hc : φ b ⊗ₜ[A] q = φ b • 1 ⊗ₜ q := by rw [smul_tmul', smul_eq_mul, mul_one]
      rw [LinearEquiv.eq_symm_apply, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, hb, hc,
        map_smul, map_smul, ← h, ← hφ, ← map_smul, algebraMap_smul, tmul_smul]
  rw [Submodule.baseChange_eq_span, Submodule.map_span, Submodule.map_span, Submodule.map_coe,
    Submodule.map_coe, Set.image_image, Set.image_image, Set.image_image]
  exact congrArg _ (Set.image_congr fun y _ ↦ by simp [key])

/-! ### Perfect algebras and their underlying rings -/

/-- The perfect ring underlying a perfect `K`-algebra. -/
private abbrev toPerfAlg (S : PerfectFpAlgCat.{u} p K.obj) : PerfAlg.{u} p :=
  ⟨.of S.obj, isPerfectFpAlgebra_iff.mpr (CommAlgCat.isPerfectFpAlgebra_iff.mp S.property)⟩

/-- The structure map of a perfect `K`-algebra. -/
private abbrev structureMap (S : PerfectFpAlgCat.{u} p K.obj) : K ⟶ toPerfAlg S :=
  ObjectProperty.homMk (CommRingCat.ofHom (algebraMap K.obj S.obj))

/-- The map of perfect rings underlying a map of perfect `K`-algebras. -/
private abbrev toPerfAlgMap {S T : PerfectFpAlgCat.{u} p K.obj} (g : S ⟶ T) :
    toPerfAlg S ⟶ toPerfAlg T :=
  ObjectProperty.homMk (CommRingCat.ofHom (g.hom.hom : S.obj →+* T.obj))

omit [Fact p.Prime] in
private theorem structureMap_comp {S T : PerfectFpAlgCat.{u} p K.obj} (g : S ⟶ T) :
    structureMap S ≫ toPerfAlgMap g = structureMap T :=
  ObjectProperty.hom_ext _ (CommRingCat.hom_ext g.hom.hom.comp_algebraMap)

/-! ### The fibre as a functor of filtrations -/

variable {Λ : WittLattice n K}

/-- The points over `T` of the fibre of the Demazure resolution over the lattice `Λ` over `K`. -/
private abbrev FiberPoint (μ : Fin n → ℕ) (Λ : WittLattice n K) {T : PerfAlg.{u} p} (φ : K ⟶ T) :
    Type u :=
  {c : ℕ → WittLattice n T // c 0 = standard _ _ _ ∧ IsDemazureChain (p : 𝕎 T.obj) μ c ∧
    c (univ.sup μ) = (perfectWittLatticeFunctor p n).map φ Λ}

variable (hΛ : Λ ≤ standard _ _ _) {S T : PerfectFpAlgCat.{u} p K.obj}

include hΛ in
private theorem map_le_standard {T : PerfAlg.{u} p} (φ : K ⟶ T) :
    Λ.awayNatCastBaseChange (WittVector.map φ.hom.hom) ≤ standard _ _ _ :=
  (awayNatCastBaseChange_mono _ hΛ).trans (awayNatCastBaseChange_standard _).le

include hΛ in
private theorem exists_quotientEquiv (S : PerfectFpAlgCat.{u} p K.obj) :
    letI := WittVector.mapAlgebra p K.obj S.obj
    ∃ e : 𝕎 S.obj ⊗[𝕎 K.obj] RelQuotient (standard _ _ _) Λ ≃ₗ[𝕎 S.obj]
      RelQuotient (standard _ _ _) ((perfectWittLatticeFunctor p n).map (structureMap S) Λ),
      IsRelQuotientBaseChange (WittVector.map (structureMap S).hom.hom) e :=
  letI := WittVector.mapAlgebra p K.obj S.obj
  exists_isRelQuotientBaseChange rfl hΛ (awayNatCastBaseChange_standard _) rfl

/-- The quotient of `W(S)ⁿ` by the base change of `Λ` is the base change of `W(K)ⁿ ⧸ Λ`. -/
private noncomputable def quotientEquiv (S : PerfectFpAlgCat.{u} p K.obj) :
    letI := WittVector.mapAlgebra p K.obj S.obj
    𝕎 S.obj ⊗[𝕎 K.obj] RelQuotient (standard _ _ _) Λ ≃ₗ[𝕎 S.obj]
      RelQuotient (standard _ _ _) ((perfectWittLatticeFunctor p n).map (structureMap S) Λ) :=
  (exists_quotientEquiv hΛ S).choose

/-- The identification `quotientEquiv` is transitive in `K → S → T`. -/
private theorem exists_apply_quotientEquiv (g : S ⟶ T) :
    letI := WittVector.mapAlgebra p K.obj S.obj
    letI := WittVector.mapAlgebra p K.obj T.obj
    letI := (WittVector.map (p := p) (toPerfAlgMap g).hom.hom).toAlgebra
    ∃ d : 𝕎 T.obj ⊗[𝕎 S.obj] RelQuotient (standard _ _ _)
        ((perfectWittLatticeFunctor p n).map (structureMap S) Λ) ≃ₗ[𝕎 T.obj]
          RelQuotient (standard _ _ _) ((perfectWittLatticeFunctor p n).map (structureMap T) Λ),
      IsRelQuotientBaseChange (WittVector.map (toPerfAlgMap g).hom.hom) d ∧
        ∀ q, d (1 ⊗ₜ quotientEquiv hΛ S (1 ⊗ₜ q)) = quotientEquiv hΛ T (1 ⊗ₜ q) := by
  let := WittVector.mapAlgebra p K.obj S.obj
  let := WittVector.mapAlgebra p K.obj T.obj
  let := (WittVector.map (p := p) (toPerfAlgMap g).hom.hom).toAlgebra
  obtain ⟨d, hd⟩ := exists_isRelQuotientBaseChange (f := WittVector.map (toPerfAlgMap g).hom.hom)
    rfl (map_le_standard hΛ (structureMap S)) (awayNatCastBaseChange_standard _)
    (Λ' := (perfectWittLatticeFunctor p n).map (structureMap T) Λ)
    (by rw [← structureMap_comp g, Functor.map_comp_apply]; rfl)
  refine ⟨d, hd, fun q ↦ ?_⟩
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  -- The images of `v` over `S` and over `T`.
  let v' : (standard (𝕎 S.obj) (Localization.Away (p : 𝕎 S.obj)) (Fin n)).toSubmodule :=
    ⟨_, (awayNatCastBaseChange_standard _).le (compLeft_mem_awayNatCastBaseChange
      (WittVector.map (structureMap S).hom.hom) v.property)⟩
  let v'' : (standard (𝕎 T.obj) (Localization.Away (p : 𝕎 T.obj)) (Fin n)).toSubmodule :=
    ⟨_, (awayNatCastBaseChange_standard _).le (compLeft_mem_awayNatCastBaseChange
      (WittVector.map (toPerfAlgMap g).hom.hom) v'.property)⟩
  have h : WittVector.map (structureMap T).hom.hom = (WittVector.map (toPerfAlgMap g).hom.hom).comp
      (WittVector.map (p := p) (structureMap S).hom.hom) := by
    rw [← WittVector.map_comp, ← structureMap_comp g]
    rfl
  have hS := isRelQuotientBaseChange_iff.mp (exists_quotientEquiv hΛ S).choose_spec v v' rfl
  have hT := isRelQuotientBaseChange_iff.mp (exists_quotientEquiv hΛ T).choose_spec v v'' <|
    funext fun i ↦ (congr(Localization.awayNatCastMap p $h (v.val i)).trans
      congr($(Localization.awayNatCastMap_comp ..) (v.val i))).symm
  exact (congrArg (fun z ↦ d (1 ⊗ₜ z)) hS).trans
    ((isRelQuotientBaseChange_iff.mp hd v' v'' rfl).trans hT.symm)

private theorem span_natCast_eq_map (S : PerfectFpAlgCat.{u} p K.obj) :
    letI := WittVector.mapAlgebra p K.obj S.obj
    Ideal.span {(p : 𝕎 S.obj)} =
      (Ideal.span {(p : 𝕎 K.obj)}).map (algebraMap (𝕎 K.obj) (𝕎 S.obj)) := by
  rw [Ideal.map_span, Set.image_singleton, map_natCast]

variable (μ) in
/-- The points over `S` of the fibre of the Demazure resolution over `Λ` are the Demazure
filtrations of `W(S) ⊗ (W(K)ⁿ ⧸ Λ)`. -/
private noncomputable def fiberEquiv (S : PerfectFpAlgCat.{u} p K.obj) :
    FiberPoint μ Λ (structureMap S) ≃
      (wittDemazureFunctor p μ (RelQuotient (standard _ _ _) Λ)).obj S :=
  letI := WittVector.mapAlgebra p K.obj S.obj
  let E := Ideal.DemazureFiltration.congr (μ := μ) (span_natCast_eq_map S)
    (quotientEquiv hΛ S).symm
  let F := demazureChainEquiv (IsLocalization.Away.algebraMap_isUnit _) μ
    (map_le_standard hΛ (structureMap S))
  F.trans E

private theorem fiberEquiv_apply_N (c : FiberPoint μ Λ (structureMap S)) (i : ℕ) :
    letI := WittVector.mapAlgebra p K.obj S.obj
    Ideal.Filtration.N (Ideal.DemazureFiltration.toFiltration (fiberEquiv μ hΛ S c)) i =
      ((demazureChainEquiv (IsLocalization.Away.algebraMap_isUnit _) μ
        (map_le_standard hΛ (structureMap S)) c).N i).map (quotientEquiv hΛ S).symm.toLinearMap :=
  letI := WittVector.mapAlgebra p K.obj S.obj
  Ideal.DemazureFiltration.congr_N (span_natCast_eq_map S) (quotientEquiv hΛ S).symm _ i

/-- The identification `fiberEquiv` is natural. -/
private theorem map_fiberEquiv (g : S ⟶ T) {c : FiberPoint μ Λ (structureMap S)}
    {c' : FiberPoint μ Λ (structureMap T)}
    (hc : ∀ i, (perfectWittLatticeFunctor p n).map (toPerfAlgMap g) (c.val i) = c'.val i) :
    (wittDemazureFunctor p μ (RelQuotient (standard _ _ _) Λ)).map g (fiberEquiv μ hΛ S c) =
      fiberEquiv μ hΛ T c' := by
  let := WittVector.mapAlgebra p K.obj S.obj
  let := WittVector.mapAlgebra p K.obj T.obj
  let := (WittVector.map (p := p) (toPerfAlgMap g).hom.hom).toAlgebra
  obtain ⟨d, hd, key⟩ := exists_apply_quotientEquiv hΛ g
  refine Ideal.DemazureFiltration.ext fun i ↦ ?_
  refine congr(($(wittDemazureFunctor_map_apply g (fiberEquiv μ hΛ S c))).N i).trans <|
    (Ideal.DemazureFiltration.map_N _ _ _ i).trans ?_
  let φ : 𝕎 S.obj →ₐ[𝕎 K.obj] 𝕎 T.obj := ((CommAlgCat.wittVector p K.obj).map g.hom).hom
  have h := span_rTensor_image_map_symm (φ := φ)
    (fun _ ↦ (CommAlgCat.wittVector_map_hom_apply ..).symm)
    (quotientEquiv hΛ S) (quotientEquiv hΛ T) d key ((demazureChainEquiv
      (IsLocalization.Away.algebraMap_isUnit _) μ (map_le_standard hΛ (structureMap S)) c).N i)
  rw [map_baseChange_demazureChainEquiv_N _ (IsLocalization.Away.algebraMap_isUnit _) _
    (map_le_standard hΛ (structureMap T)) hd c c' hc i, ← fiberEquiv_apply_N,
    ← fiberEquiv_apply_N] at h
  exact h

/-! ### Natural functions -/

/-- **Functions on the fibres of the Demazure resolution are constant.** Let `K` be a perfect field
of characteristic `p` and `Λ` a Witt vector lattice over `K`. Let `f` assign an element of `T` to
every Demazure chain of type `μ` over `T` from the standard lattice to the base change of `Λ`, for
every perfect ring `T` over `K`, and suppose that `f` commutes with ring maps. If there is such a
chain over `K`, then all values of `f` are the images of one element of `K`.

This is the statement `H⁰ = K` of [BS17, Lemma 7.13] for the space of Demazure filtrations of
`W(K)ⁿ ⧸ Λ`, which is the fibre of the Demazure resolution over `Λ`. -/
theorem exists_forall_apply_eq_of_demazureResolutionEnd_eq (hK : IsField K.obj)
    {f : ∀ (T : PerfAlg.{u} p) (φ : K ⟶ T) (c : (demazureResolution p n μ).obj T),
      (demazureResolutionEnd μ).app T c = (perfectWittLatticeFunctor p n).map φ Λ → T.obj}
    (hf : ∀ (T T' : PerfAlg.{u} p) (φ : K ⟶ T) (g : T ⟶ T') (c : (demazureResolution p n μ).obj T)
      (h : (demazureResolutionEnd μ).app T c = (perfectWittLatticeFunctor p n).map φ Λ)
      (h' : (demazureResolutionEnd μ).app T' ((demazureResolution p n μ).map g c) =
        (perfectWittLatticeFunctor p n).map (φ ≫ g) Λ),
        f T' (φ ≫ g) ((demazureResolution p n μ).map g c) h' = g.hom.hom (f T φ c h))
    {c₀ : (demazureResolution p n μ).obj K} (h₀ : (demazureResolutionEnd μ).app K c₀ = Λ) :
    ∃ a : K.obj, ∀ (T : PerfAlg.{u} p) (φ : K ⟶ T) (c : (demazureResolution p n μ).obj T)
      (h : (demazureResolutionEnd μ).app T c = (perfectWittLatticeFunctor p n).map φ Λ),
      f T φ c h = φ.hom.hom a := by
  let := hK.toField
  have : PerfectRing K.obj p := (isPerfectFpAlgebra_iff.mp K.property).1
  have : CharP K.obj p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr
    (isPerfectFpAlgebra_iff.mp K.property).2
  have hend {T : PerfAlg.{u} p} (c : (demazureResolution p n μ).obj T) :
      (demazureResolutionEnd μ).app T c = c.val (univ.sup μ) :=
    demazureResolutionStep_app_apply _ _ _
  replace h₀ : c₀.val (univ.sup μ) = Λ := (hend c₀).symm.trans h₀
  have hΛ : Λ ≤ standard _ _ _ := h₀ ▸ demazureResolution_apply_le_standard c₀ _
  -- The value of `f` at a point of the fibre, and its naturality.
  let v (T : PerfAlg.{u} p) (φ : K ⟶ T) (c : FiberPoint μ Λ φ) : T.obj :=
    f T φ ⟨c.val, c.property.1, c.property.2.1⟩ ((hend _).trans c.property.2.2)
  have hv {S T : PerfectFpAlgCat.{u} p K.obj} (g : S ⟶ T) (c : FiberPoint μ Λ (structureMap S)) :
      ∃ c' : FiberPoint μ Λ (structureMap T),
        (∀ i, (perfectWittLatticeFunctor p n).map (toPerfAlgMap g) (c.val i) = c'.val i) ∧
        v _ (structureMap T) c' = g.hom.hom (v _ (structureMap S) c) := by
    have h : (perfectWittLatticeFunctor p n).map (toPerfAlgMap g) (c.val (univ.sup μ)) =
        (perfectWittLatticeFunctor p n).map (structureMap S ≫ toPerfAlgMap g) Λ :=
      (congrArg _ c.property.2.2).trans (Functor.map_comp_apply _ _ _ _).symm
    let c' := (demazureResolution p n μ).map (toPerfAlgMap g) ⟨c.val, c.property.1, c.property.2.1⟩
    rw [← structureMap_comp g]
    exact ⟨⟨c'.val, c'.property.1, c'.property.2, h⟩, fun _ ↦ rfl, hf _ _ _ _ _ _ _⟩
  -- The regular function on `Dem_μ(W(K)ⁿ ⧸ Λ)` given by `f`.
  let F : wittDemazureFunctor p μ (RelQuotient (standard _ _ _) Λ) ⟶
      PerfectFpAlgCat.affineLine p K.obj :=
    { app S := ↾fun x ↦ v _ (structureMap S) ((fiberEquiv μ hΛ S).symm x)
      naturality S T g := by
        refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
        obtain ⟨c, rfl⟩ := (fiberEquiv μ hΛ S).surjective x
        obtain ⟨c', hc', h⟩ := hv g c
        rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, map_fiberEquiv hΛ g hc']
        exact (congrArg _ ((fiberEquiv μ hΛ T).symm_apply_apply c')).trans <| h.trans
          (congrArg (fun c ↦ g.hom.hom (v _ (structureMap S) c))
            ((fiberEquiv μ hΛ S).symm_apply_apply c)).symm }
  obtain ⟨a, ha, -⟩ := existsUnique_wittDemazureFunctor_app_eq_algebraMap
    ⟨fiberEquiv μ hΛ _ ⟨c₀.val, c₀.property.1, c₀.property.2, h₀.trans
      ((perfectWittLatticeFunctor p n).map_id_apply _ Λ).symm⟩⟩ F
  refine ⟨a, fun T φ c h ↦ ?_⟩
  let := φ.hom.hom.toAlgebra
  let S : PerfectFpAlgCat.{u} p K.obj :=
    ⟨.of K.obj T.obj, CommAlgCat.isPerfectFpAlgebra_iff.mpr (isPerfectFpAlgebra_iff.mp T.property)⟩
  let d : FiberPoint μ Λ (structureMap S) :=
    ⟨c.val, c.property.1, c.property.2, (hend c).symm.trans h⟩
  exact (congrArg (v _ (structureMap S)) ((fiberEquiv μ hΛ S).symm_apply_apply d)).symm.trans
    (ha S (fiberEquiv μ hΛ S d))

end TauCeti.AffineGrassmannian
