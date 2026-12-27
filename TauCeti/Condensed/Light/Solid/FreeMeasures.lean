/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import TauCeti.Condensed.Light.Solid.Measures
public import TauCeti.Condensed.Light.Solid.Separator

import TauCeti.CategoryTheory.Generator.GeneratorCogenerator
import TauCeti.Condensed.Light.Basic
import TauCeti.Condensed.Light.NullSequence.Descent
import TauCeti.Condensed.Light.Solid.Discrete
import TauCeti.Topology.Category.LightProfinite.Approximation

/-!
# The free light solid module on a light profinite set

Let `R` be a quotient of `ℤ` and let `S` be a light profinite set with finite quotients `S_n`.
The light condensed module `lim_n R[S_n]` of measures on `S` is the free light solid module on `S`:

* every map from `R[S]` to a light solid module extends uniquely along the Dirac measures
  `R[S] ⟶ lim_n R[S_n]` (`TauCeti.lightMeasuresUnit_comp_bijective`);
* equivalently, `lim_n R[S_n]` is the light solidification of `R[S]`
  (`TauCeti.lightSolidificationFreeIso`), and the solidification unit is given by the Dirac
  measures (`TauCeti.unit_comp_lightSolidificationFreeIso_hom`).

Together with `TauCeti.exists_lightMeasures_iso_pi` this is the identification
`ℤ■[S] ≅ lim_n ℤ[S_n] ≅ ∏_J ℤ`, `J` countable, of Rodríguez Camargo, *Notes on Solid Geometry*,
[Theorem 3.2.4](https://arxiv.org/abs/2603.03012v1). By `TauCeti.projective_lightSolidMeasures`
and `TauCeti.isFinitelyPresentable_lightSolidMeasures` this object is compact projective. When `S`
is infinite it is isomorphic to `∏_ℕ R`, so it is also a separator of light solid modules
(`TauCeti.isSeparator_lightSolidMeasures`).

## The proof

*Existence.* Let `x` be a section over `S` of a light solid module `M`, and let `rₙ : S ⟶ S` be
maps through the finite quotients of `S` that converge to the identity. Then
`x = r₀* x + ∑ₙ (rₙ₊₁* x - rₙ* x)`. The first term factors through `S_0`, so it extends linearly to
`R[S_0]` and hence to the measures. The differences are the restriction of one null sequence `v` of
`M`, indexed by the pairs of an index `n` and a point of `S_{n+1}`
(`TauCeti.exists_map_levelMap_eq_sub`). By the universal property of `∏_ℕ R`, the null sequence `v`
extends to a map `E : ∏_ℕ R ⟶ M`. The composite of `E` with the map `lim_n R[S_n] ⟶ ∏_ℕ R` that
takes the coefficients of a measure at all points of all `S_{n+1}` extends the sum of the
differences.

*Uniqueness.* A map from the measures to a discrete module factors through some `R[S_n]`, so it is
determined by its values on Dirac measures. It follows that an endomorphism of `lim_n R[S_n]` which
fixes the Dirac measures is the identity. Extending the solidification unit of `R[S]` to the
measures therefore gives an inverse of the induced map from the solidification of `R[S]` to
`lim_n R[S_n]`.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory LightCondensed Opposite
  LightProfinite

namespace TauCeti

variable {R : Type u} [CommRing R] {S : LightProfinite.{u}}

local notation "D" => LightCondMod.LocallyConstant.functor R

section Discrete

/-- A map from `∏_ℕ R` to a discrete module only depends on finitely many coordinates. -/
private lemma exists_hom_eq_sum (hR : Function.Surjective (Int.cast : ℤ → R)) (N : ModuleCat.{u} R)
    (g : (∏ᶜ fun _ : ℕ ↦ (D).obj (ModuleCat.of R R)) ⟶ (D).obj N) :
    ∃ (F : Finset ℕ) (a : ℕ → N), g = ∑ k ∈ F, Pi.π _ k ≫
      (D).map (ModuleCat.ofHom (LinearMap.toSpanSingleton R N (a k))) := by
  let a := N.nullSeqHomEquivFinsupp (nullSeqToPi R ≫ g)
  refine ⟨a.support, a, nullSeqToPi_hom_ext hR (ModuleCat.isLightSolid_locallyConstant N) ?_⟩
  apply N.nullSeqHomEquivFinsupp.injective
  ext n
  rw [Preadditive.comp_sum, map_sum, sum_apply]
  simp only [nullSeqToPi_comp_π_assoc, ModuleCat.nullSeqHomEquivFinsupp_postcomp,
    AddEquiv.apply_symm_apply, Finsupp.mapRange_apply, ModuleCat.hom_ofHom,
    LinearMap.toSpanSingleton_apply, Finsupp.single_apply, ite_smul, one_smul, zero_smul]
  simp [a]

/-- A map from the measures on `S` to a discrete module factors through some `R[S_n]`. -/
private lemma exists_hom_eq_π_comp (hR : Function.Surjective (Int.cast : ℤ → R))
    (N : ModuleCat.{u} R) (g : lightMeasures R S ⟶ (D).obj N) :
    ∃ (n : ℕ) (f : ModuleCat.of R (S.fintypeDiagram.obj (op n) →₀ R) ⟶ N),
      g = limit.π (lightMeasuresDiagram R S) (op n) ≫ (D).map f := by
  classical
  let P (g : lightMeasures R S ⟶ (D).obj N) : Prop :=
    ∃ (n : ℕ) (f : ModuleCat.of R (S.fintypeDiagram.obj (op n) →₀ R) ⟶ N),
      g = limit.π (lightMeasuresDiagram R S) (op n) ≫ (D).map f
  -- The maps which factor in this way are closed under addition.
  have hadd (g₁ g₂) (h₁ : P g₁) (h₂ : P g₂) : P (g₁ + g₂) := by
    obtain ⟨n₁, f₁, rfl⟩ := h₁
    obtain ⟨n₂, f₂, rfl⟩ := h₂
    refine ⟨max n₁ n₂, ModuleCat.ofHom (Finsupp.lmapDomain R R
        (S.fintypeDiagram.map (homOfLE (le_max_left n₁ n₂)).op)) ≫ f₁ +
      ModuleCat.ofHom (Finsupp.lmapDomain R R
        (S.fintypeDiagram.map (homOfLE (le_max_right n₁ n₂)).op)) ≫ f₂, ?_⟩
    rw [Functor.map_add, Preadditive.comp_add, Functor.map_comp, Functor.map_comp,
      ← limit.w (lightMeasuresDiagram R S) (homOfLE (le_max_left n₁ n₂)).op,
      ← limit.w (lightMeasuresDiagram R S) (homOfLE (le_max_right n₁ n₂)).op,
      Category.assoc, Category.assoc]
  have hzero : P 0 := ⟨0, 0, by rw [Functor.map_zero, comp_zero]⟩
  obtain ⟨J, _, -, e, he⟩ := exists_lightMeasures_iso_pi R S
  obtain ⟨c, hc⟩ := Countable.exists_injective_nat J
  -- Extending by zero makes the product over `J` a retract of the product over `ℕ`.
  let i : (∏ᶜ fun _ : J ↦ (D).obj (ModuleCat.of R R)) ⟶ ∏ᶜ fun _ : ℕ ↦ (D).obj (ModuleCat.of R R) :=
    Pi.lift fun k ↦ if h : k ∈ Set.range c then Pi.π _ h.choose else 0
  let q : (∏ᶜ fun _ : ℕ ↦ (D).obj (ModuleCat.of R R)) ⟶ ∏ᶜ fun _ : J ↦ (D).obj (ModuleCat.of R R) :=
    Pi.lift fun j ↦ Pi.π _ (c j)
  have hiq : i ≫ q = 𝟙 _ := by
    refine Pi.hom_ext _ _ fun j ↦ ?_
    have h : c j ∈ Set.range c := ⟨j, rfl⟩
    rw [Category.assoc, Pi.lift_comp_π, Pi.lift_comp_π, dite_eq_left h, Category.id_comp,
      hc h.choose_spec]
  obtain ⟨F, a, hF⟩ := exists_hom_eq_sum hR N (q ≫ e.inv ≫ g)
  have hg : g = ∑ k ∈ F, e.hom ≫ i ≫ Pi.π _ k ≫
      (D).map (ModuleCat.ofHom (LinearMap.toSpanSingleton R N (a k))) := by
    simp_rw [← Preadditive.comp_sum]
    rw [← hF, reassoc_of% hiq, e.hom_inv_id_assoc]
  rw [hg]
  refine Finset.sum_induction _ P hadd hzero fun k _ ↦ ?_
  rw [Pi.lift_comp_π_assoc]
  split_ifs with hk
  · obtain ⟨n, f, hf⟩ := he hk.choose
    exact ⟨n, f ≫ ModuleCat.ofHom (LinearMap.toSpanSingleton R N (a k)), by
      rw [reassoc_of% hf, Functor.map_comp]⟩
  · simpa only [zero_comp, comp_zero] using hzero

/-- Maps from the measures on `S` to a discrete module are determined by the Dirac measures. -/
private lemma hom_ext_locallyConstant (hR : Function.Surjective (Int.cast : ℤ → R))
    (N : ModuleCat.{u} R) {g : lightMeasures R S ⟶ (D).obj N}
    (h : lightMeasuresUnit R S ≫ g = 0) : g = 0 := by
  obtain ⟨n, f, rfl⟩ := exists_hom_eq_π_comp hR N g
  suffices f = 0 by rw [this, Functor.map_zero, comp_zero]
  ext t
  obtain ⟨s, rfl⟩ := S.proj_surjective n t
  have h' := congrArg (fun g ↦ N.lightLocallyConstantSectionsEquiv S
    (S.freeModuleHomEquiv g) s) h
  simp only [← Category.assoc] at h'
  rw [freeModuleHomEquiv_postcomp, ModuleCat.lightLocallyConstantSectionsEquiv_map_app_apply,
    freeModuleHomEquiv_postcomp, lightMeasuresUnit_π_apply] at h'
  rw [map_zero, map_zero, zero_apply] at h'
  exact h'

/-- Endomorphisms of the measures on `S` are determined by the Dirac measures. -/
private lemma eq_id_of_unit_comp (hR : Function.Surjective (Int.cast : ℤ → R))
    {g : lightMeasures R S ⟶ lightMeasures R S}
    (h : lightMeasuresUnit R S ≫ g = lightMeasuresUnit R S) : g = 𝟙 _ := by
  refine limit.hom_ext fun ⟨n⟩ ↦ sub_eq_zero.mp (hom_ext_locallyConstant hR _ ?_)
  rw [Preadditive.comp_sub, ← Category.assoc, h, Category.id_comp, sub_self]

/-- A section `y` of `M` over the finite quotient `S_n` extends linearly to `R[S_n]`. The result is
stated for the section over `S` obtained from the Dirac measures. -/
private lemma exists_π_comp_section_eq {M : LightCondMod R} (n : ℕ)
    (y : M.obj.obj (op (S.component n))) :
    ∃ H : (D).obj (ModuleCat.of R (S.fintypeDiagram.obj (op n) →₀ R)) ⟶ M,
      S.freeModuleHomEquiv
        (lightMeasuresUnit R S ≫ limit.π (lightMeasuresDiagram R S) (op n) ≫ H) =
          M.obj.map (S.proj n).op y := by
  let N := ModuleCat.of R (S.fintypeDiagram.obj (op n) →₀ R)
  let pt := LightProfinite.of PUnit.{u + 1}
  let adj := LightCondMod.LocallyConstant.adjunction R
  let ev : ((D).obj N).obj.obj (op pt) ⟶ N := ModuleCat.ofHom
    (FunLike.evalLinearMap R (LocallyConstant pt N) PUnit.unit ∘ₗ
      (N.lightLocallyConstantSectionsEquiv pt).toLinearMap)
  let l : N ⟶ M.obj.obj (op pt) := ModuleCat.ofHom
    (Finsupp.linearCombination R fun t : S.component n ↦ M.obj.map (pt.const t).op y)
  -- The unit of the adjunction is invertible, so a map out of `R[S_n]` is prescribed by its values
  -- on constant sections over the point.
  let H : (D).obj N ⟶ M := (adj.homEquiv N M).symm (adj.unit.app N ≫ ev ≫ l)
  have hH : H.hom.app (op pt) = ev ≫ l := by
    refine (cancel_epi (adj.unit.app N)).mp ?_
    exact (adj.homEquiv_unit (f := H)).symm.trans ((adj.homEquiv N M).apply_symm_apply _)
  -- The tautological section of `R[S_n]` over `S_n`.
  let τ : ((D).obj N).obj.obj (op (S.component n)) :=
    (N.lightLocallyConstantSectionsEquiv _).symm
      ⟨fun t ↦ Finsupp.single t 1, IsLocallyConstant.of_discrete _⟩
  refine ⟨H, ?_⟩
  have hτ : S.freeModuleHomEquiv (lightMeasuresUnit R S ≫ limit.π (lightMeasuresDiagram R S) (op n))
      = ((D).obj N).obj.map (S.proj n).op τ := by
    apply (N.lightLocallyConstantSectionsEquiv S).injective
    ext s : 1
    rw [freeModuleHomEquiv_postcomp, lightMeasuresUnit_π_apply,
      ModuleCat.lightLocallyConstantSectionsEquiv_map_apply, LinearEquiv.apply_symm_apply]
    rfl
  have hHτ : H.hom.app (op (S.component n)) τ = y := by
    refine LightCondMod.ext_of_finite M fun t ↦ ?_
    have hev : ev (((D).obj N).obj.map (pt.const t).op τ) = Finsupp.single t 1 :=
      (ModuleCat.lightLocallyConstantSectionsEquiv_map_apply N (pt.const t) τ PUnit.unit).trans
        (by rw [LinearEquiv.apply_symm_apply]; rfl)
    rw [← NatTrans.naturality_apply, hH, ConcreteCategory.comp_apply, hev]
    exact (Finsupp.linearCombination_single R 1 t).trans (one_smul R _)
  rw [← Category.assoc, freeModuleHomEquiv_postcomp, hτ, NatTrans.naturality_apply, hHτ]

end Discrete

section Coordinates

/-- The coordinates of a section of `∏_ℕ R`. -/
private noncomputable def coord {T : LightProfinite.{u}} (m : ℕ)
    (a : (∏ᶜ fun _ : ℕ ↦ (D).obj (ModuleCat.of R R)).obj.obj (op T)) : LocallyConstant T R :=
  (ModuleCat.of R R).lightLocallyConstantSectionsEquiv T
    ((Pi.π (fun _ : ℕ ↦ (D).obj (ModuleCat.of R R)) m).hom.app (op T) a)

private lemma coord_sub {T : LightProfinite.{u}} (m : ℕ)
    (a b : (∏ᶜ fun _ : ℕ ↦ (D).obj (ModuleCat.of R R)).obj.obj (op T)) :
    coord m (a - b) = coord m a - coord m b := by
  simp only [coord, map_sub]

private lemma coord_zero {T : LightProfinite.{u}} (m : ℕ) :
    coord m (0 : (∏ᶜ fun _ : ℕ ↦ (D).obj (ModuleCat.of R R)).obj.obj (op T)) = 0 := by
  simp only [coord, map_zero]

private lemma coord_map {T T' : LightProfinite.{u}} (f : T' ⟶ T) (m : ℕ)
    (a : (∏ᶜ fun _ : ℕ ↦ (D).obj (ModuleCat.of R R)).obj.obj (op T)) (t : T') :
    coord m ((∏ᶜ fun _ : ℕ ↦ (D).obj (ModuleCat.of R R)).obj.map f.op a) t = coord m a (f t) := by
  rw [coord, NatTrans.naturality_apply, ModuleCat.lightLocallyConstantSectionsEquiv_map_apply,
    coord]

private lemma coord_freeModuleHomEquiv {T : LightProfinite.{u}} (m : ℕ)
    (g : (free R).obj T.toCondensed ⟶ ∏ᶜ fun _ : ℕ ↦ (D).obj (ModuleCat.of R R)) :
    coord m (T.freeModuleHomEquiv g) =
      (ModuleCat.of R R).lightLocallyConstantSectionsEquiv T
        (T.freeModuleHomEquiv (g ≫ Pi.π _ m)) := by
  rw [coord, freeModuleHomEquiv_postcomp]

private lemma coord_ext {T : LightProfinite.{u}}
    {a b : (∏ᶜ fun _ : ℕ ↦ (D).obj (ModuleCat.of R R)).obj.obj (op T)}
    (h : ∀ m t, coord m a t = coord m b t) : a = b := by
  obtain ⟨g, rfl⟩ := T.freeModuleHomEquiv.surjective a
  obtain ⟨g', rfl⟩ := T.freeModuleHomEquiv.surjective b
  refine congrArg _ (Pi.hom_ext _ _ fun m ↦ T.freeModuleHomEquiv.injective
    (((ModuleCat.of R R).lightLocallyConstantSectionsEquiv T).injective ?_))
  rw [← coord_freeModuleHomEquiv, ← coord_freeModuleHomEquiv]
  exact LocallyConstant.ext (h m)

private lemma exists_coord_eq {T : LightProfinite.{u}} (c : ℕ → LocallyConstant T R) :
    ∃ a : (∏ᶜ fun _ : ℕ ↦ (D).obj (ModuleCat.of R R)).obj.obj (op T), ∀ m, coord m a = c m :=
  ⟨T.freeModuleHomEquiv (Pi.lift fun m ↦ T.freeModuleHomEquiv.symm
      (((ModuleCat.of R R).lightLocallyConstantSectionsEquiv T).symm (c m))), fun m ↦ by
    rw [coord_freeModuleHomEquiv, Pi.lift_comp_π, AddEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply]⟩

end Coordinates

section Extension

variable (S) in
/-- The projection of the measures on `S` to `∏_ℕ R` whose coordinate at the code of a pair of an
index `n` and a point `t` of `S_{n+1}` is the coefficient at `t`. The coordinates at the other
natural numbers vanish. -/
private noncomputable def levelCoeff :
    lightMeasures R S ⟶ ∏ᶜ fun _ : ℕ ↦ (D).obj (ModuleCat.of R R) :=
  Pi.lift fun m ↦ limit.π (lightMeasuresDiagram R S) (op (m.unpair.1 + 1)) ≫
    (D).map (ModuleCat.ofHom (Finsupp.linearCombination R fun t : S.component (m.unpair.1 + 1) ↦
      if levelCode S m.unpair.1 t = m.unpair.2 then (1 : R) else 0))

private lemma coord_unit_comp_levelCoeff (m : ℕ) (s : S) :
    coord m (S.freeModuleHomEquiv (lightMeasuresUnit R S ≫ levelCoeff S)) s =
      if levelCode S m.unpair.1 (S.proj (m.unpair.1 + 1) s) = m.unpair.2 then 1 else 0 := by
  rw [coord_freeModuleHomEquiv, Category.assoc, levelCoeff, Pi.lift_comp_π, ← Category.assoc,
    freeModuleHomEquiv_postcomp, ModuleCat.lightLocallyConstantSectionsEquiv_map_app_apply,
    freeModuleHomEquiv_postcomp, lightMeasuresUnit_π_apply]
  exact (Finsupp.linearCombination_single R 1 _).trans (one_smul R _)

/-- The null sequence of unit vectors of `∏_ℕ R`, as a section over the convergent sequence. -/
private noncomputable def unitVectors :
    (∏ᶜ fun _ : ℕ ↦ (D).obj (ModuleCat.of R R)).obj.obj (op liftedSequence.{u}) :=
  (reducedLightFreeHomEquiv R (Under.mk inftyPoint.{u}) _ (nullSeqToPi R)).val

private lemma coord_unitVectors_sequencePoint (m n : ℕ) :
    coord (R := R) m unitVectors (sequencePoint n) = if n = m then 1 else 0 := by
  have h : (Pi.π (fun _ : ℕ ↦ (D).obj (ModuleCat.of R R)) m).hom.app (op liftedSequence.{u})
      unitVectors = (reducedLightFreeHomEquiv R (Under.mk inftyPoint.{u}) _
        (nullSeqToPi R ≫ Pi.π _ m)).val :=
    (reducedLightFreeHomEquiv_postcomp_val R (Under.mk inftyPoint.{u}) (nullSeqToPi R)
      (Pi.π _ m)).symm
  rw [coord, h, nullSeqToPi_comp_π]
  refine (ModuleCat.reducedLightFreeHomEquiv_nullSeqHomEquivFinsupp_symm_apply _ _ n).trans ?_
  classical simp only [Finsupp.single_apply, eq_comm]

private lemma coord_unitVectors_sequenceInfty (m : ℕ) :
    coord (R := R) m unitVectors sequenceInfty = 0 := by
  have h : (Pi.π (fun _ : ℕ ↦ (D).obj (ModuleCat.of R R)) m).hom.app (op liftedSequence.{u})
      unitVectors = (reducedLightFreeHomEquiv R (Under.mk inftyPoint.{u}) _
        (nullSeqToPi R ≫ Pi.π _ m)).val :=
    (reducedLightFreeHomEquiv_postcomp_val R (Under.mk inftyPoint.{u}) (nullSeqToPi R)
      (Pi.π _ m)).symm
  rw [coord, h]
  exact ModuleCat.lightLocallyConstantSectionsEquiv_reducedLightFreeHomEquiv_sequenceInfty _ _

variable (S) in
/-- The locus where the `m`th coordinate of the tail sums of the unit vectors indexed by
`levelMap S` is `1`: the pairs `(j, s)` such that `m` codes the pair of an index `n ≥ j` and the
image of `s` in `S_{n+1}`. -/
private noncomputable def tailSet (m : ℕ) : Set (liftedSequence.{u} ⊗ S : LightProfinite.{u}) :=
  (⋃ j ∈ Set.Iic m.unpair.1, fst liftedSequence.{u} S ⁻¹' {sequencePoint j}) ∩
    (S.proj (m.unpair.1 + 1) ∘ snd liftedSequence.{u} S) ⁻¹'
      {t | levelCode S m.unpair.1 t = m.unpair.2}

private lemma isClopen_tailSet (m : ℕ) : IsClopen (tailSet S m) :=
  ((Set.finite_Iic _).isClopen_biUnion fun j _ ↦ (isClopen_singleton_sequencePoint j).preimage
    (fst liftedSequence.{u} S).hom.hom.continuous).inter
      ((isClopen_discrete _).preimage
        ((S.proj _).hom.hom.continuous.comp (snd liftedSequence.{u} S).hom.hom.continuous))

private lemma mem_tailSet_sequencePoint (m n : ℕ) (s : S) :
    prodMk (sequencePoint n) s ∈ tailSet S m ↔ n ≤ m.unpair.1 ∧
      levelCode S m.unpair.1 (S.proj (m.unpair.1 + 1) s) = m.unpair.2 := by
  simp [tailSet]

private lemma notMem_tailSet_sequenceInfty (m : ℕ) (s : S) :
    prodMk sequenceInfty s ∉ tailSet S m := by
  simp [tailSet]

variable (R S) in
/-- The tail sums of the null family of unit vectors of `∏_ℕ R` indexed by `levelMap S`. Their
first term is the image of the Dirac measures. -/
private lemma exists_tailSum_unitVectors :
    ∃ W : (∏ᶜ fun _ : ℕ ↦ (D).obj (ModuleCat.of R R)).obj.obj (op (liftedSequence.{u} ⊗ S)),
      (∏ᶜ fun _ : ℕ ↦ (D).obj (ModuleCat.of R R)).obj.map (inftyPoint ▷ S).op W = 0 ∧
      W - (∏ᶜ fun _ : ℕ ↦ (D).obj (ModuleCat.of R R)).obj.map (natShift ▷ S).op W =
        (∏ᶜ fun _ : ℕ ↦ (D).obj (ModuleCat.of R R)).obj.map (levelMap S).op unitVectors ∧
      (∏ᶜ fun _ : ℕ ↦ (D).obj (ModuleCat.of R R)).obj.map (sequenceHead S).op W =
        S.freeModuleHomEquiv (lightMeasuresUnit R S ≫ levelCoeff S) := by
  classical
  obtain ⟨W, hW⟩ := exists_coord_eq fun m ↦ LocallyConstant.charFn R (isClopen_tailSet (S := S) m)
  have hWp (m : ℕ) (p) : coord m W p = if p ∈ tailSet S m then 1 else 0 := by
    rw [hW, LocallyConstant.coe_charFn, Set.indicator_apply, Pi.one_apply]
  refine ⟨W, coord_ext fun m p ↦ ?_, coord_ext fun m p ↦ ?_, coord_ext fun m s ↦ ?_⟩
  · induction p using prodMk_induction with | h a s
    rw [coord_map, coord_zero, whiskerRight_prodMk, inftyPoint_apply, hWp,
      ite_eq_right (notMem_tailSet_sequenceInfty m s)]
    rfl
  · induction p using prodMk_induction with | h c s
    rw [coord_sub, sub_apply, coord_map, coord_map, whiskerRight_prodMk, hWp, hWp]
    induction c using liftedSequence_cases with
    | hinfty =>
      rw [levelMap_prodMk_sequenceInfty, natShift_apply_infty, sub_self,
        coord_unitVectors_sequenceInfty]
    | hpoint n =>
      rw [levelMap_prodMk_sequencePoint, natShift_apply_sequencePoint,
        coord_unitVectors_sequencePoint]
      simp only [mem_tailSet_sequencePoint]
      have hiff : Nat.pair n (levelCode S n (S.proj (n + 1) s)) = m ↔
          n = m.unpair.1 ∧ levelCode S m.unpair.1 (S.proj (m.unpair.1 + 1) s) = m.unpair.2 := by
        constructor
        · intro h
          have h' : m.unpair = (n, levelCode S n (S.proj (n + 1) s)) := by rw [← h, Nat.unpair_pair]
          obtain rfl : n = m.unpair.1 := by rw [h']
          exact ⟨rfl, (congrArg Prod.snd h').symm⟩
        · rintro ⟨rfl, h⟩
          rw [h, Nat.pair_unpair]
      by_cases hc : levelCode S m.unpair.1 (S.proj (m.unpair.1 + 1) s) = m.unpair.2
      · simp only [hiff, hc, and_true]
        rcases lt_trichotomy n m.unpair.1 with h | h | h
        · simp [h.le, h.ne, Nat.succ_le_of_lt h]
        · simp [h]
        · simp [h.not_ge, h.ne', show ¬ n + 1 ≤ m.unpair.1 by omega]
      · simp [hiff, hc]
  · rw [coord_map, hWp, sequenceHead_apply, coord_unit_comp_levelCoeff]
    simp [mem_tailSet_sequencePoint]

/-- For a quotient `R` of `ℤ`, every map from the free module on `S` to a light solid module
extends along the Dirac measures to the measures on `S`. -/
theorem exists_lightMeasuresUnit_comp_eq (hR : Function.Surjective (Int.cast : ℤ → R))
    {M : LightCondMod R} (hM : IsLightSolid M) (g : (free R).obj S.toCondensed ⟶ M) :
    ∃ G, lightMeasuresUnit R S ≫ G = g := by
  let x := S.freeModuleHomEquiv g
  let A := S.sequenceApprox
  -- The differences of the approximations of `x` descend to a null section `v` over the convergent
  -- sequence, which extends to a map `E` out of `∏_ℕ R`.
  obtain ⟨v, hv, hvx⟩ := exists_map_levelMap_eq_sub x
  let e := reducedLightFreeHomEquiv R (Under.mk inftyPoint.{u}) M
  obtain ⟨E, hE⟩ := exists_nullSeqToPi_comp_eq hR hM (e.symm ⟨v, AddMonoidHom.mem_ker.mpr hv⟩)
  have hEv : E.hom.app (op liftedSequence.{u}) unitVectors = v := by
    refine (reducedLightFreeHomEquiv_postcomp_val R (Under.mk inftyPoint.{u}) (nullSeqToPi R)
      E).symm.trans ?_
    rw [hE, AddEquiv.apply_symm_apply]
  -- The image under `E` of the tail sums of the unit vectors is the null family `x - rₙ* x`: both
  -- have the same differences.
  obtain ⟨W, hW₀, hW, hWh⟩ := exists_tailSum_unitVectors R S
  let y := M.obj.map (snd liftedSequence.{u} S).op x - M.obj.map A.op x
  have hy : M.obj.map (inftyPoint ▷ S).op y = 0 := by
    have : inftyPoint ▷ S ≫ A = inftyPoint ▷ S ≫ snd liftedSequence.{u} S :=
      ConcreteCategory.hom_ext _ _ fun p ↦ by
        induction p using prodMk_induction with | h a s
        simp [A]
    rw [map_sub, LightCondMod.map_map, LightCondMod.map_map, this, sub_self]
  have hEW : E.hom.app (op (liftedSequence.{u} ⊗ S)) W = y := by
    refine hM.eq_of_sub_map_natShift_eq ?_ hy ?_
    · rw [← NatTrans.naturality_apply, hW₀, map_zero]
    · rw [← NatTrans.naturality_apply, ← map_sub, hW, NatTrans.naturality_apply, hEv, hvx]
      simp only [y, A, map_sub, LightCondMod.map_map, whiskerRight_snd]
      abel
  -- At the first index this extends `x - r₀* x`, and `r₀* x` factors through a finite quotient.
  have hhead : S.freeModuleHomEquiv (lightMeasuresUnit R S ≫ levelCoeff S ≫ E) =
      x - M.obj.map (S.approx 0).op x := by
    rw [← Category.assoc, freeModuleHomEquiv_postcomp, ← hWh, NatTrans.naturality_apply, hEW,
      map_sub, LightCondMod.map_map, LightCondMod.map_map,
      show sequenceHead S ≫ snd liftedSequence.{u} S = 𝟙 S from
        ConcreteCategory.hom_ext _ _ fun s ↦ by simp [sequenceHead_apply],
      show sequenceHead S ≫ A = S.approx 0 from
        ConcreteCategory.hom_ext _ _ fun s ↦ by simp [A, sequenceHead_apply]]
    simp
  obtain ⟨f, hf⟩ := S.exists_approx_eq_proj_comp 0
  obtain ⟨H, hH⟩ := exists_π_comp_section_eq (R := R) 0 (M.obj.map f.op x)
  refine ⟨limit.π (lightMeasuresDiagram R S) (op 0) ≫ H + levelCoeff S ≫ E,
    S.freeModuleHomEquiv.injective ?_⟩
  rw [Preadditive.comp_add, map_add, hH, hhead, LightCondMod.map_map, ← hf]
  exact add_sub_cancel _ _

end Extension

variable (S) in
/-- For a quotient `R` of `ℤ`, the light solidification of the free module `R[S]` on a light
profinite set `S` is the module `lim_n R[S_n]` of measures on `S`. -/
noncomputable def lightSolidificationFreeIso (hR : Function.Surjective (Int.cast : ℤ → R)) :
    (IsLightSolid (R := R)).ι.leftAdjoint.obj ((free R).obj S.toCondensed) ≅
      lightSolidMeasures R S :=
  let adj := Adjunction.ofIsRightAdjoint (IsLightSolid (R := R)).ι
  let p := (adj.homEquiv _ (lightSolidMeasures R S)).symm (lightMeasuresUnit R S)
  have hp : adj.unit.app ((free R).obj S.toCondensed) ≫ p.hom = lightMeasuresUnit R S :=
    (adj.homEquiv_unit (f := p)).symm.trans ((adj.homEquiv _ _).apply_symm_apply _)
  -- The unit of the solidification extends to the measures; this gives the inverse.
  have h := exists_lightMeasuresUnit_comp_eq hR
    ((IsLightSolid (R := R)).ι.leftAdjoint.obj ((free R).obj S.toCondensed)).property
    (adj.unit.app ((free R).obj S.toCondensed))
  { hom := p
    inv := ObjectProperty.homMk h.choose
    hom_inv_id := (adj.homEquiv _ _).injective <| by
      rw [adj.homEquiv_unit, adj.homEquiv_unit]
      change adj.unit.app _ ≫ p.hom ≫ h.choose = adj.unit.app _ ≫ 𝟙 _
      rw [reassoc_of% hp, h.choose_spec, Category.comp_id]
    inv_hom_id := by
      ext1
      refine eq_id_of_unit_comp hR ?_
      change lightMeasuresUnit R S ≫ h.choose ≫ p.hom = _
      rw [reassoc_of% h.choose_spec, hp] }

variable (S) in
/-- The solidification unit of `R[S]`, followed by `lightSolidificationFreeIso`, sends a point of
`S` to its Dirac measure. -/
@[reassoc (attr := simp)]
lemma unit_comp_lightSolidificationFreeIso_hom (hR : Function.Surjective (Int.cast : ℤ → R)) :
    (Adjunction.ofIsRightAdjoint (IsLightSolid (R := R)).ι).unit.app
        ((free R).obj S.toCondensed) ≫ (lightSolidificationFreeIso S hR).hom.hom =
      lightMeasuresUnit R S :=
  let adj := Adjunction.ofIsRightAdjoint (IsLightSolid (R := R)).ι
  (adj.homEquiv_unit (f := (lightSolidificationFreeIso S hR).hom)).symm.trans
    ((adj.homEquiv _ (lightSolidMeasures R S)).apply_symm_apply _)

/-- The universal property of the measures on a light profinite set `S`, for a quotient `R` of
`ℤ`: maps from `lim_n R[S_n]` to a light solid module `M` correspond to maps `R[S] ⟶ M`, that is
to sections of `M` over `S`, by restriction along the Dirac measures. -/
theorem lightMeasuresUnit_comp_bijective (hR : Function.Surjective (Int.cast : ℤ → R))
    {M : LightCondMod R} (hM : IsLightSolid M) :
    Function.Bijective fun G : lightMeasures R S ⟶ M ↦ lightMeasuresUnit R S ≫ G := by
  refine ⟨fun G G' h ↦ ?_, exists_lightMeasuresUnit_comp_eq hR hM⟩
  let adj := Adjunction.ofIsRightAdjoint (IsLightSolid (R := R)).ι
  let G₁ : lightSolidMeasures R S ⟶ ⟨M, hM⟩ := ObjectProperty.homMk G
  let G₂ : lightSolidMeasures R S ⟶ ⟨M, hM⟩ := ObjectProperty.homMk G'
  suffices G₁ = G₂ from congrArg (·.hom) this
  rw [← cancel_epi (lightSolidificationFreeIso S hR).hom]
  apply (adj.homEquiv _ _).injective
  rw [adj.homEquiv_unit, adj.homEquiv_unit, Functor.map_comp, Functor.map_comp]
  change adj.unit.app _ ≫ (lightSolidificationFreeIso S hR).hom.hom ≫ G =
    adj.unit.app _ ≫ (lightSolidificationFreeIso S hR).hom.hom ≫ G'
  rw [unit_comp_lightSolidificationFreeIso_hom_assoc,
    unit_comp_lightSolidificationFreeIso_hom_assoc]
  exact h

/-- The measures on an infinite light profinite set are isomorphic to `∏_ℕ R`. -/
theorem nonempty_lightSolidMeasures_iso_lightSolidPi [Infinite S] :
    Nonempty (lightSolidMeasures R S ≅ lightSolidPi R) := by
  obtain ⟨J, _, hJ, e, -⟩ := exists_lightMeasures_iso_pi R S
  have := hJ ‹_›
  obtain ⟨c⟩ := nonempty_equiv_of_countable (α := J) (β := ℕ)
  exact ⟨ObjectProperty.isoMk _ (e ≪≫ Pi.whiskerEquiv
    (g := fun _ : ℕ ↦ (D).obj (ModuleCat.of R R)) c fun _ ↦ Iso.refl _)⟩

/-- For a quotient `R` of `ℤ`, the measures on an infinite light profinite set are a separator of
light solid modules. -/
theorem isSeparator_lightSolidMeasures [Infinite S]
    (hR : Function.Surjective (Int.cast : ℤ → R)) : IsSeparator (lightSolidMeasures R S) :=
  (isSeparator_lightSolidPi hR).of_iso nonempty_lightSolidMeasures_iso_lightSolidPi.some.symm

end TauCeti
