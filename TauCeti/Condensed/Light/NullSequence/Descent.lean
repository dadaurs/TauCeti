/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import TauCeti.Condensed.Light.NullSequence.Sections
public import TauCeti.Topology.Category.LightProfinite.Approximation

import TauCeti.Condensed.Light.Basic

/-!
# Descending the differences of approximations to a null sequence

Let `x` be a section of a light condensed module `M` over a light profinite set `S`, and let
`rₙ : S ⟶ S` be maps through the finite quotients of `S` that converge to the identity
(`LightProfinite.sequenceApprox`). The differences `rₙ₊₁* x - rₙ* x` form a null family over `S`.
The `n`th difference only depends on the image of a point in the finite quotient `S_{n+1}`, so the
family is the restriction of a single null section over the convergent sequence `ℕ∪{∞}`, whose
terms are indexed by the pairs of an index `n` and a point of `S_{n+1}`
(`TauCeti.exists_map_levelMap_eq_sub`). The restriction is along the map
`TauCeti.levelMap S : ℕ∪{∞} × S ⟶ ℕ∪{∞}`, which sends `(n, s)` to the code of the pair formed by
`n` and the image of `s`, and keeps the limit point.

The descent glues sections along finite jointly surjective families of maps
(`TauCeti.exists_map_eq_of_glue`). It reduces statements on sections of light solid modules over
`S` to null sequences: `TauCeti.Condensed.Light.Solid.Separator` uses it to show that a light
solid module without nonzero null sequences vanishes, and
`TauCeti.Condensed.Light.Solid.FreeMeasures` to extend a section over `S` to the measures on `S`.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory LightCondensed Opposite
  LightProfinite

namespace TauCeti

variable {R : Type u} [CommRing R] {M : LightCondMod R}

/-- A section `z` over `T` that glues along `p : T ⟶ ℕ∪{∞}` with `0` along a map `κ` fixing
infinity comes from a section over `ℕ∪{∞}` that vanishes at infinity and along `κ`. -/
lemma exists_map_eq_of_glue
    {T : LightProfinite.{u}} (p : T ⟶ liftedSequence.{u})
    (κ : liftedSequence.{u} ⟶ liftedSequence.{u}) (hκ : inftyPoint ≫ κ = inftyPoint)
    (hcov : ∀ c, c ∈ Set.range p ∨ c ∈ Set.range κ) {z : M.obj.obj (op T)}
    (hpp : ∀ ⦃W : LightProfinite.{u}⦄ (f g : W ⟶ T), f ≫ p = g ≫ p →
      M.obj.map f.op z = M.obj.map g.op z)
    (hpκ : ∀ ⦃W : LightProfinite.{u}⦄ (f : W ⟶ T) (g : W ⟶ liftedSequence.{u}), f ≫ p = g ≫ κ →
      M.obj.map f.op z = 0) :
    ∃ v : M.obj.obj (op liftedSequence.{u}), M.obj.map inftyPoint.op v = 0 ∧
      M.obj.map p.op v = z ∧ M.obj.map κ.op v = 0 := by
  let T' : Bool → LightProfinite.{u} := fun b ↦ bif b then T else liftedSequence.{u}
  let π : (b : Bool) → T' b ⟶ liftedSequence.{u}
    | true => p
    | false => κ
  let x : (b : Bool) → M.obj.obj (op (T' b))
    | true => z
    | false => 0
  have hπ (c : liftedSequence.{u}) : ∃ b t, π b t = c := by
    rcases hcov c with ⟨t, ht⟩ | ⟨t, ht⟩
    · exact ⟨true, t, ht⟩
    · exact ⟨false, t, ht⟩
  have hx ⦃W : LightProfinite.{u}⦄ (a b : Bool) (f : W ⟶ T' a) (g : W ⟶ T' b)
      (hfg : f ≫ π a = g ≫ π b) : M.obj.map f.op (x a) = M.obj.map g.op (x b) := by
    cases a <;> cases b
    · exact (map_zero _).trans (map_zero _).symm
    · exact (map_zero _).trans (hpκ g f hfg.symm).symm
    · exact (hpκ f g hfg).trans (map_zero _).symm
    · exact hpp f g hfg
  obtain ⟨v, hv⟩ := LightCondMod.exists_map_eq_of_jointly_surjective M π hπ x hx
  have hvκ : M.obj.map κ.op v = 0 := hv false
  exact ⟨v, by rw [← hκ, ← LightCondMod.map_map, hvκ, map_zero], hv true, hvκ⟩

section Descent

variable (S : LightProfinite.{u})

/-- An injective coding of the points of the `n + 1`st finite quotient of `S` by natural
numbers. -/
noncomputable def levelCode (n : ℕ) : S.component (n + 1) → ℕ :=
  (Countable.exists_injective_nat (S.component (n + 1))).choose

lemma levelCode_injective (n : ℕ) : Function.Injective (levelCode S n) :=
  (Countable.exists_injective_nat (S.component (n + 1))).choose_spec

/-- The function underlying `levelMap`. -/
private noncomputable def levelMapFun (p : (liftedSequence ⊗ S : LightProfinite.{u})) :
    liftedSequence.{u} :=
  (liftedSequenceEquiv (fst liftedSequence.{u} S p)).elim sequenceInfty fun n ↦
    sequencePoint (Nat.pair n (levelCode S n (S.proj (n + 1) (snd liftedSequence.{u} S p))))

private lemma levelMapFun_prodMk_sequencePoint (n : ℕ) (s : S) :
    levelMapFun S (prodMk (sequencePoint n) s) =
      sequencePoint (Nat.pair n (levelCode S n (S.proj (n + 1) s))) := by
  simp [levelMapFun]

private lemma levelMapFun_prodMk_sequenceInfty (s : S) :
    levelMapFun S (prodMk sequenceInfty s) = sequenceInfty := by
  simp [levelMapFun]

private lemma continuous_levelMapFun : Continuous (levelMapFun S) := by
  refine continuous_of_isClopen_preimage_sequencePoint fun k ↦ ?_
  have hset : levelMapFun S ⁻¹' {sequencePoint k} =
      fst liftedSequence.{u} S ⁻¹' {sequencePoint k.unpair.1} ∩
        (S.proj (k.unpair.1 + 1) ∘ snd liftedSequence.{u} S) ⁻¹'
          {c | levelCode S k.unpair.1 c = k.unpair.2} := by
    ext p
    induction p using prodMk_induction with | h c s
    induction c using liftedSequence_cases with
    | hpoint n =>
      simp only [Set.mem_preimage, levelMapFun_prodMk_sequencePoint, Set.mem_singleton_iff,
        sequencePoint_inj, Set.mem_inter_iff, fst_prodMk, Function.comp_apply, snd_prodMk,
        Set.mem_ofPred_eq]
      constructor
      · rintro rfl
        rw [Nat.unpair_pair]
        exact ⟨rfl, rfl⟩
      · rintro ⟨rfl, h⟩
        rw [h, Nat.pair_unpair]
    | hinfty => simp [levelMapFun_prodMk_sequenceInfty]
  rw [hset]
  exact ((isClopen_singleton_sequencePoint _).preimage
    (fst liftedSequence.{u} S).hom.hom.continuous).inter
      ((isClopen_discrete _).preimage
        ((S.proj _).hom.hom.continuous.comp (snd liftedSequence.{u} S).hom.hom.continuous))

/-- A map from `ℕ∪{∞} × S` to `ℕ∪{∞}` that keeps the limit point and records, at a finite index
`n`, the index and the image of a point in the `n + 1`st finite quotient of `S`. -/
noncomputable def levelMap : liftedSequence.{u} ⊗ S ⟶ liftedSequence.{u} :=
  CompHausLike.ofHom _ ⟨levelMapFun S, continuous_levelMapFun S⟩

private lemma levelMap_apply (p : (liftedSequence ⊗ S : LightProfinite.{u})) :
    levelMap S p = levelMapFun S p := (rfl)

/-- At a finite index `n`, the family `levelMap S` records `n` and the image of the point in the
`n + 1`st finite quotient. -/
@[simp]
lemma levelMap_prodMk_sequencePoint (n : ℕ) (s : S) :
    levelMap S (prodMk (sequencePoint n) s) =
      sequencePoint (Nat.pair n (levelCode S n (S.proj (n + 1) s))) :=
  levelMapFun_prodMk_sequencePoint S n s

/-- The family `levelMap S` keeps the limit point. -/
@[simp]
lemma levelMap_prodMk_sequenceInfty (s : S) :
    levelMap S (prodMk sequenceInfty s) = sequenceInfty :=
  levelMapFun_prodMk_sequenceInfty S s

private lemma levelMap_eq_sequenceInfty_iff (p : (liftedSequence ⊗ S : LightProfinite.{u})) :
    levelMap S p = sequenceInfty ↔ fst liftedSequence.{u} S p = sequenceInfty := by
  induction p using prodMk_induction with | h c s
  induction c using liftedSequence_cases with
  | hpoint n => simp
  | hinfty => simp

/-- Two points with the same image under `levelMap` lie both at infinity, or have the same
images under the approximation family and under its shift. -/
private lemma levelMap_eq_imp (p q : (liftedSequence ⊗ S : LightProfinite.{u}))
    (h : levelMap S p = levelMap S q) :
    (fst liftedSequence.{u} S p = sequenceInfty ∧ fst liftedSequence.{u} S q = sequenceInfty) ∨
      (S.sequenceApprox p = S.sequenceApprox q ∧
        (natShift ▷ S ≫ S.sequenceApprox) p = (natShift ▷ S ≫ S.sequenceApprox) q) := by
  induction p using prodMk_induction with | h c s
  induction q using prodMk_induction with | h c' s'
  have hp := levelMap_eq_sequenceInfty_iff S (prodMk c s)
  have hq := levelMap_eq_sequenceInfty_iff S (prodMk c' s')
  induction c using liftedSequence_cases with
  | hinfty =>
    exact Or.inl ⟨rfl, hq.mp (h.symm.trans (levelMap_prodMk_sequenceInfty S s))⟩
  | hpoint n =>
    induction c' using liftedSequence_cases with
    | hinfty =>
      exact absurd (hp.mp (h.trans (levelMap_prodMk_sequenceInfty S s'))) (by simp)
    | hpoint n' =>
      right
      have h' := h
      rw [levelMap_apply, levelMap_apply, levelMapFun_prodMk_sequencePoint,
        levelMapFun_prodMk_sequencePoint, sequencePoint_inj, Nat.pair_eq_pair] at h'
      obtain ⟨rfl, h'⟩ := h'
      have hs := levelCode_injective S n h'
      have hs' : S.proj n s = S.proj n s' := by
        rw [← S.proj_comp_transitionMap' n, Function.comp_apply, Function.comp_apply, hs]
      simp only [ConcreteCategory.comp_apply, whiskerRight_prodMk, natShift_apply_sequencePoint,
        sequenceApprox_prodMk_sequencePoint]
      exact ⟨S.approx_eq_of_proj_eq hs', S.approx_eq_of_proj_eq hs⟩

open Classical in
/-- The function underlying `offLevelMap`. -/
private noncomputable def offLevelMapFun (c : liftedSequence.{u}) : liftedSequence.{u} :=
  if c ∈ Set.range (levelMap S) ∧ c ≠ sequenceInfty then sequenceInfty else c

private lemma continuous_offLevelMapFun : Continuous (offLevelMapFun S) := by
  refine continuous_of_isClopen_preimage_sequencePoint fun k ↦ ?_
  by_cases hk : sequencePoint k ∈ Set.range (levelMap S)
  · convert isClopen_empty
    ext c
    simp only [offLevelMapFun, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false,
      iff_false]
    split_ifs with hc
    · exact sequenceInfty_ne_sequencePoint k
    · rintro rfl
      exact hc ⟨hk, sequencePoint_ne_sequenceInfty k⟩
  · convert isClopen_singleton_sequencePoint k
    ext c
    simp only [offLevelMapFun, Set.mem_preimage, Set.mem_singleton_iff]
    split_ifs with hc
    · exact ⟨fun h ↦ absurd h (sequenceInfty_ne_sequencePoint k), fun h ↦ absurd (h ▸ hc.1) hk⟩
    · rfl

/-- The map from `ℕ∪{∞}` to itself that sends the finite points in the image of `levelMap S` to
infinity and fixes the other points. -/
private noncomputable def offLevelMap : liftedSequence.{u} ⟶ liftedSequence.{u} :=
  CompHausLike.ofHom _ ⟨offLevelMapFun S, continuous_offLevelMapFun S⟩

private lemma offLevelMap_apply (c : liftedSequence.{u}) : offLevelMap S c = offLevelMapFun S c :=
  (rfl)

private lemma inftyPoint_comp_offLevelMap : inftyPoint ≫ offLevelMap S = inftyPoint :=
  ConcreteCategory.hom_ext _ _ fun _ ↦ by simp [offLevelMap_apply, offLevelMapFun]

/-- Every point of `ℕ∪{∞}` is in the image of `levelMap S` or fixed by `offLevelMap S`. -/
private lemma mem_range_levelMap_or (c : liftedSequence.{u}) :
    c ∈ Set.range (levelMap S) ∨ offLevelMap S c = c := by
  by_cases hc : c ∈ Set.range (levelMap S)
  · exact Or.inl hc
  · exact Or.inr (by simp [offLevelMap_apply, offLevelMapFun, hc])

/-- The images of `levelMap S` and `offLevelMap S` only meet at infinity. -/
private lemma fst_eq_sequenceInfty_of_offLevelMap_eq {c : liftedSequence.{u}}
    {p : (liftedSequence ⊗ S : LightProfinite.{u})} (h : offLevelMap S c = levelMap S p) :
    fst liftedSequence.{u} S p = sequenceInfty := by
  rw [← levelMap_eq_sequenceInfty_iff, ← h, offLevelMap_apply, offLevelMapFun]
  split_ifs with hc
  · rfl
  · have hc' : offLevelMap S c = c := by
      rw [offLevelMap_apply, offLevelMapFun]
      split_ifs
      rfl
    rw [hc'] at h
    by_contra hne
    exact hc ⟨⟨p, h.symm⟩, h ▸ hne⟩

end Descent

/-- The differences `rₙ₊₁* x - rₙ* x` of the approximations of a section `x` through the finite
quotients of `S` are the restriction along `levelMap S` of a null section over the convergent
sequence. -/
theorem exists_map_levelMap_eq_sub {S : LightProfinite.{u}} (x : M.obj.obj (op S)) :
    ∃ v : M.obj.obj (op liftedSequence.{u}), M.obj.map inftyPoint.op v = 0 ∧
      M.obj.map (levelMap S).op v =
        M.obj.map (natShift ▷ S ≫ S.sequenceApprox).op x - M.obj.map S.sequenceApprox.op x := by
  let A := S.sequenceApprox
  let A' := natShift ▷ S ≫ S.sequenceApprox
  -- The differences form a null family.
  let z := M.obj.map A'.op x - M.obj.map A.op x
  have hz : M.obj.map (inftyPoint ▷ S).op z = 0 := by
    rw [map_sub, ← LightCondMod.map_map M A (natShift ▷ S) x, map_inftyPoint_map_natShift,
      sub_self]
  have hzΦ ⦃W : LightProfinite.{u}⦄ (f g : W ⟶ liftedSequence.{u} ⊗ S)
      (hfg : f ≫ levelMap S = g ≫ levelMap S) : M.obj.map f.op z = M.obj.map g.op z := by
    refine LightCondMod.ext_of_isClosed_cover M
      (K₁ := {w | A (f w) = A (g w) ∧ A' (f w) = A' (g w)})
      (K₂ := {w | fst liftedSequence.{u} S (f w) = sequenceInfty ∧
        fst liftedSequence.{u} S (g w) = sequenceInfty})
      ((isClosed_eq (f ≫ A).hom.hom.continuous (g ≫ A).hom.hom.continuous).inter
        (isClosed_eq (f ≫ A').hom.hom.continuous (g ≫ A').hom.hom.continuous))
      ((isClosed_singleton.preimage (f ≫ fst _ _).hom.hom.continuous).inter
        (isClosed_singleton.preimage (g ≫ fst _ _).hom.hom.continuous))
      (fun w ↦ (levelMap_eq_imp S _ _ (ConcreteCategory.congr_hom hfg w)).symm)
      (fun T π hπ ↦ ?_) fun T π hπ ↦ ?_
    · simp only [z, map_sub, LightCondMod.map_map]
      rw [show π ≫ f ≫ A = π ≫ g ≫ A from ConcreteCategory.hom_ext _ _ fun t ↦ (hπ t).1,
        show π ≫ f ≫ A' = π ≫ g ≫ A' from ConcreteCategory.hom_ext _ _ fun t ↦ (hπ t).2]
    · rw [LightCondMod.map_map, LightCondMod.map_map,
        map_eq_zero_of_fst_eq_sequenceInfty hz (π ≫ f) fun t ↦ (hπ t).1,
        map_eq_zero_of_fst_eq_sequenceInfty hz (π ≫ g) fun t ↦ (hπ t).2]
  -- Glue `z` along `levelMap S` with `0` along `offLevelMap S`; the images of the two maps only
  -- meet at infinity, where `z` vanishes.
  obtain ⟨v, hv, hvz, -⟩ := exists_map_eq_of_glue (levelMap S) (offLevelMap S)
    (inftyPoint_comp_offLevelMap S)
    (fun c ↦ (mem_range_levelMap_or S c).imp_right fun hc ↦ ⟨c, hc⟩) hzΦ fun _ f _ hfg ↦
      map_eq_zero_of_fst_eq_sequenceInfty hz f fun w ↦
        fst_eq_sequenceInfty_of_offLevelMap_eq S (ConcreteCategory.congr_hom hfg w).symm
  exact ⟨v, hv, hvz⟩

end TauCeti
