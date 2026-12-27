/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.LeftKanExtension.Cocone
import Mathlib.CategoryTheory.LiftingProperties.Limits
import TauCeti.AlgebraicTopology.Quasicategory.Comma
import TauCeti.AlgebraicTopology.Quasicategory.Final.Colimit
import TauCeti.AlgebraicTopology.Quasicategory.Final.RightAnodyne
import TauCeti.AlgebraicTopology.Quasicategory.Final.TrivialFibrationCancellation
import TauCeti.AlgebraicTopology.Quasicategory.RightFibration.KanComplex
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.WeakHomotopyEquivalence

/-!
# Colimits preserved by left Kan extensions

Let `i : A ⟶ C` be the inclusion of a full subcategory of a quasicategory and `G : C ⟶ D` a map to
a quasicategory which is a left Kan extension of its restriction to `A`. Let `K ⋆ Δ[0] ⟶ C` be a
cocone with vertex `x`, and suppose that for every edge `y : i a ⟶ x` with `a` in `A` the simplicial
set `K ×_{C_{/x}} (C_{/x})_{y/}` is weakly contractible. This says that every such edge factors
through the diagram in an essentially unique way. If the image of the diagram in `D` has a colimit,
then `G` sends the cocone to a colimit cocone
(`SSet.coslice.isColimit_map_of_isLeftKanExtension`).

For the inclusion of the `κ`-compact objects and colimit cocones of `κ`-filtered diagrams the
condition holds, so that left Kan extensions from the `κ`-compact objects preserve `κ`-filtered
colimits.

For the proof, factor `K ⟶ C_{/x}` into a right anodyne map and a right fibration `E ⟶ C_{/x}`. The
restriction of `E ⟶ C ⟶ D` to the full subcategory `A ×_C E` has the same colimit as the restriction
to `A ×_C C_{/x}`, since `A ×_C E ⟶ A ×_C C_{/x}` is a right fibration with contractible fibres. As
`E ⟶ C` is a right fibration, `E ⟶ D` is again a left Kan extension from `A ×_C E`.

## References

* J. Lurie, *Higher Topos Theory*, Lemma 5.3.5.8 and Proposition 5.3.5.10.
-/

public section

universe u

open CategoryTheory Limits MorphismProperty Simplicial

namespace SSet

variable {A C D E S K : SSet.{u}}

namespace leftComma

instance rightFibration_π (i : A ⟶ C) [Quasicategory C] (x : C _⦋0⦌) :
    RightFibration (π i x) :=
  .of_isPullback (isPullback i x).flip

/-- If the source of `i : A ⟶ C` is a quasicategory, then so is `A ×_C C_{/x}`. -/
instance quasicategory [Quasicategory A] [Quasicategory C] (i : A ⟶ C) (x : C _⦋0⦌) :
    Quasicategory (leftComma i x) :=
  quasicategory_of_innerFibration (π i x)

variable {i : S ⟶ C} {σ : E ⟶ C} {s : A ⟶ S} {j : A ⟶ E}

/-- The map `A ×_E E_{/e} ⟶ S ×_C C_{/σ e}` of comma simplicial sets induced by a cartesian square
expressing `j : A ⟶ E` as the base change of `i : S ⟶ C` along `σ : E ⟶ C`. -/
noncomputable def baseChange (sq : IsPullback s j i σ) (e : E _⦋0⦌) :
    leftComma j e ⟶ leftComma i (σ.app _ e) :=
  lift (π j e ≫ s) (coconeMap j e ≫ σ) (by rw [inr_coconeMap_assoc, const_comp])
    (by rw [inl_coconeMap_assoc, Category.assoc, sq.w])

@[reassoc (attr := simp)]
lemma baseChange_π (sq : IsPullback s j i σ) (e : E _⦋0⦌) :
    baseChange sq e ≫ π i (σ.app _ e) = π j e ≫ s :=
  lift_π _ _ _ _

@[reassoc (attr := simp)]
lemma map_baseChange_coconeMap (sq : IsPullback s j i σ) (e : E _⦋0⦌) :
    join.map (baseChange sq e) (𝟙 _) ≫ coconeMap i (σ.app _ e) = coconeMap j e ≫ σ :=
  map_lift_coconeMap _ _ _ _

/-- Along a right fibration `σ`, the map of comma simplicial sets of a cartesian square is a trivial
fibration. -/
theorem rlp_baseChange (sq : IsPullback s j i σ) [RightFibration σ] (e : E _⦋0⦌) :
    (monomorphisms SSet.{u}).rlp (baseChange sq e) := by
  have h : 𝟙 _ ≫ const e ≫ σ = (const (σ.app _ e) : Δ[0] ⟶ C) := by
    rw [Category.id_comp, const_comp]
  let ψ : slice (const e : Δ[0] ⟶ E) ⟶ slice (const (σ.app _ e)) := slice.map (𝟙 _) σ h
  have hψ : (monomorphisms SSet.{u}).rlp ψ := slice.rlp_map_of_rightFibration σ _ _
  have w : toSlice j e ≫ ψ = baseChange sq e ≫ toSlice i _ := by
    apply slice.hom_ext
    rw [baseChange, lift_toSlice, Equiv.apply_symm_apply, slice.homEquiv_comp_map_coe,
      homEquiv_toSlice, join.map_id, Category.id_comp]
  refine (monomorphisms SSet.{u}).rlp.of_isPullback (f' := toSlice j e)
    (f := toSlice i (σ.app _ e)) (.of_bot ?_ w (isPullback i _).flip) hψ
  have h₁ : baseChange sq e ≫ π i _ = π j e ≫ s := lift_π _ _ _ _
  have h₂ : ψ ≫ slice.π _ = slice.π _ ≫ σ := slice.map_π _ _ _
  rw [h₁, h₂]
  exact (isPullback j e).flip.paste_vert sq.flip

/-- Left Kan extensions are stable under base change along right fibrations. -/
private lemma isColimit_pointwiseCocone_baseChange [Quasicategory C] [Quasicategory D]
    [Quasicategory S] (sq : IsPullback s j i σ) [RightFibration σ] {G : C ⟶ D} (e : E _⦋0⦌)
    (h : coslice.IsColimit _ (pointwiseCocone i (σ.app _ e) G)) :
    coslice.IsColimit _ (pointwiseCocone j e (σ ≫ G)) := by
  have hf : IsFinal (baseChange sq e) := by
    rw [← Category.comp_id (baseChange sq e),
      isFinal_precomp_iff_of_rlp_monomorphisms (rlp_baseChange sq e)]
    exact rightAnodyneExtensions.isFinal (rightAnodyneExtensions.id_mem _)
  have h₁ : baseChange sq e ≫ π i _ = π j e ≫ s := lift_π _ _ _ _
  have w : baseChange sq e ≫ (π i _ ≫ i ≫ G) ≫ 𝟙 D = π j e ≫ j ≫ σ ≫ G := by
    rw [Category.comp_id, reassoc_of% h₁, reassoc_of% sq.w]
  refine ((coslice.isColimit_map_iff_of_isFinal hf w _).2 h).of_val_eq ?_
  rw [coslice.objEquiv_map_app_coe, objEquiv_pointwiseCocone_coe, objEquiv_pointwiseCocone_coe,
    Category.comp_id, baseChange, map_lift_coconeMap_assoc, Category.assoc]

end leftComma

namespace coslice

/-- **Colimits preserved by left Kan extensions.** Let `i : S ⟶ C` be the inclusion of a full
subcategory of a quasicategory and `G : C ⟶ D` a map to a quasicategory which is a left Kan
extension of its restriction to `S`. Let `a` be a cocone with vertex `x` under a diagram
`p : K ⟶ C`, such that `K ×_{C_{/x}} (C_{/x})_{y/}` is weakly contractible for every vertex `y` of
`C_{/x}` whose image in `C` lies in `S`. If `p ≫ G` has a colimit, then the image of `a` is a
colimit cocone. -/
theorem isColimit_map_of_isLeftKanExtension [Quasicategory C] [Quasicategory D] [Quasicategory S]
    (i : S ⟶ C) [Mono i] (hi : ∀ n : ℕ, HasLiftingProperty ∂Δ[n + 1].ι i) {G : C ⟶ D}
    (hG : ∀ x, IsColimit _ (leftComma.pointwiseCocone i x G)) {p : K ⟶ C}
    {a : (coslice p) _⦋0⦌} {x : C _⦋0⦌} (hx : join.inr _ _ ≫ (objEquiv a).val = const x)
    (hK : ∀ y : (slice (const x : Δ[0] ⟶ C)) _⦋0⦌,
      (slice.π _).app _ y ∈ Set.range (i.app (.op ⦋0⦌)) →
        IsWeaklyContractible (comma (slice.homEquiv.symm ⟨(objEquiv a).val, hx⟩) y))
    (hp : ∃ c, IsColimit (p ≫ G) c) :
    IsColimit (p ≫ G) ((map (𝟙 K) G (Category.id_comp _)).app _ a) := by
  let f : K ⟶ slice (const x : Δ[0] ⟶ C) := slice.homEquiv.symm ⟨(objEquiv a).val, hx⟩
  -- Factor `f` into a right anodyne map `r` and a right fibration `ρ`.
  let F := factorizationData rightAnodyneExtensions rightFibrations f
  let E := F.Z
  let r : K ⟶ E := F.i
  let ρ : E ⟶ slice (const x : Δ[0] ⟶ C) := F.p
  have hr : rightAnodyneExtensions r := F.hi
  have hf : r ≫ ρ = f := F.fac
  have : RightFibration ρ := ⟨F.hp⟩
  have : Quasicategory E := quasicategory_of_innerFibration ρ
  let σ : E ⟶ C := ρ ≫ slice.π _
  -- The full subcategory `A` of `E`, with its projection to `S ×_C C_{/x}`.
  let A := pullback (leftComma.toSlice i x) ρ
  let t : A ⟶ leftComma i x := pullback.fst _ _
  let j : A ⟶ E := pullback.snd _ _
  have sqt : IsPullback t j (leftComma.toSlice i x) ρ := IsPullback.of_hasPullback _ _
  have sq : IsPullback (t ≫ leftComma.π i x) j i σ :=
    (sqt.flip.paste_vert (leftComma.isPullback i x).flip).flip
  have : Mono j := (monomorphisms SSet.{u}).of_isPullback sq (monomorphisms.infer_property i)
  have hj (n : ℕ) : HasLiftingProperty ∂Δ[n + 1].ι j := sq.hasLiftingProperty _
  have : RightFibration t := .of_isPullback sqt.flip
  have : Quasicategory A := quasicategory_of_innerFibration t
  -- The fibres of `t` are fibres of `ρ`, hence contractible.
  have ht : IsFinal t := by
    rw [← Category.comp_id t, isFinal_precomp_iff_of_rlp_monomorphisms]
    · exact rightAnodyneExtensions.isFinal (rightAnodyneExtensions.id_mem _)
    rw [RightFibration.rlp_monomorphisms_iff_isWeaklyContractible_fiber]
    intro z
    let y := (leftComma.toSlice i x).app _ z
    have hy : IsWeaklyContractible (comma f y) := hK y ⟨(leftComma.π i x).app _ z, by
      simpa only [NatTrans.comp_app_apply] using
        congr(($((leftComma.isPullback i x).w).app _ z))⟩
    have := (rightAnodyneExtensions_le_anodyneExtensions _
      (comma.rightAnodyneExtensions_map (i := ρ) y hr hf)).isWeakHomotopyEquivalence
    have : IsWeaklyContractible (comma ρ y) :=
      (isWeaklyContractible_iff_of_isWeakHomotopyEquivalence (comma.map (b := y) r hf)).1 hy
    have := RightFibration.isWeaklyContractible_fiber_of_isWeaklyContractible_comma ρ y
    exact .of_iso (fiber.isoOfIsPullback sqt.flip z).symm
  -- The cocone under `σ ≫ G` with vertex `G x`.
  let c : (coslice (σ ≫ G)) _⦋0⦌ := objEquiv.symm ⟨(slice.homEquiv ρ).val ≫ G, by
    rw [← slice.comp_π_assoc, Category.assoc]⟩
  have hrE : r ≫ (σ ≫ G) ≫ 𝟙 D = p ≫ G := by
    rw [Category.comp_id, Category.assoc, reassoc_of% hf, slice.comp_π_assoc,
      Equiv.apply_symm_apply, reassoc_of% (objEquiv a).property]
  have htA : t ≫ (leftComma.π i x ≫ i ≫ G) ≫ 𝟙 D = j ≫ σ ≫ G := by
    rw [Category.comp_id]
    simpa only [Category.assoc] using congr($(sq.w) ≫ G)
  have hc : IsColimit (σ ≫ G) c := by
    refine (isColimit_map_iff_of_isLeftKanExtension j hj
      (fun e ↦ leftComma.isColimit_pointwiseCocone_baseChange sq e (hG _))
      ((exists_isColimit_iff_of_isFinal hr.isFinal hrE).1 hp)
      ((exists_isColimit_iff_of_isFinal ht htA).2 ⟨_, hG x⟩) c).1 ?_
    refine ((isColimit_map_iff_of_isFinal ht htA _).2 (hG x)).of_val_eq ?_
    rw [objEquiv_map_app_coe, objEquiv_map_app_coe, leftComma.objEquiv_pointwiseCocone_coe,
      Equiv.apply_symm_apply, Category.comp_id, Category.comp_id, ← Category.assoc,
      ← Category.assoc, ← slice.homEquiv_comp_coe, ← sqt.w, slice.homEquiv_comp_coe,
      leftComma.homEquiv_toSlice]
  refine ((isColimit_map_iff_of_isFinal hr.isFinal hrE c).2 hc).of_val_eq ?_
  rw [objEquiv_map_app_coe, objEquiv_map_app_coe, Equiv.apply_symm_apply, Category.comp_id,
    join.map_id, Category.id_comp, ← Category.assoc, ← slice.homEquiv_comp_coe, hf,
    Equiv.apply_symm_apply]

end coslice

end SSet
