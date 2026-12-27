/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.CardinalFiltered
public import TauCeti.AlgebraicTopology.SimplicialSet.WeaklyContractible
import TauCeti.AlgebraicTopology.Quasicategory.CardinalFiltered.PullbackCoslice
import TauCeti.AlgebraicTopology.Quasicategory.RightFibration.KanComplex
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.Join
import TauCeti.AlgebraicTopology.SimplicialSet.CardinalFiltered.Coslice
import TauCeti.AlgebraicTopology.SimplicialSet.CardinalFiltered.WeaklyContractible
import TauCeti.AlgebraicTopology.SimplicialSet.Join.Associator
import TauCeti.AlgebraicTopology.SimplicialSet.Join.Cylinder
import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.FiniteExtension

/-!
# Weakly contractible left fibrations over a filtered simplicial set

Let `v : V ⟶ K` be a left fibration of quasicategories, with `K` a `κ`-filtered simplicial set for a
regular cardinal `κ`. Then `V` is weakly contractible if and only if it is `κ`-filtered
(`SSet.LeftFibration.isCardinalFiltered_iff_isWeaklyContractible`). In terms of the functor `F` from
`K` to spaces classified by `v`, this says that a `κ`-filtered colimit of spaces is contractible
exactly when the category of elements of `F` is `κ`-filtered.

For `κ = ℵ₀`, let `T ⟶ V` be a finite diagram. Its extension to the cone on `T` exists after an
anodyne extension `S ⟶ Y` of a finite simplicial set `S` over `V`, through which `T ⟶ V` factors.
Since `K` is filtered, `S ⟶ V` can be transported into a fibre of `v`. This fibre is a Kan complex,
so the transported map extends to `Y`, and we obtain a cocone on the transported diagram
`T ⟶ V`. This cocone is carried back to the original diagram along the transport. The case of a
general `κ` follows by `SSet.LeftFibration.isCardinalFiltered_of_aleph0`.

## References

* J. Lurie, *Higher Topos Theory*, Lemma 5.3.1.20 and Proposition 5.3.2.5.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits HomotopicalAlgebra Simplicial

universe w u

namespace SSet

open modelCategoryQuillen

variable {V K : SSet.{u}} {κ : Cardinal.{w}}

/-- For a left fibration `p : X ⟶ Y`, the map `X_{/a} ⟶ X ×_Y Y_{/(a ≫ p)}` is a Kan fibration. -/
private lemma fibration_lift_slice {X Y : SSet.{u}} (p : X ⟶ Y) [LeftFibration p] (a : Δ[0] ⟶ X) :
    Fibration (pullback.lift (slice.π a) (slice.map (q := a ≫ p) (𝟙 _) p (Category.id_comp _))
      (slice.map_π _ _ _).symm) := by
  let j := (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι
  -- The target is that of the relative slice map of `p` along the empty subcomplex of `Δ[0]`.
  let m := slice.map (p := j ≫ a) (q := j ≫ a ≫ p) (𝟙 _) p (Category.id_comp _)
  let r := slice.map (p := a ≫ p) (q := j ≫ a ≫ p) j (𝟙 Y) (by simp)
  have := slice.isIso_π (p := j ≫ a) Subcomplex.not_nonempty_bot
  have := slice.isIso_π (p := j ≫ a ≫ p) Subcomplex.not_nonempty_bot
  have hs : IsPullback (pullback.fst m r ≫ slice.π (j ≫ a)) (pullback.snd m r) p
      (slice.π (a ≫ p)) := by
    rw [← Category.comp_id (slice.π (a ≫ p)),
      ← slice.map_π j (𝟙 Y) (q := j ≫ a ≫ p) (by simp)]
    exact (IsPullback.of_hasPullback m r).paste_horiz (.of_horiz_isIso ⟨(slice.map_π _ _ _).symm⟩)
  have heq : slice.restrictionMap j p a ≫ hs.isoPullback.hom =
      pullback.lift (slice.π a) (slice.map (q := a ≫ p) (𝟙 _) p (Category.id_comp _))
        (slice.map_π _ _ _).symm := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst, Category.assoc, hs.isoPullback_hom_fst,
        slice.restrictionMap_fst_assoc, slice.map_π, Category.comp_id]
    · rw [Category.assoc, hs.isoPullback_hom_snd, pullback.lift_snd]
      exact slice.restrictionMap_snd j p a
  rw [← heq]
  infer_instance

/-- Homotopy extension for cocones over a left fibration `p : X ⟶ Y`: a homotopy of a diagram in `X`
extends to a given cocone on its end if this is the case for the image in `Y`. -/
private lemma exists_extension_map_ι₁_id {T X Y : SSet.{u}} (p : X ⟶ Y) [LeftFibration p]
    (f : join T Δ[0] ⟶ X) (H : T ⊗ Δ[1] ⟶ X) (h : join.inl _ _ ≫ f = ι₁ ≫ H)
    (e : join (T ⊗ Δ[1]) Δ[0] ⟶ Y) (he : join.map ι₁ (𝟙 _) ≫ e = f ≫ p)
    (he' : join.inl _ _ ≫ e = H ≫ p) :
    ∃ a : join (T ⊗ Δ[1]) Δ[0] ⟶ X, join.inl _ _ ≫ a = H := by
  obtain ⟨x, hx₀⟩ : ∃ x : Δ[0] ⟶ X, join.inr _ _ ≫ f = x := ⟨_, rfl⟩
  have hx : join.inr _ _ ≫ e = x ≫ p := by
    rw [← hx₀, Category.assoc, ← he, join.inr_map_assoc, Category.id_comp]
  let φ : T ⟶ slice x := slice.homEquiv.symm ⟨f, hx₀⟩
  let ψ : T ⊗ Δ[1] ⟶ slice (x ≫ p) := slice.homEquiv.symm ⟨e, hx⟩
  let P := pullback.lift (slice.π x) (slice.map (q := x ≫ p) (𝟙 _) p (Category.id_comp _))
      (slice.map_π _ _ _).symm
  have hP : P ≫ pullback.fst _ _ = slice.π x := pullback.lift_fst _ _ _
  have hP' : P ≫ pullback.snd _ _ = slice.map (𝟙 _) p (Category.id_comp _) :=
    pullback.lift_snd _ _ _
  have : Fibration P := fibration_lift_slice p x
  have := rightAnodyneExtensions_le_anodyneExtensions _ (rightAnodyneExtensions_ι₁ T) _
    (mem_fibrations P)
  have sq : CommSq φ ι₁ P (pullback.lift H ψ (by
      rw [slice.comp_π, Equiv.apply_symm_apply, he'])) := ⟨by
    refine pullback.hom_ext ?_ (slice.hom_ext ?_)
    · rw [Category.assoc, Category.assoc, hP, pullback.lift_fst, slice.comp_π,
        Equiv.apply_symm_apply, h]
    · rw [Category.assoc, Category.assoc, hP', pullback.lift_snd,
        slice.homEquiv_comp_map_coe, slice.homEquiv_comp_coe, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply, he, join.map_id, Category.id_comp]⟩
  refine ⟨(slice.homEquiv sq.lift).val, ?_⟩
  rw [← slice.comp_π, ← hP, sq.fac_right_assoc, pullback.lift_fst]

/-- A weakly contractible left fibration over an `ℵ₀`-filtered simplicial set is `ℵ₀`-filtered. -/
theorem LeftFibration.isCardinalFiltered_aleph0
    [K.IsCardinalFiltered Cardinal.aleph0.{w}] [IsWeaklyContractible V] (v : V ⟶ K)
    [LeftFibration v] : V.IsCardinalFiltered Cardinal.aleph0.{w} where
  exists_join_extension T hT t := by
    have : T.Finite := ⟨(hasCardinalLT_aleph0_iff _).1 hT⟩
    have : Fact Cardinal.aleph0.{w}.IsRegular := ⟨Cardinal.isRegular_aleph0⟩
    have : (join T Δ[0]).Finite := ⟨(hasCardinalLT_aleph0_iff _).1 (hasCardinalLT_N_join hT
      (hasCardinalLT_of_finite _ Cardinal.aleph0.{w} le_rfl))⟩
    obtain ⟨S, Y, _, s, j, t', b, hj, rfl, hb⟩ :=
      IsWeaklyContractible.exists_anodyneExtensions_extension (join.inl T Δ[0]) t
    -- Transport `s` along a cocone on its image in `K`.
    obtain ⟨c, hc⟩ := IsCardinalFiltered.exists_join_extension (K := K)
      (hasCardinalLT_of_finite S.N Cardinal.aleph0.{w} le_rfl) (s ≫ v)
    have := (leftAnodyneExtensions_ι₀ S).hasLiftingProperty v
    have sq : CommSq s ι₀ v (join.cylinderToCocone S ≫ c) :=
      ⟨by rw [join.ι₀_cylinderToCocone_assoc, hc]⟩
    -- Its end lies in a fibre of `v`, which is a Kan complex, so it extends to `Y`.
    let k : K _⦋0⦌ := yonedaEquiv (join.inr S Δ[0] ≫ c)
    have hk : (ι₁ ≫ sq.lift) ≫ v = const k := by
      rw [Category.assoc, sq.fac_right, join.ι₁_cylinderToCocone_assoc,
        ← yonedaEquiv.symm_apply_apply (join.inr S Δ[0] ≫ c), yonedaEquiv_symm_zero, comp_const]
    obtain ⟨g, hg, hgv⟩ : ∃ g : Y ⟶ V, j ≫ g = ι₁ ≫ sq.lift ∧ g ≫ v = const k := by
      let φ : S ⟶ fiber v k := fiber.lift (ι₁ ≫ sq.lift) v k hk
      have := fiber.kanComplex_of_leftFibration v k
      have := hj _ ((fibration_iff _).1 ((isFibrant_iff_of_isTerminal
        (stdSimplex.isTerminalObj₀.from (fiber v k : SSet.{u})) stdSimplex.isTerminalObj₀).1 this))
      have sq' : CommSq φ j (stdSimplex.isTerminalObj₀.from (fiber v k : SSet.{u}))
          (stdSimplex.isTerminalObj₀.from Y) := ⟨stdSimplex.isTerminalObj₀.hom_ext _ _⟩
      exact ⟨sq'.lift ≫ (fiber v k).ι, by rw [sq'.fac_left_assoc, fiber.lift_ι], by simp⟩
    -- The transport extends to cocones, since its image in `K` does: this image is the
    -- restriction of a cocone on `S ⋆ Δ[0]` with the same cone point.
    let r : join (join S Δ[0]) Δ[0] ⟶ join S Δ[0] := (join.associator _ _ _).hom ≫
      join.map (𝟙 _) (stdSimplex.isTerminalObj₀.from _)
    have hr : join.inl _ _ ≫ r = 𝟙 _ := by
      rw [join.inl_associator_hom_assoc, ← join.map_comp, Category.comp_id,
        stdSimplex.isTerminalObj₀.hom_ext (join.inl _ _ ≫ _) (𝟙 _), join.map_id]
    have hr' : join.map (join.inr S Δ[0]) (𝟙 _) ≫ r =
        stdSimplex.isTerminalObj₀.from _ ≫ join.inr _ _ := by
      rw [← join.inr_associator_inv_assoc, Iso.inv_hom_id_assoc, join.inr_map]
    obtain ⟨a, ha'⟩ := exists_extension_map_ι₁_id v (b ≫ g) (t' ▷ Δ[1] ≫ sq.lift)
      (by rw [reassoc_of% hb, hg, ι₁_comp_assoc])
      (join.map (t' ▷ Δ[1] ≫ join.cylinderToCocone S) (𝟙 _) ≫ r ≫ c) (by
        have h : ι₁ ≫ t' ▷ Δ[1] ≫ join.cylinderToCocone S =
            stdSimplex.isTerminalObj₀.from T ≫ join.inr S Δ[0] := by
          rw [ι₁_comp_assoc, join.ι₁_cylinderToCocone, ← Category.assoc]
          congr 1
        rw [← join.map_comp_assoc, h, Category.assoc b, hgv, comp_const, join.map_comp_assoc,
          reassoc_of% hr',
          ← yonedaEquiv.symm_apply_apply (join.inr S Δ[0] ≫ c), yonedaEquiv_symm_zero, comp_const,
          comp_const]) (by
        rw [join.inl_map_assoc, reassoc_of% hr, Category.assoc, Category.assoc, sq.fac_right])
    refine ⟨join.map ι₀ (𝟙 _) ≫ a, ?_⟩
    rw [join.inl_map_assoc, ha', ι₀_comp_assoc, sq.fac_left]

/-- **Weakly contractible left fibrations over a filtered simplicial set are filtered**: if
`V ⟶ K` is a left fibration of quasicategories with `K` a `κ`-filtered simplicial set, for a regular
cardinal `κ`, then `V` is `κ`-filtered exactly when it is weakly contractible. -/
theorem LeftFibration.isCardinalFiltered_iff_isWeaklyContractible [Quasicategory V]
    [Fact κ.IsRegular] [K.IsCardinalFiltered κ] (v : V ⟶ K) [LeftFibration v] :
    V.IsCardinalFiltered κ ↔ IsWeaklyContractible V := by
  have hκ : Cardinal.aleph0 ≤ κ := (Fact.out : κ.IsRegular).aleph0_le
  refine ⟨fun _ ↦ IsCardinalFiltered.isWeaklyContractible hκ, fun _ ↦ ?_⟩
  have := IsCardinalFiltered.of_le K hκ
  have : V.IsCardinalFiltered Cardinal.aleph0.{w} := isCardinalFiltered_aleph0 v
  exact isCardinalFiltered_of_aleph0 v

end SSet
