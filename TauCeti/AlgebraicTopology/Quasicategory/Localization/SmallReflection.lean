/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CompactObject
public import TauCeti.AlgebraicTopology.Quasicategory.Localization.LocalObjects
public import TauCeti.AlgebraicTopology.SimplicialSet.ULift
import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.FilteredSlice
import TauCeti.AlgebraicTopology.Quasicategory.Limit.SliceLifting
import TauCeti.AlgebraicTopology.Quasicategory.Localization.ColimitReflection
import TauCeti.AlgebraicTopology.Quasicategory.RightFibration.TransportEquivalence
import TauCeti.AlgebraicTopology.SimplicialSet.Join.Small
import TauCeti.AlgebraicTopology.SimplicialSet.SmallFactorization
import TauCeti.AlgebraicTopology.SimplicialSet.SmallFamily

/-!
# Reflections by the small object argument over compact objects

Let `C` be a quasicategory with `κ`-filtered colimits and `j : D ⟶ C` a fully faithful functor from
a small quasicategory whose values are `κ`-compact, for instance a small model of the
`κ`-compact objects. Suppose that diagrams in `D` with fewer than `κ` nondegenerate simplices have
cocones which `j` sends to colimit cocones. Let `W` be a set of edges of `D`. We show that the
colimit `x` of a small diagram `A ⟶ D ⟶ C` has a reflection in the full subcategory of the objects
of `C` which are local for the image of `W`
(`SSet.exists_isInitialVertex_comma_localObjects_of_small`).

The small object argument factors `A ⟶ D` as `A ⟶ E ⟶ D`, attaching to `A` three kinds of cells
over `D`:

* the horns `Λ[n + 1, i]` with `0 < i`, so that `E ⟶ D` is a right fibration;
* the horns `Λ[n + 1, 0]` over the simplices whose first edge is in `W`, so that transport in
  `E ⟶ D` along the edges of `W` is an equivalence. Hence the colimit of `E ⟶ D ⟶ C` is local;
* the inclusions `Y ⟶ Y ⋆ Δ[0]` over the cocones in `D` which `j` sends to colimit cocones, for `Y`
  with fewer than `κ` nondegenerate simplices, so that `E` is `κ`-filtered.

A local object does not see these cells, because the corresponding lifts against restrictions of
cones exist. So the colimit of `E ⟶ D ⟶ C` is the reflection of `x`.

In contrast with the usual construction of localizations, no transfinite iteration takes place
in `C`.

## Main results

* `SSet.exists_isInitialVertex_comma_localObjects_of_small`: the existence of the reflection.

## References

* J. Lurie, *Higher Topos Theory*, Propositions 5.5.4.2 and 5.5.4.15.
-/

public section

open CategoryTheory Limits MorphismProperty Opposite Simplicial

universe w u

namespace SSet

private lemma small_sigma_stdSimplex (m : ℕ) :
    Small.{w} (Σ n : ℕ, (Δ[m] : SSet.{max w u}) _⦋n⦌) := by
  have (n : ℕ) : Small.{w} ((Δ[m] : SSet.{max w u}) _⦋n⦌) :=
    small_of_injective stdSimplex.objEquiv.injective
  infer_instance

private lemma small_sigma_subcomplex {X : SSet.{u}} [Small.{w} (Σ n : ℕ, X _⦋n⦌)]
    (A : X.Subcomplex) : Small.{w} (Σ n : ℕ, (A : SSet) _⦋n⦌) :=
  small_of_injective (f := fun x ↦ (⟨x.1, x.2.val⟩ : Σ n : ℕ, X _⦋n⦌)) (by
    rintro ⟨n, x⟩ ⟨m, y⟩ h
    obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 h
    exact Sigma.ext rfl (heq_of_eq (Subtype.ext (eq_of_heq h))))

private lemma small_sigma_uliftFunctor (X : SSet.{w}) :
    Small.{w} (Σ n : ℕ, (uliftFunctor.{u}.obj X) _⦋n⦌) :=
  small_of_injective (f := fun x ↦ (⟨x.1, x.2.down⟩ : Σ n : ℕ, X _⦋n⦌)) (by
    rintro ⟨n, x⟩ ⟨m, y⟩ h
    obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 h
    exact Sigma.ext rfl (heq_of_eq (ULift.ext (eq_of_heq h))))

private lemma hasCardinalLT_N_of_iso {X Y : SSet.{u}} (e : X ≅ Y) {κ : Cardinal.{w}}
    (h : HasCardinalLT Y.N κ) : HasCardinalLT X.N κ := by
  refine h.of_injective (fun x ↦ N.mk (e.hom.app _ x.simplex)
    ((nonDegenerate_iff_of_isIso _ _).2 x.nonDegenerate)) (Function.LeftInverse.injective
      (g := fun y ↦ N.mk (e.inv.app _ y.simplex)
        ((nonDegenerate_iff_of_isIso _ _).2 y.nonDegenerate)) fun x ↦ ?_)
  obtain ⟨n, y, rfl⟩ := x.mk_surjective
  refine (N.ext_iff _ _).2 ?_
  change S.mk (e.inv.app _ (e.hom.app _ y.val)) = S.mk y.val
  rw [Iso.hom_inv_id_app_apply]

/-- The maps of the small object argument: the horns `Λ[n + 1, i]` with `0 < i`, the horns
`Λ[n + 1, 0]`, and the inclusions of the members of a family of simplicial sets in their cones. -/
private inductive Cell (ι : Type w) : Type w where
  | rightHorn (n : ℕ) (i : Fin (n + 2)) (hi : 0 < i)
  | leftHorn (n : ℕ)
  | cone (a : ι)

namespace Cell

variable {ι : Type w} (Y : ι → SSet.{w})

/-- The source of a cell. -/
private noncomputable def src (a : Cell ι) : SSet.{max w u} :=
  match a with
  | rightHorn n i _ => Λ[n + 1, i]
  | leftHorn n => Λ[n + 1, 0]
  | cone a => uliftFunctor.{u}.obj (Y a)

/-- The target of a cell. -/
private noncomputable def tgt (a : Cell ι) : SSet.{max w u} :=
  match a with
  | rightHorn n _ _ => Δ[n + 1]
  | leftHorn n => Δ[n + 1]
  | cone a => join (uliftFunctor.{u}.obj (Y a)) Δ[0]

/-- The inclusion of a cell. -/
private noncomputable def map (a : Cell ι) : src.{w, u} Y a ⟶ tgt.{w, u} Y a :=
  match a with
  | rightHorn n i _ => Λ[n + 1, i].ι
  | leftHorn n => Λ[n + 1, 0].ι
  | cone a => join.inl (uliftFunctor.{u}.obj (Y a)) Δ[0]

private lemma small_tgt (a : Cell ι) : Small.{w} (Σ n : ℕ, (tgt.{w, u} Y a) _⦋n⦌) := by
  cases a with
  | rightHorn n i hi => exact small_sigma_stdSimplex _
  | leftHorn n => exact small_sigma_stdSimplex _
  | cone a =>
    have := small_sigma_stdSimplex.{w, u} 0
    have := small_sigma_uliftFunctor.{w, u} (Y a)
    exact join.small_sigma _ _

private lemma small_src (a : Cell ι) : Small.{w} (Σ n : ℕ, (src.{w, u} Y a) _⦋n⦌) := by
  have := small_sigma_stdSimplex.{w, u}
  cases a with
  | rightHorn n i hi => exact small_sigma_subcomplex _
  | leftHorn n => exact small_sigma_subcomplex _
  | cone a => exact small_sigma_uliftFunctor.{w, u} _

end Cell

variable {C : SSet.{max w u}} [C.Quasicategory] {D : SSet.{w}} [D.Quasicategory]
  {j : uliftFunctor.{u}.obj D ⟶ C} {κ : Cardinal.{w}}

/-- **Reflections of colimits of small diagrams of compact objects.** Let `j : D ⟶ C` be a fully
faithful functor from a small quasicategory to a quasicategory with `κ`-filtered colimits, with
`κ`-compact values. Suppose that every diagram in `D` with fewer than `κ` nondegenerate simplices
has a cocone which `j` sends to a colimit cocone. Then, for every set `W` of edges of `D` and every
small diagram `f : A ⟶ D`, the colimit of `f ≫ j` has a reflection in the full subcategory of
objects local for the image of `W`. -/
theorem exists_isInitialVertex_comma_localObjects_of_small
    [C.HasCardinalFilteredColimits κ]
    (hj : ∀ a b, IsWeakHomotopyEquivalence (rightMappingSpace.map a b j))
    (hκ : ∀ a, IsCardinalCompact (j.app _ a) κ)
    (hcolim : ∀ ⦃Y : SSet.{max w u}⦄, HasCardinalLT Y.N κ → ∀ g : Y ⟶ uliftFunctor.{u}.obj D,
      ∃ b : join Y Δ[0] ⟶ uliftFunctor.{u}.obj D, join.inl Y Δ[0] ≫ b = g ∧
        coslice.IsColimit (join.inl Y Δ[0] ≫ b ≫ j) (coslice.objEquiv.symm ⟨b ≫ j, rfl⟩))
    (W : Set ((uliftFunctor.{u}.obj D) _⦋1⦌)) {A : SSet.{w}} (f : A ⟶ D)
    {c : (coslice (uliftFunctor.{u}.map f ≫ j)) _⦋0⦌} (hc : coslice.IsColimit _ c) :
    ∃ z, (comma (localObjects (j.app _ '' W)).ι ((coslice.π _).app _ c)).IsInitialVertex z := by
  obtain ⟨ι, Y, hY⟩ := exists_small_family_of_hasCardinalLT.{w, u} κ
  -- The simplices over which the cells are attached.
  let P : ∀ a : Cell ι, (Cell.tgt.{w, u} Y a ⟶ uliftFunctor.{u}.obj D) → Prop :=
    fun a ↦ match a with
    | .rightHorn _ _ _ => fun _ ↦ True
    | .leftHorn n => fun b ↦ b.app _ (stdSimplex.edge (n + 1) 0 1 (Fin.zero_le _)) ∈ W
    | .cone a => fun b ↦ coslice.IsColimit (join.inl (uliftFunctor.{u}.obj (Y a)) Δ[0] ≫ b ≫ j)
        (coslice.objEquiv.symm ⟨b ≫ j, rfl⟩)
  have := Cell.small_src.{w, u} Y
  have := Cell.small_tgt.{w, u} Y
  obtain ⟨E, k, p, hkp, hp, hk⟩ := exists_small_factorization.{w, u} (Cell.map.{w, u} Y) P f
  let p' := uliftFunctor.{u}.map p
  have : RightFibration p' := (rightFibration_iff_hasLiftingProperty _).2 fun n i hi ↦ by
    obtain _ | n := n
    · fin_cases i
      exact absurd hi (lt_irrefl _)
    · exact ⟨fun {s b} sq ↦ hp (.rightHorn n i hi) b trivial s sq⟩
  have := small_sigma_uliftFunctor.{w, u} E
  have : (uliftFunctor.{u}.obj E).IsCardinalFiltered κ := ⟨fun Z hZ g ↦ by
    obtain ⟨a, ⟨e⟩⟩ := hY Z hZ
    obtain ⟨b, hb, hb'⟩ := hcolim (hasCardinalLT_N_of_iso e hZ) (e.hom ≫ g ≫ p')
    let sq : CommSq (e.hom ≫ g) (join.inl (uliftFunctor.{u}.obj (Y a)) Δ[0]) p' b :=
      ⟨by rw [Category.assoc]; exact hb.symm⟩
    have : sq.HasLift := hp (.cone a) b hb' (e.hom ≫ g) sq
    exact ⟨join.map e.inv (𝟙 _) ≫ sq.lift, by
      rw [join.inl_map_assoc, sq.fac_left, e.inv_hom_id_assoc]⟩⟩
  obtain ⟨d, hd⟩ := HasCardinalFilteredColimits.exists_isColimit κ (p' ≫ j)
  have hloc : IsLocalObject (j.app _ '' W) ((coslice.π _).app _ d) := by
    rintro x y e ⟨s, hs, he⟩
    let e' := (Edge.mk' s).map j
    have he' : e'.edge = e.edge := he
    obtain rfl := e'.src_eq.symm.trans ((congrArg (C.δ 1) he').trans e.src_eq)
    obtain rfl := e'.tgt_eq.symm.trans ((congrArg (C.δ 0) he').trans e.tgt_eq)
    obtain rfl : e' = e := Edge.ext he'
    have := hκ ((uliftFunctor.{u}.obj D).δ 1 s)
    have := hκ ((uliftFunctor.{u}.obj D).δ 0 s)
    refine (hd.isWeakHomotopyEquivalence_precomp_iff_transport κ hj (Edge.mk' s)).2
      (RightFibration.isWeakHomotopyEquivalence_transport_of_hasLift_horn_zero _
        fun n σ hσ a sq ↦ hp (.leftHorn n) σ ?_ a sq)
    change σ.app _ _ ∈ W
    rw [hσ]
    exact hs
  have aux (q) (hq : uliftFunctor.{u}.map k ≫ p' ≫ j = q) (c : (coslice q) _⦋0⦌)
      (hc : coslice.IsColimit q c) : ∃ z, (comma (localObjects (j.app _ '' W)).ι
        ((coslice.π _).app _ c)).IsInitialVertex z := by
    subst hq
    refine exists_isInitialVertex_comma_of_isColimit (IsLocalObject (j.app _ '' W))
      (uliftFunctor.{u}.map k) (p' ≫ j) (fun m τ hτ s t sq ht ↦ ?_) hc hd hloc
    refine hk j _ (slice.π _) (fun a b hb s t sq ht ↦ ?_) s t sq ht
    match a, b, hb, s, t, sq, ht with
    | .rightHorn n i hi, b, hb, s, t, sq, ht =>
      exact ((rightFibration_iff_hasLiftingProperty _).1 (slice.rightFibration_map τ ∂Δ[m].ι)
        i hi).sq_hasLift sq
    | .leftHorn n, b, hb, s, t, sq, ht =>
      exact slice.hasLift_horn_zero_of_precomp (b ≫ j) ((Edge.mk' _).map j) rfl
        (hτ _ _ ⟨_, hb, rfl⟩) sq ht
    | .cone a, b, hb, s, t, sq, ht => exact slice.hasLift_inl_of_isColimit _ (b ≫ j) hb sq ht
  exact aux _ (by rw [← hkp, Functor.map_comp, Category.assoc]) c hc

end SSet
