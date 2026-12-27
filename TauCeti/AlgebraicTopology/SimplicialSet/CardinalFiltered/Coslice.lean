/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.Finite
public import TauCeti.AlgebraicTopology.SimplicialSet.CardinalFiltered
public import TauCeti.AlgebraicTopology.SimplicialSet.Coslice
import TauCeti.AlgebraicTopology.SimplicialSet.Join.Associator
import TauCeti.AlgebraicTopology.SimplicialSet.Join.Op
import TauCeti.AlgebraicTopology.SimplicialSet.Join.StdSimplex
import TauCeti.AlgebraicTopology.SimplicialSet.Op

/-!
# Small simplicial sets and coslices of filtered simplicial sets

Let `κ` be a regular cardinal. A simplicial set covered by fewer than `κ` simplicial sets with
fewer than `κ` nondegenerate simplices has fewer than `κ` nondegenerate simplices
(`SSet.hasCardinalLT_N_of_jointly_surjective`). In particular the join of two `κ`-small simplicial
sets is `κ`-small (`SSet.hasCardinalLT_N_join`).

It follows that the coslice `K_{t/}` of a `κ`-filtered simplicial set `K` under a `κ`-small diagram
`t : T ⟶ K` is again `κ`-filtered (`SSet.IsCardinalFiltered.coslice`): a diagram `S ⟶ K_{t/}` is a
diagram `T ⋆ S ⟶ K`, and a cocone on the latter is a cocone on the former. Conversely, `K` is
`κ`-filtered as soon as its coslices under `κ`-small diagrams are nonempty
(`SSet.isCardinalFiltered_iff_forall_nonempty_coslice`).

## References

* J. Lurie, *Higher Topos Theory*, Definition 5.3.1.7 and Lemma 5.3.1.12.
-/

public section

open CategoryTheory Opposite Simplicial

universe w v u

namespace SSet

variable {K L T : SSet.{u}} {κ : Cardinal.{w}}

/-- A map which is surjective on simplices is surjective on nondegenerate simplices, so its target
has fewer than `κ` nondegenerate simplices when its source does. More generally this holds for a
jointly surjective family of fewer than `κ` maps. -/
lemma hasCardinalLT_N_of_jointly_surjective [Fact κ.IsRegular] {ι : Type v}
    (hι : HasCardinalLT ι κ) {X : ι → SSet.{u}} (hX : ∀ i, HasCardinalLT (X i).N κ)
    (f : ∀ i, X i ⟶ K) (hf : ∀ ⦃n : ℕ⦄ (y : K _⦋n⦌), ∃ i x, (f i).app _ x = y) :
    HasCardinalLT K.N κ := by
  let S := {x : Σ i, (X i).N // (f x.1).app _ x.2.simplex ∈ K.nonDegenerate _}
  have hS : HasCardinalLT S κ :=
    (hasCardinalLT_sigma _ κ hι hX).of_injective _ Subtype.val_injective
  refine hS.of_surjective (fun x ↦ N.mk _ x.property) fun y ↦ ?_
  obtain ⟨n, ⟨y, hy⟩, rfl⟩ := y.mk_surjective
  obtain ⟨i, x, rfl⟩ := hf y
  have hx : x ∈ (X i).nonDegenerate n := fun hx ↦ hy (SSet.degenerate_le_preimage (f i) n hx)
  exact ⟨⟨⟨i, N.mk x hx⟩, hy⟩, rfl⟩

/-- The target of a map surjective on simplices has fewer than `κ` nondegenerate simplices when the
source does. -/
lemma hasCardinalLT_N_of_epi [Fact κ.IsRegular] (f : K ⟶ L) [Epi f] (hK : HasCardinalLT K.N κ) :
    HasCardinalLT L.N κ :=
  hasCardinalLT_N_of_jointly_surjective (ι := Unit)
    (hasCardinalLT_of_finite _ κ (Fact.out : κ.IsRegular).aleph0_le) (fun _ ↦ hK) (fun _ ↦ f)
    fun n y ↦ ⟨(), (epi_iff_surjective _).1 ((NatTrans.epi_iff_epi_app f).1 ‹_› (op ⦋n⦌)) y⟩

/-- The source of a monomorphism has fewer than `κ` nondegenerate simplices when the target
does. -/
lemma hasCardinalLT_N_of_mono (f : K ⟶ L) [Mono f] (hL : HasCardinalLT L.N κ) :
    HasCardinalLT K.N κ :=
  hL.of_injective
    (fun x ↦ N.mk (f.app _ x.simplex) fun h ↦ x.nonDegenerate ((degenerate_iff_of_mono f _).1 h))
    fun x y h ↦ by
      obtain ⟨n, x, rfl⟩ := x.mk_surjective
      obtain ⟨m, y, rfl⟩ := y.mk_surjective
      obtain ⟨hd, h⟩ := (S.ext_iff' _ _).1 ((N.ext_iff _ _).1 h)
      have hd : n = m := hd
      subst hd
      obtain rfl : x = y := Subtype.ext
        ((mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app f).1 ‹_› _) h)
      rfl

/-- Passing to the opposite does not change the number of nondegenerate simplices. -/
lemma hasCardinalLT_N_op_iff : HasCardinalLT K.op.N κ ↔ HasCardinalLT K.N κ :=
  hasCardinalLT_iff_of_equiv N.opEquiv.toEquiv κ

/-- Isomorphic simplicial sets have the same number of nondegenerate simplices. -/
lemma hasCardinalLT_N_iff_of_iso (e : K ≅ L) : HasCardinalLT K.N κ ↔ HasCardinalLT L.N κ :=
  hasCardinalLT_iff_of_equiv (N.orderIsoOfIso e).toEquiv κ

section join

variable [Fact κ.IsRegular]

/-- The join `K ⋆ L` is covered by `L` and the joins `Δ[n] ⋆ L` for the nondegenerate simplices of
`K`. -/
private lemma hasCardinalLT_N_join_aux (hK : HasCardinalLT K.N κ) (hL : HasCardinalLT L.N κ)
    (h : ∀ n : ℕ, HasCardinalLT (join (Δ[n] : SSet.{u}) L).N κ) :
    HasCardinalLT (join K L).N κ := by
  have hκ : Cardinal.aleph0 ≤ κ := (Fact.out : κ.IsRegular).aleph0_le
  let Z : Option K.N → Over (join K L)
    | none => Over.mk (join.inr K L)
    | some x => Over.mk (join.map (yonedaEquiv.symm x.simplex) (𝟙 L))
  refine hasCardinalLT_N_of_jointly_surjective ((hasCardinalLT_option_iff _ κ hκ).2 hK)
    (X := fun i ↦ (Z i).left) (by rintro (_ | x); exacts [hL, h _]) (fun i ↦ (Z i).hom)
    fun m y ↦ ?_
  obtain ⟨l, hl⟩ | ⟨t, g, hg⟩ :=
    join.exists_eq_comp_inr_or_exists_eq_comp_map (yonedaEquiv.symm y)
  · refine ⟨none, yonedaEquiv l, ?_⟩
    change (join.inr K L).app _ (yonedaEquiv l) = y
    rw [← yonedaEquiv_comp, ← hl, Equiv.apply_symm_apply]
  · obtain ⟨k, σ, _, x, hx⟩ := K.exists_nonDegenerate (yonedaEquiv g)
    have hg' : stdSimplex.map σ ≫ yonedaEquiv.symm x.val = g := by
      rw [← yonedaEquiv.symm_apply_apply g, hx]
      exact (yonedaEquiv_symm_naturality_left σ x.val)
    have hy : (join.map (yonedaEquiv.symm x.val) (𝟙 L)).app _
        (yonedaEquiv (t ≫ join.map (stdSimplex.map σ) (𝟙 L))) = y := by
      rw [← yonedaEquiv_comp, Category.assoc, ← join.map_comp, Category.comp_id, hg', ← hg,
        Equiv.apply_symm_apply]
    exact ⟨some (N.mk x.val x.property), _, hy⟩

/-- **The join of two simplicial sets with fewer than `κ` nondegenerate simplices has fewer than `κ`
nondegenerate simplices**, for a regular cardinal `κ`. -/
lemma hasCardinalLT_N_join (hK : HasCardinalLT K.N κ) (hL : HasCardinalLT L.N κ) :
    HasCardinalLT (join K L).N κ := by
  have hκ : Cardinal.aleph0 ≤ κ := (Fact.out : κ.IsRegular).aleph0_le
  have hΔ (n : ℕ) : HasCardinalLT (Δ[n] : SSet.{u}).N κ := hasCardinalLT_of_finite _ κ hκ
  -- The join of a `κ`-small simplicial set with a simplex.
  have h₁ {T : SSet.{u}} (hT : HasCardinalLT T.N κ) (m : ℕ) :
      HasCardinalLT (join T (Δ[m] : SSet.{u})).N κ :=
    hasCardinalLT_N_join_aux hT (hΔ m) fun n ↦
      (hasCardinalLT_N_iff_of_iso (join.stdSimplexIso n m)).2 (hΔ _)
  refine hasCardinalLT_N_join_aux hK hL fun n ↦ ?_
  rw [← hasCardinalLT_N_op_iff, hasCardinalLT_N_iff_of_iso (join.opIso _ _)]
  let e := stdSimplex.opIso.{u} ⦋n⦌
  let e' : join L.op (stdSimplex.obj ⦋n⦌).op ≅ join L.op Δ[n] :=
    ⟨join.map (𝟙 _) e.hom, join.map (𝟙 _) e.inv, by simp [← join.map_comp],
      by simp [← join.map_comp]⟩
  exact (hasCardinalLT_N_iff_of_iso e').2 (h₁ (hasCardinalLT_N_op_iff.2 hL) n)

end join

namespace IsCardinalFiltered

variable [Fact κ.IsRegular]

/-- The coslice of a `κ`-filtered simplicial set under a `κ`-small diagram is `κ`-filtered. -/
theorem coslice [K.IsCardinalFiltered κ] (hT : HasCardinalLT T.N κ) (t : T ⟶ K) :
    (coslice t).IsCardinalFiltered κ where
  exists_join_extension S hS f := by
    obtain ⟨F, hF⟩ := exists_join_extension (K := K) (hasCardinalLT_N_join hT hS)
      (coslice.homEquiv f).val
    refine ⟨coslice.homEquiv.symm ⟨(join.associator T S Δ[0]).inv ≫ F, ?_⟩, ?_⟩
    · rw [join.inl_associator_inv_assoc, hF, (coslice.homEquiv f).property]
    · apply coslice.hom_ext
      rw [coslice.homEquiv_comp_coe, Equiv.apply_symm_apply, ← join.inl_associator_hom_assoc,
        Iso.hom_inv_id_assoc, hF]

end IsCardinalFiltered

/-- A simplicial set is `κ`-filtered exactly when its coslices under `κ`-small diagrams are
nonempty. -/
lemma isCardinalFiltered_iff_forall_nonempty_coslice :
    K.IsCardinalFiltered κ ↔ ∀ ⦃T : SSet.{u}⦄, HasCardinalLT T.N κ → ∀ t : T ⟶ K,
      Nonempty ((coslice t) _⦋0⦌) := by
  refine ⟨fun _ T hT t ↦ ?_, fun h ↦ ⟨fun T hT t ↦ ?_⟩⟩
  · obtain ⟨F, hF⟩ := IsCardinalFiltered.exists_join_extension (K := K) hT t
    exact ⟨coslice.objEquiv.symm ⟨F, hF⟩⟩
  · obtain ⟨c⟩ := h hT t
    exact ⟨_, (coslice.objEquiv c).property⟩

/-- `κ`-filteredness lifts along trivial fibrations. -/
lemma IsCardinalFiltered.of_rlp_monomorphisms [L.IsCardinalFiltered κ] {p : K ⟶ L}
    (hp : (MorphismProperty.monomorphisms SSet.{u}).rlp p) : K.IsCardinalFiltered κ where
  exists_join_extension Y hY f := by
    obtain ⟨F, hF⟩ := exists_join_extension (K := L) hY (f ≫ p)
    have := hp (join.inl Y Δ[0]) (.infer_property _)
    have sq : CommSq f (join.inl Y Δ[0]) p F := ⟨hF.symm⟩
    exact ⟨sq.lift, sq.fac_left⟩

end SSet
