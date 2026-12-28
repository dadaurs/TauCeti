/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.PushforwardSquare
public import TauCeti.AlgebraicTopology.Quasicategory.Core
public import TauCeti.AlgebraicTopology.Quasicategory.Stable
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Composition
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Equivalence
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Cancellation
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.RelativeTransport
import TauCeti.AlgebraicTopology.Quasicategory.HomotopyCategory
import TauCeti.AlgebraicTopology.SimplicialSet.Join.ConeCylinder

/-!
# Invariance of the base change condition

Let `q : Y ⟶ B` be a coCartesian fibration. The condition that pushforward along a square of `B`
preserves Cartesian edges (`SSet.PushforwardPreservesCartesian`) is invariant under equivalence of
squares (`SSet.PushforwardPreservesCartesian.of_homotopy`). Two pushout squares on the same span are
equivalent (`SSet.IsPushoutSquare.exists_homotopy`), hence the condition holds for one of them if
and only if it holds for the other (`SSet.PushforwardPreservesCartesian.of_isPushoutSquare`).
It also holds for the squares whose edges in the second direction are equivalences
(`SSet.PushforwardPreservesCartesian.of_isEquivalence`).
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace SSet

open HomotopyCategory

variable {Y B : SSet.{u}} {q : Y ⟶ B}

namespace Edge

variable [Quasicategory B] [InnerFibration q] {x y z : Y _⦋0⦌} {f : Y.Edge x y} {g : Y.Edge y z}
  {h : Y.Edge x z}

/-- If a composite `g ∘ f` is Cartesian and `f` is an equivalence, then `g` is Cartesian. -/
lemma IsCartesian.right_of_isEquivalence (hh : h.IsCartesian q) (hf : f.IsEquivalence)
    (c : CompStruct f g h) : g.IsCartesian q := by
  have := quasicategory_of_innerFibration q
  have := (isEquivalence_iff_isIso_homotopyCategoryHomMk f).1 hf
  obtain ⟨u, hu⟩ := homMk_surjective (inv (homMk f))
  have hu' := (isEquivalence_iff_isIso_homotopyCategoryHomMk u).2 (by rw [hu]; infer_instance)
  have e : homMk u ≫ homMk h = homMk g := by
    rw [← homMk_comp_homMk c, hu, IsIso.inv_hom_id_assoc]
  obtain ⟨c'⟩ := (homMk_comp_homMk_eq_iff _ _ _).1 e
  exact (hu'.isCartesian q).of_compStruct hh c'

/-- If a composite `g ∘ f` is Cartesian and `g` is an equivalence, then `f` is Cartesian. -/
lemma IsCartesian.left_of_isEquivalence (hh : h.IsCartesian q) (hg : g.IsEquivalence)
    (c : CompStruct f g h) : f.IsCartesian q := by
  have := quasicategory_of_innerFibration q
  have := (isEquivalence_iff_isIso_homotopyCategoryHomMk g).1 hg
  obtain ⟨u, hu⟩ := homMk_surjective (inv (homMk g))
  have hu' := (isEquivalence_iff_isIso_homotopyCategoryHomMk u).2 (by rw [hu]; infer_instance)
  have e : homMk h ≫ homMk u = homMk f := by
    rw [← homMk_comp_homMk c, hu, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  obtain ⟨c'⟩ := (homMk_comp_homMk_eq_iff _ _ _).1 e
  exact hh.of_compStruct (hu'.isCartesian q) c'

end Edge

/-- In a square whose edges in the second direction are equivalences, the edge in the first
direction at `1` is Cartesian if and only if the one at `0` is. -/
lemma square.isCartesian_edgeFst_iff [Quasicategory B] [InnerFibration q] {σ : Δ[1] ⊗ Δ[1] ⟶ Y}
    (h : ∀ i, (square.edgeSnd σ i).IsEquivalence) :
    (square.edgeFst σ 1).IsCartesian q ↔ (square.edgeFst σ 0).IsCartesian q := by
  obtain ⟨d, s, s', -⟩ := square.exists_compStruct σ
  exact ⟨fun h₁ ↦ (((h 0).isCartesian q).of_compStruct h₁ s').left_of_isEquivalence (h 1) s,
    fun h₀ ↦ (h₀.of_compStruct ((h 1).isCartesian q) s).right_of_isEquivalence (h 0) s'⟩

/-- In a square whose edges in the second direction are equivalences, the edge in the first
direction at `1` is coCartesian if the one at `0` is. -/
lemma square.isCoCartesian_edgeFst_one [Quasicategory B] [CoCartesianFibration q]
    {σ : Δ[1] ⊗ Δ[1] ⟶ Y} (h : ∀ i, (square.edgeSnd σ i).IsEquivalence)
    (h₀ : (square.edgeFst σ 0).IsCoCartesian q) : (square.edgeFst σ 1).IsCoCartesian q := by
  obtain ⟨d, s, s', -⟩ := square.exists_compStruct σ
  exact ((h 0).isCoCartesian q).right_of_compStruct
    (h₀.of_compStruct ((h 1).isCoCartesian q) s) s'

namespace PushforwardPreservesCartesian

variable [Quasicategory B] [CoCartesianFibration q]

/-- **Invariance under equivalence.** Pushforward along a square preserves Cartesian edges if
it does so for an equivalent square. -/
theorem of_homotopy {b b' : Δ[1] ⊗ Δ[1] ⟶ B} (hb : PushforwardPreservesCartesian q b')
    (H : (Δ[1] ⊗ Δ[1]) ⊗ Δ[1] ⟶ B) (h₀ : ι₀ ≫ H = b) (h₁ : ι₁ ≫ H = b')
    (he : ∀ x : (Δ[1] ⊗ Δ[1] : SSet.{u}) _⦋0⦌,
      (Edge.mk' (yonedaEquiv (lift (const x) (𝟙 Δ[1]) ≫ H))).IsEquivalence) :
    PushforwardPreservesCartesian q b := by
  intro σ hσ hc hσ₀
  obtain ⟨R⟩ := RelativeTransport.nonempty (q := q) (t := σ) (r := 𝟙 _) (θ := H)
    (by rw [hσ, h₀, Category.id_comp])
  have hR (x : (Δ[1] ⊗ Δ[1] : SSet.{u}) _⦋0⦌) :
      (Edge.mk' (yonedaEquiv (lift (const x) (𝟙 Δ[1]) ≫ R.homotopy))).IsEquivalence := by
    refine (Edge.isEquivalence_iff_isCoCartesian_and_isEquivalence_map _ q).2
      ⟨R.isCoCartesian x, (Edge.isEquivalence_iff_of_edge_eq ?_).1 (he x)⟩
    rw [Edge.map_edge, Edge.mk'_edge, Edge.mk'_edge, ← yonedaEquiv_comp, Category.assoc,
      R.homotopy_comp, id_whiskerRight, Category.id_comp]
  have hsq {x y : (Δ[1] ⊗ Δ[1] : SSet.{u}) _⦋0⦌} (c : Edge x y) (i : Fin 2) :
      (square.edgeSnd (R.square c) i).IsEquivalence := by
    exact (Edge.isEquivalence_iff_of_edge_eq (e := Edge.mk' _)
      (R.square_edgeSnd c i).symm).1 (hR _)
  let c₁ (i : Fin 2) : Edge _ _ := square.edgeFst (𝟙 (Δ[1] ⊗ Δ[1] : SSet.{u})) i
  let c₂ (i : Fin 2) : Edge _ _ := square.edgeSnd (𝟙 (Δ[1] ⊗ Δ[1] : SSet.{u})) i
  have h₁σ (i : Fin 2) : (square.edgeFst σ i).edge = (square.edgeFst (R.square (c₁ i)) 0).edge := by
    rw [R.square_edgeFst_zero, square.edgeFst_edge, square.edgeFst_edge, ← yonedaEquiv_comp,
      Category.comp_id]
  have h₂σ (i : Fin 2) : (square.edgeSnd σ i).edge = (square.edgeFst (R.square (c₂ i)) 0).edge := by
    rw [R.square_edgeFst_zero, square.edgeSnd_edge, square.edgeSnd_edge, ← yonedaEquiv_comp,
      Category.comp_id]
  have h₁σ' (i : Fin 2) : (square.edgeFst (ι₁ ≫ R.homotopy) i).edge =
      (square.edgeFst (R.square (c₁ i)) 1).edge := by
    rw [R.square_edgeFst_one, R.functor_fst, square.edgeFst_edge, square.edgeFst_edge,
      ← yonedaEquiv_comp, Category.comp_id]
  have h₂σ' (i : Fin 2) : (square.edgeSnd (ι₁ ≫ R.homotopy) i).edge =
      (square.edgeFst (R.square (c₂ i)) 1).edge := by
    rw [R.square_edgeFst_one, R.functor_fst, square.edgeSnd_edge, square.edgeSnd_edge,
      ← yonedaEquiv_comp, Category.comp_id]
  refine ((square.isCartesian_edgeFst_iff (hsq (c₂ 1))).1 ((hb (ι₁ ≫ R.homotopy) ?_ (fun i ↦ ?_)
    ?_).of_edge_eq (h₂σ' 1))).of_edge_eq (h₂σ 1).symm
  · rw [Category.assoc, R.homotopy_comp, id_whiskerRight, Category.id_comp, h₁]
  · exact (square.isCoCartesian_edgeFst_one (hsq (c₁ i))
      ((hc i).of_edge_eq (h₁σ i))).of_edge_eq (h₁σ' i).symm
  · exact ((square.isCartesian_edgeFst_iff (hsq (c₂ 0))).2
      (hσ₀.of_edge_eq (h₂σ 0))).of_edge_eq (h₂σ' 0).symm

/-- Pushforward preserves the Cartesian edges over equivalences. -/
theorem of_isEquivalence {b : Δ[1] ⊗ Δ[1] ⟶ B} (hb : ∀ i, (square.edgeSnd b i).IsEquivalence) :
    PushforwardPreservesCartesian q b := by
  intro σ hσ hc hσ₀
  have := quasicategory_of_innerFibration q
  have hb' (i : Fin 2) : ((square.edgeSnd σ i).map q).IsEquivalence := by
    refine (Edge.isEquivalence_iff_of_edge_eq ?_).1 (hb i)
    rw [Edge.map_edge, square.edgeSnd_edge, square.edgeSnd_edge, ← hσ, ← yonedaEquiv_comp,
      Category.assoc]
  have h₀ := (Edge.isEquivalence_iff_isCartesian_and_isEquivalence_map _ q).2 ⟨hσ₀, hb' 0⟩
  obtain ⟨d, s, s', -⟩ := square.exists_compStruct σ
  have h₁ := (hc 0).right_of_compStruct ((h₀.isCoCartesian q).of_compStruct (hc 1) s') s
  exact ((Edge.isEquivalence_iff_isCoCartesian_and_isEquivalence_map _ q).2
    ⟨h₁, hb' 1⟩).isCartesian q

end PushforwardPreservesCartesian

/-- **Uniqueness of pushouts.** Two pushout squares on the same span are equivalent. -/
theorem IsPushoutSquare.exists_homotopy {σ τ : Δ[1] ⊗ Δ[1] ⟶ B}
    (hσ : IsPushoutSquare σ) (hτ : IsPushoutSquare τ)
    (h₁ : (square.edgeFst σ 0).edge = (square.edgeFst τ 0).edge)
    (h₂ : (square.edgeSnd σ 0).edge = (square.edgeSnd τ 0).edge) :
    ∃ H : (Δ[1] ⊗ Δ[1]) ⊗ Δ[1] ⟶ B, ι₀ ≫ H = σ ∧ ι₁ ≫ H = τ ∧
      ∀ x : (Δ[1] ⊗ Δ[1] : SSet.{u}) _⦋0⦌,
        (Edge.mk' (yonedaEquiv (lift (const x) (𝟙 Δ[1]) ≫ H))).IsEquivalence := by
  have hst : square.span τ = square.span σ := by
    refine horn₂₀.isPushout.hom_ext ?_ ?_
    · rw [square.ι_two_comp_span, square.ι_two_comp_span]
      exact yonedaEquiv.injective (by rw [← square.edgeFst_edge, ← square.edgeFst_edge, h₁])
    · rw [square.ι_one_comp_span, square.ι_one_comp_span]
      exact yonedaEquiv.injective (by rw [← square.edgeSnd_edge, ← square.edgeSnd_edge, h₂])
  obtain ⟨η⟩ := coslice.IsColimit.nonempty_edge ((isPushoutSquare_iff_isColimit rfl).1 hσ)
    (coslice.objEquiv.symm ⟨square.coconeIso.hom ≫ τ, (square.span_def τ).symm.trans hst⟩)
  have hη := coslice.IsColimit.isEquivalence ((isPushoutSquare_iff_isColimit rfl).1 hσ)
    ((isPushoutSquare_iff_isColimit hst).1 hτ) η
  let F := yonedaEquiv.symm η.edge
  let T := (coslice.homEquiv F).val
  have hT (v : Fin 2) (d : (coslice (square.span σ)) _⦋0⦌)
      (hd : F.app _ (stdSimplex.obj₀Equiv.symm v) = d) :
      join.map (𝟙 _) (const (stdSimplex.obj₀Equiv.symm v)) ≫ T = (coslice.objEquiv d).val := by
    rw [coslice.objEquiv_apply, ← coslice.homEquiv_comp_coe]
    refine congrArg (fun G ↦ (coslice.homEquiv G).val) (yonedaEquiv.injective ?_)
    rw [Equiv.apply_symm_apply, const_comp, yonedaEquiv_const, hd]
  have hF₀ : F.app _ (stdSimplex.obj₀Equiv.symm 0) =
      coslice.objEquiv.symm ⟨square.coconeIso.hom ≫ σ, (square.span_def σ).symm⟩ := by
    refine .trans ?_ η.src_eq
    rw [← Equiv.apply_symm_apply yonedaEquiv η.edge, ← stdSimplex.yonedaEquiv_δ_comp,
      stdSimplex.δ_one_eq_const, const_comp, yonedaEquiv_const]
  have hF₁ : F.app _ (stdSimplex.obj₀Equiv.symm 1) = coslice.objEquiv.symm
      ⟨square.coconeIso.hom ≫ τ, (square.span_def τ).symm.trans hst⟩ := by
    refine .trans ?_ η.tgt_eq
    rw [← Equiv.apply_symm_apply yonedaEquiv η.edge, ← stdSimplex.yonedaEquiv_δ_comp,
      stdSimplex.δ_zero_eq_const, const_comp, yonedaEquiv_const]
  have hend (v : Fin 2) (ρ : Δ[1] ⊗ Δ[1] ⟶ B)
      (h : join.map (𝟙 _) (const (stdSimplex.obj₀Equiv.symm v)) ≫ T = square.coconeIso.hom ≫ ρ) :
      lift (𝟙 _) (const (stdSimplex.obj₀Equiv.symm v)) ≫
        square.coconeIso.inv ▷ _ ≫ join.coneCylinder _ _ ≫ T = ρ := by
    rw [lift_whiskerRight_assoc, Category.id_comp]
    have h' : lift square.coconeIso.{u}.inv (const (stdSimplex.obj₀Equiv.symm v)) =
        square.coconeIso.inv ≫ lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _ ≫
          (const (stdSimplex.obj₀Equiv.symm v) : Δ[0] ⟶ Δ[1])) := by
      rw [comp_lift, Category.comp_id, comp_const, comp_const]
    rw [h', Category.assoc, join.lift_id_const_coneCylinder_assoc, h, Iso.inv_hom_id_assoc]
  refine ⟨square.coconeIso.inv ▷ _ ≫ join.coneCylinder _ _ ≫ T, ?_, ?_, fun x ↦ ?_⟩
  · refine .trans ?_ (hend 0 σ ((hT 0 _ hF₀).trans (by rw [Equiv.apply_symm_apply])))
    rw [lift_const_zero_eq_comp_ι₀, Category.id_comp]
  · refine .trans ?_ (hend 1 τ ((hT 1 _ hF₁).trans (by rw [Equiv.apply_symm_apply])))
    rw [lift_const_one_eq_comp_ι₁, Category.id_comp]
  · rw [lift_whiskerRight_assoc, const_comp]
    generalize square.coconeIso.inv.app _ x = v
    obtain ⟨i, hi⟩ := stdSimplex.obj₀Equiv.symm.surjective ((join.π _ _).app _ v)
    have hv : const v ≫ join.π (Λ[2, 0] : SSet.{u}) Δ[0] =
        (const (stdSimplex.const 1 i _) : Δ[1] ⟶ _) := by
      rw [const_comp, ← hi, stdSimplex.obj₀Equiv_symm_apply]
    fin_cases i
    · obtain ⟨a, ha⟩ := join.exists_comp_inl_eq_iff.2 hv
      obtain ⟨w, h⟩ : ∃ w, lift (const v) (𝟙 Δ[1]) ≫ join.coneCylinder _ _ ≫ T = const w := by
        refine ⟨(join.map (𝟙 _) (const (stdSimplex.obj₀Equiv.symm 0)) ≫ T).app _ v, ?_⟩
        rw [← ha, join.lift_inl_coneCylinder_assoc, ← const_comp, ← ha, Category.assoc,
          join.inl_map_assoc, Category.id_comp]
      refine (Edge.isEquivalence_iff_of_edge_eq (e := Edge.id w) (e' := Edge.mk' _) ?_).1
        (Edge.isEquivalence_id w)
      rw [Edge.mk'_edge, h, yonedaEquiv_const_one, Edge.id_edge]
    · obtain ⟨a, ha⟩ := join.exists_comp_inr_eq_iff.2 hv
      refine (Edge.isEquivalence_iff_of_edge_eq (e' := Edge.mk' _) ?_).1
        (hη.map (coslice.π (square.span σ)))
      rw [Edge.mk'_edge, ← ha, join.lift_inr_coneCylinder_assoc, Category.id_comp,
        ← coslice.comp_π, yonedaEquiv_comp, Equiv.apply_symm_apply, Edge.map_edge]

namespace PushforwardPreservesCartesian

/-- Whether pushforward along a pushout square preserves Cartesian edges only depends on the span
of the square. -/
theorem of_isPushoutSquare [Quasicategory B] [CoCartesianFibration q] {b b' : Δ[1] ⊗ Δ[1] ⟶ B}
    (h : PushforwardPreservesCartesian q ((β_ _ _).hom ≫ b')) (hb' : IsPushoutSquare b')
    (hb : IsPushoutSquare b) (h₁ : (square.edgeFst b 0).edge = (square.edgeFst b' 0).edge)
    (h₂ : (square.edgeSnd b 0).edge = (square.edgeSnd b' 0).edge) :
    PushforwardPreservesCartesian q ((β_ _ _).hom ≫ b) := by
  obtain ⟨H, h₀, h₁, he⟩ := hb.exists_homotopy hb' h₁ h₂
  refine h.of_homotopy ((β_ _ _).hom ▷ _ ≫ H) ?_ ?_ fun x ↦ ?_
  · rw [ι₀_comp_assoc, h₀]
  · rw [ι₁_comp_assoc, h₁]
  · refine (Edge.isEquivalence_iff_of_edge_eq ?_).1 (he ((β_ Δ[1] Δ[1]).hom.app _ x))
    rw [Edge.mk'_edge, Edge.mk'_edge, lift_whiskerRight_assoc, const_comp]

end PushforwardPreservesCartesian

end SSet
