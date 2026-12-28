/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Limit.NaturalEquivalence
import TauCeti.AlgebraicTopology.Quasicategory.HomotopyCategory
import Mathlib.CategoryTheory.Limits.Types.Pushouts
import TauCeti.AlgebraicTopology.SimplicialSet.Colimits
import TauCeti.AlgebraicTopology.SimplicialSet.Join.Square

/-!
# Replacement of discrete diagrams and spans by equivalent ones

Existence of colimits in a quasicategory is invariant under natural equivalence of diagrams. We
spell this out for discrete diagrams, where a natural equivalence is a family of equivalences, and
for spans, where it is given by three equivalences for which two squares commute in the homotopy
category.

## Main results

* `SSet.coslice.exists_homotopy_sigma`, `SSet.coslice.exists_isColimit_iff_of_sigma`: discrete
  diagrams.
* `SSet.coslice.exists_homotopy_of_horn₂₀`, `SSet.coslice.exists_isColimit_iff_of_horn₂₀`: spans.
-/

public section

universe w u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial

namespace SSet.coslice

open HomotopyCategory

variable {C : SSet.{u}} [C.Quasicategory]

omit [C.Quasicategory] in
/-- Two discrete diagrams whose values are related by a family of equivalences are equivalent. -/
theorem exists_homotopy_sigma {I : Type w} [HasCoproduct fun _ : I ↦ (Δ[0] : SSet.{u})]
    {p q : (∐ fun _ : I ↦ (Δ[0] : SSet.{u})) ⟶ C} {x y : I → C _⦋0⦌}
    (hp : ∀ i, Sigma.ι _ i ≫ p = yonedaEquiv.symm (x i))
    (hq : ∀ i, Sigma.ι _ i ≫ q = yonedaEquiv.symm (y i))
    (e : ∀ i, C.Edge (x i) (y i)) (he : ∀ i, (e i).IsEquivalence) :
    ∃ H : Homotopy p q, ∀ k, (H.component k).IsEquivalence := by
  let c := isColimitCofanMkObjOfIsColimit (tensorRight (Δ[1] : SSet.{u})) _ _
    (coproductIsCoproduct fun _ : I ↦ (Δ[0] : SSet.{u}))
  let h : (∐ fun _ : I ↦ (Δ[0] : SSet.{u})) ⊗ Δ[1] ⟶ C :=
    Cofan.IsColimit.desc c fun i ↦ snd _ _ ≫ yonedaEquiv.symm (e i).edge
  have hι (i) : (Sigma.ι (fun _ : I ↦ (Δ[0] : SSet.{u})) i ▷ Δ[1]) ≫ h =
      snd _ _ ≫ yonedaEquiv.symm (e i).edge := Cofan.IsColimit.fac c _ i
  let H : Homotopy p q := Homotopy.mk' h
    (Sigma.hom_ext _ _ fun i ↦ by
      rw [← ι₀_comp_assoc, hι, ι₀_snd_assoc, hp i, const_comp, yonedaEquiv_symm_zero,
        (e i).yonedaEquiv_symm_edge_app_zero])
    (Sigma.hom_ext _ _ fun i ↦ by
      rw [← ι₁_comp_assoc, hι, ι₁_snd_assoc, hq i, const_comp, yonedaEquiv_symm_zero,
        (e i).yonedaEquiv_symm_edge_app_one])
  refine ⟨H, fun k ↦ ?_⟩
  obtain ⟨⟨i⟩, v, rfl⟩ := exists_ι_app_eq_of_isColimit
    (coproductIsCoproduct fun _ : I ↦ (Δ[0] : SSet.{u})) k
  refine (Edge.isEquivalence_iff_of_edge_eq ?_).2 (he i)
  rw [← yonedaEquiv.symm.injective.eq_iff, Homotopy.component_edge, Equiv.symm_apply_apply]
  have := congrArg (lift (const v) (𝟙 Δ[1]) ≫ ·) (hι i)
  change _ ≫ h = _
  simpa using this

/-- Two discrete diagrams whose values are related by a family of equivalences have colimits
simultaneously. -/
theorem exists_isColimit_iff_of_sigma {I : Type w} [HasCoproduct fun _ : I ↦ (Δ[0] : SSet.{u})]
    {p q : (∐ fun _ : I ↦ (Δ[0] : SSet.{u})) ⟶ C} {x y : I → C _⦋0⦌}
    (hp : ∀ i, Sigma.ι _ i ≫ p = yonedaEquiv.symm (x i))
    (hq : ∀ i, Sigma.ι _ i ≫ q = yonedaEquiv.symm (y i))
    (e : ∀ i, C.Edge (x i) (y i)) (he : ∀ i, (e i).IsEquivalence) :
    (∃ c, IsColimit p c) ↔ ∃ c, IsColimit q c :=
  have ⟨H, hH⟩ := exists_homotopy_sigma hp hq e he
  exists_isColimit_iff_of_pointwiseEquivalence H hH

omit [C.Quasicategory] in
/-- Two squares `Δ[1] ⊗ Δ[1] ⟶ C` with a common edge give a homotopy of spans. -/
private lemma exists_homotopy_horn₂₀ {p q : (Λ[2, 0] : SSet.{u}) ⟶ C} (σ τ : Δ[1] ⊗ Δ[1] ⟶ C)
    (h : (square.edgeSnd σ 0).edge = (square.edgeSnd τ 0).edge)
    (hp₁ : horn₂₀.ι₀₁ ≫ p = yonedaEquiv.symm (square.edgeFst σ 0).edge)
    (hp₂ : horn₂₀.ι₀₂ ≫ p = yonedaEquiv.symm (square.edgeFst τ 0).edge)
    (hq₁ : horn₂₀.ι₀₁ ≫ q = yonedaEquiv.symm (square.edgeFst σ 1).edge)
    (hq₂ : horn₂₀.ι₀₂ ≫ q = yonedaEquiv.symm (square.edgeFst τ 1).edge)
    (h₁ : ∀ i, (square.edgeSnd σ i).IsEquivalence) (h₂ : ∀ i, (square.edgeSnd τ i).IsEquivalence) :
    ∃ H : Homotopy p q, ∀ k, (H.component k).IsEquivalence := by
  let sq := horn₂₀.isPushout.{u}.map (tensorRight (Δ[1] : SSet.{u}))
  let h := sq.desc σ τ ((square.δ_rev_tensorHom_id_comp_eq_iff σ τ 0 0).2 h)
  have hσ : horn₂₀.ι₀₁ ▷ Δ[1] ≫ h = σ := sq.inl_desc _ _ _
  have hτ : horn₂₀.ι₀₂ ▷ Δ[1] ≫ h = τ := sq.inr_desc _ _ _
  let H : Homotopy p q := Homotopy.mk' h
    (horn₂₀.isPushout.hom_ext (by
      rw [← ι₀_comp_assoc, hσ, hp₁, square.edgeFst_edge, Equiv.symm_apply_apply]
      rfl) (by
      rw [← ι₀_comp_assoc, hτ, hp₂, square.edgeFst_edge, Equiv.symm_apply_apply]
      rfl))
    (horn₂₀.isPushout.hom_ext (by
      rw [← ι₁_comp_assoc, hσ, hq₁, square.edgeFst_edge, Equiv.symm_apply_apply]
      rfl) (by
      rw [← ι₁_comp_assoc, hτ, hq₂, square.edgeFst_edge, Equiv.symm_apply_apply]
      rfl))
  have key (i : (Δ[1] : SSet.{u}) ⟶ Λ[2, 0]) (ρ : Δ[1] ⊗ Δ[1] ⟶ C) (hρ : i ▷ Δ[1] ≫ h = ρ)
      (hρ' : ∀ i, (square.edgeSnd ρ i).IsEquivalence) (v : Δ[1] _⦋0⦌) :
      (H.component (i.app _ v)).IsEquivalence := by
    obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
    refine (Edge.isEquivalence_iff_of_edge_eq ?_).2 (hρ' j)
    rw [Homotopy.component_edge, square.edgeSnd_edge, ← hρ]
    refine congrArg yonedaEquiv ?_
    change _ ≫ h = _
    simp
  refine ⟨H, fun k ↦ ?_⟩
  obtain ⟨v, rfl⟩ | ⟨v, rfl⟩ := Limits.Types.eq_or_eq_of_isPushout
    (horn₂₀.isPushout.app (.op ⦋0⦌)) k
  · exact key _ _ hσ h₁ v
  · exact key _ _ hτ h₂ v

/-- Two spans whose vertices are related by equivalences, such that the two squares commute in the
homotopy category, are equivalent. -/
theorem exists_homotopy_of_horn₂₀ {p q : (Λ[2, 0] : SSet.{u}) ⟶ C}
    {x y z x' y' z' : C _⦋0⦌} {f : C.Edge x y} {g : C.Edge x z} {f' : C.Edge x' y'}
    {g' : C.Edge x' z'} (hp₁ : horn₂₀.ι₀₁ ≫ p = yonedaEquiv.symm f.edge)
    (hp₂ : horn₂₀.ι₀₂ ≫ p = yonedaEquiv.symm g.edge)
    (hq₁ : horn₂₀.ι₀₁ ≫ q = yonedaEquiv.symm f'.edge)
    (hq₂ : horn₂₀.ι₀₂ ≫ q = yonedaEquiv.symm g'.edge)
    {a : C.Edge x x'} {b : C.Edge y y'} {d : C.Edge z z'} (ha : a.IsEquivalence)
    (hb : b.IsEquivalence) (hd : d.IsEquivalence)
    (h₁ : homMk f ≫ homMk b = homMk a ≫ homMk f')
    (h₂ : homMk g ≫ homMk d = homMk a ≫ homMk g') :
    ∃ H : Homotopy p q, ∀ k, (H.component k).IsEquivalence := by
  obtain ⟨m, ⟨s⟩⟩ := f.exists_compStruct b
  obtain ⟨m', ⟨t⟩⟩ := g.exists_compStruct d
  obtain ⟨s'⟩ := (homMk_comp_homMk_eq_iff _ _ _).1 (h₁.symm.trans (homMk_comp_homMk s))
  obtain ⟨t'⟩ := (homMk_comp_homMk_eq_iff _ _ _).1 (h₂.symm.trans (homMk_comp_homMk t))
  obtain ⟨σ, -, -, hσ₁, hσ₂, hσ₃, hσ₄⟩ := s.exists_square s'
  obtain ⟨τ, -, -, hτ₁, hτ₂, hτ₃, hτ₄⟩ := t.exists_square t'
  exact exists_homotopy_horn₂₀ (p := p) (q := q) σ τ (hσ₃.trans hτ₃.symm)
    (hσ₁ ▸ hp₁) (hτ₁ ▸ hp₂) (hσ₄ ▸ hq₁) (hτ₄ ▸ hq₂)
    (Fin.forall_fin_two.2 ⟨(Edge.isEquivalence_iff_of_edge_eq hσ₃).2 ha,
      (Edge.isEquivalence_iff_of_edge_eq hσ₂).2 hb⟩)
    (Fin.forall_fin_two.2 ⟨(Edge.isEquivalence_iff_of_edge_eq hτ₃).2 ha,
      (Edge.isEquivalence_iff_of_edge_eq hτ₂).2 hd⟩)

/-- Two spans whose vertices are related by equivalences, such that the two squares commute in the
homotopy category, have colimits simultaneously. -/
theorem exists_isColimit_iff_of_horn₂₀ {p q : (Λ[2, 0] : SSet.{u}) ⟶ C}
    {x y z x' y' z' : C _⦋0⦌} {f : C.Edge x y} {g : C.Edge x z} {f' : C.Edge x' y'}
    {g' : C.Edge x' z'} (hp₁ : horn₂₀.ι₀₁ ≫ p = yonedaEquiv.symm f.edge)
    (hp₂ : horn₂₀.ι₀₂ ≫ p = yonedaEquiv.symm g.edge)
    (hq₁ : horn₂₀.ι₀₁ ≫ q = yonedaEquiv.symm f'.edge)
    (hq₂ : horn₂₀.ι₀₂ ≫ q = yonedaEquiv.symm g'.edge)
    {a : C.Edge x x'} {b : C.Edge y y'} {d : C.Edge z z'} (ha : a.IsEquivalence)
    (hb : b.IsEquivalence) (hd : d.IsEquivalence)
    (h₁ : homMk f ≫ homMk b = homMk a ≫ homMk f')
    (h₂ : homMk g ≫ homMk d = homMk a ≫ homMk g') :
    (∃ c, IsColimit p c) ↔ ∃ c, IsColimit q c :=
  have ⟨H, hH⟩ := exists_homotopy_of_horn₂₀ hp₁ hp₂ hq₁ hq₂ ha hb hd h₁ h₂
  exists_isColimit_iff_of_pointwiseEquivalence H hH

end SSet.coslice
