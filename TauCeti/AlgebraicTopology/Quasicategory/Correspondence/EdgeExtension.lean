/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.OuterHornLift

/-!
# Extending a map to an edge of the nerve of a partial order

Let `i : A ⟶ N(P)` be a monomorphism to the nerve of a partial order, and `x < y` in `P`. A map
`α : A ⟶ X` and an edge `f` of `X` define a map on the union of `A` and the edge from `x` to `y`
if the edge belongs to `A` and is sent to `f`, or if one of its endpoints belongs to `A` and is sent
to the endpoint of `f`, while the other endpoint does not belong to `A`
(`SSet.nerve.CompatibleEdge.exists_extension`).
-/

@[expose] public section

universe u

open CategoryTheory Simplicial Opposite

namespace SSet

/-- Maps on two simplicial sets embedded in `Z` which agree on the intersection of the images and
lie over a map `b : Z ⟶ S` glue to a map over `b` on the union of the images. -/
lemma Subcomplex.exists_desc_over_of_range_sup_eq {A B X Z S : SSet.{u}} (i : A ⟶ Z) (j : B ⟶ Z)
    [Mono i] [Mono j] {W : Z.Subcomplex} (hW : range i ⊔ range j = W) (f : A ⟶ X) (g : B ⟶ X)
    (h : ∀ (n : SimplexCategoryᵒᵖ) (a : A.obj n) (b : B.obj n),
      i.app n a = j.app n b → f.app n a = g.app n b)
    {p : X ⟶ S} {b : Z ⟶ S} (hf : f ≫ p = i ≫ b) (hg : g ≫ p = j ≫ b) :
    ∃ d : (W : SSet) ⟶ X, lift i (le_sup_left.trans hW.le) ≫ d = f ∧
      lift j (le_sup_right.trans hW.le) ≫ d = g ∧ d ≫ p = W.ι ≫ b := by
  obtain ⟨a, ha, ha'⟩ := exists_desc_of_range_sup_eq i j hW f g h
  refine ⟨a, ha, ha', NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun s ↦ ?_)⟩
  obtain ⟨s, hs⟩ := s
  obtain ⟨z, rfl⟩ | ⟨z, rfl⟩ := hW.ge n hs
  · exact (congrArg (p.app n) (ConcreteCategory.congr_hom (congr_app ha n) z)).trans
      (ConcreteCategory.congr_hom (congr_app hf n) z)
  · exact (congrArg (p.app n) (ConcreteCategory.congr_hom (congr_app ha' n) z)).trans
      (ConcreteCategory.congr_hom (congr_app hg n) z)

namespace nerve

variable {P : Type u} [PartialOrder P] {x y : P}

/-- The chains in the edge from `x` to `y`. -/
lemma mem_range_edgeLE (h : x ≤ y) {n : ℕ} (s : (nerve P) _⦋n⦌) :
    s ∈ (Subcomplex.range (yonedaEquiv.symm (edgeLE h))).obj _ ↔
      ∀ j, s.obj j = x ∨ s.obj j = y := by
  classical
  constructor
  · rintro ⟨t, rfl⟩ j
    have key (l : Fin 2) : (edgeLE h).obj l = x ∨ (edgeLE h).obj l = y := by
      fin_cases l
      exacts [.inl rfl, .inr rfl]
    exact key (t.down.toOrderHom j)
  · intro H
    let t : Fin (n + 1) →o Fin 2 := ⟨fun j ↦ if s.obj j = x then 0 else 1, fun j j' hj ↦ by
      dsimp only
      split_ifs with h₁ h₂ h₂
      · exact le_rfl
      · exact Fin.zero_le _
      · exact absurd (le_antisymm (h₂ ▸ s.monotone hj)
          (h.trans_eq ((H j).resolve_left h₁).symm)) h₁
      · exact le_rfl⟩
    refine ⟨stdSimplex.objEquiv.symm (SimplexCategory.mkHom t), ?_⟩
    refine CategoryTheory.Functor.ext (fun j ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
    change (edgeLE h).obj (if s.obj j = x then 0 else 1) = s.obj j
    split_ifs with h₁
    · exact h₁.symm
    · exact ((H j).resolve_left h₁).symm

lemma mono_edgeLE (h : x ≤ y) (hne : x ≠ y) : Mono (yonedaEquiv.symm (edgeLE h)) := by
  rw [NatTrans.mono_iff_mono_app]
  rintro ⟨⟨n⟩⟩
  rw [mono_iff_injective]
  intro s t hst
  refine stdSimplex.ext _ _ fun j ↦ ?_
  have : (edgeLE h).obj (s.down.toOrderHom j) = (edgeLE h).obj (t.down.toOrderHom j) :=
    congrArg (fun s : (nerve P) _⦋n⦌ ↦ s.obj j) hst
  change s.down.toOrderHom j = t.down.toOrderHom j
  generalize s.down.toOrderHom j = c at this ⊢
  generalize t.down.toOrderHom j = c' at this ⊢
  fin_cases c <;> fin_cases c'
  exacts [rfl, absurd this hne, absurd this.symm hne, rfl]

variable {A X S : SSet.{u}} (i : A ⟶ nerve P) [Mono i] (α : A ⟶ X)

/-- A map on `A` and an edge of `X` agree on the intersection of `A` with the edge from `x` to `y`
if the intersection is one endpoint, on which they agree. -/
private lemma app_eq_of_vertex (h : x ≤ y) (f : X _⦋1⦌) (v : A _⦋0⦌) (c c' : Fin 2) (hc : c ≠ c')
    (hv : i.app _ v = ComposableArrows.mk₀ ((edgeLE h).obj c))
    (hf : α.app _ v = X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ c).op f)
    (hn : ∀ (n : ℕ) (a : A _⦋n⦌) (j), (i.app _ a).obj j ≠ (edgeLE h).obj c')
    {n : ℕ} (a : A _⦋n⦌) (b : (Δ[1] : SSet.{u}) _⦋n⦌)
    (hab : i.app _ a = (yonedaEquiv.symm (edgeLE h)).app _ b) :
    α.app _ a = (yonedaEquiv.symm f).app _ b := by
  have hb : stdSimplex.objEquiv b =
      SimplexCategory.const ⦋n⦌ ⦋0⦌ 0 ≫ SimplexCategory.const ⦋0⦌ ⦋1⦌ c := by
    ext j : 3
    have h' : b.down.toOrderHom j ≠ c' := fun e ↦ hn n a j (by
      rw [hab, ← e]
      rfl)
    change b.down.toOrderHom j = c
    exact (by decide : ∀ c c' d : Fin 2, c ≠ c' → d ≠ c' → d = c) _ _ _ hc h'
  have ha : a = A.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op v := by
    apply (mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app i).1 inferInstance _)
    rw [i.naturality_apply, hv, hab, yonedaEquiv_symm_app, hb]
    exact CategoryTheory.Functor.ext (fun j ↦ rfl) (fun _ _ _ ↦ Subsingleton.elim _ _)
  rw [ha, α.naturality_apply, hf, yonedaEquiv_symm_app, hb, op_comp, X.map_comp]
  rfl

/-- The condition under which a map on `A` and an edge `f` of `X` define a map on the union of `A`
and the edge from `x` to `y`: either this edge is in `A` and is sent to `f`, or exactly one of its
endpoints is in `A`, and is sent to the endpoint of `f`. -/
def CompatibleEdge (h : x ≤ y) (f : X _⦋1⦌) : Prop :=
  (∃ z : A _⦋1⦌, i.app _ z = edgeLE h ∧ α.app _ z = f) ∨
    (∃ v : A _⦋0⦌, i.app _ v = ComposableArrows.mk₀ y ∧ α.app _ v = X.δ 0 f ∧
      ∀ (n : ℕ) (a : A _⦋n⦌) (j), (i.app _ a).obj j ≠ x) ∨
    ∃ v : A _⦋0⦌, i.app _ v = ComposableArrows.mk₀ x ∧ α.app _ v = X.δ 1 f ∧
      ∀ (n : ℕ) (a : A _⦋n⦌) (j), (i.app _ a).obj j ≠ y

variable {i α}

lemma CompatibleEdge.app_eq {h : x ≤ y} {f : X _⦋1⦌} (H : CompatibleEdge i α h f)
    (n : SimplexCategoryᵒᵖ) (a : A.obj n) (b : (Δ[1] : SSet.{u}).obj n)
    (hab : i.app _ a = (yonedaEquiv.symm (edgeLE h)).app _ b) :
    α.app _ a = (yonedaEquiv.symm f).app _ b := by
  obtain ⟨⟨n⟩⟩ := n
  obtain ⟨z, hz, rfl⟩ | ⟨v, hv, hv', hn⟩ | ⟨v, hv, hv', hn⟩ := H
  · have : yonedaEquiv.symm (edgeLE h) = yonedaEquiv.symm z ≫ i := by
      rw [yonedaEquiv_symm_comp, hz]
    rw [this] at hab
    rw [← yonedaEquiv_symm_comp]
    exact congrArg (α.app _)
      ((mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app i).1 inferInstance _) hab)
  · refine app_eq_of_vertex i α h f v 1 0 (by decide) hv (hv'.trans ?_) hn a b hab
    exact congrArg (fun θ : ⦋0⦌ ⟶ ⦋1⦌ ↦ X.map θ.op f) (by ext j; fin_cases j; rfl)
  · refine app_eq_of_vertex i α h f v 0 1 (by decide) hv (hv'.trans ?_) hn a b hab
    exact congrArg (fun θ : ⦋0⦌ ⟶ ⦋1⦌ ↦ X.map θ.op f) (by ext j; fin_cases j; rfl)

/-- Extend a map `α : A ⟶ X` along the union of a monomorphism `i : A ⟶ N(P)` and the edge from
`x` to `y`. -/
lemma CompatibleEdge.exists_extension {p : X ⟶ S} {b : nerve P ⟶ S} (hα : α ≫ p = i ≫ b)
    {W : (nerve P).Subcomplex} {h : x ≤ y} (hne : x ≠ y)
    (hW : Subcomplex.range i ⊔ Subcomplex.range (yonedaEquiv.symm (edgeLE h)) = W)
    {f : X _⦋1⦌} (hf : p.app _ f = b.app _ (edgeLE h)) (H : CompatibleEdge i α h f) :
    ∃ a : (W : SSet) ⟶ X, Subcomplex.lift i (le_sup_left.trans hW.le) ≫ a = α ∧
      (∀ he : edgeLE h ∈ W.obj _, a.app _ ⟨_, he⟩ = f) ∧ a ≫ p = W.ι ≫ b := by
  have := mono_edgeLE h hne
  obtain ⟨a, ha, ha', hap⟩ := Subcomplex.exists_desc_over_of_range_sup_eq i _ hW α _ H.app_eq hα
    (by rw [yonedaEquiv_symm_comp, yonedaEquiv_symm_comp, hf])
  refine ⟨a, ha, fun he ↦ ?_, hap⟩
  have h₁ := congrArg yonedaEquiv ha'
  rw [yonedaEquiv_comp, Equiv.apply_symm_apply] at h₁
  refine (congrArg (a.app _) (Subtype.ext ?_)).trans h₁
  have h₂ := yonedaEquiv_comp (Subcomplex.lift (yonedaEquiv.symm (edgeLE h))
    (le_sup_right.trans hW.le)) W.ι
  rw [Subcomplex.lift_ι, Equiv.apply_symm_apply] at h₂
  exact h₂

end nerve

end SSet
