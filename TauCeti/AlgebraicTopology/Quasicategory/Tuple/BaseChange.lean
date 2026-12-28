/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Tuple.Entries
public import TauCeti.AlgebraicTopology.Quasicategory.Tuple.PairEdge
import TauCeti.AlgebraicTopology.Quasicategory.Tuple.ConstantEdge
import TauCeti.AlgebraicTopology.Quasicategory.Tuple.Cartesian
import TauCeti.AlgebraicTopology.Quasicategory.Tuple.Single
import TauCeti.AlgebraicTopology.Quasicategory.Tuple.EntryEdge
import TauCeti.AlgebraicTopology.Quasicategory.Tuple.Inert
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.PushoutBaseChange

/-!
# Base change along maps out of a tuple of length one

Let `(C, K)` be a geometric setup, `f` a map of tuples with target `W` and components in `K`, and
`g : (c) ⟶ W` a map from a tuple of length one. If the components of `f` at the elements which `g`
does not send to the basepoint are equivalences, then the base change of `f` along `g` is an
equivalence (`SSet.tuple.isEquivalence_of_isBaseChange_of_component`). The proof factors `g`
through constant tuples `(c, …, c)` (`SSet.tuple.exists_split`) and entries of `W`
(`SSet.tuple.Entries.exists_factor`).

## References

* C. Heyer and L. Mann, *6-Functor Formalisms and Smooth Representations*, Proposition 3.3.3.
-/

public section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite TauCeti

namespace SSet.tuple

open finPointedOp

variable {C : SSet.{u}} [Quasicategory C] {K : Set (C _⦋1⦌)}

omit [Quasicategory C] in
/-- An edge of a geometric setup has a base change along every edge with the same target. -/
lemma _root_.SSet.IsGeometricSetup.exists_isBaseChange (hK : IsGeometricSetup C K)
    {x y z : C _⦋0⦌} (f : C.Edge x z) (g : C.Edge y z) (hf : f.edge ∈ K) :
    ∃ (w : C _⦋0⦌) (f' : C.Edge w y), f'.edge ∈ K ∧ IsBaseChange f.edge g.edge f'.edge := by
  obtain ⟨σ, h₁, h₂, hσ⟩ := hK.exists_isPullbackSquare_of_mem g f hf
  refine ⟨_, (square.edgeFst σ 0).ofEq rfl ?_, hK.mem_of_isPullbackSquare hσ (h₂ ▸ hf), ?_⟩
  · rw [← (square.edgeSnd σ 1).src_eq, h₁, g.src_eq]
  · have := hσ.isBaseChange
    rwa [h₂, h₁] at this

variable {W b : (tuple C) _⦋0⦌} {n k : FinPointed.{u}} {c : C _⦋0⦌}

/-- **Splitting a map out of a tuple of length one.** Let `β : ⟨n⟩ ⟶ ⟨1⟩` send only the basepoint
to the basepoint. A map `g : (c) ⟶ W` over `γ ≫ β` factors through a map `h : (c, …, c) ⟶ W` over
`γ`, and the base change of `f` along `g` is that along `(c) ⟶ (c, …, c)` of the base change `f₂` of
`f` along `h`. -/
theorem exists_split (hK : IsGeometricSetup C K) (f : (tuple C).Edge b W) (hf : f.edge ∈ edges K)
    (β : n ⟶ .mk 1) (hβ : ∀ a < n.len + 1, a ≠ 0 → β.act a ≠ 0) (γ : k ⟶ n)
    (g : (tuple C).Edge ((single C).app _ c) W)
    (hg : (proj C).app _ g.edge = (nerve.edgeMk (γ ≫ β).op).edge) :
    ∃ (h : (tuple C).Edge ((diagonalAt C (ComposableArrows.mk₀ (op n))).app _ c) W)
      (d : (tuple C) _⦋0⦌)
      (f₂ : (tuple C).Edge d ((diagonalAt C (ComposableArrows.mk₀ (op n))).app _ c)),
      (proj C).app _ h.edge = (nerve.edgeMk γ.op).edge ∧
      Nonempty (Edge.CompStruct (constantEdge c β) h g) ∧ f₂.edge ∈ edges K ∧
      IsBaseChange f.edge h.edge f₂.edge ∧
      ∃ f', IsBaseChange f₂.edge (constantEdge c β).edge f' := by
  obtain ⟨h, hh, hc, -⟩ := exists_compStruct_constantEdge β hβ γ g hg
  obtain ⟨d, f₂, hf₂, h₂⟩ := (isGeometricSetup_edges hK).exists_isBaseChange f h hf
  obtain ⟨_, f', -, h'⟩ := (isGeometricSetup_edges hK).exists_isBaseChange f₂ (constantEdge c β) hf₂
  exact ⟨h, d, f₂, hh, hc, hf₂, h₂, _, h'⟩

/-- A map from a tuple of length one over an inert projection `ρ i` factors through the entry
`i`. -/
theorem Entries.exists_factor (e : Entries k W) (i : Fin k.len)
    (g : (tuple C).Edge ((single C).app _ c) W)
    (hg : (proj C).app _ g.edge = (nerve.edgeMk (FinPointed.ρ i).op).edge) :
    ∃ (t : C _⦋1⦌) (g' : (tuple C).Edge ((single C).app _ c) (e.entry i)),
      g'.edge = (single C).app _ t ∧ Nonempty (Edge.CompStruct g' (e.edge i) g) := by
  have he : (e.edge i).IsCartesian (proj C) := by
    refine isCartesian_proj_of_existsUnique _ (fun x hx hx₀ ↦ ?_) (e.isEquivalence_component i)
    have hs : (proj C).app _ (e.entry i) = nerveEquiv.symm (op (.mk 1)) := by
      rw [← (e.edge i).src_eq, δ_naturality_apply, e.proj_app_edge]
      exact (nerve.edgeMk _).src_eq
    rw [hs] at hx
    obtain ⟨c, hc, hc'⟩ := (FinPointed.isInert_ρ i).existsUnique_act
      (isValid_nerveEquiv_symm.1 hx) hx₀
    simp only [e.proj_app, e.proj_app_edge, isValid_nerveEquiv_symm, edgeAct_edgeMk]
    exact ⟨c, hc, hc'⟩
  obtain ⟨σ, hσ, hσ₁, hσ₀⟩ := he.exists_lift_two (h := g)
    (yonedaEquiv.symm (finPointedOp.σ 0 (nerve.edgeMk (FinPointed.ρ i).op).edge))
    (by rw [stdSimplex.δ_comp_yonedaEquiv_symm, hg]
        exact congrArg _ (δ_comp_σ_succ_apply (0 : Fin 2) _))
    (by rw [stdSimplex.δ_comp_yonedaEquiv_symm, e.proj_app_edge]
        exact congrArg _ (δ_comp_σ_self_apply (0 : Fin 2) _))
  obtain ⟨s, rfl⟩ := yonedaEquiv.symm.surjective σ
  rw [stdSimplex.δ_comp_yonedaEquiv_symm] at hσ₀ hσ₁
  rw [yonedaEquiv_symm_comp] at hσ
  replace hσ := yonedaEquiv.symm.injective hσ
  replace hσ₀ := yonedaEquiv.symm.injective hσ₀
  replace hσ₁ := yonedaEquiv.symm.injective hσ₁
  obtain ⟨x, y, z, g', e', g'', t, rfl⟩ := Edge.CompStruct.exists_of_simplex s
  rw [t.d₀] at hσ₀
  rw [t.d₁] at hσ₁
  obtain rfl : y = _ := by rw [← e'.src_eq, hσ₀, (e.edge i).src_eq]
  obtain rfl : z = _ := by rw [← e'.tgt_eq, hσ₀, (e.edge i).tgt_eq]
  obtain rfl : x = _ := by rw [← g''.src_eq, hσ₁, g.src_eq]
  obtain rfl := Edge.ext hσ₀
  obtain rfl := Edge.ext hσ₁
  obtain ⟨u, hu⟩ := exists_single_app_eq (t := g'.edge) (by
    rw [← t.d₂, δ_naturality_apply, hσ]
    exact (δ_comp_σ_of_gt'_apply (n := 0) (i := 2) (j := 0) (by decide) _).trans
      (congrArg _ (nerve.edgeMk _).src_eq))
  exact ⟨u, g', hu.symm, ⟨t⟩⟩

/-- The restriction of a map `α : ⟨k⟩ ⟶ ⟨1⟩` to the elements at which it does not vanish, as an
endomorphism of `⟨k⟩`. -/
def restrict (α : k ⟶ .mk 1) : k ⟶ k :=
  ⟨fun a ↦ if α.toFun a = 0 then 0 else a, by simp⟩

lemma act_restrict (α : k ⟶ .mk 1) (a : ℕ) :
    (restrict α).act a = if α.act a = 0 then 0 else a := by
  by_cases ha : a < k.len + 1
  · rw [FinPointed.Hom.act_of_lt _ ha, FinPointed.Hom.act_of_lt _ ha]
    exact (apply_ite Fin.val (α.toFun ⟨a, ha⟩ = 0) 0 (⟨a, ha⟩ : Fin (k.len + 1))).trans
      (if_congr Fin.ext_iff rfl rfl)
  · have h (l : FinPointed.{u}) (f : k ⟶ l) : f.act a = 0 := dite_eq_right ha
    rw [h, h, ite_eq_left rfl]

lemma act_fold (n : FinPointed.{u}) {a : ℕ} (ha : a < n.len + 1) :
    (FinPointed.fold n).act a = if a = 0 then 0 else 1 := by
  rw [FinPointed.Hom.act_of_lt _ ha, FinPointed.fold_toFun]
  split_ifs <;> simp_all [Fin.ext_iff]

lemma act_mk_one (α : k ⟶ .mk 1) {a : ℕ} (h : α.act a ≠ 0) : α.act a = 1 := by
  have : α.act a < 2 := FinPointed.Hom.act_lt α a
  omega

lemma restrict_fold (α : k ⟶ .mk 1) : restrict α ≫ FinPointed.fold k = α := by
  refine FinPointed.hom_ext_act fun a ha ↦ ?_
  rw [FinPointed.act_comp, act_restrict]
  split_ifs with h
  · rw [h, FinPointed.Hom.act_zero]
  · rw [act_fold _ ha, act_mk_one α h, ite_eq_right]
    rintro rfl
    exact h (FinPointed.Hom.act_zero α)

lemma act_fold_ne_zero (n : FinPointed.{u}) (a : ℕ) (ha : a < n.len + 1) (ha₀ : a ≠ 0) :
    (FinPointed.fold n).act a ≠ 0 := by
  rw [act_fold _ ha, ite_eq_right ha₀]
  exact one_ne_zero

/-- The factorization of `α : ⟨k⟩ ⟶ ⟨1⟩` through `⟨2⟩` which separates the element `w` from the
others. -/
def separate (α : k ⟶ .mk 1) (w : ℕ) : k ⟶ .mk 2 :=
  ⟨fun a ↦ if α.toFun a = 0 then 0 else if (a : ℕ) = w then 1 else 2, by simp⟩

lemma act_separate (α : k ⟶ .mk 1) (w a : ℕ) :
    (separate α w).act a = if α.act a = 0 then 0 else if a = w then 1 else 2 := by
  by_cases ha : a < k.len + 1
  · rw [FinPointed.Hom.act_of_lt _ ha, FinPointed.Hom.act_of_lt _ ha]
    refine (apply_ite Fin.val (α.toFun ⟨a, ha⟩ = 0) (0 : Fin 3) _).trans
      (if_congr Fin.ext_iff rfl ((apply_ite Fin.val (a = w) (1 : Fin 3) 2).trans rfl))
  · have h (l : FinPointed.{u}) (f : k ⟶ l) : f.act a = 0 := dite_eq_right ha
    rw [h, h, ite_eq_left rfl]

lemma separate_fold (α : k ⟶ .mk 1) (w : ℕ) :
    separate α w ≫ FinPointed.fold (.mk 2) = α := by
  refine FinPointed.hom_ext_act fun a _ ↦ ?_
  rw [FinPointed.act_comp, act_separate]
  split_ifs with h h'
  · rw [h, FinPointed.Hom.act_zero]
  · rw [act_mk_one α h, act_fold _ (by decide), ite_eq_right one_ne_zero]
  · rw [act_mk_one α h, act_fold _ (by decide), ite_eq_right two_ne_zero]

lemma separate_ρ_zero (α : k ⟶ .mk 1) (w : ℕ) :
    (∃ i, separate α w ≫ FinPointed.ρ (n := .mk 2) 0 = FinPointed.ρ i) ∨
      ∀ a, (separate α w ≫ FinPointed.ρ (n := .mk 2) 0).act a = 0 := by
  have key (a : ℕ) : (separate α w ≫ FinPointed.ρ (n := .mk 2) 0).act a =
      if α.act a ≠ 0 ∧ a = w then 1 else 0 := by
    rw [FinPointed.act_comp, act_separate]
    split_ifs with h h₁ h₂ h₂ h₁
    · exact absurd h h₁.1
    · exact FinPointed.Hom.act_zero _
    · rw [corrOperad.act_ρ _ (by decide)]
      rfl
    · exact absurd ⟨h, ‹a = w›⟩ ‹¬(α.act a ≠ 0 ∧ a = w)›
    · exact absurd (‹α.act a ≠ 0 ∧ a = w›).2 ‹¬a = w›
    · rw [corrOperad.act_ρ _ (by decide)]
      rfl
  by_cases h : α.act w = 0
  · refine .inr fun a ↦ ?_
    rw [key, ite_eq_right]
    rintro ⟨h', rfl⟩
    exact h' h
  · have hw : w < k.len + 1 := by
      by_contra hw
      exact h (dite_eq_right hw)
    have hw₀ : w ≠ 0 := by
      rintro rfl
      exact h (FinPointed.Hom.act_zero α)
    refine .inl ⟨⟨w - 1, by omega⟩, FinPointed.hom_ext_act fun a ha ↦ ?_⟩
    rw [key, corrOperad.act_ρ _ ha]
    refine if_congr ⟨fun ⟨_, _⟩ ↦ ?_, fun h' ↦ ?_⟩ rfl rfl
    · dsimp only
      omega
    · dsimp only at h'
      obtain rfl : a = w := by omega
      exact ⟨h, rfl⟩

lemma separate_ρ_one (α : k ⟶ .mk 1) (w : ℕ) {a : ℕ}
    (h : (separate α w ≫ FinPointed.ρ (n := .mk 2) 1).act a ≠ 0) : a ≠ w := by
  rintro rfl
  rw [FinPointed.act_comp, act_separate, ite_eq_left rfl] at h
  split_ifs at h
  · exact h (FinPointed.Hom.act_zero _)
  · rw [corrOperad.act_ρ _ (by decide)] at h
    exact h rfl

/-- The entry `i` of the restriction is either trivial or that of `⟨k⟩`. -/
lemma restrict_ρ (α : k ⟶ .mk 1) (i : Fin k.len) :
    (α.act (i + 1) ≠ 0 ∧ restrict α ≫ FinPointed.ρ i = FinPointed.ρ i) ∨
      ∀ a, (restrict α ≫ FinPointed.ρ i).act a = 0 := by
  by_cases h : α.act (i + 1) = 0
  · refine .inr fun a ↦ ?_
    rw [FinPointed.act_comp, act_restrict]
    split_ifs with h'
    · exact FinPointed.Hom.act_zero _
    · by_cases ha : a < k.len + 1
      · rw [corrOperad.act_ρ i ha, ite_eq_right]
        rintro rfl
        exact h' h
      · exact dite_eq_right ha
  · refine .inl ⟨h, FinPointed.hom_ext_act fun a ha ↦ ?_⟩
    rw [FinPointed.act_comp, act_restrict]
    split_ifs with h'
    · rw [FinPointed.Hom.act_zero, corrOperad.act_ρ i ha, ite_eq_right]
      rintro rfl
      exact h h'
    · rfl

variable {f : (tuple C).Edge b W} {g : (tuple C).Edge ((single C).app _ c) W} {f' : (tuple C) _⦋1⦌}

/-- A map out of a tuple of length one which sends every element to the basepoint factors through a
map `h` out of the empty tuple, and every base change along `h` is an equivalence. -/
theorem exists_split_of_act_eq_zero (hK : IsGeometricSetup C K)
    (hf : f.edge ∈ edges K) {α : k ⟶ .mk 1} (hα : ∀ a, α.act a = 0)
    (hg : (proj C).app _ g.edge = (nerve.edgeMk α.op).edge) :
    ∃ (β : FinPointed.mk 0 ⟶ .mk 1)
      (h : (tuple C).Edge ((diagonalAt C (ComposableArrows.mk₀ (op (.mk 0)))).app _ c) W)
      (d : (tuple C) _⦋0⦌)
      (f₂ : (tuple C).Edge d ((diagonalAt C (ComposableArrows.mk₀ (op (.mk 0)))).app _ c)),
      Nonempty (Edge.CompStruct (constantEdge c β) h g) ∧ f₂.IsEquivalence ∧
      IsBaseChange f.edge h.edge f₂.edge ∧
      ∃ f', IsBaseChange f₂.edge (constantEdge c β).edge f' := by
  let β : FinPointed.mk.{u} 0 ⟶ .mk 1 := ⟨fun _ ↦ 0, rfl⟩
  let γ : k ⟶ FinPointed.mk 0 := ⟨fun _ ↦ 0, rfl⟩
  obtain ⟨h, d, f₂, -, hc, hf₂, h₂, h'⟩ := exists_split hK f hf β
    (fun a (ha : a < 1) ha₀ ↦ by omega) γ g (by
      rw [hg, show γ ≫ β = α from FinPointed.hom_ext_act fun a _ ↦ ?_]
      rw [hα, FinPointed.act_comp, show γ.act a = 0 by
        have : γ.act a < 1 := FinPointed.Hom.act_lt γ a
        omega, FinPointed.Hom.act_zero])
  exact ⟨β, h, d, f₂, hc, (constantEntries _ (.mk 0)).isEquivalence_of_isBaseChange hK f₂ hf₂
    fun i ↦ i.elim0, h₂, h'⟩

/-- The base change of a map of tuples along a map out of a tuple of length one is an equivalence
if the latter factors through the empty tuple. -/
theorem isEquivalence_of_isBaseChange_of_act_eq_zero (hK : IsGeometricSetup C K)
    (hf : f.edge ∈ edges K) {α : k ⟶ .mk 1} (hα : ∀ a, α.act a = 0)
    (hg : (proj C).app _ g.edge = (nerve.edgeMk α.op).edge) (h : IsBaseChange f.edge g.edge f') :
    (Edge.mk' f').IsEquivalence := by
  obtain ⟨β, _, _, f₂, ⟨c⟩, hf₂, h₂, _, h'⟩ := exists_split_of_act_eq_zero hK hf hα hg
  exact (h₂.comp c h').isEquivalence_of_isBaseChange h
    (h'.isEquivalence ((Edge.isEquivalence_mk'_edge_iff _).2 hf₂))

/-- The base change of a map of tuples along a map out of a tuple of length one over an inert
projection `ρ i` is an equivalence if the component at `i` is. -/
theorem isEquivalence_of_isBaseChange_ρ (hK : IsGeometricSetup C K) (e : Entries k W)
    (hf : f.edge ∈ edges K) (i : Fin k.len)
    (hi : ∀ h, (Edge.mk' (component f.edge (i + 1) h)).IsEquivalence)
    (hg : (proj C).app _ g.edge = (nerve.edgeMk (FinPointed.ρ i).op).edge)
    (h : IsBaseChange f.edge g.edge f') : (Edge.mk' f').IsEquivalence := by
  obtain ⟨t, g', -, ⟨c⟩⟩ := e.exists_factor i g hg
  obtain ⟨_, f₁, hf₁, h₁⟩ := (isGeometricSetup_edges hK).exists_isBaseChange f (e.edge i) hf
  obtain ⟨_, f₂, -, h₂⟩ := (isGeometricSetup_edges hK).exists_isBaseChange f₁ g' hf₁
  exact (h₁.comp c h₂).isEquivalence_of_isBaseChange h
    (h₂.isEquivalence ((e.isEquivalence_iff_of_isBaseChange hK i f hf h₁).2 hi))

/-- The base change of a map of tuples along a map out of a constant tuple is an equivalence if its
base changes along the maps out of the entries are. -/
theorem isEquivalence_of_isBaseChange_constant (hK : IsGeometricSetup C K)
    {h : (tuple C).Edge ((diagonalAt C (ComposableArrows.mk₀ (op n))).app _ c) W}
    {d : (tuple C) _⦋0⦌}
    {f₂ : (tuple C).Edge d ((diagonalAt C (ComposableArrows.mk₀ (op n))).app _ c)}
    (hf₂ : f₂.edge ∈ edges K) (h₂ : IsBaseChange f.edge h.edge f₂.edge)
    (H : ∀ (i : Fin n.len) (g : (tuple C).Edge ((single C).app _ c) W),
      Nonempty (Edge.CompStruct (constantEdge c (FinPointed.ρ i)) h g) → ∀ f',
        IsBaseChange f.edge g.edge f' → (Edge.mk' f').IsEquivalence) : f₂.IsEquivalence :=
  (constantEntries c n).isEquivalence_of_isBaseChange hK f₂ hf₂ fun i f' hf' ↦ by
    obtain ⟨g, ⟨c'⟩⟩ := (constantEdge c (FinPointed.ρ i)).exists_compStruct h
    exact H i g ⟨c'⟩ f' (h₂.comp c' hf')

/-- The base change of a map of tuples `f` along a map `g` out of a constant tuple which is the
restriction of a map `α : ⟨k⟩ ⟶ ⟨1⟩` is an equivalence if the components of `f` at the elements at
which `α` does not vanish are. -/
theorem isEquivalence_of_isBaseChange_restrict (hK : IsGeometricSetup C K) (e : Entries k W)
    (hf : f.edge ∈ edges K) {α : k ⟶ .mk 1}
    (hα : ∀ a h, α.act a ≠ 0 → (Edge.mk' (component f.edge a h)).IsEquivalence)
    {h : (tuple C).Edge ((diagonalAt C (ComposableArrows.mk₀ (op k))).app _ c) W}
    (hh : (proj C).app _ h.edge = (nerve.edgeMk (restrict α).op).edge) {d : (tuple C) _⦋0⦌}
    {f₂ : (tuple C).Edge d ((diagonalAt C (ComposableArrows.mk₀ (op k))).app _ c)}
    (hf₂ : f₂.edge ∈ edges K) (h₂ : IsBaseChange f.edge h.edge f₂.edge) : f₂.IsEquivalence := by
  refine isEquivalence_of_isBaseChange_constant hK hf₂ h₂ fun i g ⟨c'⟩ f' h' ↦ ?_
  have hg := proj_app_edge_of_compStruct c' ((constantEntries c k).proj_app_edge i) hh
  obtain ⟨hi, hi'⟩ | hi := restrict_ρ α i
  · rw [hi'] at hg
    exact isEquivalence_of_isBaseChange_ρ hK e hf i (fun h ↦ hα _ h hi) hg h'
  · exact isEquivalence_of_isBaseChange_of_act_eq_zero hK hf hi hg h'

/-- **Base change of a map of tuples along a map out of a tuple of length one.** Let `g : (c) ⟶ W`
lie over `α : ⟨k⟩ ⟶ ⟨1⟩`. The base change of a map of tuples `f` along `g` is an equivalence if the
components of `f` at the elements at which `α` does not vanish are equivalences. -/
theorem isEquivalence_of_isBaseChange_of_component (hK : IsGeometricSetup C K) (e : Entries k W)
    (hf : f.edge ∈ edges K) {α : k ⟶ .mk 1}
    (hα : ∀ a h, α.act a ≠ 0 → (Edge.mk' (component f.edge a h)).IsEquivalence)
    (hg : (proj C).app _ g.edge = (nerve.edgeMk α.op).edge) (h : IsBaseChange f.edge g.edge f') :
    (Edge.mk' f').IsEquivalence := by
  obtain ⟨_, _, f₂, hh, ⟨c⟩, hf₂, h₂, _, h'⟩ := exists_split hK f hf (FinPointed.fold k)
    (act_fold_ne_zero k) (restrict α) g (by rw [hg, restrict_fold])
  refine (h₂.comp c h').isEquivalence_of_isBaseChange h (h'.isEquivalence ?_)
  exact (Edge.isEquivalence_mk'_edge_iff _).2
    (isEquivalence_of_isBaseChange_restrict hK e hf hα hh hf₂ h₂)

end SSet.tuple
