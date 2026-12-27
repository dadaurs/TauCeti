/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.BoundaryColimits
public import Mathlib.AlgebraicTopology.SimplicialSet.Degenerate

/-!
# Extending maps out of levelwise free simplicial objects

Let `Y` be a simplicial set whose sets of simplices carry an algebraic structure (a monoid, a
module over a monoid) that is free in every degree on a set of *atoms*, where the atoms are
stable under degeneracies, but not necessarily under faces. A homomorphism of simplicial objects
`Y ⟶ Z` is then constructed by choosing the images of the nondegenerate atoms, dimension by
dimension: the boundary of a nondegenerate atom of dimension `n` is already mapped to `Z`, since
its faces are algebraic combinations of atoms of smaller dimension, and one has to extend a map
`∂Δ[n] ⟶ Z` to `Δ[n]`. This is the simplicial version of the attachment of free cells; the
simplicial computads of Riehl and Verity, *Homotopy coherent adjunctions and the formal theory of
monads*, are examples.

We record the freeness as a structure `SSet.FreeExtension Y Z`, which consists of the atoms of
`Y` and of a predicate `IsHom` on the functions `Y _⦋n⦌ → Z _⦋n⦌`, and prove a relative version,
over a map `p : Z ⟶ Z'`.

## Main definitions and results

* `SSet.FreeExtension`: the data of atoms of `Y` and of homomorphisms to `Z`, such that every
  function on the atoms extends to a homomorphism, and naturality can be checked on atoms.
* `SSet.FreeExtension.exists_lift`: a lift to `Z` of a map `Y ⟶ Z'` exists if all the lifting
  problems given by the nondegenerate atoms can be solved.
-/

public section

universe u

open CategoryTheory Opposite Simplicial

namespace SSet

/-- A structure of levelwise free object on `Y`, seen from the simplicial set `Z`: a set of atoms
of `Y`, stable under degeneracies, and a notion of homomorphism `Y _⦋n⦌ → Z _⦋n⦌` such that every
function on the atoms extends to a homomorphism and such that the compatibility of homomorphisms
with an operator can be checked on the atoms. -/
structure FreeExtension (Y Z : SSet.{u}) where
  /-- The atoms, which generate the simplices of `Y`. -/
  atom ⦃n : ℕ⦄ : Y _⦋n⦌ → Prop
  /-- The functions that are homomorphisms. -/
  IsHom ⦃n : ℕ⦄ : (Y _⦋n⦌ → Z _⦋n⦌) → Prop
  /-- A function on the atoms extends to a homomorphism. -/
  exists_isHom {n : ℕ} (f₀ : ∀ a : Y _⦋n⦌, atom a → Z _⦋n⦌) :
    ∃ f, IsHom f ∧ ∀ a ha, f a = f₀ a ha
  /-- The naturality of homomorphisms can be checked on the atoms. -/
  naturality {m n : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌) {f : Y _⦋n⦌ → Z _⦋n⦌} {g : Y _⦋m⦌ → Z _⦋m⦌}
    (hf : IsHom f) (hg : IsHom g) (h : ∀ a, atom a → g (Y.map α.op a) = Z.map α.op (f a))
    (y : Y _⦋n⦌) : g (Y.map α.op y) = Z.map α.op (f y)
  /-- The atoms are stable under degeneracies. -/
  atom_map {m n : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌) [Epi α] {a : Y _⦋n⦌} : atom a → atom (Y.map α.op a)

namespace FreeExtension

variable {Y Z Z' : SSet.{u}} (𝓕 : FreeExtension Y Z) (p : Z ⟶ Z') (q : Y ⟶ Z')
  (R : Y _⦋0⦌ → Z _⦋0⦌ → Prop)

/-- A homomorphism lifting `q` defined in dimensions `< N`. -/
private structure IsPartialLift (N : ℕ) (f : ∀ k : ℕ, k < N → Y _⦋k⦌ → Z _⦋k⦌) : Prop where
  isHom (k : ℕ) (hk : k < N) : 𝓕.IsHom (f k hk)
  map {m n : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌) (hm : m < N) (hn : n < N) (y : Y _⦋n⦌) :
    f m hm (Y.map α.op y) = Z.map α.op (f n hn y)
  comp (k : ℕ) (hk : k < N) (y : Y _⦋k⦌) : p.app _ (f k hk y) = q.app _ y
  rel (h0 : 0 < N) (y : Y _⦋0⦌) : R y (f 0 h0 y)

variable {𝓕 p q R}

/-- The value on a degenerate simplex is independent of the way the simplex is written as a
degeneracy. -/
private lemma IsPartialLift.map_eq_map {N : ℕ} {f : ∀ k : ℕ, k < N → Y _⦋k⦌ → Z _⦋k⦌}
    (hf : 𝓕.IsPartialLift p q R N f) {k l : ℕ} (hk : k < N) (hl : l < N) (s : ⦋N⦌ ⟶ ⦋k⦌) [Epi s]
    (b : Y.nonDegenerate k) (t : ⦋N⦌ ⟶ ⦋l⦌) (c : Y _⦋l⦌) (h : Y.map s.op b = Y.map t.op c) :
    Z.map s.op (f k hk b) = Z.map t.op (f l hl c) := by
  -- Write `t` as an epimorphism `e` followed by `m`, and `m^* c` as a degeneracy of `d`.
  obtain ⟨j, e, m, he, hj, rfl⟩ : ∃ (j : ℕ) (e : ⦋N⦌ ⟶ ⦋j⦌) (m : ⦋j⦌ ⟶ ⦋l⦌), Epi e ∧ j ≤ l ∧
      e ≫ m = t :=
    ⟨(Limits.image t).len, Limits.factorThruImage t, Limits.image.ι t, inferInstance,
      SimplexCategory.len_le_of_mono (Limits.image.ι t), Limits.image.fac t⟩
  have hj' : j < N := by lia
  obtain ⟨i, r, hr, d, hd⟩ := Y.exists_nonDegenerate (Y.map m.op c)
  have hi : i ≤ j := SimplexCategory.len_le_of_epi r
  have h₁ : Y.map s.op b.val = Y.map (e ≫ r).op d := by
    rw [h, op_comp, op_comp, Functor.map_comp, Functor.map_comp]
    exact congrArg (Y.map e.op) hd
  obtain rfl := Y.unique_nonDegenerate_dim _ s b rfl (e ≫ r) d h₁
  obtain rfl := Y.unique_nonDegenerate_simplex _ s b rfl (e ≫ r) d h₁
  obtain rfl := Y.unique_nonDegenerate_map _ s b rfl (e ≫ r) b h₁
  rw [op_comp, op_comp, Functor.map_comp, Functor.map_comp]
  change Z.map e.op (Z.map r.op _) = Z.map e.op (Z.map m.op _)
  rw [← hf.map r hj' hk, ← hf.map m hj' hl, hd]

/-- The faces of an atom of dimension `n + 1`, which are already mapped to `Z`, form a map out of
the boundary. -/
private lemma IsPartialLift.exists_boundary {n : ℕ}
    {f : ∀ k : ℕ, k < n + 1 → Y _⦋k⦌ → Z _⦋k⦌} (hf : 𝓕.IsPartialLift p q R (n + 1) f)
    (a : Y _⦋n + 1⦌) :
    ∃ τ : (∂Δ[n + 1] : SSet) ⟶ Z, ∀ (m : ℕ) (hm : m < n + 1) (β : ⦋m⦌ ⟶ ⦋n⦌) (j : Fin (n + 2)),
      Z.map β.op (yonedaEquiv (boundary.ι j ≫ τ)) =
        f m hm (Y.map (β ≫ SimplexCategory.δ j).op a) := by
  let d (j : Fin (n + 2)) : Δ[n] ⟶ Z :=
    yonedaEquiv.symm (f n n.lt_succ_self (Y.map (SimplexCategory.δ j).op a))
  have hd {m : ℕ} (hm : m < n + 1) (β : ⦋m⦌ ⟶ ⦋n⦌) (j : Fin (n + 2)) :
      Z.map β.op (yonedaEquiv (d j)) = f m hm (Y.map (β ≫ SimplexCategory.δ j).op a) := by
    rw [Equiv.apply_symm_apply, ← hf.map β hm n.lt_succ_self, op_comp, Functor.map_comp]
    rfl
  have hd' {m : ℕ} (β : ⦋m⦌ ⟶ ⦋n⦌) (j : Fin (n + 2)) :
      yonedaEquiv (stdSimplex.map β ≫ d j) = Z.map β.op (yonedaEquiv (d j)) := by
    rw [← SSet.yonedaEquiv_symm_map, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have hcomp : boundary.IsCompatible d := by
    obtain _ | n := n
    · simp
    · rw [boundary.isCompatible_iff]
      intro j k hjk
      obtain ⟨j, rfl⟩ := j.eq_castSucc_of_ne_last (Fin.ne_last_of_lt hjk)
      obtain ⟨k, rfl⟩ := k.eq_succ_of_ne_zero (Fin.ne_zero_of_lt hjk)
      rw [Fin.pred_succ, Fin.castPred_castSucc]
      apply yonedaEquiv.injective
      have h₁ := (hd' (SimplexCategory.δ k) j.castSucc).trans (hd (by lia) _ _)
      have h₂ := (hd' (SimplexCategory.δ j) k.succ).trans (hd (by lia) _ _)
      rw [← SimplexCategory.δ_comp_δ (by grind)] at h₁
      exact h₁.trans h₂.symm
  exact ⟨hcomp.desc, fun m hm β j ↦ by rw [hcomp.ι_desc, hd hm]⟩

/-- The value of the extension on an atom of dimension `N`. -/
private lemma IsPartialLift.exists_value
    (H₀ : ∀ a : Y _⦋0⦌, 𝓕.atom a → ∃ z, p.app _ z = q.app _ a ∧ R a z)
    (H : ∀ (n : ℕ) (a : Y _⦋n + 1⦌), 𝓕.atom a → a ∈ Y.nonDegenerate (n + 1) →
      ∀ τ : (∂Δ[n + 1] : SSet) ⟶ Z, ∂Δ[n + 1].ι ≫ yonedaEquiv.symm a ≫ q = τ ≫ p →
        (∀ i, R (Y.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ i).op a)
          (τ.app _ (boundary.vertex n i))) →
        ∃ σ : Δ[n + 1] ⟶ Z, ∂Δ[n + 1].ι ≫ σ = τ ∧ σ ≫ p = yonedaEquiv.symm a ≫ q)
    {N : ℕ} {f : ∀ k : ℕ, k < N → Y _⦋k⦌ → Z _⦋k⦌} (hf : 𝓕.IsPartialLift p q R N f)
    (a : Y _⦋N⦌) (ha : 𝓕.atom a) :
    ∃ z : Z _⦋N⦌, p.app _ z = q.app _ a ∧
      (∀ (m : ℕ) (hm : m < N) (α : ⦋m⦌ ⟶ ⦋N⦌), f m hm (Y.map α.op a) = Z.map α.op z) ∧
      (∀ (k : ℕ) (hk : k < N) (s : ⦋N⦌ ⟶ ⦋k⦌) (b : Y _⦋k⦌), a = Y.map s.op b →
        z = Z.map s.op (f k hk b)) ∧
      ∀ h : N = 0, R (h ▸ a) (h ▸ z) := by
  by_cases had : a ∈ Y.degenerate N
  · -- A degenerate atom.
    obtain ⟨k, s, hs, b, rfl⟩ := Y.exists_nonDegenerate a
    have hk : k < N := by
      refine lt_of_le_of_ne (SimplexCategory.len_le_of_epi s) ?_
      rintro rfl
      obtain rfl := SimplexCategory.eq_id_of_epi s
      exact (Y.mem_degenerate_iff_notMem_nonDegenerate _).1 had (by simp)
    refine ⟨Z.map s.op (f k hk b), ?_, fun m hm α ↦ ?_, fun l hl t c h ↦ ?_, fun h ↦ by lia⟩
    · rw [NatTrans.naturality_apply, NatTrans.naturality_apply, hf.comp]
    · have h₁ : Y.map α.op (Y.map s.op b.val) = Y.map (α ≫ s).op b := by
        rw [op_comp, Functor.map_comp]; rfl
      rw [h₁, hf.map _ hm hk, op_comp, Functor.map_comp]; rfl
    · exact hf.map_eq_map hk hl s b t c h
  · have had' := (Y.mem_nonDegenerate_iff_notMem_degenerate _).2 had
    have hdeg (k : ℕ) (hk : k < N) (s : ⦋N⦌ ⟶ ⦋k⦌) (b : Y _⦋k⦌) (h : a = Y.map s.op b) :
        False := had ⟨k, hk, s, b, h.symm⟩
    obtain _ | n := N
    · obtain ⟨z, hz, hz'⟩ := H₀ a ha
      exact ⟨z, hz, fun m hm ↦ by lia, fun k hk ↦ by lia, fun _ ↦ hz'⟩
    · -- The faces of the atom are already mapped to `Z`.
      obtain ⟨τ, hτ⟩ := hf.exists_boundary a
      obtain ⟨σ, hσ, hσ'⟩ := H n a ha had' τ (boundary.hom_ext fun j ↦ by
          rw [boundary.ι_ι_assoc]
          apply yonedaEquiv.injective
          have h₁ := hτ n n.lt_succ_self (𝟙 _) j
          rw [op_id, CategoryTheory.Functor.map_id, Category.id_comp] at h₁
          rw [← Category.assoc, ← Category.assoc, yonedaEquiv_comp _ p, yonedaEquiv_comp _ q,
            stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
          refine .trans ?_ (congrArg (p.app _) h₁).symm
          rw [hf.comp]
          rfl)
        (fun i ↦ by
          obtain ⟨l, r, rfl⟩ : ∃ (l : Fin (n + 2)) (r : Fin (n + 1)), l.succAbove r = i := by
            obtain ⟨l, hl⟩ := exists_ne i
            exact ⟨l, Fin.exists_succAbove_eq hl.symm⟩
          have h₁ := hτ 0 (Nat.succ_pos n) (SimplexCategory.const ⦋0⦌ ⦋n⦌ r) l
          have h₂ : SimplexCategory.const ⦋0⦌ ⦋n⦌ r ≫ SimplexCategory.δ l =
              SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (l.succAbove r) := by
            ext; rfl
          rw [h₂, yonedaEquiv_comp, ← NatTrans.naturality_apply,
            boundary.map_const_yonedaEquiv_ι] at h₁
          rw [h₁]
          exact hf.rel _ _)
      refine ⟨yonedaEquiv σ, ?_, fun m hm α ↦ ?_, fun k hk s b h ↦ (hdeg k hk s b h).elim,
        fun h ↦ by lia⟩
      · rw [← yonedaEquiv_comp, hσ', yonedaEquiv_comp, Equiv.apply_symm_apply]
      · obtain ⟨j, β, rfl⟩ := SimplexCategory.eq_comp_δ_of_not_surjective α (fun h ↦ by
          have := SimplexCategory.epi_iff_surjective.2 h
          exact absurd (SimplexCategory.len_le_of_epi α) (by simp; lia))
        rw [← hτ m hm, ← hσ, boundary.ι_ι_assoc, stdSimplex.yonedaEquiv_δ_comp, op_comp,
          Functor.map_comp]
        rfl

private lemma IsPartialLift.exists_succ
    (H₀ : ∀ a : Y _⦋0⦌, 𝓕.atom a → ∃ z, p.app _ z = q.app _ a ∧ R a z)
    (H : ∀ (n : ℕ) (a : Y _⦋n + 1⦌), 𝓕.atom a → a ∈ Y.nonDegenerate (n + 1) →
      ∀ τ : (∂Δ[n + 1] : SSet) ⟶ Z, ∂Δ[n + 1].ι ≫ yonedaEquiv.symm a ≫ q = τ ≫ p →
        (∀ i, R (Y.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ i).op a)
          (τ.app _ (boundary.vertex n i))) →
        ∃ σ : Δ[n + 1] ⟶ Z, ∂Δ[n + 1].ι ≫ σ = τ ∧ σ ≫ p = yonedaEquiv.symm a ≫ q)
    (hp : ∀ (n : ℕ) (f : Y _⦋n⦌ → Z _⦋n⦌), 𝓕.IsHom f →
      (∀ a, 𝓕.atom a → p.app _ (f a) = q.app _ a) → ∀ y, p.app _ (f y) = q.app _ y)
    (hR : ∀ f : Y _⦋0⦌ → Z _⦋0⦌, 𝓕.IsHom f → (∀ a, 𝓕.atom a → R a (f a)) → ∀ y, R y (f y))
    {N : ℕ} {f : ∀ k : ℕ, k < N → Y _⦋k⦌ → Z _⦋k⦌} (hf : 𝓕.IsPartialLift p q R N f) :
    ∃ g : ∀ k : ℕ, k < N + 1 → Y _⦋k⦌ → Z _⦋k⦌, 𝓕.IsPartialLift p q R (N + 1) g ∧
      ∀ k (hk : k < N), g k (by lia) = f k hk := by
  choose v hv₁ hv₂ hv₃ hv₄ using hf.exists_value H₀ H
  obtain ⟨F, hF, hFv⟩ := 𝓕.exists_isHom v
  obtain ⟨g, hg, rfl⟩ : ∃ g : ∀ k : ℕ, k < N + 1 → Y _⦋k⦌ → Z _⦋k⦌,
      (∀ k (hk : k < N), g k (by lia) = f k hk) ∧ g N N.lt_succ_self = F := by
    refine ⟨fun k hk ↦ if h : k < N then f k h else (show N = k by lia) ▸ F, fun k hk ↦ ?_, ?_⟩
    · simp [hk]
    · simp
  -- Naturality for the operators which change the dimension.
  have h₁ {m : ℕ} (hm : m < N) (α : ⦋m⦌ ⟶ ⦋N⦌) (y : Y _⦋N⦌) :
      f m hm (Y.map α.op y) = Z.map α.op (g N N.lt_succ_self y) :=
    𝓕.naturality α hF (hf.isHom m hm) (fun a ha ↦ by rw [hFv a ha, hv₂ a ha m hm]) y
  have h₂ {k : ℕ} (hk : k < N) (s : ⦋N⦌ ⟶ ⦋k⦌) (y : Y _⦋k⦌) :
      g N N.lt_succ_self (Y.map s.op y) = Z.map s.op (f k hk y) := by
    obtain ⟨j, e, m, he, hj, rfl⟩ : ∃ (j : ℕ) (e : ⦋N⦌ ⟶ ⦋j⦌) (m : ⦋j⦌ ⟶ ⦋k⦌), Epi e ∧ j ≤ k ∧
        e ≫ m = s :=
      ⟨(Limits.image s).len, Limits.factorThruImage s, Limits.image.ι s, inferInstance,
        SimplexCategory.len_le_of_mono (Limits.image.ι s), Limits.image.fac s⟩
    have hj' : j < N := by lia
    rw [op_comp, Functor.map_comp, Functor.map_comp]
    change g N _ (Y.map e.op (Y.map m.op y)) = Z.map e.op (Z.map m.op _)
    rw [← hf.map m hj' hk]
    exact 𝓕.naturality e (hf.isHom j hj') hF
      (fun a ha ↦ by rw [hFv _ (𝓕.atom_map e ha)]; exact hv₃ _ _ j hj' e a rfl) _
  refine ⟨g, ⟨fun k hk ↦ ?_, fun {m n} α hm hn y ↦ ?_, fun k hk y ↦ ?_, fun h0 y ↦ ?_⟩, hg⟩
  · obtain hk | rfl := (Nat.lt_succ_iff.1 hk).lt_or_eq
    · rw [hg k hk]
      exact hf.isHom k hk
    · exact hF
  · obtain hm | rfl := (Nat.lt_succ_iff.1 hm).lt_or_eq
    · rw [hg m hm]
      obtain hn | rfl := (Nat.lt_succ_iff.1 hn).lt_or_eq
      · rw [hg n hn, hf.map α hm hn]
      · exact h₁ hm α y
    · obtain hn | rfl := (Nat.lt_succ_iff.1 hn).lt_or_eq
      · rw [hg n hn, h₂ hn]
      · by_cases hα : Function.Surjective α.toOrderHom
        · have := SimplexCategory.epi_iff_surjective.2 hα
          obtain rfl := SimplexCategory.eq_id_of_epi α
          simp
        · obtain _ | n := n
          · exact (hα fun x ↦ ⟨x, Subsingleton.elim (α := Fin 1) _ _⟩).elim
          · obtain ⟨j, β, rfl⟩ := SimplexCategory.eq_comp_δ_of_not_surjective α hα
            rw [op_comp, Functor.map_comp, Functor.map_comp]
            change g _ _ (Y.map β.op (Y.map (SimplexCategory.δ j).op y)) =
              Z.map β.op (Z.map (SimplexCategory.δ j).op _)
            rw [h₂ n.lt_succ_self, h₁ n.lt_succ_self]
  · obtain hk | rfl := (Nat.lt_succ_iff.1 hk).lt_or_eq
    · rw [hg k hk, hf.comp]
    · exact hp _ _ hF (fun a ha ↦ by rw [hFv a ha, hv₁ a ha]) y
  · obtain hN | rfl := N.eq_zero_or_pos.symm
    · rw [hg 0 hN]
      exact hf.rel hN y
    · exact hR _ hF (fun a ha ↦ by rw [hFv a ha]; exact hv₄ a ha rfl) y

variable (𝓕 p q R) in
/-- **Extension of maps out of a levelwise free simplicial object.** Let `p : Z ⟶ Z'` and
`q : Y ⟶ Z'` be maps, where `Y` is levelwise free. Suppose that every atom of dimension `0` has a
lift to `Z`, and that for every nondegenerate atom of dimension `n + 1`, every lift of its
boundary to `Z` extends to a lift of the atom. Then `q` lifts to a homomorphism `Y ⟶ Z`. In order
to solve these lifting problems one may use a relation `R` between the vertices of `Y` and their
images, provided that it can be checked on the atoms. -/
theorem exists_lift
    (hp : ∀ (n : ℕ) (f : Y _⦋n⦌ → Z _⦋n⦌), 𝓕.IsHom f →
      (∀ a, 𝓕.atom a → p.app _ (f a) = q.app _ a) → ∀ y, p.app _ (f y) = q.app _ y)
    (hR : ∀ f : Y _⦋0⦌ → Z _⦋0⦌, 𝓕.IsHom f → (∀ a, 𝓕.atom a → R a (f a)) → ∀ y, R y (f y))
    (H₀ : ∀ a : Y _⦋0⦌, 𝓕.atom a → ∃ z, p.app _ z = q.app _ a ∧ R a z)
    (H : ∀ (n : ℕ) (a : Y _⦋n + 1⦌), 𝓕.atom a → a ∈ Y.nonDegenerate (n + 1) →
      ∀ τ : (∂Δ[n + 1] : SSet) ⟶ Z, ∂Δ[n + 1].ι ≫ yonedaEquiv.symm a ≫ q = τ ≫ p →
        (∀ i, R (Y.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ i).op a)
          (τ.app _ (boundary.vertex n i))) →
        ∃ σ : Δ[n + 1] ⟶ Z, ∂Δ[n + 1].ι ≫ σ = τ ∧ σ ≫ p = yonedaEquiv.symm a ≫ q) :
    ∃ F : Y ⟶ Z, F ≫ p = q ∧ (∀ n, 𝓕.IsHom (n := n) (F.app (op ⦋n⦌))) ∧
      ∀ y : Y _⦋0⦌, R y (F.app _ y) := by
  choose next hnext using fun (N : ℕ) (f : ∀ k : ℕ, k < N → Y _⦋k⦌ → Z _⦋k⦌)
    (hf : 𝓕.IsPartialLift p q R N f) ↦ hf.exists_succ H₀ H hp hR
  let stage (N : ℕ) : {f : ∀ k : ℕ, k < N → Y _⦋k⦌ → Z _⦋k⦌ // 𝓕.IsPartialLift p q R N f} :=
    N.rec ⟨fun k hk ↦ by lia, fun k hk ↦ by lia, fun _ hm ↦ by lia, fun k hk ↦ by lia,
      fun h ↦ by lia⟩ fun N f ↦ ⟨next N f.val f.property, (hnext N _ f.property).1⟩
  have hstage (N k : ℕ) (hk : k < N) :
      (stage N).val k hk = (stage (k + 1)).val k k.lt_succ_self := by
    induction N with
    | zero => lia
    | succ N ih =>
      obtain hk' | rfl := (Nat.lt_succ_iff.1 hk).lt_or_eq
      · exact ((hnext N _ (stage N).property).2 k hk').trans (ih hk')
      · rfl
  refine ⟨{ app := fun n ↦ ↾fun y ↦ (stage (n.unop.len + 1)).val n.unop.len (by lia) y
            naturality := fun {n m} α ↦ ?_ }, ?_,
        fun n ↦ (stage (n + 1)).property.isHom n n.lt_succ_self,
    fun y ↦ (stage 1).property.rel _ y⟩
  · ext y
    have h := (stage (max m.unop.len n.unop.len + 1)).property.map α.unop (by lia) (by lia) y
    rw [hstage _ m.unop.len, hstage _ n.unop.len] at h
    exact h
  · ext n y
    exact (stage (n.unop.len + 1)).property.comp _ _ y

end FreeExtension

end SSet
