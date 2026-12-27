/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Toggle
public import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Extension
public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.HornFilling
import TauCeti.AlgebraicTopology.Quasicategory.EquivalenceCartesian

/-!
# Lifting along pairings of the nerve of a partial order

Let `A` be a subcomplex of the nerve of a partial order with a rule `t` which adds an element to the
chains outside `A`, or removes it (`SSet.nerve.Toggle`). A map from `A` to the total space of an
inner fibration `p` extends to the nerve, over a given map to the base, if the first edges of the
chains `T` starting with `t T` are sent to `p`-coCartesian edges and the last edges of the chains
ending with `t T` to `p`-Cartesian edges (`SSet.nerve.Toggle.exists_lift`).
-/

public section

universe u

open CategoryTheory Simplicial Opposite

namespace SSet.nerve

variable {P : Type u} [PartialOrder P]

/-- The edge of the nerve of a partial order given by two comparable elements. -/
abbrev edgeLE {x y : P} (h : x ≤ y) : (nerve P) _⦋1⦌ := ComposableArrows.mk₁ (homOfLE h)

namespace Toggle

variable {A : (nerve P).Subcomplex} (τ : Toggle A) {C S : SSet.{u}} (p : C ⟶ S)

/-- A map `A ⟶ C` over a map from the nerve of a partial order to `S` lifts to the whole nerve if
`p : C ⟶ S` is an inner fibration, the first edge of every chain which starts with its toggled
element is sent to a coCartesian edge, and the last edge of every chain which ends with its toggled
element is sent to a Cartesian edge. -/
theorem exists_lift [InnerFibration p] (a : (A : SSet) ⟶ C) (b : nerve P ⟶ S)
    (hab : a ≫ p = A.ι ≫ b)
    (h₀ : ∀ s : τ.Index, s.index = 0 →
      ∃ h : edgeLE (s.simplex.monotone (Fin.zero_le 1)) ∈ A.obj _,
        (Edge.mk' (a.app _ ⟨_, h⟩)).IsCoCartesian p)
    (h₁ : ∀ s : τ.Index, s.index = Fin.last _ →
      ∃ h : edgeLE (s.simplex.monotone (Fin.le_last (Fin.last s.dim).castSucc)) ∈ A.obj _,
        (Edge.mk' (a.app _ ⟨_, h⟩)).IsCartesian p) :
    ∃ l : nerve P ⟶ C, A.ι ≫ l = a ∧ l ≫ p = b := by
  refine τ.pairingCore.exists_lift_of_hornFilling p a b hab fun s B hB g hg hgp σ₀ hσ₀ ↦ ?_
  change τ.Index at s
  change (Λ[s.dim + 1, s.index] : SSet) ⟶ B at σ₀
  change σ₀ ≫ B.ι = Λ[s.dim + 1, s.index].ι ≫ yonedaEquiv.symm s.simplex at hσ₀
  change ∃ σ : Δ[s.dim + 1] ⟶ C, Λ[s.dim + 1, s.index].ι ≫ σ = σ₀ ≫ g ∧
    σ ≫ p = yonedaEquiv.symm s.simplex ≫ b
  have hτ : (σ₀ ≫ g) ≫ p = Λ[s.dim + 1, s.index].ι ≫ yonedaEquiv.symm s.simplex ≫ b := by
    rw [Category.assoc, hgp, ← Category.assoc σ₀, hσ₀, Category.assoc]
  -- The horn has the prescribed value on the edges in `A`.
  have hedge {i j : Fin (s.dim + 2)} (hij : i ≤ j) (H)
      (h : edgeLE (s.simplex.monotone hij) ∈ A.obj _) :
      (σ₀ ≫ g).app _ (horn.edge (s.dim + 1) s.index i j hij H) = a.app _ ⟨_, h⟩ := by
    have he : σ₀.app _ (horn.edge (s.dim + 1) s.index i j hij H) =
        (Subcomplex.homOfLE hB).app _ ⟨_, h⟩ := by
      apply Subtype.ext
      refine (congrArg (fun f ↦ f.app _ (horn.edge (s.dim + 1) s.index i j hij H)) hσ₀).trans ?_
      refine CategoryTheory.Functor.ext (fun k ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
      fin_cases k <;> rfl
    exact (congrArg (g.app _) he).trans (congrArg (fun f ↦ f.app _ (⟨_, h⟩ : (A : SSet) _⦋1⦌)) hg)
  -- An edge in `A` is not a chain outside `A`, so the horns below have dimension at least two.
  have hdim {i j : Fin (s.dim + 2)} (hij : i ≤ j) (hne : i ≠ j)
      (h : edgeLE (s.simplex.monotone hij) ∈ A.obj _) : ∃ d, s.dim = d + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero fun hd ↦ (τ.notMem_iff _).2 ?_ h
    convert! s.out using 1
    ext x
    constructor
    · rintro ⟨k, rfl⟩
      fin_cases k
      exacts [⟨i, rfl⟩, ⟨j, rfl⟩]
    · rintro ⟨k, rfl⟩
      have key : ∀ (N : ℕ) (_ : N = 0) (i j k : Fin (N + 2)), i ≠ j → k = i ∨ k = j := by
        rintro N rfl
        decide
      obtain rfl | rfl := key _ hd i j k hne
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩]
  by_cases hi₀ : s.index = 0
  · obtain ⟨h, hc⟩ := h₀ s hi₀
    obtain ⟨d, hd⟩ := hdim (Fin.zero_le 1) (by simp) h
    have key : ∀ (N : ℕ) (i : Fin (N + 2)) (_ : N = d + 1) (_ : i = 0)
        (φ : (Λ[N + 1, i] : SSet) ⟶ C) (τ : Δ[N + 1] ⟶ S), φ ≫ p = Λ[N + 1, i].ι ≫ τ →
        (∀ H, (Edge.mk' (φ.app _ (horn.edge (N + 1) i 0 1 (Fin.zero_le _) H))).IsCoCartesian p) →
        ∃ σ : Δ[N + 1] ⟶ C, Λ[N + 1, i].ι ≫ σ = φ ∧ σ ≫ p = τ := by
      rintro N i rfl rfl φ τ hφ H
      exact (H (by simp)).exists_lift_horn_zero φ rfl τ hφ
    exact key _ _ hd hi₀ _ _ hτ fun H ↦ hc.of_edge_eq (hedge _ H h).symm
  by_cases hi₁ : s.index = Fin.last _
  · obtain ⟨h, hc⟩ := h₁ s hi₁
    obtain ⟨d, hd⟩ := hdim (Fin.le_last (Fin.last s.dim).castSucc) (Fin.castSucc_lt_last _).ne h
    have key : ∀ (N : ℕ) (i : Fin (N + 2)) (_ : N = d + 1) (_ : i = Fin.last _)
        (φ : (Λ[N + 1, i] : SSet) ⟶ C) (τ : Δ[N + 1] ⟶ S), φ ≫ p = Λ[N + 1, i].ι ≫ τ →
        (∀ H, (Edge.mk' (φ.app _ (horn.edge (N + 1) i (Fin.last N).castSucc (Fin.last (N + 1))
          (Fin.le_last _) H))).IsCartesian p) →
        ∃ σ : Δ[N + 1] ⟶ C, Λ[N + 1, i].ι ≫ σ = φ ∧ σ ≫ p = τ := by
      rintro N i rfl rfl φ τ hφ H
      exact (H (by simp)).exists_lift_horn_last φ rfl τ hφ
    exact key _ _ hd hi₁ _ _ hτ fun H ↦ hc.of_edge_eq (hedge _ H h).symm
  · have := (mem_innerFibrations p) _
      (horn_ι_mem_innerHornInclusions (Fin.pos_iff_ne_zero.2 hi₀) (Fin.lt_last_iff_ne_last.2 hi₁))
    let sq : CommSq (σ₀ ≫ g) Λ[s.dim + 1, s.index].ι p (yonedaEquiv.symm s.simplex ≫ b) := ⟨hτ⟩
    obtain ⟨⟨l, hl₁, hl₂⟩⟩ := (this.sq_hasLift sq).exists_lift
    exact ⟨l, hl₁, hl₂⟩

end Toggle

end SSet.nerve
