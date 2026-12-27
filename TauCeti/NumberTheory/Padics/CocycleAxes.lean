/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.CocycleSum

/-!
# Continuous primitives on finite p-adic lattices

For a symmetric two-cocycle, primitives on two additive summands combine
by adding the mixed cocycle value. Summing the coordinate projections
therefore reduces the construction to one copy of the p-adic integers.
-/

public section

namespace PadicInt

variable {M : Type*} [AddCommGroup M]

private theorem exchange {G : Type*} [AddCommGroup G] (z : G → G → M)
    (hc : ∀ x y t, z x y + z (x + y) t = z y t + z x (y + t))
    (hs : ∀ x y, z x y = z y x) (a b c d : G) :
    z a c + z b d + z (a + c) (b + d) =
      z a b + z c d + z (a + b) (c + d) := by
  rw [add_assoc, ← hc (a + c) b d, ← add_assoc, hc a c b,
    add_assoc (z a b), ← hc (a + b) c d, ← add_assoc, hc a b c,
    hs c b, add_comm c b, add_assoc a c b, add_comm c b, add_assoc a b c]

/-- Combine primitives for pullbacks along two additive maps. -/
theorem add_primitive {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (z : G → G → M) (hc : ∀ x y t, z x y + z (x + y) t = z y t + z x (y + t))
    (hs : ∀ x y, z x y = z y x)
    (u v : H →+ G) (b c : H → M)
    (hb : ∀ x y, b (x + y) = b x + b y + z (u x) (u y))
    (hd : ∀ x y, c (x + y) = c x + c y + z (v x) (v y)) (x y : H) :
    b (x + y) + c (x + y) + z (u (x + y)) (v (x + y)) =
      (b x + c x + z (u x) (v x)) + (b y + c y + z (u y) (v y)) +
        z ((u + v) x) ((u + v) y) := by
  rw [hb, hd, map_add, map_add, add_apply, add_apply]
  calc
    _ = (b x + b y + c x + c y) + (z (u x) (u y) + z (v x) (v y) +
        z (u x + u y) (v x + v y)) := by abel
    _ = _ := by rw [exchange z hc hs]; abel

variable [TopologicalSpace M] [IsTopologicalAddGroup M]

/-- Combine continuous primitives for the pullbacks along a finite family of maps. -/
theorem sum_primitive {G H ι : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [AddCommGroup H] [TopologicalSpace H]
    (z : G → G → M) (hz : Continuous (Function.uncurry z))
    (hc : ∀ x y t, z x y + z (x + y) t = z y t + z x (y + t))
    (hs : ∀ x y, z x y = z y x) (u : ι → H →+ G) (hu : ∀ i, Continuous (u i))
    (hb : ∀ i, ∃ b : H → M, Continuous b ∧ ∀ x y, b (x + y) = b x + b y + z (u i x) (u i y))
    (s : Finset ι) :
    ∃ b : H → M, Continuous b ∧ ∀ x y, b (x + y) = b x + b y +
      z ((∑ i ∈ s, u i) x) ((∑ i ∈ s, u i) y) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun _ ↦ -z 0 0, continuous_const, fun x y ↦ ?_⟩
    simp
  | @insert i s hi ih =>
    obtain ⟨b, hbc, hbe⟩ := hb i
    obtain ⟨c, hcc, hce⟩ := ih
    have hcont : Continuous (∑ j ∈ s, u j : H →+ G) := by
      simp only [show ⇑(∑ j ∈ s, u j : H →+ G) = fun x ↦ ∑ j ∈ s, u j x by
        funext x; rw [sum_apply]]
      exact continuous_finsetSum _ fun j _ ↦ hu j
    rw [Finset.sum_insert hi]
    exact ⟨_, (hbc.add hcc).add (hz.comp ((hu i).prodMk hcont)),
      add_primitive z hc hs _ _ b c hbe hce⟩

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [Finite ι] [T2Space M]
  {R : Type*} [CommRing R] [Module R M] {I : Ideal R} [IsAdicComplete I M]

local notation "G" => ι → ℤ_[p]

/-- Every continuous symmetric two-cocycle on a finite p-adic lattice admits
a continuous primitive with values in a complete adic module. -/
theorem exists_continuous_primitive_pi_adic
    (hM : ‹TopologicalSpace M› = I.adicModuleTopology M) (hI : I.FG) (hp : (p : R) ∈ I)
    (z : (G) → (G) → M) (hz : Continuous (Function.uncurry z))
    (hc : ∀ x y t, z x y + z (x + y) t = z y t + z x (y + t))
    (hs : ∀ x y, z x y = z y x) :
    ∃ b : (G) → M, Continuous b ∧ ∀ x y, b (x + y) = b x + b y + z x y := by
  classical
  let := Fintype.ofFinite ι
  let e (i : ι) : ℤ_[p] →+ (G) :=
    (LinearMap.single ℤ_[p] (fun _ ↦ ℤ_[p]) i).toAddMonoidHom
  have he (i) : Continuous (e i) := by
    apply continuous_pi
    intro j
    by_cases h : j = i
    · subst j
      change Continuous fun a : ℤ_[p] ↦ (Pi.single i a : G) i
      simp only [Pi.single_eq_same]
      exact continuous_id
    · simpa [e, Pi.single_apply, h] using (continuous_const (y := (0 : ℤ_[p])) (X := ℤ_[p]))
  let u (i : ι) : (G) →+ (G) := (e i).comp (Pi.evalAddMonoidHom _ i)
  have hu (i) : Continuous (u i) := (he i).comp (continuous_apply i)
  have hsum (x : G) : (∑ i, u i) x = x := by
    funext j
    simp [sum_apply, u, e, Pi.single_apply]
  suffices H : ∀ i, ∃ b : (G) → M, Continuous b ∧
      ∀ x y, b (x + y) = b x + b y + z (u i x) (u i y) by
    simpa only [hsum] using sum_primitive z hz hc hs u hu H Finset.univ
  intro i
  obtain ⟨b, hb, hb'⟩ := exists_continuous_primitive_adic hM hI hp
    (fun x y ↦ z (e i x) (e i y)) (hz.comp ((he i).prodMap (he i)))
    (by intros; simp only [map_add]; exact hc _ _ _)
  exact ⟨_, hb.comp (continuous_apply i), fun x y ↦ hb' (x i) (y i)⟩

end PadicInt
