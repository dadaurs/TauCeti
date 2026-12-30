/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Logic.Small.Set
public import TauCeti.AlgebraicTopology.SimplicialSet.Horn
public import TauCeti.AlgebraicTopology.SimplicialSet.Subcomplex

/-!
# Small subcomplexes closed under fillers

A subcomplex `K` of a simplicial set `Q` is *filler closed* when, for every simplex `σ` of `Q` and
every set of faces of `σ` lying in `K`, some simplex of `K` has the same faces there. For all
faces this says that `K ⟶ Q` reflects the existence of fillers of boundaries, and for all faces but
one that it reflects the existence of fillers of horns. A filler closed subcomplex of a Kan complex
is therefore a Kan complex, and one of a quasicategory is a quasicategory.

Every small set of simplices of `Q` lies in a filler closed subcomplex with a small set of
simplices, which can moreover be chosen closed under any assignment of small sets of simplices to
the simplices of `Q`. This is the closure argument behind the smallness results of
*Higher Topos Theory*, §5.4.1: it produces small models of Kan complexes and quasicategories as
subcomplexes.

## Main declarations

* `SSet.Subcomplex.IsFillerClosed`: filler closed subcomplexes.
* `SSet.Subcomplex.IsFillerClosed.kanComplex`, `SSet.Subcomplex.IsFillerClosed.quasicategory`.
* `SSet.Subcomplex.exists_small_isFillerClosed`: the existence of small filler closed subcomplexes.

## References

* J. Lurie, *Higher Topos Theory*, Proposition 5.4.1.2.
-/

public section

open CategoryTheory Simplicial Opposite

universe w u

namespace SSet.Subcomplex

variable {Q : SSet.{u}}

/-- A subcomplex `K` of `Q` is *filler closed* when for every simplex `σ` of `Q` and every set `J`
of faces of `σ` lying in `K`, some simplex of `K` has the same faces as `σ` in `J`. -/
@[expose]
def IsFillerClosed (K : Q.Subcomplex) : Prop :=
  ∀ ⦃n : ℕ⦄ (J : Set (Fin (n + 2))) (σ : Q _⦋n + 1⦌), (∀ j ∈ J, Q.δ j σ ∈ K.obj (op ⦋n⦌)) →
    ∃ τ ∈ K.obj (op ⦋n + 1⦌), ∀ j ∈ J, Q.δ j τ = Q.δ j σ

namespace IsFillerClosed

variable {K : Q.Subcomplex} (hK : K.IsFillerClosed)

include hK

/-- The defining property of filler closed subcomplexes. -/
lemma exists_filler {n : ℕ} (J : Set (Fin (n + 2))) (σ : Q _⦋n + 1⦌)
    (h : ∀ j ∈ J, Q.δ j σ ∈ K.obj (op ⦋n⦌)) :
    ∃ τ ∈ K.obj (op ⦋n + 1⦌), ∀ j ∈ J, Q.δ j τ = Q.δ j σ :=
  hK J σ h

/-- Horns of a filler closed subcomplex which extend to `Q` extend to the subcomplex. -/
lemma exists_horn_extension {n : ℕ} {i : Fin (n + 2)} (a : (Λ[n + 1, i] : SSet.{u}) ⟶ K)
    (b : Δ[n + 1] ⟶ Q) (h : a ≫ K.ι = Λ[n + 1, i].ι ≫ b) :
    ∃ l : Δ[n + 1] ⟶ K, a = Λ[n + 1, i].ι ≫ l := by
  have hb (j : Fin (n + 2)) (hj : j ≠ i) :
      Q.δ j (yonedaEquiv b) = (yonedaEquiv (horn.ι i j hj ≫ a)).val := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← horn.ι_ι_assoc i j hj, ← h, ← Category.assoc,
      yonedaEquiv_comp]
    rfl
  obtain ⟨τ, hτ, h'⟩ := hK {i}ᶜ (yonedaEquiv b) fun j hj ↦ hb j hj ▸ Subtype.property _
  refine ⟨yonedaEquiv.symm ⟨τ, hτ⟩, horn.hom_ext' fun j hj ↦ yonedaEquiv.injective (Subtype.ext ?_)⟩
  rw [horn.ι_ι_assoc, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, ← hb j hj]
  exact (h' j hj).symm

/-- A filler closed subcomplex of a Kan complex is a Kan complex. -/
theorem kanComplex [KanComplex Q] : KanComplex (K : SSet.{u}) :=
  kanComplex_of_hornFilling _ fun _ _ a ↦ by
    obtain ⟨b, hb⟩ := KanComplex.hornFilling (a ≫ K.ι)
    exact hK.exists_horn_extension a b hb

/-- A filler closed subcomplex of a quasicategory is a quasicategory. -/
theorem quasicategory [Q.Quasicategory] : Quasicategory (K : SSet.{u}) where
  hornFilling' n i a h0 hn := by
    obtain ⟨b, hb⟩ := Quasicategory.hornFilling h0 hn (a ≫ K.ι)
    exact hK.exists_horn_extension a b hb

end IsFillerClosed

/-! ### Existence of small filler closed subcomplexes -/

section Closure

variable (R : (Σ n : ℕ, Q _⦋n⦌) → Set (Σ n : ℕ, Q _⦋n⦌))

/-- One step of the closure: add to a set of simplices its images under the simplicial operators,
the sets `R s`, and a filler for each family of faces which has one. -/
private noncomputable def step (S : Set (Σ n : ℕ, Q _⦋n⦌)) : Set (Σ n : ℕ, Q _⦋n⦌) :=
  S ∪ (Set.range fun d : Σ (s : S) (m : ℕ), ⦋m⦌ ⟶ ⦋s.val.1⦌ ↦ ⟨d.2.1, Q.map d.2.2.op d.1.val.2⟩) ∪
    (⋃ s ∈ S, R s) ∪
    Set.range fun d : {d : Σ (n : ℕ) (J : Set (Fin (n + 2))), J → {x : Q _⦋n⦌ // ⟨n, x⟩ ∈ S} //
        ∃ σ : Q _⦋d.1 + 1⦌, ∀ j : d.2.1, Q.δ j.val σ = (d.2.2 j).val} ↦
      ⟨d.val.1 + 1, d.property.choose⟩

variable {R}

private lemma small_step (hR : ∀ s, Small.{w} (R s)) (S : Set (Σ n : ℕ, Q _⦋n⦌)) [Small.{w} S] :
    Small.{w} (step R S) := by
  have (n : ℕ) : Small.{w} {x : Q _⦋n⦌ // ⟨n, x⟩ ∈ S} :=
    small_of_injective (β := S) (f := fun x ↦ ⟨_, x.property⟩) fun x y h ↦ by
      simpa [Subtype.ext_iff] using h
  have : Small.{w} (⋃ s ∈ S, R s) := by
    rw [Set.biUnion_eq_iUnion]
    infer_instance
  unfold step
  infer_instance

/-- **Small filler closed subcomplexes exist.** Given small sets `R s` of simplices of `Q` indexed
by the simplices `s` of `Q`, every small set of simplices of `Q` is contained in a filler closed
subcomplex with a small set of simplices, which contains `R s` for each of its simplices `s`. -/
theorem exists_small_isFillerClosed (hR : ∀ s, Small.{w} (R s)) (S : Set (Σ n : ℕ, Q _⦋n⦌))
    [Small.{w} S] :
    ∃ K : Q.Subcomplex, Small.{w} (Σ n : ℕ, (K : SSet.{u}) _⦋n⦌) ∧ K.IsFillerClosed ∧
      (∀ s ∈ S, s.2 ∈ K.obj (op ⦋s.1⦌)) ∧
      ∀ ⦃n : ℕ⦄, ∀ x ∈ K.obj (op ⦋n⦌), ∀ s ∈ R ⟨n, x⟩, s.2 ∈ K.obj (op ⦋s.1⦌) := by
  let F (k : ℕ) := (step R)^[k] S
  have hF (k : ℕ) : F (k + 1) = step R (F k) := Function.iterate_succ_apply' _ _ _
  have hs (k : ℕ) : Small.{w} (F k) := by
    induction k with
    | zero => assumption
    | succ k _ => rw [hF]; exact small_step hR _
  have hm : Monotone F := monotone_nat_of_le_succ fun k ↦ by
    rw [hF]
    exact fun x hx ↦ .inl (.inl (.inl hx))
  let K : Q.Subcomplex :=
    { obj m := {x | ∃ k, ⟨m.unop.len, x⟩ ∈ F k}
      map := by
        rintro ⟨⟨m⟩⟩ ⟨⟨m'⟩⟩ f x ⟨k, hx⟩
        refine ⟨k + 1, ?_⟩
        rw [hF]
        exact .inl (.inl (.inr ⟨⟨⟨_, hx⟩, m', f.unop⟩, rfl⟩)) }
  have hK {n : ℕ} (x : Q _⦋n⦌) : x ∈ K.obj (op ⦋n⦌) ↔ ∃ k, ⟨n, x⟩ ∈ F k := Iff.rfl
  refine ⟨K, ?_, fun n J σ hσ ↦ ?_, fun s hs ↦ ⟨0, hs⟩, fun n x ⟨k, hx⟩ s hs ↦ ⟨k + 1, ?_⟩⟩
  · exact small_of_injective (β := ⋃ k, F k)
      (f := fun s ↦ ⟨⟨s.1, s.2.val⟩, Set.mem_iUnion.2 s.2.property⟩) fun ⟨n, x⟩ ⟨m, y⟩ h ↦ by
        obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 (Subtype.ext_iff.1 h)
        exact congrArg _ (Subtype.ext (eq_of_heq h))
  · choose! k hk using fun j hj ↦ (hK _).1 (hσ j hj)
    let N := Finset.univ.sup k
    have hN (j) (hj : j ∈ J) : ⟨n, Q.δ j σ⟩ ∈ F N :=
      hm (Finset.le_sup (Finset.mem_univ j)) (hk j hj)
    let d : {d : Σ (n : ℕ) (J : Set (Fin (n + 2))), J → {x : Q _⦋n⦌ // ⟨n, x⟩ ∈ F N} //
        ∃ σ : Q _⦋d.1 + 1⦌, ∀ j : d.2.1, Q.δ j.val σ = (d.2.2 j).val} :=
      ⟨⟨n, J, fun j ↦ ⟨_, hN j.val j.property⟩⟩, σ, fun _ ↦ rfl⟩
    refine ⟨d.property.choose, ⟨N + 1, ?_⟩, fun j hj ↦ d.property.choose_spec ⟨j, hj⟩⟩
    rw [hF]
    exact .inr ⟨d, rfl⟩
  · rw [hF]
    exact .inl (.inr (Set.mem_biUnion hx hs))

end Closure

end SSet.Subcomplex
