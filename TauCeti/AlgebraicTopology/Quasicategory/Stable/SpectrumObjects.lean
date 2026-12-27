/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Limit.OppositeCone
public import TauCeti.AlgebraicTopology.Quasicategory.Stable.LoopFunctor
public import TauCeti.AlgebraicTopology.Quasicategory.Stable.Staircase
import TauCeti.AlgebraicTopology.Quasicategory.FullSubcategory.Limit
import TauCeti.AlgebraicTopology.Quasicategory.FullSubcategory.TerminalVertex
import TauCeti.AlgebraicTopology.Quasicategory.Limit.EquivalenceSquare
import TauCeti.AlgebraicTopology.Quasicategory.MappingSpace.TerminalVertex
import TauCeti.AlgebraicTopology.Quasicategory.Stable.Rotation

/-!
# Spectrum objects

A *spectrum object* of a quasicategory `C` is a sequence of loop squares in `C` of which each ends
where the next one begins, that is a sequence of vertices `E n` together with squares that exhibit
`E n` as a loop object of `E (n + 1)`. The spectrum objects are the vertices of a full subcategory
`Sp(C)` of the diagrams on the staircase.

If `C` has a zero vertex, then so does `Sp(C)`, and `Sp(C)` has all limits that `C` has. Both
are computed in the quasicategory of diagrams.

## Main definitions

* `SSet.spectrumObjects C`: the quasicategory `Sp(C)` of spectrum objects.
* `SSet.spectrumObjects.square C n`: the loop square `n` of a spectrum object, as a functor.

## Main results

* `SSet.IsLoopSq.of_forall_isLimit`: objectwise limits of functors that preserve a loop square
  preserve this loop square.
* `SSet.spectrumObjects.hasZeroVertex`: `Sp(C)` has a zero vertex if `C` has one.
* `SSet.spectrumObjects.exists_isLimit`: `Sp(C)` has the limits that `C` has.

## References

* J. Lurie, *Higher Algebra*, Definition 1.4.2.8 and Proposition 1.4.2.24, where spectrum objects
  are the limit of the tower of loop functors.
* The description by loop squares on a staircase is that of the library *Quantum Topology*
  (`github.com/formal-math-library/quantum-topology`, `InfinityFoundations/Spectra.lean`).
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial
open Opposite

namespace SSet

variable {C K S Z : SSet.{u}}

section Limit

variable [Quasicategory C]

/-- In a quasicategory with a zero vertex, every terminal vertex is a zero vertex. -/
lemma IsTerminalVertex.isZeroVertex {x : C _⦋0⦌} (hx : C.IsTerminalVertex x)
    (h₀ : C.HasZeroVertex) : C.IsZeroVertex x := by
  obtain ⟨o, ho⟩ := hasZeroVertex_iff.1 h₀
  obtain ⟨e⟩ := hx.nonempty_edge o
  exact (isZeroVertex_iff_of_isEquivalence e
    (ho.isTerminalVertex.nonempty_invStruct hx e).some.isEquivalence).1 ho

/-- An objectwise limit of functors sends a vertex to a terminal vertex if the functors do. -/
lemma slice.isTerminalVertex_of_forall_isLimit {p : K ⟶ (ihom S).obj C} (c : (slice p) _⦋0⦌)
    (hc : ∀ x, IsLimit (p ≫ evalAt x C)
      ((map (𝟙 K) (evalAt x C) (Category.id_comp _)).app _ c)) (x : S _⦋0⦌)
    (h : ∀ k, C.IsTerminalVertex ((ihomObj₀Equiv S C (p.app _ k)).app _ x)) :
    C.IsTerminalVertex ((ihomObj₀Equiv S C ((π p).app _ c)).app _ x) := by
  -- Terminal vertices are the limits of the empty diagram.
  have hE : ¬ ((⊥ : S.Subcomplex) : SSet).Nonempty := Subcomplex.not_nonempty_bot
  let q := (⊥ : S.Subcomplex).ι
  have := isIso_π q hE
  let e : (slice q) _⦋0⦌ := (inv (π q)).app _ x
  have he : (π q).app _ e = x := by simp [e]
  have key (f : S ⟶ C) : IsLimit (q ≫ f) ((map (𝟙 _) f (Category.id_comp _)).app _ e) ↔
      C.IsTerminalVertex (f.app _ x) := by
    rw [isLimit_iff_isTerminalVertex_π _ hE, ← ConcreteCategory.comp_apply, ← NatTrans.comp_app,
      map_π, NatTrans.comp_app, ConcreteCategory.comp_apply, he]
  exact (key _).1 (isLimit_map_of_forall_isLimit c hc e (fun k ↦ (key _).2 (h k))
    (Category.id_comp _))

/-- **Objectwise limits of functors preserve the fibre squares that the functors preserve.** -/
theorem IsFiberSq.of_forall_isLimit (h₀ : C.HasZeroVertex) {p : K ⟶ (ihom S).obj C}
    (c : (slice p) _⦋0⦌) (hc : ∀ x, slice.IsLimit (p ≫ evalAt x C)
      ((slice.map (𝟙 K) (evalAt x C) (Category.id_comp _)).app _ c)) (τ : Δ[1] ⊗ Δ[1] ⟶ S)
    (h : ∀ k, IsFiberSq (τ ≫ ihomObj₀Equiv S C (p.app _ k))) :
    IsFiberSq (τ ≫ ihomObj₀Equiv S C ((slice.π p).app _ c)) where
  isZeroVertex := by
    rw [square.vertex_comp]
    refine (slice.isTerminalVertex_of_forall_isLimit c hc _ fun k ↦ ?_).isZeroVertex h₀
    rw [← square.vertex_comp]
    exact (h k).isZeroVertex.isTerminalVertex
  isPullbackSquare := (isPullbackSquare_comp_iff_isLimit _ _).2
    (slice.isLimit_map_of_forall_isLimit c hc _
      (fun k ↦ (isPullbackSquare_comp_iff_isLimit _ _).1 (h k).isPullbackSquare) _)

/-- **Objectwise limits of functors preserve the loop squares that the functors preserve.** -/
theorem IsLoopSq.of_forall_isLimit (h₀ : C.HasZeroVertex) {p : K ⟶ (ihom S).obj C}
    (c : (slice p) _⦋0⦌) (hc : ∀ x, slice.IsLimit (p ≫ evalAt x C)
      ((slice.map (𝟙 K) (evalAt x C) (Category.id_comp _)).app _ c)) (τ : Δ[1] ⊗ Δ[1] ⟶ S)
    (h : ∀ k, IsLoopSq (τ ≫ ihomObj₀Equiv S C (p.app _ k))) :
    IsLoopSq (τ ≫ ihomObj₀Equiv S C ((slice.π p).app _ c)) where
  toIsFiberSq := .of_forall_isLimit h₀ c hc τ fun k ↦ (h k).toIsFiberSq
  isZeroVertex' := by
    rw [square.vertex_comp]
    refine (slice.isTerminalVertex_of_forall_isLimit c hc _ fun k ↦ ?_).isZeroVertex h₀
    rw [← square.vertex_comp]
    exact (h k).isZeroVertex'.isTerminalVertex

/-- The constant square at a zero vertex is a loop square. -/
lemma isLoopSq_const {o : C _⦋0⦌} (ho : C.IsZeroVertex o) :
    IsLoopSq (const o : Δ[1] ⊗ Δ[1] ⟶ C) := by
  have h (a b) : square.vertex (const o : Δ[1] ⊗ Δ[1] ⟶ C) a b = o := by
    rw [square.vertex_def, comp_const, yonedaEquiv_const]
  refine ⟨⟨by rwa [h], ?_⟩, by rwa [h]⟩
  rw [← comp_const (snd Δ[1] Δ[1])]
  exact square.isPullbackSquare_snd_comp _

omit [Quasicategory C] in
/-- A square in a full subcategory is a loop square if it is one in the ambient quasicategory. -/
lemma IsLoopSq.of_comp_fullEnhancedSubcategory_ι {P : C _⦋0⦌ → Prop}
    {σ : Δ[1] ⊗ Δ[1] ⟶ (C.fullEnhancedSubcategory P : SSet)}
    (h : IsLoopSq (σ ≫ (C.fullEnhancedSubcategory P).ι)) : IsLoopSq σ := by
  refine ⟨⟨fullEnhancedSubcategory.isZeroVertex_of_app P _ ?_, ?_⟩,
    fullEnhancedSubcategory.isZeroVertex_of_app P _ ?_⟩
  · have := h.isZeroVertex
    rwa [square.vertex_comp] at this
  · exact (isPullbackSquare_iff _).2 (slice.isLimit_of_map_fullEnhancedSubcategory_ι P _ _
      ((isPullbackSquare_comp_iff_isLimit _ _).1 h.isPullbackSquare))
  · have := h.isZeroVertex'
    rwa [square.vertex_comp] at this

end Limit

/-- Restriction along `g` sends the vertex given by a map `f` to the vertex given by `g ≫ f`. -/
lemma ihomObj₀Equiv_pre_app_app (g : K ⟶ S) (F : ((ihom S).obj C) _⦋0⦌) :
    ihomObj₀Equiv K C (((pre g).app C).app _ F) = g ≫ ihomObj₀Equiv S C F := by
  rw [← Equiv.eq_symm_apply, ← pre_app_app_ihomObj₀Equiv_symm, Equiv.symm_apply_apply]

variable (C) in
/-- The quasicategory `Sp(C)` of spectrum objects of `C`: diagrams on the staircase all of whose
squares are loop squares. -/
@[expose] noncomputable def spectrumObjects : ((ihom staircase.{u}).obj C).Subcomplex :=
  fullEnhancedSubcategory _ fun F ↦ ∀ n, IsLoopSq (staircase.square n ≫ ihomObj₀Equiv _ C F)

namespace spectrumObjects

/-- The vertices of `SSet.spectrumObjects` are the diagrams of loop squares. -/
lemma mem_iff (F : ((ihom staircase.{u}).obj C) _⦋0⦌) :
    F ∈ (spectrumObjects C).obj _ ↔
      ∀ n, IsLoopSq (staircase.square n ≫ ihomObj₀Equiv _ C F) :=
  mem_fullEnhancedSubcategory_obj_zero_iff _ _

instance [Quasicategory C] : Quasicategory (spectrumObjects C : SSet) := by
  unfold spectrumObjects
  infer_instance

/-- A family of diagrams of loop squares, as a map to `SSet.spectrumObjects`. -/
noncomputable def lift (f : Z ⟶ (ihom staircase.{u}).obj C)
    (hf : ∀ (z : Z _⦋0⦌) n, IsLoopSq (staircase.square n ≫ ihomObj₀Equiv _ C (f.app _ z))) :
    Z ⟶ (spectrumObjects C : SSet) :=
  Subcomplex.lift f ((range_le_fullEnhancedSubcategory_iff _ _).2 hf)

/-- The family of diagrams underlying `SSet.spectrumObjects.lift`. -/
@[reassoc (attr := simp)]
lemma lift_ι (f : Z ⟶ (ihom staircase.{u}).obj C)
    (hf : ∀ (z : Z _⦋0⦌) n, IsLoopSq (staircase.square n ≫ ihomObj₀Equiv _ C (f.app _ z))) :
    lift f hf ≫ (spectrumObjects C).ι = f :=
  Subcomplex.lift_ι _ _

variable (C) in
/-- The functor taking a spectrum object to its loop square `n`. -/
noncomputable def square (n : ℕ) : (spectrumObjects C : SSet) ⟶ (loopSquares C : SSet) :=
  loopSquares.lift ((spectrumObjects C).ι ≫ (pre (staircase.square n)).app C) fun z ↦ by
    have h := (mem_iff _).1 z.property n
    rwa [← ihomObj₀Equiv_pre_app_app] at h

@[reassoc (attr := simp)]
lemma square_ι (n : ℕ) : square C n ≫ (loopSquares C).ι =
    (spectrumObjects C).ι ≫ (pre (staircase.square n)).app C :=
  loopSquares.lift_ι _ _

/-- `Sp(C)` has a zero vertex if `C` has one: the constant diagram at a zero vertex. -/
theorem hasZeroVertex [Quasicategory C] (h₀ : C.HasZeroVertex) :
    (spectrumObjects C : SSet).HasZeroVertex := by
  obtain ⟨o, ho⟩ := hasZeroVertex_iff.1 h₀
  let F : ((ihom staircase.{u}).obj C) _⦋0⦌ := (ihomObj₀Equiv _ C).symm (const o)
  have hF : F ∈ (spectrumObjects C).obj _ := (mem_iff F).2 fun n ↦ by
    rw [Equiv.apply_symm_apply, comp_const]
    exact isLoopSq_const ho
  refine hasZeroVertex_iff.2 ⟨⟨F, hF⟩, ?_⟩
  refine fullEnhancedSubcategory.isZeroVertex_of_app _ _ (isZeroVertex_of_forall_evalAt fun k ↦ ?_)
  change C.IsZeroVertex ((evalAt k C).app _ F)
  rw [evalAt_app_ihomObj₀Equiv_symm]
  simpa using ho

/-- **`Sp(C)` has the limits that `C` has**, and they are computed objectwise. -/
theorem exists_isLimit [Quasicategory C] (h₀ : C.HasZeroVertex)
    (hC : ∀ q : K ⟶ C, ∃ c, slice.IsLimit q c) (q : K ⟶ (spectrumObjects C : SSet)) :
    ∃ c, slice.IsLimit q c := by
  obtain ⟨c, hc⟩ := slice.exists_forall_isLimit_evalAt (p := q ≫ (spectrumObjects C).ι)
    fun s ↦ hC _
  obtain ⟨d, hd, -⟩ := slice.exists_isLimit_map_fullEnhancedSubcategory_ι_eq _ q c
    (slice.isLimit_of_forall_evalAt c hc) fun n ↦
      .of_forall_isLimit h₀ c hc _ fun k ↦ (mem_iff _).1 (q.app _ k).property n
  exact ⟨d, hd⟩

variable (C) in
/-- The functor `Sp(C) ⟶ Sp(C)` which forgets the first loop square of a spectrum object and
transposes the others. -/
noncomputable def shift : (spectrumObjects C : SSet) ⟶ (spectrumObjects C : SSet) :=
  lift ((spectrumObjects C).ι ≫ (pre staircase.shift).app C) fun z n ↦ by
    have h := ((mem_iff _).1 z.property (n + 1)).flip
    rw [← Category.assoc, ← staircase.square_shift, Category.assoc,
      ← ihomObj₀Equiv_pre_app_app] at h
    exact h

@[reassoc (attr := simp)]
lemma shift_ι : shift C ≫ (spectrumObjects C).ι =
    (spectrumObjects C).ι ≫ (pre staircase.shift).app C :=
  lift_ι _ _

/-- A square of spectrum objects is a loop square if it is one in the diagrams. -/
lemma isLoopSq_of_comp_ι {σ : Δ[1] ⊗ Δ[1] ⟶ (spectrumObjects C : SSet)}
    (h : IsLoopSq (σ ≫ (spectrumObjects C).ι)) : IsLoopSq σ :=
  .of_comp_fullEnhancedSubcategory_ι h

/-- Families of spectrum objects are equal when their families of loop squares are. -/
lemma hom_ext {f g : Z ⟶ (spectrumObjects C : SSet)}
    (h : ∀ n, f ≫ (spectrumObjects C).ι ≫ (pre (staircase.square n)).app C =
      g ≫ (spectrumObjects C).ι ≫ (pre (staircase.square n)).app C) : f = g := by
  rw [← cancel_mono (spectrumObjects C).ι]
  exact staircase.ihom_hom_ext fun n ↦ by simpa using h n

end spectrumObjects

end SSet
