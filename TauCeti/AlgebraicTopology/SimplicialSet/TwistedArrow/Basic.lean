/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplexCategory.Twist
public import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.Op
public import Mathlib.AlgebraicTopology.Quasicategory.InnerFibration

import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.InsertClosed

/-!
# The twisted arrow simplicial set

The twisted arrow simplicial set `SSet.twistedArrow A` of a simplicial set `A` has as `n`-simplices
the simplices `⦋n⦌ᵒᵖ ⋆ ⦋n⦌ ⟶ A`, that is the `(2 n + 1)`-simplices of `A`. Its vertices are the
edges of `A`. Restriction to the two factors is a map `twistedArrow A ⟶ Aᵒᵖ ⊗ A`. If `A` is a
quasicategory, then this map is a left fibration (`SSet.twistedArrow.leftFibration_proj`).

To extend a horn `Λ[m, i]` with `i < m`, one has to extend to `Δ[2 m + 1]` a map defined on the
subcomplex of the simplices which avoid both copies of some vertex `j ≠ i`, or lie in one of the two
factors. This inclusion is inner anodyne: first one adds the face opposite to the second copy of
`m`, by joining the first copy of `i`, then the remaining simplices, by joining the second copy of
`i`.

## References

* J. Lurie, *Higher Algebra*, Proposition 5.2.1.3.
* D.-C. Cisinski, *Higher Categories and Homotopical Algebra*, Proposition 5.6.2.
-/

public section

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  SimplexCategory

namespace SSet

/-- The twisted arrow simplicial set of `A`: its `n`-simplices are the simplices
`⦋n⦌ᵒᵖ ⋆ ⦋n⦌ ⟶ A`. -/
@[expose]
def twistedArrow (A : SSet.{u}) : SSet.{u} := twist.op ⋙ A

namespace twistedArrow

variable (A : SSet.{u})

variable {A} in
/-- The `n`-simplices of the twisted arrow simplicial set of `A` are the `(2 n + 1)`-simplices of
`A`. -/
@[expose]
def objEquiv {n : ℕ} : (twistedArrow A) _⦋n⦌ ≃ A _⦋2 * n + 1⦌ := Equiv.refl _

variable {A} in
lemma objEquiv_map {n m : ℕ} (f : ⦋n⦌ ⟶ ⦋m⦌) (x : (twistedArrow A) _⦋m⦌) :
    objEquiv ((twistedArrow A).map f.op x) = A.map (twistMap f).op (objEquiv x) :=
  rfl

private lemma map_comp_op {A : SSet.{u}} {k l d : ℕ} (f : ⦋d⦌ ⟶ ⦋k⦌) (g : ⦋k⦌ ⟶ ⦋l⦌) (x : A _⦋l⦌) :
    A.map (f ≫ g).op x = A.map f.op (A.map g.op x) :=
  Functor.map_comp_apply A g.op f.op x

/-- The restriction of a simplex `⦋n⦌ᵒᵖ ⋆ ⦋n⦌ ⟶ A` to the first factor. -/
@[expose]
def left : twistedArrow A ⟶ A.op where
  app n := ↾fun x ↦ opObjEquiv.symm (A.map (twistInl n.unop.len).op x)
  naturality n m f := by
    ext x
    obtain ⟨⟨n⟩⟩ := n
    obtain ⟨⟨m⟩⟩ := m
    refine opObjEquiv.injective ?_
    change A.map (twistInl m).op (A.map (twistMap f.unop).op (objEquiv x)) =
      A.map (rev.map f.unop).op (A.map (twistInl n).op (objEquiv x))
    rw [← map_comp_op, twistInl_comp_twistMap]
    exact map_comp_op _ _ _

/-- The restriction of a simplex `⦋n⦌ᵒᵖ ⋆ ⦋n⦌ ⟶ A` to the second factor. -/
@[expose]
def right : twistedArrow A ⟶ A where
  app n := ↾fun x ↦ A.map (twistInr n.unop.len).op x
  naturality n m f := by
    ext x
    obtain ⟨⟨n⟩⟩ := n
    obtain ⟨⟨m⟩⟩ := m
    change A.map (twistInr m).op (A.map (twistMap f.unop).op (objEquiv x)) =
      A.map f.unop.op (A.map (twistInr n).op (objEquiv x))
    rw [← map_comp_op, twistInr_comp_twistMap, map_comp_op]

variable {A} in
lemma left_app {n : ℕ} (x : (twistedArrow A) _⦋n⦌) :
    opObjEquiv ((left A).app _ x) = A.map (twistInl n).op (objEquiv x) := rfl

variable {A} in
lemma right_app {n : ℕ} (x : (twistedArrow A) _⦋n⦌) :
    (right A).app _ x = A.map (twistInr n).op (objEquiv x) := rfl

/-- The map from the twisted arrow simplicial set of `A` to `Aᵒᵖ ⊗ A`. -/
abbrev proj : twistedArrow A ⟶ A.op ⊗ A := lift (left A) (right A)

section horn

variable {A} {m : ℕ} {i : Fin (m + 1)} (a : (Λ[m, i] : SSet.{u}) ⟶ twistedArrow A) (β γ : A _⦋m⦌)

/-- The simplex of `A` which `a` assigns to a simplex `σ` of the horn. -/
private def val {k : ℕ} (σ : ⦋k⦌ ⟶ ⦋m⦌)
    (h : stdSimplex.objEquiv.symm σ ∈ Λ[m, i].obj (op ⦋k⦌)) : A _⦋2 * k + 1⦌ :=
  objEquiv (a.app (op ⦋k⦌) ⟨_, h⟩)

/-- The values of the map to be extended in the proof that `twistedArrow.proj` is a left fibration,
as a relation between the simplices of `⦋m⦌ᵒᵖ ⋆ ⦋m⦌` and those of `A`. -/
private inductive Rel {d : ℕ} : (⦋d⦌ ⟶ ⦋2 * m + 1⦌) → A _⦋d⦌ → Prop
  | horn {k : ℕ} (σ : ⦋k⦌ ⟶ ⦋m⦌) (hσ : Mono σ)
      (h : stdSimplex.objEquiv.symm σ ∈ Λ[m, i].obj (op ⦋k⦌)) (y : ⦋d⦌ ⟶ ⦋2 * k + 1⦌) :
      Rel (y ≫ twistMap σ) (A.map y.op (val a σ h))
  | left (y : ⦋d⦌ ⟶ ⦋m⦌) : Rel (y ≫ twistInl m) (A.map y.op β)
  | right (y : ⦋d⦌ ⟶ ⦋m⦌) : Rel (y ≫ twistInr m) (A.map y.op γ)

private lemma val_comp {k l : ℕ} (σ : ⦋k⦌ ⟶ ⦋m⦌)
    (h : stdSimplex.objEquiv.symm σ ∈ Λ[m, i].obj (op ⦋k⦌)) (s : ⦋l⦌ ⟶ ⦋k⦌)
    (h' : stdSimplex.objEquiv.symm (s ≫ σ) ∈ Λ[m, i].obj (op ⦋l⦌)) :
    val a (s ≫ σ) h' = A.map (twistMap s).op (val a σ h) :=
  congrArg objEquiv (NatTrans.naturality_apply a s.op ⟨_, h⟩)

private lemma val_congr {k : ℕ} {σ τ : ⦋k⦌ ⟶ ⦋m⦌} (e : σ = τ)
    (h : stdSimplex.objEquiv.symm σ ∈ Λ[m, i].obj (op ⦋k⦌))
    (h' : stdSimplex.objEquiv.symm τ ∈ Λ[m, i].obj (op ⦋k⦌)) : val a σ h = val a τ h' := by
  subst e
  rfl

private lemma rel_unique_horn {d k l : ℕ} (σ : ⦋k⦌ ⟶ ⦋m⦌) [Mono σ]
    (h : stdSimplex.objEquiv.symm σ ∈ Λ[m, i].obj (op ⦋k⦌)) (y : ⦋d⦌ ⟶ ⦋2 * k + 1⦌)
    (τ : ⦋l⦌ ⟶ ⦋m⦌) [Mono τ] (h' : stdSimplex.objEquiv.symm τ ∈ Λ[m, i].obj (op ⦋l⦌))
    (z : ⦋d⦌ ⟶ ⦋2 * l + 1⦌) (e : y ≫ twistMap σ = z ≫ twistMap τ) :
    A.map y.op (val a σ h) = A.map z.op (val a τ h') := by
  classical
  -- The set of the vertices of `⦋m⦌` involved in `y ≫ twistMap σ`.
  let x := y ≫ twistMap σ
  let I : Finset (Fin (m + 1)) := Finset.univ.filter fun j ↦
    ∃ k, x.toOrderHom k = twistLeft j ∨ x.toOrderHom k = twistRight j
  have hI {j} : j ∈ I ↔ ∃ k, x.toOrderHom k = twistLeft j ∨ x.toOrderHom k = twistRight j := by
    simp [I]
  have hI₀ : I.Nonempty := by
    obtain ⟨j, hj⟩ | ⟨j, hj⟩ := eq_twistLeft_or_eq_twistRight (x.toOrderHom 0)
    · exact ⟨j, hI.2 ⟨0, .inl hj⟩⟩
    · exact ⟨j, hI.2 ⟨0, .inr hj⟩⟩
  obtain ⟨p, ρ, hρ, hρ'⟩ := stdSimplex.exists_strictMono I hI₀
  have : Mono ρ := mono_iff_injective.2 hρ.injective
  -- Both `σ` and `τ` contain these vertices.
  have key {q : ℕ} (θ : ⦋q⦌ ⟶ ⦋m⦌) [Mono θ] (w : ⦋d⦌ ⟶ ⦋2 * q + 1⦌) (hw : w ≫ twistMap θ = x) :
      ∃ s : ⦋p⦌ ⟶ ⦋q⦌, s ≫ θ = ρ := by
    refine exists_comp_eq_of_mono θ ρ fun t ↦ ?_
    obtain ⟨k, hk⟩ := hI.1 ((hρ' _).2 ⟨t, rfl⟩)
    rw [← hw] at hk
    change (twistMap θ).toOrderHom (w.toOrderHom k) = _ ∨
      (twistMap θ).toOrderHom (w.toOrderHom k) = _ at hk
    obtain ⟨j, hj⟩ | ⟨j, hj⟩ := eq_twistLeft_or_eq_twistRight (w.toOrderHom k)
    · rw [hj, twistMap_twistLeft] at hk
      exact ⟨j, twistLeft_injective (hk.resolve_right (twistLeft_ne_twistRight _ _))⟩
    · rw [hj, twistMap_twistRight] at hk
      exact ⟨j, twistRight_injective (hk.resolve_left (twistRight_ne_twistLeft _ _))⟩
  obtain ⟨s, hs⟩ := key σ y rfl
  obtain ⟨t, ht⟩ := key τ z e.symm
  obtain ⟨u, hu⟩ := exists_comp_twistMap_eq ρ x fun k j hk ↦ (hρ' j).1 (hI.2 ⟨k, hk⟩)
  have h₁ : stdSimplex.objEquiv.symm (s ≫ σ) ∈ Λ[m, i].obj (op ⦋p⦌) := Λ[m, i].map s.op h
  have h₂ : stdSimplex.objEquiv.symm (t ≫ τ) ∈ Λ[m, i].obj (op ⦋p⦌) := Λ[m, i].map t.op h'
  have := mono_twistMap σ
  have := mono_twistMap τ
  have hy : y = u ≫ twistMap s := by
    rw [← cancel_mono (twistMap σ), Category.assoc, ← twistMap_comp, hs, hu]
  have hz : z = u ≫ twistMap t := by
    rw [← cancel_mono (twistMap τ), Category.assoc, ← twistMap_comp, ht, hu, ← e]
  rw [hy, hz, map_comp_op, map_comp_op, ← val_comp a σ h s h₁, ← val_comp a τ h' t h₂,
    val_congr a (hs.trans ht.symm) h₁ h₂]

variable {a β γ}

private lemma rel_unique_left (h₁ : ∀ (k : ℕ) (σ : ⦋k⦌ ⟶ ⦋m⦌)
      (h : stdSimplex.objEquiv.symm σ ∈ Λ[m, i].obj (op ⦋k⦌)),
      A.map (twistInl k).op (val a σ h) = A.map (rev.map σ).op β)
    {d k : ℕ} (σ : ⦋k⦌ ⟶ ⦋m⦌) (h : stdSimplex.objEquiv.symm σ ∈ Λ[m, i].obj (op ⦋k⦌))
    (y : ⦋d⦌ ⟶ ⦋2 * k + 1⦌) (w : ⦋d⦌ ⟶ ⦋m⦌) (e : y ≫ twistMap σ = w ≫ twistInl m) :
    A.map y.op (val a σ h) = A.map w.op β := by
  obtain ⟨v, rfl⟩ : ∃ v : ⦋d⦌ ⟶ ⦋k⦌, v ≫ twistInl k = y := by
    refine exists_comp_eq_of_mono (twistInl k) y fun t ↦ ?_
    obtain ⟨j, hj⟩ | ⟨j, hj⟩ := eq_twistLeft_or_eq_twistRight (y.toOrderHom t)
    · exact ⟨j.rev, by rw [hj, twistInl_apply, Fin.rev_rev]⟩
    · have ht : (twistMap σ).toOrderHom (y.toOrderHom t) =
          (twistInl m).toOrderHom (w.toOrderHom t) :=
        congr(($e).toOrderHom t)
      rw [hj, twistMap_twistRight, twistInl_apply] at ht
      exact absurd ht (twistRight_ne_twistLeft _ _)
  obtain rfl : v ≫ rev.map σ = w := by
    rw [Category.assoc, twistInl_comp_twistMap] at e
    exact (cancel_mono (twistInl m)).1 ((Category.assoc _ _ _).trans e)
  rw [map_comp_op, h₁]
  exact (map_comp_op v (rev.map σ) β).symm

private lemma rel_unique_right (h₂ : ∀ (k : ℕ) (σ : ⦋k⦌ ⟶ ⦋m⦌)
      (h : stdSimplex.objEquiv.symm σ ∈ Λ[m, i].obj (op ⦋k⦌)),
      A.map (twistInr k).op (val a σ h) = A.map σ.op γ)
    {d k : ℕ} (σ : ⦋k⦌ ⟶ ⦋m⦌) (h : stdSimplex.objEquiv.symm σ ∈ Λ[m, i].obj (op ⦋k⦌))
    (y : ⦋d⦌ ⟶ ⦋2 * k + 1⦌) (w : ⦋d⦌ ⟶ ⦋m⦌) (e : y ≫ twistMap σ = w ≫ twistInr m) :
    A.map y.op (val a σ h) = A.map w.op γ := by
  obtain ⟨v, rfl⟩ : ∃ v : ⦋d⦌ ⟶ ⦋k⦌, v ≫ twistInr k = y := by
    refine exists_comp_eq_of_mono (twistInr k) y fun t ↦ ?_
    obtain ⟨j, hj⟩ | ⟨j, hj⟩ := eq_twistLeft_or_eq_twistRight (y.toOrderHom t)
    · have ht : (twistMap σ).toOrderHom (y.toOrderHom t) =
          (twistInr m).toOrderHom (w.toOrderHom t) :=
        congr(($e).toOrderHom t)
      rw [hj, twistMap_twistLeft, twistInr_apply] at ht
      exact absurd ht (twistLeft_ne_twistRight _ _)
    · exact ⟨j, by rw [hj, twistInr_apply]⟩
  obtain rfl : v ≫ σ = w := by
    rw [Category.assoc, twistInr_comp_twistMap] at e
    exact (cancel_mono (twistInr m)).1 ((Category.assoc _ _ _).trans e)
  rw [map_comp_op, h₂, map_comp_op]

private lemma rel_unique (h₁ : ∀ (k : ℕ) (σ : ⦋k⦌ ⟶ ⦋m⦌)
      (h : stdSimplex.objEquiv.symm σ ∈ Λ[m, i].obj (op ⦋k⦌)),
      A.map (twistInl k).op (val a σ h) = A.map (rev.map σ).op β)
    (h₂ : ∀ (k : ℕ) (σ : ⦋k⦌ ⟶ ⦋m⦌)
      (h : stdSimplex.objEquiv.symm σ ∈ Λ[m, i].obj (op ⦋k⦌)),
      A.map (twistInr k).op (val a σ h) = A.map σ.op γ)
    {d : ℕ} {x : ⦋d⦌ ⟶ ⦋2 * m + 1⦌} {c c' : A _⦋d⦌} (hc : Rel a β γ x c) (hc' : Rel a β γ x c') :
    c = c' := by
  have hlr (y z : ⦋d⦌ ⟶ ⦋m⦌) (e : y ≫ twistInl m = z ≫ twistInr m) : False := by
    have ht : (twistInl m).toOrderHom (y.toOrderHom 0) = (twistInr m).toOrderHom (z.toOrderHom 0) :=
      congr(($e).toOrderHom 0)
    rw [twistInl_apply, twistInr_apply] at ht
    exact twistLeft_ne_twistRight _ _ ht
  generalize hx : x = x' at hc'
  obtain ⟨σ, hσ, h, y⟩ | y | y := hc <;> obtain ⟨τ, hτ, h', z⟩ | z | z := hc'
  · exact rel_unique_horn a σ h y τ h' z hx
  · exact rel_unique_left h₁ σ h y z hx
  · exact rel_unique_right h₂ σ h y z hx
  · exact (rel_unique_left h₁ τ h' z y hx.symm).symm
  · rw [(cancel_mono _).1 hx]
  · exact (hlr _ _ hx).elim
  · exact (rel_unique_right h₂ τ h' z y hx.symm).symm
  · exact (hlr _ _ hx.symm).elim
  · rw [(cancel_mono _).1 hx]

variable (a β γ) in
/-- The subcomplex on which the map to be extended is defined. -/
private def domain : (Δ[2 * m + 1] : SSet.{u}).Subcomplex where
  obj d := {x | ∃ c, Rel a β γ (d := d.unop.len) (stdSimplex.objEquiv x) c}
  map {d e} f := by
    rintro x ⟨c, hc⟩
    obtain ⟨⟨d⟩⟩ := d
    obtain ⟨⟨e⟩⟩ := e
    refine ⟨A.map f c, ?_⟩
    change Rel a β γ (f.unop ≫ stdSimplex.objEquiv x) (A.map f.unop.op c)
    generalize (stdSimplex.objEquiv x : ⦋d⦌ ⟶ ⦋2 * m + 1⦌) = y at hc
    obtain ⟨σ, hσ, h, y⟩ | y | y := hc
    · rw [← Category.assoc, ← map_comp_op]
      exact .horn σ hσ h _
    · rw [← Category.assoc, ← map_comp_op]
      exact .left _
    · rw [← Category.assoc, ← map_comp_op]
      exact .right _

/-- The condition on a set of vertices of `⦋m⦌ᵒᵖ ⋆ ⦋m⦌` that the corresponding face lies in the
domain of the map to be extended. -/
private def IsDomainFace (i : Fin (m + 1)) (I : Finset (Fin (2 * m + 1 + 1))) : Prop :=
  (∃ j ≠ i, twistLeft j ∉ I ∧ twistRight j ∉ I) ∨ (∀ k ∈ I, ∃ j, k = twistLeft j) ∨
    ∀ k ∈ I, ∃ j, k = twistRight j

private lemma face_le_domain_iff {I : Finset (Fin (2 * m + 1 + 1))} (hI : I.Nonempty) :
    stdSimplex.face I ≤ domain a β γ ↔ IsDomainFace i I := by
  classical
  constructor
  · intro h
    obtain ⟨d, x, hx, hx'⟩ := stdSimplex.exists_strictMono I hI
    obtain ⟨c, hc⟩ : stdSimplex.objEquiv.symm x ∈ (domain a β γ).obj (op ⦋d⦌) := h _ (by
      rw [stdSimplex.mem_face_iff]
      exact fun j ↦ (hx' _).2 ⟨j, rfl⟩)
    rw [Equiv.apply_symm_apply] at hc
    obtain ⟨σ, hσ, h, y⟩ | y | y := hc
    · rw [mem_horn_iff_notMem_range] at h
      obtain ⟨j, hj, hj'⟩ := h
      refine .inl ⟨j, hj, fun h' ↦ ?_, fun h' ↦ ?_⟩ <;> obtain ⟨t, ht⟩ := (hx' _).1 h' <;>
        change (twistMap σ).toOrderHom (y.toOrderHom t) = _ at ht <;>
        obtain ⟨q, hq⟩ | ⟨q, hq⟩ := eq_twistLeft_or_eq_twistRight (y.toOrderHom t) <;>
        rw [hq] at ht
      · rw [twistMap_twistLeft] at ht
        exact hj' ⟨q, twistLeft_injective ht⟩
      · rw [twistMap_twistRight] at ht
        exact twistRight_ne_twistLeft _ _ ht
      · rw [twistMap_twistLeft] at ht
        exact twistLeft_ne_twistRight _ _ ht
      · rw [twistMap_twistRight] at ht
        exact hj' ⟨q, twistRight_injective ht⟩
    · refine .inr (.inl fun k hk ↦ ?_)
      obtain ⟨t, rfl⟩ := (hx' _).1 hk
      exact ⟨_, twistInl_apply (y.toOrderHom t)⟩
    · refine .inr (.inr fun k hk ↦ ?_)
      obtain ⟨t, rfl⟩ := (hx' _).1 hk
      exact ⟨_, twistInr_apply (y.toOrderHom t)⟩
  · rintro h ⟨⟨d⟩⟩ x hx
    obtain ⟨x, rfl⟩ := stdSimplex.objEquiv.symm.surjective x
    rw [stdSimplex.mem_face_iff] at hx
    change ∀ k, x.toOrderHom k ∈ I at hx
    suffices ∃ c, Rel a β γ x c by
      obtain ⟨c, hc⟩ := this
      exact ⟨c, by rwa [Equiv.apply_symm_apply]⟩
    obtain ⟨j, hj, hj₁, hj₂⟩ | h | h := h
    · obtain ⟨p, σ, hσ, hσ'⟩ := stdSimplex.exists_strictMono ({j}ᶜ : Finset (Fin (m + 1)))
        ⟨i, by simpa using hj.symm⟩
      have : Mono σ := mono_iff_injective.2 hσ.injective
      obtain ⟨y, rfl⟩ := exists_comp_twistMap_eq σ x fun k q hk ↦ (hσ' q).1 (by
        rw [Finset.mem_compl, Finset.mem_singleton]
        rintro rfl
        obtain hk | hk := hk
        · exact hj₁ (hk ▸ hx k)
        · exact hj₂ (hk ▸ hx k))
      refine ⟨_, .horn σ this ?_ y⟩
      rw [mem_horn_iff_notMem_range]
      refine ⟨j, hj, fun ⟨t, ht⟩ ↦ ?_⟩
      simpa using (hσ' j).2 ⟨t, ht⟩
    · obtain ⟨y, rfl⟩ := exists_comp_eq_of_mono (twistInl m) x fun k ↦ by
        obtain ⟨j, hj⟩ := h _ (hx k)
        exact ⟨j.rev, by rw [hj, twistInl_apply, Fin.rev_rev]⟩
      exact ⟨_, .left y⟩
    · obtain ⟨y, rfl⟩ := exists_comp_eq_of_mono (twistInr m) x fun k ↦ by
        obtain ⟨j, hj⟩ := h _ (hx k)
        exact ⟨j, by rw [hj, twistInr_apply]⟩
      exact ⟨_, .right y⟩

/-- The inclusion of the domain of the map to be extended is inner anodyne. -/
private lemma innerAnodyneExtensions_domain_ι (hi : i < Fin.last m) :
    innerAnodyneExtensions (domain a β γ).ι := by
  classical
  let B : (Δ[2 * m + 1] : SSet.{u}).Subcomplex := stdSimplex.face {twistRight (Fin.last m)}ᶜ
  have hB {I : Finset (Fin (2 * m + 1 + 1))} :
      stdSimplex.face I ≤ B ↔ twistRight (Fin.last m) ∉ I := by
    rw [stdSimplex.face_le_face_iff]
    exact Finset.subset_compl_singleton
  have h₀ {A : (Δ[2 * m + 1] : SSet.{u}).Subcomplex} {I : Finset (Fin (2 * m + 1 + 1))}
      (h : I.Nonempty → stdSimplex.face I ≤ A) : stdSimplex.face I ≤ A := by
    obtain rfl | hI := I.eq_empty_or_nonempty
    · simp
    · exact h hI
  -- First add the face opposite to the second copy of `m`.
  have h₁ : innerAnodyneExtensions (Subcomplex.homOfLE (inf_le_right : domain a β γ ⊓ B ≤ B)) := by
    refine innerAnodyneExtensions_homOfLE_of_insert (twistLeft i) _ ?_ ?_ ?_ ?_
    · intro I hI hI'
      refine h₀ fun hI₀ ↦ le_inf ((face_le_domain_iff hI₀).2 (.inr (.inl fun k hk ↦ ?_))) hI'
      obtain h | ⟨j, rfl⟩ := eq_twistLeft_or_eq_twistRight k
      · exact h
      · exact absurd (hI _ hk) (twistLeft_lt_twistRight _ _).not_ge
    · intro I hI hI'
      refine h₀ fun hI₀ ↦ le_inf ((face_le_domain_iff hI₀).2
        (.inl ⟨Fin.last m, hi.ne', fun h ↦ ?_, hB.1 hI'⟩)) hI'
      exact (twistLeft_le_twistLeft_iff.1 (hI _ h)).not_gt hi
    · intro I hI₀ hI
      obtain ⟨hI, hI'⟩ := le_inf_iff.1 hI
      have hI'' : twistRight (Fin.last m) ∉ insert (twistLeft i) I := by
        simpa using hB.1 hI'
      refine le_inf ((face_le_domain_iff (Finset.insert_nonempty _ _)).2 ?_) (hB.2 hI'')
      obtain ⟨j, hj, hj₁, hj₂⟩ | h | h := (face_le_domain_iff hI₀).1 hI
      · exact .inl ⟨j, hj, by simp [hj, hj₁], by simp [hj₂]⟩
      · exact .inr (.inl fun k hk ↦ (Finset.mem_insert.1 hk).elim (fun hk ↦ ⟨i, hk⟩) (h k))
      · refine .inl ⟨Fin.last m, hi.ne', fun h' ↦ ?_, hI''⟩
        obtain h' | h' := Finset.mem_insert.1 h'
        · exact hi.ne' (twistLeft_injective h')
        · obtain ⟨j, hj⟩ := h _ h'
          exact twistLeft_ne_twistRight _ _ hj
    · intro I _ hI
      exact hB.2 (by simpa using hB.1 hI)
  -- Then add the remaining simplices.
  have h₂ : innerAnodyneExtensions (Subcomplex.homOfLE (le_top : domain a β γ ⊔ B ≤ ⊤)) := by
    refine innerAnodyneExtensions_homOfLE_of_insert (twistRight i) _ ?_ ?_ ?_ fun _ _ _ ↦ le_top
    · intro I hI _
      refine (hB.2 fun h ↦ ?_).trans le_sup_right
      exact (twistRight_le_twistRight_iff.1 (hI _ h)).not_gt hi
    · intro I hI _
      refine h₀ fun hI₀ ↦ le_trans ((face_le_domain_iff hI₀).2 (.inr (.inr fun k hk ↦ ?_)))
        le_sup_left
      obtain ⟨j, rfl⟩ | h := eq_twistLeft_or_eq_twistRight k
      · exact absurd (hI _ hk) (twistLeft_lt_twistRight _ _).not_ge
      · exact h
    · intro I hI₀ hI
      have hB' (h : twistRight (Fin.last m) ∉ I) :
          stdSimplex.face (insert (twistRight i) I) ≤ domain a β γ ⊔ B :=
        (hB.2 (by simp [h, hi.ne'])).trans le_sup_right
      obtain hI | hI := (stdSimplex.face_le_sup_iff hI₀).1 hI
      swap
      · exact hB' (hB.1 hI)
      obtain ⟨j, hj, hj₁, hj₂⟩ | h | h := (face_le_domain_iff hI₀).1 hI
      · exact le_trans ((face_le_domain_iff (Finset.insert_nonempty _ _)).2
          (.inl ⟨j, hj, by simp [hj₁], by simp [hj, hj₂]⟩)) le_sup_left
      · refine hB' fun h' ↦ ?_
        obtain ⟨j, hj⟩ := h _ h'
        exact twistRight_ne_twistLeft _ _ hj
      · exact le_trans ((face_le_domain_iff (Finset.insert_nonempty _ _)).2 (.inr (.inr fun k hk ↦
          (Finset.mem_insert.1 hk).elim (fun hk ↦ ⟨i, hk⟩) (h k)))) le_sup_left
  have hsq : Subcomplex.BicartSq (domain a β γ ⊓ B) (domain a β γ) B (domain a β γ ⊔ B) :=
    ⟨rfl, rfl⟩
  have h₃ := innerAnodyneExtensions.comp_mem _ _
    (innerAnodyneExtensions.of_isPushout hsq.isPushout h₁) h₂
  have h₄ := innerAnodyneExtensions.comp_mem _ (⊤ : (Δ[2 * m + 1] : SSet.{u}).Subcomplex).ι h₃
    (.of_isIso _)
  exact h₄

private lemma Rel.comp {d e : ℕ} {x : ⦋d⦌ ⟶ ⦋2 * m + 1⦌} {c : A _⦋d⦌} (hc : Rel a β γ x c)
    (f : ⦋e⦌ ⟶ ⦋d⦌) : Rel a β γ (f ≫ x) (A.map f.op c) := by
  obtain ⟨σ, hσ, h, y⟩ | y | y := hc
  · rw [← Category.assoc, ← map_comp_op]
    exact .horn σ hσ h _
  · rw [← Category.assoc, ← map_comp_op]
    exact .left _
  · rw [← Category.assoc, ← map_comp_op]
    exact .right _

/-- If `A` is a quasicategory, there is a `(2 m + 1)`-simplex of `A` which restricts to the given
simplices. -/
private lemma exists_simplex [Quasicategory A] (hi : i < Fin.last m)
    (h₁ : ∀ (k : ℕ) (σ : ⦋k⦌ ⟶ ⦋m⦌)
      (h : stdSimplex.objEquiv.symm σ ∈ Λ[m, i].obj (op ⦋k⦌)),
      A.map (twistInl k).op (val a σ h) = A.map (rev.map σ).op β)
    (h₂ : ∀ (k : ℕ) (σ : ⦋k⦌ ⟶ ⦋m⦌)
      (h : stdSimplex.objEquiv.symm σ ∈ Λ[m, i].obj (op ⦋k⦌)),
      A.map (twistInr k).op (val a σ h) = A.map σ.op γ) :
    ∃ c₀ : A _⦋2 * m + 1⦌, ∀ (d : ℕ) (x : ⦋d⦌ ⟶ ⦋2 * m + 1⦌) (c : A _⦋d⦌),
      Rel a β γ x c → A.map x.op c₀ = c := by
  let φ : (domain a β γ : SSet.{u}) ⟶ A :=
    { app d := ↾fun x ↦ x.property.choose
      naturality d e f := by
        ext x
        obtain ⟨⟨d⟩⟩ := d
        obtain ⟨⟨e⟩⟩ := e
        exact rel_unique h₁ h₂ ((domain a β γ : SSet.{u}).map f x).property.choose_spec
          (x.property.choose_spec.comp f.unop) }
  have : HasLiftingProperty (domain a β γ).ι (terminal.from A) :=
    innerAnodyneExtensions_domain_ι (a := a) (β := β) (γ := γ) hi _ (mem_innerFibrations _)
  have sq : CommSq φ (domain a β γ).ι (terminal.from A) (terminal.from _) := ⟨Subsingleton.elim _ _⟩
  refine ⟨yonedaEquiv sq.lift, fun d x c hc ↦ ?_⟩
  have hx : stdSimplex.objEquiv.symm x ∈ (domain a β γ).obj (op ⦋d⦌) :=
    ⟨c, by rwa [Equiv.apply_symm_apply]⟩
  have h : A.map x.op (yonedaEquiv sq.lift) = φ.app _ ⟨_, hx⟩ := by
    refine Eq.trans ?_ congr(($sq.fac_left).app (op ⦋d⦌) ⟨_, hx⟩)
    exact (NatTrans.naturality_apply sq.lift x.op _).symm.trans
      (congrArg _ (congrArg stdSimplex.objEquiv.symm (Category.comp_id x)))
  refine h.trans (rel_unique h₁ h₂ hx.choose_spec ?_)
  rwa [Equiv.apply_symm_apply]

end horn

/-- The twisted arrow simplicial set of a quasicategory `A` is a left fibration over `Aᵒᵖ ⊗ A`. -/
instance leftFibration_proj [Quasicategory A] : LeftFibration (proj A) := by
  rw [leftFibration_iff_hasLiftingProperty]
  rintro (_ | m) i hi
  · exact absurd hi (by simp)
  refine ⟨fun {a b} sq ↦ ?_⟩
  let β : A _⦋m + 1⦌ := opObjEquiv (yonedaEquiv (b ≫ fst _ _))
  let γ : A _⦋m + 1⦌ := yonedaEquiv (b ≫ snd _ _)
  have hb₁ {k : ℕ} (σ : ⦋k⦌ ⟶ ⦋m + 1⦌) :
      opObjEquiv ((b ≫ fst _ _).app _ (stdSimplex.objEquiv.symm σ)) = A.map (rev.map σ).op β := by
    refine (congrArg opObjEquiv ?_).trans (congrArg opObjEquiv
      (NatTrans.naturality_apply (b ≫ fst _ _) σ.op (stdSimplex.objEquiv.symm (𝟙 _))))
    exact congrArg _ (congrArg stdSimplex.objEquiv.symm (Category.comp_id σ).symm)
  have hb₂ {k : ℕ} (σ : ⦋k⦌ ⟶ ⦋m + 1⦌) :
      (b ≫ snd _ _).app _ (stdSimplex.objEquiv.symm σ) = A.map σ.op γ := by
    refine Eq.trans ?_ (NatTrans.naturality_apply (b ≫ snd _ _) σ.op
      (stdSimplex.objEquiv.symm (𝟙 _)))
    exact congrArg _ (congrArg stdSimplex.objEquiv.symm (Category.comp_id σ).symm)
  obtain ⟨c₀, hc₀⟩ := exists_simplex (a := a) (β := β) (γ := γ) hi
    (fun k σ h ↦ by
      rw [← hb₁]
      exact congr(opObjEquiv (($(sq.w) ≫ fst _ _).app _ ⟨_, h⟩)))
    (fun k σ h ↦ by
      rw [← hb₂]
      exact congr(($(sq.w) ≫ snd _ _).app _ ⟨_, h⟩))
  have hl {k : ℕ} (σ : ⦋k⦌ ⟶ ⦋m + 1⦌) : objEquiv ((yonedaEquiv.symm (objEquiv.symm c₀)).app _
      (stdSimplex.objEquiv.symm σ)) = A.map (twistMap σ).op c₀ := rfl
  refine ⟨⟨yonedaEquiv.symm (objEquiv.symm c₀), ?_, ?_⟩⟩
  · refine horn.hom_ext _ _ fun j hj ↦ objEquiv.injective ?_
    have := hc₀ _ _ _ (.horn (SimplexCategory.δ j) inferInstance (horn.face i j hj).property (𝟙 _))
    rw [Category.id_comp, op_id, Functor.map_id_apply] at this
    exact (hl (SimplexCategory.δ j)).trans this
  · refine yonedaEquiv.injective (Prod.ext ?_ ?_)
    · refine opObjEquiv.injective ?_
      have := hc₀ _ _ _ (.left (𝟙 _))
      rw [Category.id_comp, op_id, Functor.map_id_apply] at this
      refine Eq.trans ?_ this
      exact congrArg (A.map (twistInl (m + 1)).op) ((hl (𝟙 _)).trans (by
        rw [show twistMap (𝟙 ⦋m + 1⦌) = 𝟙 _ from twist.map_id _, op_id, Functor.map_id_apply]))
    · have := hc₀ _ _ _ (.right (𝟙 _))
      rw [Category.id_comp, op_id, Functor.map_id_apply] at this
      refine Eq.trans ?_ this
      exact congrArg (A.map (twistInr (m + 1)).op) ((hl (𝟙 _)).trans (by
        rw [show twistMap (𝟙 ⦋m + 1⦌) = 𝟙 _ from twist.map_id _, op_id, Functor.map_id_apply]))

end twistedArrow

end SSet
