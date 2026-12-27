/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.TwistedArrow.Basic

import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.InsertClosed

/-!
# Extending maps to the twisted arrow simplicial set

Let `P` be a subcomplex of `Δ[m]`. A map `P ⟶ twistedArrow A` whose first projection is the
restriction of a given `m`-simplex of `Aᵒᵖ` amounts to a map to `A` from the subcomplex
`SSet.twistedArrow.domain P False` of `Δ[2 m + 1]` whose simplices either only involve the two
copies of the vertices of some simplex of `P`, or lie in the first copy of `Δ[m]`. If the second
projection is prescribed as well, then one has to add the second copy of `Δ[m]`, which gives the
subcomplex `SSet.twistedArrow.domain P True`. So extending the map from `P` to `Δ[m]` amounts to
extending a map from `domain P r` to `Δ[2 m + 1]` (`SSet.twistedArrow.exists_domain_map`).

## Main results

* `SSet.twistedArrow.domain`: the subcomplex described above.
* `SSet.twistedArrow.face_le_domain_iff`: the faces of `Δ[2 m + 1]` contained in it.
* `SSet.twistedArrow.exists_domain_map`: the description of extensions.
* `SSet.twistedArrow.domain_hom_ext`: maps from `domain P False` are determined by their values on
  the generating simplices.
-/

public section

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  SimplexCategory

namespace SSet.twistedArrow

variable {A : SSet.{u}} {m : ℕ}

/-- The subcomplex of `Δ[2 m + 1]` of the simplices which only involve the two copies of the
vertices of some simplex of `P`, or lie in the first copy of `Δ[m]`, or, if `r` holds, in the
second copy. -/
def domain (P : (Δ[m] : SSet.{u}).Subcomplex) (r : Prop) :
    (Δ[2 * m + 1] : SSet.{u}).Subcomplex where
  obj d := {x | (∃ (k : ℕ) (σ : ⦋k⦌ ⟶ ⦋m⦌) (_ : Mono σ)
      (_ : stdSimplex.objEquiv.symm σ ∈ P.obj (op ⦋k⦌)) (y : d.unop ⟶ ⦋2 * k + 1⦌),
        y ≫ twistMap σ = stdSimplex.objEquiv x) ∨
    (∃ y : d.unop ⟶ ⦋m⦌, y ≫ twistInl m = stdSimplex.objEquiv x) ∨
      r ∧ ∃ y : d.unop ⟶ ⦋m⦌, y ≫ twistInr m = stdSimplex.objEquiv x}
  map {d e} f := by
    rintro x (⟨k, σ, hσ, h, y, hy⟩ | ⟨y, hy⟩ | ⟨hr, y, hy⟩)
    · exact .inl ⟨k, σ, hσ, h, f.unop ≫ y, by rw [Category.assoc, hy]; rfl⟩
    · exact .inr (.inl ⟨f.unop ≫ y, by rw [Category.assoc, hy]; rfl⟩)
    · exact .inr (.inr ⟨hr, f.unop ≫ y, by rw [Category.assoc, hy]; rfl⟩)

/-- A nonempty face lies in `domain P r` exactly when the vertices of `Δ[m]` which it involves span
a simplex of `P`, or it lies in the first copy of `Δ[m]`, or, if `r` holds, in the second copy. -/
lemma face_le_domain_iff {P : (Δ[m] : SSet.{u}).Subcomplex} {r : Prop}
    {I : Finset (Fin (2 * m + 1 + 1))} (hI : I.Nonempty) :
    stdSimplex.face I ≤ domain P r ↔
      (∃ J, stdSimplex.face J ≤ P ∧ ∀ j, twistLeft j ∈ I ∨ twistRight j ∈ I → j ∈ J) ∨
        (∀ k ∈ I, ∃ j, k = twistLeft j) ∨ r ∧ ∀ k ∈ I, ∃ j, k = twistRight j := by
  classical
  constructor
  · intro h
    obtain ⟨d, x, hx, hx'⟩ := stdSimplex.exists_strictMono I hI
    have hc : stdSimplex.objEquiv.symm x ∈ (domain P r).obj (op ⦋d⦌) := h _ (by
      rw [stdSimplex.mem_face_iff]
      exact fun j ↦ (hx' _).2 ⟨j, rfl⟩)
    obtain ⟨k, σ, _, h, y, rfl⟩ | ⟨y, rfl⟩ | ⟨hr, y, rfl⟩ := hc
    · refine .inl ⟨Finset.univ.image σ.toOrderHom, stdSimplex.face_le_of_mem h (fun i hi ↦ ?_),
        fun j hj ↦ ?_⟩
      · obtain ⟨t, -, ht⟩ := Finset.mem_image.1 hi
        exact ⟨t, ht⟩
      · refine Finset.mem_image.2 ?_
        obtain hj | hj := hj <;> obtain ⟨t, ht⟩ := (hx' _).1 hj <;>
          change (twistMap σ).toOrderHom (y.toOrderHom t) = _ at ht <;>
          obtain ⟨q, hq⟩ | ⟨q, hq⟩ := eq_twistLeft_or_eq_twistRight (y.toOrderHom t) <;>
          rw [hq] at ht
        · rw [twistMap_twistLeft] at ht
          exact ⟨q, Finset.mem_univ _, twistLeft_injective ht⟩
        · rw [twistMap_twistRight] at ht
          exact absurd ht (twistRight_ne_twistLeft _ _)
        · rw [twistMap_twistLeft] at ht
          exact absurd ht (twistLeft_ne_twistRight _ _)
        · rw [twistMap_twistRight] at ht
          exact ⟨q, Finset.mem_univ _, twistRight_injective ht⟩
    · refine .inr (.inl fun k hk ↦ ?_)
      obtain ⟨t, rfl⟩ := (hx' _).1 hk
      exact ⟨_, twistInl_apply (y.toOrderHom t)⟩
    · refine .inr (.inr ⟨hr, fun k hk ↦ ?_⟩)
      obtain ⟨t, rfl⟩ := (hx' _).1 hk
      exact ⟨_, twistInr_apply (y.toOrderHom t)⟩
  · rintro h ⟨⟨d⟩⟩ x hx
    obtain ⟨x, rfl⟩ := stdSimplex.objEquiv.symm.surjective x
    rw [stdSimplex.mem_face_iff] at hx
    change ∀ k, x.toOrderHom k ∈ I at hx
    obtain ⟨J, hJ, hJ'⟩ | h | ⟨hr, h⟩ := h
    · have hJ₀ : J.Nonempty := by
        obtain ⟨j, hj⟩ | ⟨j, hj⟩ := eq_twistLeft_or_eq_twistRight (x.toOrderHom 0)
        · exact ⟨j, hJ' _ (.inl (hj ▸ hx 0))⟩
        · exact ⟨j, hJ' _ (.inr (hj ▸ hx 0))⟩
      obtain ⟨p, σ, hσ, hσ'⟩ := stdSimplex.exists_strictMono J hJ₀
      have : Mono σ := mono_iff_injective.2 hσ.injective
      obtain ⟨y, rfl⟩ := exists_comp_twistMap_eq σ x fun k q hk ↦
        (hσ' q).1 (hJ' q (hk.imp
          (fun h : x.toOrderHom k = twistLeft q ↦ h ▸ hx k)
          (fun h : x.toOrderHom k = twistRight q ↦ h ▸ hx k)))
      refine .inl ⟨_, σ, this, hJ _ ?_, y, rfl⟩
      rw [stdSimplex.mem_face_iff]
      exact fun j ↦ (hσ' _).2 ⟨j, rfl⟩
    · obtain ⟨y, rfl⟩ := exists_comp_eq_of_mono (twistInl m) x fun k ↦ by
        obtain ⟨j, hj⟩ := h _ (hx k)
        exact ⟨j.rev, by rw [hj, twistInl_apply, Fin.rev_rev]⟩
      exact .inr (.inl ⟨y, rfl⟩)
    · obtain ⟨y, rfl⟩ := exists_comp_eq_of_mono (twistInr m) x fun k ↦ by
        obtain ⟨j, hj⟩ := h _ (hx k)
        exact ⟨j, by rw [hj, twistInr_apply]⟩
      exact .inr (.inr ⟨hr, y, rfl⟩)

lemma twistMap_mem_domain {P : (Δ[m] : SSet.{u}).Subcomplex} (r : Prop) {k : ℕ} (σ : ⦋k⦌ ⟶ ⦋m⦌)
    [Mono σ] (h : stdSimplex.objEquiv.symm σ ∈ P.obj (op ⦋k⦌)) :
    stdSimplex.objEquiv.symm (twistMap σ) ∈ (domain P r).obj (op ⦋2 * k + 1⦌) :=
  .inl ⟨k, σ, inferInstance, h, 𝟙 _, Category.id_comp _⟩

lemma twistInl_mem_domain (P : (Δ[m] : SSet.{u}).Subcomplex) (r : Prop) :
    stdSimplex.objEquiv.symm (twistInl m) ∈ (domain P r).obj (op ⦋m⦌) :=
  .inr (.inl ⟨𝟙 _, Category.id_comp _⟩)

section

variable {P : (Δ[m] : SSet.{u}).Subcomplex} (a : (P : SSet.{u}) ⟶ twistedArrow A) (r : Prop)
  (β γ : A _⦋m⦌)

/-- The simplex of `A` which `a` assigns to a simplex `σ` of `P`. -/
private def val {k : ℕ} (σ : ⦋k⦌ ⟶ ⦋m⦌)
    (h : stdSimplex.objEquiv.symm σ ∈ P.obj (op ⦋k⦌)) : A _⦋2 * k + 1⦌ :=
  objEquiv (a.app (op ⦋k⦌) ⟨_, h⟩)

/-- The values of the map to be extended, as a relation between the simplices of
`⦋m⦌ᵒᵖ ⋆ ⦋m⦌` and those of `A`. -/
private inductive Rel {d : ℕ} : (⦋d⦌ ⟶ ⦋2 * m + 1⦌) → A _⦋d⦌ → Prop
  | simplex {k : ℕ} (σ : ⦋k⦌ ⟶ ⦋m⦌) (hσ : Mono σ)
      (h : stdSimplex.objEquiv.symm σ ∈ P.obj (op ⦋k⦌)) (y : ⦋d⦌ ⟶ ⦋2 * k + 1⦌) :
      Rel (y ≫ twistMap σ) (A.map y.op (val a σ h))
  | left (y : ⦋d⦌ ⟶ ⦋m⦌) : Rel (y ≫ twistInl m) (A.map y.op β)
  | right (hr : r) (y : ⦋d⦌ ⟶ ⦋m⦌) : Rel (y ≫ twistInr m) (A.map y.op γ)

private lemma val_comp {k l : ℕ} (σ : ⦋k⦌ ⟶ ⦋m⦌)
    (h : stdSimplex.objEquiv.symm σ ∈ P.obj (op ⦋k⦌)) (s : ⦋l⦌ ⟶ ⦋k⦌)
    (h' : stdSimplex.objEquiv.symm (s ≫ σ) ∈ P.obj (op ⦋l⦌)) :
    val a (s ≫ σ) h' = A.map (twistMap s).op (val a σ h) :=
  congrArg objEquiv (NatTrans.naturality_apply a s.op ⟨_, h⟩)

private lemma val_congr {k : ℕ} {σ τ : ⦋k⦌ ⟶ ⦋m⦌} (e : σ = τ)
    (h : stdSimplex.objEquiv.symm σ ∈ P.obj (op ⦋k⦌))
    (h' : stdSimplex.objEquiv.symm τ ∈ P.obj (op ⦋k⦌)) : val a σ h = val a τ h' := by
  subst e
  rfl

private lemma rel_unique_simplex {d k l : ℕ} (σ : ⦋k⦌ ⟶ ⦋m⦌) [Mono σ]
    (h : stdSimplex.objEquiv.symm σ ∈ P.obj (op ⦋k⦌)) (y : ⦋d⦌ ⟶ ⦋2 * k + 1⦌)
    (τ : ⦋l⦌ ⟶ ⦋m⦌) [Mono τ] (h' : stdSimplex.objEquiv.symm τ ∈ P.obj (op ⦋l⦌))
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
  have h₁ : stdSimplex.objEquiv.symm (s ≫ σ) ∈ P.obj (op ⦋p⦌) := P.map s.op h
  have h₂ : stdSimplex.objEquiv.symm (t ≫ τ) ∈ P.obj (op ⦋p⦌) := P.map t.op h'
  have := mono_twistMap σ
  have := mono_twistMap τ
  have hy : y = u ≫ twistMap s := by
    rw [← cancel_mono (twistMap σ), Category.assoc, ← twistMap_comp, hs, hu]
  have hz : z = u ≫ twistMap t := by
    rw [← cancel_mono (twistMap τ), Category.assoc, ← twistMap_comp, ht, hu, ← e]
  rw [hy, hz, map_comp_op, map_comp_op, ← val_comp a σ h s h₁, ← val_comp a τ h' t h₂,
    val_congr a (hs.trans ht.symm) h₁ h₂]

variable {a β γ r}

private lemma rel_unique_left (h₁ : ∀ (k : ℕ) (σ : ⦋k⦌ ⟶ ⦋m⦌)
      (h : stdSimplex.objEquiv.symm σ ∈ P.obj (op ⦋k⦌)),
      A.map (twistInl k).op (val a σ h) = A.map (rev.map σ).op β)
    {d k : ℕ} (σ : ⦋k⦌ ⟶ ⦋m⦌) (h : stdSimplex.objEquiv.symm σ ∈ P.obj (op ⦋k⦌))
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
      (h : stdSimplex.objEquiv.symm σ ∈ P.obj (op ⦋k⦌)),
      A.map (twistInr k).op (val a σ h) = A.map σ.op γ)
    {d k : ℕ} (σ : ⦋k⦌ ⟶ ⦋m⦌) (h : stdSimplex.objEquiv.symm σ ∈ P.obj (op ⦋k⦌))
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
      (h : stdSimplex.objEquiv.symm σ ∈ P.obj (op ⦋k⦌)),
      A.map (twistInl k).op (val a σ h) = A.map (rev.map σ).op β)
    (h₂ : r → ∀ (k : ℕ) (σ : ⦋k⦌ ⟶ ⦋m⦌)
      (h : stdSimplex.objEquiv.symm σ ∈ P.obj (op ⦋k⦌)),
      A.map (twistInr k).op (val a σ h) = A.map σ.op γ)
    {d : ℕ} {x : ⦋d⦌ ⟶ ⦋2 * m + 1⦌} {c c' : A _⦋d⦌} (hc : Rel a r β γ x c)
    (hc' : Rel a r β γ x c') :
    c = c' := by
  have hlr (y z : ⦋d⦌ ⟶ ⦋m⦌) (e : y ≫ twistInl m = z ≫ twistInr m) : False := by
    have ht : (twistInl m).toOrderHom (y.toOrderHom 0) = (twistInr m).toOrderHom (z.toOrderHom 0) :=
      congr(($e).toOrderHom 0)
    rw [twistInl_apply, twistInr_apply] at ht
    exact twistLeft_ne_twistRight _ _ ht
  generalize hx : x = x' at hc'
  obtain ⟨σ, hσ, h, y⟩ | y | ⟨hr, y⟩ := hc <;> obtain ⟨τ, hτ, h', z⟩ | z | ⟨hr', z⟩ := hc'
  · exact rel_unique_simplex a σ h y τ h' z hx
  · exact rel_unique_left h₁ σ h y z hx
  · exact rel_unique_right (h₂ hr') σ h y z hx
  · exact (rel_unique_left h₁ τ h' z y hx.symm).symm
  · rw [(cancel_mono _).1 hx]
  · exact (hlr _ _ hx).elim
  · exact (rel_unique_right (h₂ hr) τ h' z y hx.symm).symm
  · exact (hlr _ _ hx.symm).elim
  · rw [(cancel_mono _).1 hx]

private lemma Rel.comp {d e : ℕ} {x : ⦋d⦌ ⟶ ⦋2 * m + 1⦌} {c : A _⦋d⦌} (hc : Rel a r β γ x c)
    (f : ⦋e⦌ ⟶ ⦋d⦌) : Rel a r β γ (f ≫ x) (A.map f.op c) := by
  obtain ⟨σ, hσ, h, y⟩ | y | ⟨hr, y⟩ := hc
  · rw [← Category.assoc, ← map_comp_op]
    exact .simplex σ hσ h _
  · rw [← Category.assoc, ← map_comp_op]
    exact .left _
  · rw [← Category.assoc, ← map_comp_op]
    exact .right hr _

variable (a r β γ) in
private lemma exists_rel {d : ℕ} (x : ⦋d⦌ ⟶ ⦋2 * m + 1⦌)
    (hx : stdSimplex.objEquiv.symm x ∈ (domain P r).obj (op ⦋d⦌)) :
    ∃ c, Rel a r β γ x c := by
  obtain ⟨k, σ, hσ, h, y, rfl⟩ | ⟨y, rfl⟩ | ⟨hr, y, rfl⟩ := hx
  · exact ⟨_, .simplex σ hσ h y⟩
  · exact ⟨_, .left y⟩
  · exact ⟨_, .right hr y⟩

private lemma exists_map (h₁ : ∀ (k : ℕ) (σ : ⦋k⦌ ⟶ ⦋m⦌)
      (h : stdSimplex.objEquiv.symm σ ∈ P.obj (op ⦋k⦌)),
      A.map (twistInl k).op (val a σ h) = A.map (rev.map σ).op β)
    (h₂ : r → ∀ (k : ℕ) (σ : ⦋k⦌ ⟶ ⦋m⦌)
      (h : stdSimplex.objEquiv.symm σ ∈ P.obj (op ⦋k⦌)),
      A.map (twistInr k).op (val a σ h) = A.map σ.op γ) :
    ∃ φ : (domain P r : SSet.{u}) ⟶ A, ∀ (d : ℕ) (x : ⦋d⦌ ⟶ ⦋2 * m + 1⦌) (hx) (c : A _⦋d⦌),
      Rel a r β γ x c → φ.app (op ⦋d⦌) ⟨stdSimplex.objEquiv.symm x, hx⟩ = c := by
  let φ : (domain P r : SSet.{u}) ⟶ A :=
    { app d := ↾fun x ↦ (exists_rel a r β γ (stdSimplex.objEquiv x.val) x.property).choose
      naturality d e f := by
        ext x
        obtain ⟨⟨d⟩⟩ := d
        obtain ⟨⟨e⟩⟩ := e
        exact rel_unique h₁ h₂ (exists_rel a r β γ _
          ((domain P r : SSet.{u}).map f x).property).choose_spec
          ((exists_rel a r β γ _ x.property).choose_spec.comp f.unop) }
  exact ⟨φ, fun d x hx c hc ↦ rel_unique h₁ h₂ (exists_rel a r β γ _ hx).choose_spec hc⟩

end

/-- Two maps from `domain P False` are equal if they agree on the first copy of `Δ[m]` and on the
simplices coming from `P`. -/
lemma domain_hom_ext {P : (Δ[m] : SSet.{u}).Subcomplex} {f g : (domain P False : SSet.{u}) ⟶ A}
    (h₁ : f.app _ ⟨_, twistInl_mem_domain P False⟩ = g.app _ ⟨_, twistInl_mem_domain P False⟩)
    (h₂ : ∀ (k : ℕ) (σ : ⦋k⦌ ⟶ ⦋m⦌) (_ : Mono σ) (h : stdSimplex.objEquiv.symm σ ∈ P.obj (op ⦋k⦌)),
      f.app _ ⟨_, twistMap_mem_domain False σ h⟩ = g.app _ ⟨_, twistMap_mem_domain False σ h⟩) :
    f = g := by
  have key {d e : ℕ} (y : ⦋d⦌ ⟶ ⦋e⦌) (x : ⦋e⦌ ⟶ ⦋2 * m + 1⦌) (hx)
      (h : f.app (op ⦋e⦌) ⟨stdSimplex.objEquiv.symm x, hx⟩ = g.app _ ⟨_, hx⟩) (hx') :
      f.app (op ⦋d⦌) ⟨stdSimplex.objEquiv.symm (y ≫ x), hx'⟩ = g.app _ ⟨_, hx'⟩ :=
    (NatTrans.naturality_apply f y.op ⟨_, hx⟩).trans
      ((congrArg (A.map y.op) h).trans (NatTrans.naturality_apply g y.op ⟨_, hx⟩).symm)
  ext ⟨⟨d⟩⟩ ⟨x, hx⟩
  obtain ⟨x, rfl⟩ := stdSimplex.objEquiv.symm.surjective x
  obtain ⟨k, σ, hσ, h, y, rfl⟩ | ⟨y, rfl⟩ | ⟨h, -⟩ := id hx
  · exact key y _ _ (h₂ k σ hσ h) hx
  · exact key y _ _ h₁ hx
  · exact h.elim

/-- The map to `twistedArrow A` given by a map `Δ[2 m + 1] ⟶ A`. -/
def ofMap (c : (Δ[2 * m + 1] : SSet.{u}) ⟶ A) : Δ[m] ⟶ twistedArrow A :=
  yonedaEquiv.symm (objEquiv.symm (yonedaEquiv c))

lemma ofMap_comp {B : SSet.{u}} (c : (Δ[2 * m + 1] : SSet.{u}) ⟶ A) (f : A ⟶ B) :
    ofMap (c ≫ f) = ofMap c ≫ map f := by
  apply yonedaEquiv.injective
  rw [yonedaEquiv_comp, ofMap, ofMap, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
    yonedaEquiv_comp]
  rfl

/-- Every map `Δ[m] ⟶ twistedArrow A` is given by a map `Δ[2 m + 1] ⟶ A`. The values of this map
on the two kinds of simplices which generate `domain P False` are as stated. -/
lemma exists_ofMap_eq (t : Δ[m] ⟶ twistedArrow A) : ∃ c, ofMap c = t ∧
    c.app _ (stdSimplex.objEquiv.symm (twistInl m)) = opObjEquiv ((left A).app _ (yonedaEquiv t)) ∧
    ∀ (k : ℕ) (σ : ⦋k⦌ ⟶ ⦋m⦌), c.app _ (stdSimplex.objEquiv.symm (twistMap σ)) =
      objEquiv (t.app _ (stdSimplex.objEquiv.symm σ)) := by
  let c : Δ[2 * m + 1] ⟶ A := yonedaEquiv.symm (objEquiv (yonedaEquiv t))
  have hc {k : ℕ} (x : ⦋k⦌ ⟶ ⦋2 * m + 1⦌) :
      c.app _ (stdSimplex.objEquiv.symm x) = A.map x.op (objEquiv (yonedaEquiv t)) :=
    yonedaEquiv_symm_app_objEquiv_symm _ _
  refine ⟨c, by simp [c, ofMap], (hc _).trans (left_app _).symm, fun k σ ↦ (hc _).trans ?_⟩
  rw [← objEquiv_map]
  refine congrArg objEquiv ?_
  refine (NatTrans.naturality_apply t σ.op (stdSimplex.objEquiv.symm (𝟙 _))).symm.trans ?_
  exact congrArg _ (congrArg stdSimplex.objEquiv.symm (Category.comp_id σ))

/-- Let `P` be a subcomplex of `Δ[m]` and let `a : P ⟶ twistedArrow A` be a map whose first
projection is the restriction of `b₁`, and whose second projection is that of `b₂` if `r` holds.
Then there is a map `domain P r ⟶ A` whose extensions to `Δ[2 m + 1]` give the extensions of `a`
with the prescribed projections. Its values on the first copy of `Δ[m]` and on the simplices coming
from `P` are the given ones. -/
theorem exists_domain_map {P : (Δ[m] : SSet.{u}).Subcomplex} (r : Prop)
    (a : (P : SSet.{u}) ⟶ twistedArrow A) (b₁ : Δ[m] ⟶ A.op) (b₂ : Δ[m] ⟶ A)
    (h₁ : a ≫ left A = P.ι ≫ b₁) (h₂ : r → a ≫ right A = P.ι ≫ b₂) :
    ∃ φ : (domain P r : SSet.{u}) ⟶ A,
      φ.app _ ⟨_, twistInl_mem_domain P r⟩ = opObjEquiv (yonedaEquiv b₁) ∧
      (∀ (k : ℕ) (σ : ⦋k⦌ ⟶ ⦋m⦌) (_ : Mono σ) (h : stdSimplex.objEquiv.symm σ ∈ P.obj (op ⦋k⦌)),
        φ.app _ ⟨_, twistMap_mem_domain r σ h⟩ = objEquiv (a.app _ ⟨_, h⟩)) ∧
      ∀ c : Δ[2 * m + 1] ⟶ A, (domain P r).ι ≫ c = φ →
        P.ι ≫ ofMap c = a ∧ ofMap c ≫ left A = b₁ ∧ (r → ofMap c ≫ right A = b₂) := by
  let β : A _⦋m⦌ := opObjEquiv (yonedaEquiv b₁)
  let γ : A _⦋m⦌ := yonedaEquiv b₂
  have hb₁ {k : ℕ} (σ : ⦋k⦌ ⟶ ⦋m⦌) :
      opObjEquiv (b₁.app _ (stdSimplex.objEquiv.symm σ)) = A.map (rev.map σ).op β := by
    refine (congrArg opObjEquiv ?_).trans (congrArg opObjEquiv
      (NatTrans.naturality_apply b₁ σ.op (stdSimplex.objEquiv.symm (𝟙 _))))
    exact congrArg _ (congrArg stdSimplex.objEquiv.symm (Category.comp_id σ).symm)
  have hb₂ {k : ℕ} (σ : ⦋k⦌ ⟶ ⦋m⦌) :
      b₂.app _ (stdSimplex.objEquiv.symm σ) = A.map σ.op γ := by
    refine Eq.trans ?_ (NatTrans.naturality_apply b₂ σ.op (stdSimplex.objEquiv.symm (𝟙 _)))
    exact congrArg _ (congrArg stdSimplex.objEquiv.symm (Category.comp_id σ).symm)
  obtain ⟨φ, hφ⟩ := exists_map (a := a) (β := β) (γ := γ) (r := r)
    (fun k σ h ↦ by
      rw [← hb₁]
      exact congr(opObjEquiv ($(h₁).app _ ⟨_, h⟩)))
    (fun hr k σ h ↦ by
      rw [← hb₂]
      exact congr($(h₂ hr).app _ ⟨_, h⟩))
  have hφ₁ : φ.app _ ⟨_, twistInl_mem_domain P r⟩ = β := by
    refine hφ _ _ _ _ ?_
    have := Rel.left (a := a) (r := r) (β := β) (γ := γ) (𝟙 _)
    rwa [Category.id_comp, op_id, Functor.map_id_apply] at this
  have hφ₂ (k : ℕ) (σ : ⦋k⦌ ⟶ ⦋m⦌) (hσ : Mono σ)
      (h : stdSimplex.objEquiv.symm σ ∈ P.obj (op ⦋k⦌)) :
      φ.app _ ⟨_, twistMap_mem_domain r σ h⟩ = val a σ h := by
    refine hφ _ _ _ _ ?_
    have := Rel.simplex (a := a) (r := r) (β := β) (γ := γ) σ hσ h (𝟙 _)
    rwa [Category.id_comp, op_id, Functor.map_id_apply] at this
  refine ⟨φ, hφ₁, hφ₂, fun c hc ↦ ?_⟩
  have hc' {d : ℕ} (x : ⦋d⦌ ⟶ ⦋2 * m + 1⦌) (hx) :
      A.map x.op (yonedaEquiv c) = φ.app (op ⦋d⦌) ⟨stdSimplex.objEquiv.symm x, hx⟩ := by
    refine Eq.trans ?_ congr(($hc).app (op ⦋d⦌) ⟨_, hx⟩)
    exact (NatTrans.naturality_apply c x.op _).symm.trans
      (congrArg _ (congrArg stdSimplex.objEquiv.symm (Category.comp_id x)))
  have hl {k : ℕ} (σ : ⦋k⦌ ⟶ ⦋m⦌) : objEquiv ((ofMap c).app _
      (stdSimplex.objEquiv.symm σ)) = A.map (twistMap σ).op (yonedaEquiv c) := rfl
  have hl₀ : objEquiv (yonedaEquiv (ofMap c)) = yonedaEquiv c := by
    rw [ofMap, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  refine ⟨?_, ?_, fun hr ↦ ?_⟩
  · ext ⟨⟨k⟩⟩ ⟨x, hx⟩
    obtain ⟨σ, rfl⟩ := stdSimplex.objEquiv.symm.surjective x
    refine objEquiv.injective ((hl σ).trans ?_)
    change _ = val a σ hx
    -- Factor `σ` through the inclusion of its image.
    obtain ⟨p, ρ, hρ, hρ'⟩ := stdSimplex.exists_strictMono
      (Finset.univ.image σ.toOrderHom) (Finset.univ_nonempty.image _)
    have : Mono ρ := mono_iff_injective.2 hρ.injective
    obtain ⟨s, rfl⟩ := exists_comp_eq_of_mono ρ σ fun k ↦
      (hρ' _).1 (Finset.mem_image_of_mem _ (Finset.mem_univ k))
    have hρP : stdSimplex.objEquiv.symm ρ ∈ P.obj (op ⦋p⦌) := by
      refine stdSimplex.face_le_of_mem (I := Finset.univ.image (s ≫ ρ).toOrderHom) hx
        (fun i hi ↦ ?_) _ ?_
      · obtain ⟨t, -, ht⟩ := Finset.mem_image.1 hi
        exact ⟨t, ht⟩
      · rw [stdSimplex.mem_face_iff]
        exact fun j ↦ (hρ' _).2 ⟨j, rfl⟩
    rw [val_comp a ρ hρP s hx, twistMap_comp, map_comp_op, ← hφ₂ p ρ this hρP]
    exact congrArg _ (hc' _ _)
  · refine yonedaEquiv.injective (opObjEquiv.injective ?_)
    refine Eq.trans ?_ ((hc' _ (twistInl_mem_domain P r)).trans hφ₁)
    exact congrArg (A.map (twistInl m).op) hl₀
  · refine yonedaEquiv.injective ?_
    have := Rel.right (a := a) (r := r) (β := β) (γ := γ) hr (𝟙 _)
    rw [Category.id_comp, op_id, Functor.map_id_apply] at this
    refine Eq.trans ?_ ((hc' _ (.inr (.inr ⟨hr, 𝟙 _, Category.id_comp _⟩))).trans (hφ _ _ _ _ this))
    exact congrArg (A.map (twistInr m).op) hl₀

end SSet.twistedArrow
