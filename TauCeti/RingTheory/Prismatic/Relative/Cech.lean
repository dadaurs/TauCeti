/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.CosimplicialObject.CechCoproduct
public import TauCeti.RingTheory.Prismatic.Relative.Presentation

/-!
# The affine prismatic Čech–Alexander diagram

Repeating a polynomial presentation gives the coproducts of its prismatic envelope.
Indeed, specifying lifts indexed by `Fin (n + 1) × σ` amounts to giving `n + 1` independent
choices of lifts of the original generators. The resulting cosimplicial object has a weakly
initial term in degree zero, and the associated cochain complex is independent of presentation
up to homotopy for every coefficient functor to a preadditive category.

This is the algebraic Čech construction of Bhatt and Scholze, *Prisms and prismatic
cohomology*, Constructions 4.17–4.18. We give the bounded-site version when `p` is nilpotent
in the affine algebra. Acyclicity for the flat topology is a separate issue.
-/

public noncomputable section

open CategoryTheory Limits MvPolynomial

universe u v w v' u'

namespace TauCeti.Prism.Relative

variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A] [DeltaRing p A]
  {P : Prism p A} {R : Type v} [CommRing R] [Algebra A R] {σ τ : Type w}
  {s : σ → R} {t : τ → R}

/-- Repeating the variables of a polynomial presentation still gives a presentation. -/
theorem surjective_aeval_repeat (hs : Function.Surjective (aeval (R := A) s)) (n : ℕ) :
    Function.Surjective (aeval (R := A) (fun i : Fin (n + 1) × σ ↦ s i.2)) := by
  intro r
  obtain ⟨z, rfl⟩ := hs r
  exact ⟨rename (Prod.mk 0) z, aeval_rename _ _ _⟩

/-- An envelope together with envelopes of the repeated presentations. -/
structure CechDiagram (P : Prism p A) (s : σ → R) where
  /-- The original weakly initial prism. -/
  base : Presentation P s
  /-- Envelopes obtained by repeating the generators. -/
  term (n : ℕ) : Presentation P (fun i : Fin (n + 1) × σ ↦ s i.2)

namespace CechDiagram

/-- Choose envelopes for all the terms of a polynomial presentation. -/
def ofSurjective (hP : P.IsOrientable) (hs : Function.Surjective (aeval (R := A) s)) :
    CechDiagram P s where
  base := (nonempty_presentation hP hs).some
  term n := (nonempty_presentation hP (surjective_aeval_repeat hs n)).some

/-- The presentation indexed by all elements of the algebra. -/
def canonical (hP : P.IsOrientable) (R : Type v) [CommRing R] [Algebra A R] :
    CechDiagram P (id : R → R) :=
  ofSurjective hP fun r ↦ ⟨X r, aeval_X id r⟩

variable (X : CechDiagram P s) (Y : CechDiagram P t)

/-- Include one copy of the envelope into a term. -/
@[expose] def vertex {n : ℕ} (i : Fin (n + 1)) : X.base.obj ⟶ (X.term n).obj :=
  X.base.desc fun k ↦ (X.term n).gen (i, k)

@[simp]
theorem mapLift_vertex {n : ℕ} (i : Fin (n + 1)) (k : σ) :
    mapLift (X.vertex i) (X.base.gen k) = (X.term n).gen (i, k) :=
  X.base.mapLift_desc _ k

/-- Assemble maps from the individual copies by extending the corresponding lifts. -/
@[expose] def desc {n : ℕ} {T : Relative.{u, v, max u w} P R}
    (f : Fin (n + 1) → (X.base.obj ⟶ T)) : (X.term n).obj ⟶ T :=
  (X.term n).desc fun i ↦ mapLift (f i.1) (X.base.gen i.2)

@[reassoc (attr := simp)]
theorem vertex_desc {n : ℕ} {T : Relative.{u, v, max u w} P R}
    (f : Fin (n + 1) → (X.base.obj ⟶ T)) (i : Fin (n + 1)) :
    X.vertex i ≫ X.desc f = f i := by
  apply X.base.hom_ext
  intro k
  rw [mapLift_comp, mapLift_vertex, desc, Presentation.mapLift_desc]

/-- Maps out of the repeated envelope agree if they agree on each copy. -/
theorem hom_ext {n : ℕ} {T : Relative.{u, v, max u w} P R} {f g : (X.term n).obj ⟶ T}
    (h : ∀ i, X.vertex i ≫ f = X.vertex i ≫ g) : f = g := by
  apply (X.term n).hom_ext
  rintro ⟨i, k⟩
  rw [← mapLift_vertex, ← mapLift_comp, h, mapLift_comp, mapLift_vertex]

/-- The repeated envelopes are the coproducts in the category of relative prisms. -/
@[expose] def nerve : CechCoproduct X.base.obj where
  obj n := (X.term n).obj
  ι := X.vertex
  isColimit _ := Cofan.IsColimit.mk _ (fun c ↦ X.desc c.inj)
    (fun c i ↦ X.vertex_desc c.inj i)
    (fun c _ h ↦ X.hom_ext fun i ↦ (h i).trans (X.vertex_desc c.inj i).symm)

/-- The reindexing of the generators under every cosimplicial operator. -/
@[simp]
theorem mapLift_map {m n : SimplexCategory} (α : m ⟶ n) (i : Fin (m.len + 1)) (k : σ) :
    mapLift (X.nerve.cosimplicial.map α) ((X.term m.len).gen (i, k)) =
      (X.term n.len).gen (α.toOrderHom i, k) := by
  let f : (X.term m.len).obj ⟶ (X.term n.len).obj := X.nerve.cosimplicial.map α
  have h : X.vertex i ≫ f = X.vertex (α.toOrderHom i) := X.nerve.ι_map α i
  change mapLift f _ = _
  rw [← mapLift_vertex, ← mapLift_comp, h, mapLift_vertex]

/-- The coproduct diagram on the bounded site when all the envelopes are bounded. -/
@[expose] def boundedNerve (h : X.base.obj.D.prism.IsBounded)
    (ht : ∀ n, (X.term n).obj.D.prism.IsBounded) :
    CechCoproduct (⟨X.base.obj, h⟩ : Bounded P R) :=
  X.nerve.fullSubcategory (bounded P R) h ht

/-- The bounded-site diagram over a ring with nilpotent `p`. -/
@[expose] def boundedNerveOfIsNilpotent (hp : IsNilpotent (p : R)) :
    CechCoproduct (⟨X.base.obj, bounded_of_isNilpotent _ hp⟩ : Bounded P R) :=
  X.boundedNerve (bounded_of_isNilpotent _ hp) fun _ ↦ bounded_of_isNilpotent _ hp

variable {D : Type u'} [Category.{v'} D] [Preadditive D]

/-- Independence of the chosen generators and envelopes for the alternating complexes. -/
def homotopyEquiv (F : Relative.{u, v, max u w} P R ⥤ D) :
    HomotopyEquiv (X.nerve.complex.obj F) (Y.nerve.complex.obj F) :=
  X.nerve.homotopyEquiv Y.nerve F (X.base.weaklyInitial _).some (Y.base.weaklyInitial _).some

/-- Independence for coefficient systems defined only on the bounded site, over an algebra
with nilpotent `p`. -/
def boundedHomotopyEquiv (hp : IsNilpotent (p : R)) (F : Bounded.{u, v, max u w} P R ⥤ D) :
    HomotopyEquiv ((X.boundedNerveOfIsNilpotent hp).complex.obj F)
      ((Y.boundedNerveOfIsNilpotent hp).complex.obj F) :=
  (X.boundedNerveOfIsNilpotent hp).homotopyEquiv (Y.boundedNerveOfIsNilpotent hp) F
    (X.base.weaklyInitial_bounded hp _).some (Y.base.weaklyInitial_bounded hp _).some

end CechDiagram

end TauCeti.Prism.Relative
