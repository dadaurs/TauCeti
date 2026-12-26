/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.Relative.Cech

/-!
# When does a prismatic Čech diagram separate vertices?

With no variables the presentation is initial and the Čech diagram is constant up to
isomorphism. For a nonempty family of variables, if the category has a relative prism
whose underlying ring is nontrivial, all simplex operators can be distinguished. In
particular the two coface maps out of degree zero differ.
-/

public noncomputable section

open CategoryTheory Limits

universe u v w

namespace TauCeti.Prism.Relative

variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A] [DeltaRing p A]
  {P : Prism p A} {R : Type v} [CommRing R] [Algebra A R] {σ : Type w} {s : σ → R}

/-- With no generators, every assignment of lifts is unique. -/
def Presentation.isInitial [IsEmpty σ] (C : Presentation P s) : IsInitial C.obj :=
  IsInitial.ofUniqueHom (fun _ ↦ C.desc fun i ↦ isEmptyElim i)
    fun _ _ ↦ C.hom_ext fun i ↦ isEmptyElim i

/-- The Čech diagram of an empty presentation is constant at the initial relative prism. -/
def CechDiagram.isoConstOfIsEmpty [IsEmpty σ] (X : CechDiagram P s) :
    X.nerve.cosimplicial ≅ (Functor.const SimplexCategory).obj X.base.obj :=
  NatIso.ofComponents (fun n ↦ (X.term n.len).isInitial.uniqueUpToIso X.base.isInitial)
    (fun {m _} _ ↦ (X.term m.len).isInitial.hom_ext _ _)

/-- The base prism represents the empty family over its reduction. -/
def emptyPresentation (P : Prism p A) (σ : Type) [IsEmpty σ] :
    Presentation P (isEmptyElim : σ → A ⧸ P.ideal) where
  obj := baseObject P
  gen i := isEmptyElim i
  bijective Y :=
    ⟨fun _ _ _ ↦ (baseIsInitial P).hom_ext _ _,
      fun _ ↦ ⟨(baseIsInitial P).to Y, funext fun i ↦ isEmptyElim i⟩⟩

/-- The Čech diagram over the reduction using no variables. -/
@[expose] def emptyDiagram (P : Prism p A) :
    CechDiagram P (isEmptyElim : Empty → A ⧸ P.ideal) where
  base := emptyPresentation P Empty
  term n := by
    have h : (fun i : Fin (n + 1) × Empty ↦ (isEmptyElim : Empty → A ⧸ P.ideal) i.2) =
        isEmptyElim := funext fun i ↦ isEmptyElim i.2
    rw [h]
    exact emptyPresentation P _

/-- Translation by the prism ideal identifies the fiber of reduction with the ideal
once a lift has been chosen. -/
def liftEquiv (Y : Relative.{u, v, w} P R) {r : R} (x : Y.Lifts r) :
    Y.Lifts r ≃ Y.D.prism.ideal where
  toFun y := ⟨y.val - x.val, Ideal.Quotient.eq.mp (y.property.symm.trans x.property)⟩
  invFun z := ⟨z.val + x.val, by
    rw [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr z.property, zero_add]
    exact x.property⟩
  left_inv y := Subtype.ext (sub_add_cancel _ _)
  right_inv z := Subtype.ext (add_sub_cancel_right _ _)

/-- The invertibility of the ideal ensures a second lift over every nonzero prism. -/
theorem nontrivial_lifts (Y : Relative.{u, v, w} P R) [Nontrivial Y.D] (r : R) :
    Nontrivial (Y.Lifts r) := by
  have : Nontrivial Y.D.prism.ideal := by
    rw [← not_subsingleton_iff_nontrivial]
    intro h
    exact one_ne_zero (eq_of_smul_eq_smul (M := Y.D) (α := Y.D.prism.ideal)
      fun _ ↦ h.elim _ _)
  exact (liftEquiv Y (Classical.arbitrary (Y.Lifts r))).nontrivial

/-- A nonempty set of generators gives distinct maps to any nonzero target. -/
theorem Presentation.nontrivial_hom [Nonempty σ] (C : Presentation P s)
    (Y : Relative.{u, v, max u w} P R) [Nontrivial Y.D] : Nontrivial (C.obj ⟶ Y) := by
  let _ : Inhabited σ := ⟨Classical.arbitrary _⟩
  have : Nontrivial (Y.Lifts (s default)) := nontrivial_lifts Y _
  exact (C.homEquiv Y).nontrivial

/-- A presentation with a generator is not initial if there is a nonzero target. -/
theorem Presentation.not_isInitial [Nonempty σ] (C : Presentation P s)
    (Y : Relative.{u, v, max u w} P R) [Nontrivial Y.D] : ¬Nonempty (IsInitial C.obj) := by
  rintro ⟨h⟩
  obtain ⟨f, g, hfg⟩ := (C.nontrivial_hom Y).exists_pair_ne
  exact hfg (h.hom_ext f g)

namespace CechDiagram

variable [Nonempty σ] (X : CechDiagram P s)
  (Y : Relative.{u, v, max u w} P R) [Nontrivial Y.D]

include Y in
/-- Distinct vertices of a repeated presentation give distinct inclusions. -/
theorem vertex_injective (n : ℕ) : Function.Injective (X.vertex (n := n)) := by
  obtain ⟨f, g, hfg⟩ := (X.base.nontrivial_hom Y).exists_pair_ne
  intro i j hij
  by_contra h
  let a : Fin (n + 1) → (X.base.obj ⟶ Y) := fun k ↦ if k = i then f else g
  have e := congrArg (fun m ↦ m ≫ X.desc a) hij
  rw [vertex_desc, vertex_desc] at e
  exact hfg (by simpa [a, Ne.symm h] using e)

include Y in
/-- Even arbitrary simplex operators can be recovered from the induced maps of prisms. -/
theorem faithful : X.nerve.cosimplicial.Faithful where
  map_injective {m n} α β h := by
    apply SimplexCategory.Hom.ext
    apply DFunLike.ext
    intro i
    apply X.vertex_injective Y n.len
    exact (X.nerve.ι_map α i).symm.trans
      ((congrArg (fun f ↦ X.nerve.ι i ≫ f) h).trans (X.nerve.ι_map β i))

include Y in
/-- In particular the two maps from degree zero to degree one are different. -/
theorem δ_zero_ne_δ_one :
    X.nerve.cosimplicial.δ (n := 0) 0 ≠ X.nerve.cosimplicial.δ 1 := by
  intro h
  exact (by decide : (0 : Fin 2) ≠ 1)
    (SimplexCategory.δ_injective ((X.faithful Y).map_injective h))

end CechDiagram

end TauCeti.Prism.Relative
