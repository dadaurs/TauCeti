/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.InitialVertex
public import TauCeti.AlgebraicTopology.SimplicialSet.TwistedArrow.Basic
import TauCeti.AlgebraicTopology.SimplicialSet.TwistedArrow.InitialVertex

/-!
# The two representable restrictions of the twisted arrow simplicial set

The simplicial sets `twistedArrow A.op` and `twistedArrow A` are isomorphic, by an isomorphism which
exchanges the two projections (`SSet.twistedArrow.opIso`). Hence for a vertex `a` of a
quasicategory `A`, the identity of `a` is an initial vertex of the restrictions of `twistedArrow A`
both to `{a} × A` and to `Aᵒᵖ × {a}` (`SSet.twistedArrow.isInitialVertex_of_isPullback_left`,
`SSet.twistedArrow.isInitialVertex_of_isPullback_right`). These restrictions are the functors
corepresented by `a` on `A` and on `Aᵒᵖ`.
-/

public section

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SimplexCategory

namespace SimplexCategory

lemma rev_map_twistMap {n m : ℕ} (f : ⦋n⦌ ⟶ ⦋m⦌) : rev.map (twistMap f) = twistMap f := by
  have hl {n : ℕ} (i : Fin (n + 1)) : (twistLeft i).rev = twistRight i :=
    Fin.ext (by simp only [twistLeft, twistRight, Fin.val_rev]; omega)
  have hr {n : ℕ} (i : Fin (n + 1)) : (twistRight i).rev = twistLeft i :=
    Fin.ext (by simp only [twistLeft, twistRight, Fin.val_rev]; omega)
  ext k : 3
  change ((twistMap f).toOrderHom k.rev).rev = (twistMap f).toOrderHom k
  obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ := eq_twistLeft_or_eq_twistRight k
  · rw [hl, twistMap_twistRight, hr, twistMap_twistLeft]
  · rw [hr, twistMap_twistLeft, hl, twistMap_twistRight]

lemma rev_map_twistInl (n : ℕ) : rev.map (twistInl n) = twistInr n := by
  ext k : 3
  refine (rev_map_apply (twistInl n) k).trans ?_
  rw [twistInl_apply, twistInr_apply]
  exact Fin.ext (by simp only [twistLeft, twistRight, Fin.val_rev]; omega)

lemma rev_map_twistInr (n : ℕ) : rev.map (twistInr n) = twistInl n := by
  ext k : 3
  refine (rev_map_apply (twistInr n) k).trans ?_
  rw [twistInl_apply, twistInr_apply]
  exact Fin.ext (by simp only [twistLeft, twistRight, Fin.val_rev]; omega)

end SimplexCategory

namespace SSet.twistedArrow

variable (A : SSet.{u})

/-- The twisted arrow simplicial sets of `A` and of its opposite are isomorphic. -/
def opIso : twistedArrow A.op ≅ twistedArrow A :=
  NatIso.ofComponents (fun _ ↦ Equiv.toIso opObjEquiv) fun {n m} f ↦ by
    ext x
    obtain ⟨⟨n⟩⟩ := n
    obtain ⟨⟨m⟩⟩ := m
    change A.map (rev.map (twistMap f.unop)).op (opObjEquiv x) =
      A.map (twistMap f.unop).op (opObjEquiv x)
    rw [rev_map_twistMap]

variable {A} in
lemma objEquiv_opIso_hom_app {n : ℕ} (x : (twistedArrow A.op) _⦋n⦌) :
    objEquiv ((opIso A).hom.app _ x) = opObjEquiv (objEquiv x) := (rfl)

@[reassoc (attr := simp)]
lemma opIso_hom_left : (opIso A).hom ≫ left A = right A.op := by
  ext n x
  obtain ⟨⟨n⟩⟩ := n
  change opObjEquiv.symm (A.map (twistInl n).op (opObjEquiv x)) =
    opObjEquiv.symm (A.map (rev.map (twistInr n)).op (opObjEquiv x))
  rw [rev_map_twistInr]

variable {A} in
lemma right_app_opIso_hom_app {n : ℕ} (x : (twistedArrow A.op) _⦋n⦌) :
    (right A).app _ ((opIso A).hom.app _ x) = opObjEquiv (opObjEquiv ((left A.op).app _ x)) := by
  change A.map (twistInr n).op (opObjEquiv x) =
    A.map (rev.map (twistInl n)).op (opObjEquiv x)
  rw [rev_map_twistInl]

variable {A}

/-- The identity of `a` is an initial vertex of the restriction of `twistedArrow A` to `{a} × A`. -/
theorem isInitialVertex_of_isPullback_left [Quasicategory A] {a : A _⦋0⦌} {E : SSet.{u}}
    {g : E ⟶ twistedArrow A} {q : E ⟶ A}
    (sq : IsPullback g q (proj A) (lift (const (opObjEquiv.symm a)) (𝟙 A))) {e : E _⦋0⦌}
    (he : objEquiv (g.app _ e) = A.σ 0 a) : E.IsInitialVertex e := by
  rw [isInitialVertex_iff]
  intro n s hs
  have h := sq.w =≫ fst _ _
  simp only [Category.assoc, lift_fst, comp_const] at h
  obtain ⟨t, ht, ht'⟩ := exists_ext_boundary a (s ≫ g) (by rw [Category.assoc, h, comp_const])
    ((congrArg (fun x ↦ objEquiv (g.app _ x)) hs).trans he)
  refine ⟨sq.lift t (t ≫ right A) ?_, sq.hom_ext ?_ ?_⟩
  · ext1 <;> simp [ht', comp_const]
  · rw [Category.assoc, sq.lift_fst, ht]
  · rw [Category.assoc, sq.lift_snd, reassoc_of% ht]
    have h := sq.w =≫ snd _ _
    simp only [Category.assoc, lift_snd, Category.comp_id] at h
    rw [h]

/-- The identity of `a` is an initial vertex of the restriction of `twistedArrow A` to
`Aᵒᵖ × {a}`. -/
theorem isInitialVertex_of_isPullback_right [Quasicategory A] {a : A _⦋0⦌} {E : SSet.{u}}
    {g : E ⟶ twistedArrow A} {q : E ⟶ A.op}
    (sq : IsPullback g q (proj A) (lift (𝟙 A.op) (const a))) {e : E _⦋0⦌}
    (he : objEquiv (g.app _ e) = A.σ 0 a) : E.IsInitialVertex e := by
  let o : A ≅ A.op.op := (opFunctorCompOpFunctorIso.app A).symm
  let σ : A.op ⊗ A ≅ A.op.op ⊗ A.op :=
    { hom := lift (snd _ _ ≫ o.hom) (fst _ _)
      inv := lift (snd _ _) (fst _ _ ≫ o.inv) }
  have hr : right A ≫ o.hom = (opIso A).inv ≫ left A.op := by
    rw [Iso.eq_inv_comp]
    ext n x
    obtain ⟨⟨n⟩⟩ := n
    exact right_app_opIso_hom_app x
  have hl : left A = (opIso A).inv ≫ right A.op := by rw [Iso.eq_inv_comp, opIso_hom_left]
  have ha : o.hom.app _ a = opObjEquiv.symm (opObjEquiv.symm a) := rfl
  refine isInitialVertex_of_isPullback_left (A := A.op) (a := opObjEquiv.symm a)
    (g := g ≫ (opIso A).inv) (q := q) ?_ ?_
  · refine sq.of_iso (Iso.refl _) (opIso A).symm (Iso.refl _) σ (by simp) (by simp) ?_ ?_
    · ext1
      · simp [σ, hr]
      · simp [σ, hl]
    · ext1
      · simp only [σ, Category.assoc, lift_fst, lift_snd_assoc, const_comp, ha, comp_const]
      · simp [σ]
  · have h : A.op.σ 0 (opObjEquiv.symm a) = opObjEquiv.symm (A.σ 0 a) := op_σ A 0 _
    rw [h, ← he]
    rfl

end SSet.twistedArrow
