/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.StrictModel
public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.Unary
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.OverBase
import TauCeti.AlgebraicTopology.SimplicialNerve.HomotopicMorphisms
import TauCeti.AlgebraicTopology.SimplicialNerve.Quasicategory

/-!
# Components of coCartesian edges over inert maps

Let `f : X ⟶ Y` be a multilinear functor between sequences of quasicategories whose edge is
coCartesian over an inert map `α` of finite pointed sets. For every element `j` of the target there
is a unique element `i` with `α i = j`, and the component of `f` at `j` is a categorical equivalence
from the `i`-th member of `X` to the `j`-th member of `Y`.

## Main definitions

* `SSet.MultilinearOperators.unaryPart f j i`: the component of `f` at `j`, if `i` is the only
  element over `j`.

## Main results

* `SSet.MultilinearOperators.isCategoricalEquivalence_unaryPart_of_isCoCartesian`

## References

* J. Lurie, *Higher Algebra*, §2.1.1 and §4.8.1.
-/

public section

universe w' u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial TauCeti
  SimplicialCategory SimplicialNerve

namespace SSet.MultilinearOperators

open HomotopyCategory

variable {ι : Type w'} {K : ι → SSet.{u}} {P : SSet.{u} → Prop}

/-- The functor between members of sequences given by a component with only one variable. -/
@[expose]
def unaryPart {X Y : MultilinearOperators K P} (f : X ⟶ Y) (j : Fin Y.idx.len)
    (i : FinPointed.Hom.Over f.1 j) [_hs : Subsingleton (FinPointed.Hom.Over f.1 j)] :
    X.fam i.val ⟶ Y.fam j :=
  piObj.unarySection (fun i : FinPointed.Hom.Over f.1 j ↦ X.fam i.val) i ≫ functor f j

lemma proj_unaryPart {X Y : MultilinearOperators K P} (f : X ⟶ Y) (j : Fin Y.idx.len)
    (i : FinPointed.Hom.Over f.1 j) [Subsingleton (FinPointed.Hom.Over f.1 j)] :
    piObj.proj (fun i : FinPointed.Hom.Over f.1 j ↦ X.fam i.val) i ≫ unaryPart f j i =
      functor f j := by
  rw [unaryPart, ← Category.assoc, piObj.proj_unarySection, Category.id_comp]

/-- The component with one variable of the map between products given by a multilinear functor. -/
lemma tautological_map_proj {X Y : MultilinearOperators K P} (f : X ⟶ Y) (j : Fin Y.idx.len)
    (i : FinPointed.Hom.Over f.1 j) [Subsingleton (FinPointed.Hom.Over f.1 j)] :
    (tautological K P).toFunctor.map f ≫ piObj.proj Y.fam j =
      piObj.proj X.fam i.val ≫ unaryPart f j i := by
  rw [tautological_toFunctor_map_proj, ← proj_unaryPart f j i]
  rfl

/-- The components of a composite. -/
lemma functor_comp {X Y Z : MultilinearOperators K P} (f : X ⟶ Y) (g : Y ⟶ Z)
    (l : Fin Z.idx.len) : functor (f ≫ g) l =
      piObj.lift (fun j ↦ piObj.reindex (overIncl f.1 g.1 l j) (fun i ↦ X.fam i.val) ≫
        functor f j.val) ≫ functor g l :=
  ihomObj₀Equiv_multiComp (overIncl f.1 g.1 l) (fun i ↦ X.fam i.val) (fun j ↦ Y.fam j.val)
    (Z.fam l) (fun j ↦ (f.2 j.val).val) (g.2 l).val

private lemma unaryPart_comp {X Y Z : MultilinearOperators K P} (f : X ⟶ Y) (g : Y ⟶ Z)
    (l : Fin Z.idx.len) (j : FinPointed.Hom.Over g.1 l) (i : FinPointed.Hom.Over f.1 j.val)
    [Subsingleton (FinPointed.Hom.Over f.1 j.val)] [Subsingleton (FinPointed.Hom.Over g.1 l)]
    [hs : Subsingleton (FinPointed.Hom.Over (f.1 ≫ g.1) l)] :
    unaryPart (f ≫ g) l (overIncl f.1 g.1 l j i) (_hs := hs) =
      unaryPart f j.val i ≫ unaryPart g l j := by
  refine (congrArg (piObj.unarySection (fun i : FinPointed.Hom.Over (f.1 ≫ g.1) l ↦
    X.fam i.val) (overIncl f.1 g.1 l j i) ≫ ·) ((functor_comp f g l).trans
      (congrArg (_ ≫ ·) (proj_unaryPart g l j).symm))).trans ?_
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine Eq.trans ?_ (congrArg (fun k ↦ (piObj.unarySection (fun i : FinPointed.Hom.Over
    (f.1 ≫ g.1) l ↦ X.fam i.val) (overIncl f.1 g.1 l j i) ≫ piObj.reindex
      (overIncl f.1 g.1 l j) (fun i ↦ X.fam i.val) ≫ k) ≫ unaryPart g l j) 
        (proj_unaryPart f j.val i))
  rfl

private lemma equivalentFunctors_of_edge {X Y : MultilinearOperators K P} [IsColimitClass K P]
    {α : X.idx ⟶ Y.idx} {f g : ∀ j, (component X Y α j : SSet) _⦋0⦌}
    (e : Edge (X := mapping X Y) ⟨α, f⟩ ⟨α, g⟩) (j : Fin Y.idx.len) :
    EquivalentFunctors (ihomObj₀Equiv _ _ (f j).val) (ihomObj₀Equiv _ _ (g j).val) := by
  have : (Y.fam j).Quasicategory := IsColimitClass.quasicategory K (Y.prop j)
  obtain ⟨⟨β, x⟩, h₁, h₂⟩ := e
  obtain rfl : β = α := congrArg Sigma.fst h₁
  have h₁' := eq_of_heq (Sigma.mk.inj h₁).2
  have h₂' := eq_of_heq (Sigma.mk.inj h₂).2
  have h₃ := congrFun h₁' j
  have h₄ := congrFun h₂' j
  let e' : Edge (X := (component X Y β j : SSet)) (f j) (g j) := .mk (x j) h₃ h₄
  refine EquivalentFunctors.iff_exists_edge.2
    ⟨(e'.map (Subcomplex.ι _)).ofEq ((Equiv.symm_apply_apply _ _).symm)
      ((Equiv.symm_apply_apply _ _).symm), ?_⟩
  exact (Edge.isEquivalence_ofEq_iff _ _).2 ((Edge.isEquivalence_of_kanComplex e').map _)

/-- Homotopic morphisms have equivalent components. -/
private lemma equivalentFunctors_unaryPart [IsColimitClass K P] {X Y : MultilinearOperators K P}
    {f g : X ⟶ Y} (h : homMk (edgeMk f) = homMk (edgeMk g)) : ∃ hfg : f.1 = g.1,
      ∀ (j : Fin Y.idx.len) (i : FinPointed.Hom.Over f.1 j)
        (hs : Subsingleton (FinPointed.Hom.Over f.1 j))
        (hs' : Subsingleton (FinPointed.Hom.Over g.1 j)),
        EquivalentFunctors (unaryPart f j i) (unaryPart g j ⟨i.val, hfg ▸ i.property⟩) := by
  obtain ⟨e⟩ := homMk_edgeMk_eq_iff.1 h
  replace e := e.ofEq (homEquiv'_apply f) (homEquiv'_apply g)
  obtain ⟨α, f⟩ := f
  obtain ⟨β, g⟩ := g
  obtain rfl : α = β := by
    have h₁ := congrArg Sigma.fst e.src_eq
    have h₂ := congrArg Sigma.fst e.tgt_eq
    exact h₁.symm.trans h₂
  exact ⟨rfl, fun j i _ _ ↦ (equivalentFunctors_of_edge e j).comp_left _⟩

private lemma subsingleton_over_id (X : MultilinearOperators K P) (j : Fin X.idx.len) :
    Subsingleton (FinPointed.Hom.Over (𝟙 X : X ⟶ X).1 j) :=
  inferInstanceAs (Subsingleton (FinPointed.Hom.Over (𝟙 X.idx) j))

private lemma unaryPart_id {X : MultilinearOperators K P} (j : Fin X.idx.len) :
    unaryPart (𝟙 X) j (⟨j, rfl⟩ : FinPointed.Hom.Over (𝟙 X.idx) j)
      (_hs := subsingleton_over_id X j) = 𝟙 _ := by
  have := subsingleton_over_id X j
  refine (congrArg (_ ≫ ·) (ihomObj₀Equiv_projSimplex
    (fun i : FinPointed.Hom.Over (𝟙 X.idx) j ↦ X.fam i.val) ⟨j, rfl⟩)).trans ?_
  exact piObj.unarySection_proj _ _

private lemma equivalentFunctors_unaryPart_comp [IsColimitClass K P]
    {X Y : MultilinearOperators K P} {h : X ⟶ Y} {k : Y ⟶ X}
    (hh : homMk (edgeMk (h ≫ k)) = homMk (edgeMk (𝟙 X))) {i : Fin X.idx.len} {j : Fin Y.idx.len}
    (hi : h.1.toFun i.succ = j.succ) (hj : k.1.toFun j.succ = i.succ)
    [Subsingleton (FinPointed.Hom.Over h.1 j)] [Subsingleton (FinPointed.Hom.Over k.1 i)] :
    EquivalentFunctors (unaryPart h j ⟨i, hi⟩ ≫ unaryPart k i ⟨j, hj⟩) (𝟙 _) := by
  obtain ⟨h₁, h₂⟩ := equivalentFunctors_unaryPart hh
  have : Subsingleton (FinPointed.Hom.Over (h.1 ≫ k.1) i) := by
    have h₁ : h.1 ≫ k.1 = 𝟙 _ := h₁
    rw [h₁]
    infer_instance
  have h₃ := h₂ i ⟨i, (congrArg _ hi).trans hj⟩ this (subsingleton_over_id X i)
  exact ((EquivalentFunctors.of_eq (unaryPart_comp h k i ⟨j, hj⟩ ⟨i, hi⟩).symm).trans h₃).trans
    (.of_eq (unaryPart_id i))

/-- Over an inert map there is one element in each fibre. -/
lemma subsingleton_over_of_isInert {m n : FinPointed.{u}} {α : m ⟶ n} (hα : α.IsInert)
    (j : Fin n.len) : Subsingleton (FinPointed.Hom.Over α j) :=
  ⟨fun i i' ↦ Subtype.ext (hα.eq_of_toFun_succ_eq i.property i'.property)⟩

lemma nonempty_over_of_isInert {m n : FinPointed.{u}} {α : m ⟶ n} (hα : α.IsInert)
    (j : Fin n.len) : Nonempty (FinPointed.Hom.Over α j) := by
  obtain ⟨i, hi, -⟩ := hα.existsUnique (Fin.succ_ne_zero j)
  obtain ⟨i, rfl⟩ := FinPointed.exists_eq_succ_of_toFun_ne_zero (g := α)
    (hi ▸ Fin.succ_ne_zero j)
  exact ⟨⟨i, hi⟩⟩

/-- **Components of coCartesian edges over inert maps.** -/
theorem isCategoricalEquivalence_unaryPart_of_isCoCartesian [IsColimitClass K P]
    {X Y : MultilinearOperators K P} {g : X ⟶ Y} (hi : g.1.IsInert)
    (hg : (edgeMk g).IsCoCartesian (projection (toFinPointed K P))) (j : Fin Y.idx.len)
    (i : FinPointed.Hom.Over g.1 j) [Subsingleton (FinPointed.Hom.Over g.1 j)] :
    QCat.IsCategoricalEquivalence
      (X := ⟨X.fam i.val, IsColimitClass.quasicategory K (X.prop i.val)⟩)
      (Y := ⟨Y.fam j, IsColimitClass.quasicategory K (Y.prop j)⟩)
        (ObjectProperty.homMk (unaryPart g j i)) := by
  have hs := subsingleton_over_of_isInert hi
  let v j := (nonempty_over_of_isInert hi j).some
  let Y' : MultilinearOperators K P := ⟨Y.idx, fun j ↦ X.fam (v j).val, fun j ↦ X.prop _⟩
  let g' : X ⟶ Y' := ⟨g.1, fun j ↦ ⟨projSimplex (fun i : FinPointed.Hom.Over g.1 j ↦ X.fam i.val)
    (v j) _, projSimplex_mem _ _ _⟩⟩
  have hg'' (j) : functor g' j = piObj.proj (fun i : FinPointed.Hom.Over g.1 j ↦ X.fam i.val)
    (v j) := ihomObj₀Equiv_projSimplex _ _
  have hg' : IsUniversal g' := fun j ↦ by
    rw [hg'']
    exact isLocalEquivalence_proj (fun i : FinPointed.Hom.Over g.1 j ↦ X.fam i.val) (v j) K
  let q := projection (toFinPointed K P)
  have := quasicategory_of_innerFibration q
  have c₁ := (isCoCartesian_edgeMk g' hg').isStronglyCocartesian_homMk
    (f := (toFinPointed K P).map g) (projection_app_edgeMk_edge (toFinPointed K P) g')
  have c₂ := hg.isStronglyCocartesian_homMk
    (f := (toFinPointed K P).map g) (projection_app_edgeMk_edge (toFinPointed K P) g)
  let r := Functor.IsCocartesian.codomainUniqueUpToIso (HomotopyCategory.toBase q)
    ((toFinPointed K P).map g) (homMk (edgeMk g')) (homMk (edgeMk g))
  have hr : homMk (edgeMk g') ≫ r.hom = homMk (edgeMk g) :=
    Functor.IsCocartesian.fac (HomotopyCategory.toBase q) ((toFinPointed K P).map g) _
      (homMk (edgeMk g))
  obtain ⟨h, hh⟩ : ∃ h : Y' ⟶ Y, homMk (edgeMk h) = r.hom := by
    obtain ⟨e, he⟩ := homMk_surjective r.hom
    obtain ⟨h, rfl⟩ := edgeMk_surjective e
    exact ⟨h, he⟩
  obtain ⟨k, hk⟩ : ∃ k : Y ⟶ Y', homMk (edgeMk k) = r.inv := by
    obtain ⟨e, he⟩ := homMk_surjective r.inv
    obtain ⟨h, rfl⟩ := edgeMk_surjective e
    exact ⟨h, he⟩
  have h₁ : homMk (edgeMk (g' ≫ h)) = homMk (edgeMk g) := by
    rw [← homMk_edgeMk_comp, hh, hr]
  have h₂ : homMk (edgeMk (h ≫ k)) = homMk (edgeMk (𝟙 Y')) := by
    rw [← homMk_edgeMk_comp, hh, hk, r.hom_inv_id, homMk_edgeMk_id]
  have h₃ : homMk (edgeMk (k ≫ h)) = homMk (edgeMk (𝟙 Y)) := by
    rw [← homMk_edgeMk_comp, hh, hk, r.inv_hom_id, homMk_edgeMk_id]
  obtain ⟨h₄, h₅⟩ := equivalentFunctors_unaryPart h₁
  have hh' (j : Fin Y.idx.len) : h.1.toFun j.succ = j.succ := by
    have h₆ : g.1.toFun (v j).val.succ = j.succ := (v j).property
    exact (congrArg h.1.toFun h₆).symm.trans
      ((congrArg (fun α : X.idx ⟶ Y.idx ↦ α.toFun (v j).val.succ) h₄).trans h₆)
  have hk' (j : Fin Y.idx.len) : k.1.toFun j.succ = j.succ := by
    obtain ⟨h₆, -⟩ := equivalentFunctors_unaryPart h₂
    exact (congrArg k.1.toFun (hh' j)).symm.trans
      (congrArg (fun α : Y.idx ⟶ Y.idx ↦ α.toFun j.succ) h₆)
  have hs₁ (j : Fin Y.idx.len) : Subsingleton (FinPointed.Hom.Over h.1 j) :=
    ⟨fun i i' ↦ Subtype.ext (Fin.succ_injective _ (((hh' _).symm.trans i.property).trans
      ((hh' _).symm.trans i'.property).symm))⟩
  have hs₂ (j : Fin Y.idx.len) : Subsingleton (FinPointed.Hom.Over k.1 j) :=
    ⟨fun i i' ↦ Subtype.ext (Fin.succ_injective _ (((hk' _).symm.trans i.property).trans
      ((hk' _).symm.trans i'.property).symm))⟩
  have h₆ := equivalentFunctors_unaryPart_comp h₂ (hh' j) (hk' j)
  have h₇ := equivalentFunctors_unaryPart_comp h₃ (hk' j) (hh' j)
  have (j : Fin Y.idx.len) : (Y.fam j).Quasicategory := IsColimitClass.quasicategory K (Y.prop j)
  have (j : Fin X.idx.len) : (X.fam j).Quasicategory := IsColimitClass.quasicategory K (X.prop j)
  obtain ⟨e₁, he₁⟩ := EquivalentFunctors.iff_exists_edge.1 h₆
  obtain ⟨e₂, he₂⟩ := EquivalentFunctors.iff_exists_edge.1 h₇
  have h₈ : QCat.IsCategoricalEquivalence (X := ⟨X.fam (v j).val, inferInstance⟩)
      (Y := ⟨Y.fam j, inferInstance⟩) (ObjectProperty.homMk (unaryPart h j ⟨j, hh' j⟩)) :=
    QCat.isCategoricalEquivalence_of_isEquivalence_comp
      (ObjectProperty.homMk (unaryPart k j ⟨j, hk' j⟩)) he₁ he₂
  obtain rfl : i = v j := Subsingleton.elim _ _
  have : Subsingleton (FinPointed.Hom.Over (g'.1 ≫ h.1) j) := by
    have h₉ : g'.1 ≫ h.1 = g.1 := h₄
    rw [h₉]
    infer_instance
  have h₉ := h₅ j ⟨(v j).val, (congrArg _ (v j).property).trans (hh' j)⟩ this (hs j)
  have h₁₀ : unaryPart g' j (v j) = 𝟙 _ :=
    (congrArg (_ ≫ ·) (hg'' j)).trans (piObj.unarySection_proj _ _)
  have h₁₁ := unaryPart_comp g' h j ⟨j, hh' j⟩ (v j)
  rw [h₁₀, Category.id_comp] at h₁₁
  obtain ⟨e₃, he₃⟩ := EquivalentFunctors.iff_exists_edge.1
    ((EquivalentFunctors.of_eq h₁₁.symm).trans h₉)
  exact h₈.of_isEquivalence e₃ he₃

end SSet.MultilinearOperators

end
