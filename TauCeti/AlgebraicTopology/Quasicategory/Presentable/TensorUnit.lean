/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.PresentableTensor
public import TauCeti.AlgebraicTopology.Quasicategory.SmallSpaces.Extension
import TauCeti.AlgebraicTopology.Quasicategory.CategoricalEquivalence.Presentable
import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.SmallColimit
import TauCeti.AlgebraicTopology.Quasicategory.SmallSpaces.Compact
import TauCeti.AlgebraicTopology.Quasicategory.SmallSpaces.Density
import TauCeti.AlgebraicTopology.Quasicategory.SmallSpaces.Total
import TauCeti.AlgebraicTopology.Quasicategory.SmallSpaces.UniversalProperty
import TauCeti.AlgebraicTopology.SimplicialSet.WeaklyContractible

/-!
# The unit of the tensor product of presentable quasicategories

The tensor product of the empty family of presentable quasicategories is the quasicategory `Ani` of
spaces, with the vertex given by the point: for every locally small quasicategory `D` with small
colimits, evaluation at the point is a categorical equivalence `Fun^L(Ani, D) ⟶ D`. Moreover `Ani`
is `κ`-presentable and the point is `κ`-compact for every regular cardinal `κ`. Hence `Ani` is the
unit for the tensor product of `κ`-presentable quasicategories.

## Main results

* `SSet.smallSpaces.cardinalPresentableObjects`: `Ani` is `κ`-presentable for every regular `κ`.
* `SSet.smallSpaces.exists_isPresentableTensor_const`: the universal property of the point.
* `SSet.IsPresentableTensor.exists_isCategoricalEquivalence_smallSpaces`: every tensor product of
  the empty family is equivalent to `Ani`.

## References

* J. Lurie, *Higher Algebra*, Example 4.8.1.20.
-/

public section

universe w u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite Simplicial

namespace SSet

open QCat ColimitSketch

/-- For the empty family of sketches there are no distinguished cocones. -/
private lemma isUniversal_pi_of_isEmpty {J : Type} [IsEmpty J] {ι : Type*} {K : ι → SSet.{u}}
    (X : J → ColimitSketch K) {P : ObjectProperty QCat.{u}} {B : SSet.{u}}
    {m : piObj (fun j ↦ (X j).carrier) ⟶ B}
    (h : IsUniversal (X := .discrete K (piObj fun j ↦ (X j).carrier)) P m) :
    IsUniversal (X := .pi X) P m := by
  have key {A : SSet.{u}} {r r' : ∀ i, (join (K i) Δ[0] ⟶ A) → Prop} (hr : r = r') {m : A ⟶ B}
      (h : IsUniversal (X := ⟨A, r⟩) P m) : IsUniversal (X := ⟨A, r'⟩) P m := by
    subst hr
    exact h
  refine key (funext fun i ↦ funext fun φ ↦ propext ⟨fun h ↦ h.elim, ?_⟩) h
  rintro ⟨j, -⟩
  exact isEmptyElim j

namespace smallSpaces

/-- A vertex `x` of the quasicategory of spaces *generates* it if every property of spaces which
holds for `x` and is closed under `κ`-small colimits holds for the spaces with fewer than `κ`
nondegenerate simplices, for all `κ`. -/
@[expose] def IsGeneratingPoint (x : smallSpaces.{w} _⦋0⦌) : Prop :=
  ∀ ⦃κ : Cardinal.{w}⦄ (y : smallSpaces.{w} _⦋0⦌),
    HasCardinalLT ((fibration (const y : Δ[0] ⟶ smallSpaces.{w})).total : SSet).N κ →
    ∀ Q : smallSpaces.{w} _⦋0⦌ → Prop, Q x →
      (∀ ⦃K : SSet.{w + 1}⦄, HasCardinalLT K.N κ → ∀ (p : K ⟶ smallSpaces.{w})
        (c : (coslice p) _⦋0⦌), (∀ k, Q (p.app _ k)) → coslice.IsColimit p c →
          Q ((coslice.π p).app _ c)) → Q y

section

variable (A : SSet.{w + 1}) [∀ n, Unique (A.obj n)]

private lemma small_sigma : Small.{w} (Σ n : ℕ, A _⦋n⦌) :=
  small_of_injective (f := fun x : (Σ n : ℕ, A _⦋n⦌) ↦ x.1) fun x y h ↦ by
    obtain ⟨n, x⟩ := x
    obtain ⟨m, y⟩ := y
    obtain rfl : n = m := h
    rw [Subsingleton.elim x y]

omit [∀ n, Unique (A.obj n)] in
private lemma nonempty_isTerminal (h : ∀ n, Nonempty (Unique (A.obj n))) :
    Nonempty (IsTerminal A) := by
  have := fun n ↦ (h n).some
  exact ⟨.ofUniqueHom (fun X ↦
    { app n := ↾fun _ ↦ default
      naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ ↦ Subsingleton.elim _ _ })
    fun X f ↦ NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun _ ↦
      Subsingleton.elim _ _)⟩

omit [∀ n, Unique (A.obj n)] in
private lemma isCategoricalEquivalence_evalAt (hA : IsTerminal A.op) (a : A.op _⦋0⦌) :
    IsCategoricalEquivalence (X := (⟨presheaves A, inferInstance⟩ : QCat.{w + 1}))
      (Y := ⟨smallSpaces.{w}, inferInstance⟩)
        (ObjectProperty.homMk (evalAt a smallSpaces.{w})) := by
  have h := isIso_evalAt_of_isTerminal hA a smallSpaces.{w}
  have : IsIso (ObjectProperty.homMk (evalAt a smallSpaces.{w}) :
      (⟨presheaves A, inferInstance⟩ : QCat.{w + 1}) ⟶ ⟨smallSpaces.{w}, inferInstance⟩) :=
    ⟨ObjectProperty.homMk (inv (evalAt a smallSpaces.{w})),
      ObjectProperty.hom_ext _ (IsIso.hom_inv_id (evalAt a smallSpaces.{w})),
      ObjectProperty.hom_ext _ (IsIso.inv_hom_id (evalAt a smallSpaces.{w}))⟩
  exact .of_isIso _

private lemma isGeneratingPoint [Quasicategory A] (hA : IsTerminal A.op) :
    IsGeneratingPoint ((evalAt (opObjEquiv.symm default) smallSpaces.{w}).app _
      ((yonedaEmbedding A).app _ (default : A _⦋0⦌))) := by
  intro κ y hy Q hQ hQ'
  have := small_sigma A
  -- Write the space as the colimit of a constant diagram with value the point.
  let a : A.op _⦋0⦌ := opObjEquiv.symm default
  let f : A.op ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from _
  have hf : f ≫ const y = (const y : A.op ⟶ smallSpaces.{w}) := comp_const _ _
  have : IsIso f := isIso_of_isTerminal hA stdSimplex.isTerminalObj₀ f
  have := (isPullback_totalMap f (const y) hf).isIso_fst_of_isIso
  obtain ⟨c, _, hc, h'⟩ := yonedaEmbedding.exists_isColimit_of_total (const y : A.op ⟶ _)
  have hc' := (coslice.isColimit_iff_forall_evalAt
    (fun _ ↦ (smallSpaces.exists_isColimit _).imp fun _ h ↦ h.1) c).1 hc a
  have := hQ' (by
    rw [hasCardinalLT_N_op_iff, hasCardinalLT_N_iff_of_iso (asIso (totalMap f (const y) hf))]
    exact hy) _ _ (fun k ↦ by
      rw [NatTrans.comp_app_apply, NatTrans.comp_app_apply,
        Subsingleton.elim ((twistedArrow.opProj (A := A) (fibration (const y)).proj).app _ k)
          default]
      exact hQ) hc'
  have h₀ : (evalAt a smallSpaces.{w}).app _ ((ihomObj₀Equiv A.op smallSpaces.{w}).symm
      (const y)) = y := by
    rw [evalAt_app_ihomObj₀Equiv_symm]
    simp [SSet.const]
  rwa [← NatTrans.comp_app_apply, coslice.map_π, NatTrans.comp_app_apply, h', h₀] at this

private lemma exists_isUniversal_const [Quasicategory A] (hA : IsTerminal A)
    (hA' : IsTerminal A.op) (hA'' : IsTerminal (twistedArrow A)) : ∃ x : smallSpaces.{w} _⦋0⦌,
      IsIso (fibration (const x : Δ[0] ⟶ smallSpaces.{w})).proj ∧
        (∀ κ : Cardinal.{w}, IsCardinalCompact x κ) ∧ IsGeneratingPoint x ∧
          IsUniversal (X := .discrete smallShape.{w, w + 1} A) cocompleteObjects.{w}
            (const x : A ⟶ smallSpaces.{w}) := by
  have := small_sigma A
  let a : A _⦋0⦌ := default
  let e : (⟨presheaves A, inferInstance⟩ : QCat.{w + 1}) ⟶ ⟨smallSpaces.{w}, inferInstance⟩ :=
    ObjectProperty.homMk (evalAt (opObjEquiv.symm a) smallSpaces.{w})
  have he : IsCategoricalEquivalence e := isCategoricalEquivalence_evalAt A hA' _
  let m : A ⟶ smallSpaces.{w} := yonedaEmbedding A ≫ evalAt (opObjEquiv.symm a) smallSpaces.{w}
  have hm : m = const (m.app _ a) := by
    rw [← const_comp, hA.hom_ext (const a) (𝟙 A), Category.id_comp]
  refine ⟨m.app _ a, ?_, fun κ ↦ ?_, isGeneratingPoint A hA', ?_⟩
  · have h₁ : (const a ≫ lift (const (opObjEquiv.symm a)) (𝟙 A)) ≫ homFunctor A =
        (const (m.app _ a) : Δ[0] ⟶ smallSpaces.{w}) := by
      rw [Category.assoc, ← yonedaEmbedding.comp_evalAt, const_comp]
    have h₂ : IsIso (twistedArrow.proj A) := isIso_of_isTerminal hA''
      (IsTerminal.ofUniqueHom (fun X ↦ lift (hA'.from X) (hA.from X)) fun X f ↦
        CartesianMonoidalCategory.hom_ext _ _ (hA'.hom_ext _ _) (hA.hom_ext _ _)) _
    have h₃ : IsIso (fibration (homFunctor A)).proj := by
      rw [← homFunctorIso_hom_proj] at h₂
      exact IsIso.of_isIso_comp_left (homFunctorIso A).hom _
    exact (MorphismProperty.isomorphisms SSet).of_isPullback
      (isPullback_totalMap _ _ h₁) h₃
  · exact (he.isCardinalCompact_iff ((yonedaEmbedding A).app _ a) κ).2
      (yonedaEmbedding.isCardinalCompact a κ)
  · rw [← hm]
    exact (yonedaEmbedding.isUniversal A (Q := cocompleteObjects.{w}) fun D hD ↦ hD.2).comp
      (B := ⟨presheaves A, inferInstance⟩) he

end

/-- **The quasicategory of spaces is the unit.** There is a vertex `x` of the quasicategory of
spaces, given by the point, which is `κ`-compact for every `κ` and exhibits the quasicategory of
spaces as the tensor product of the empty family: evaluation at `x` is a categorical equivalence
from the small colimit preserving functors `smallSpaces ⟶ D` to `D`, for every locally small
quasicategory `D` with small colimits. Moreover small spaces are generated by `x` under colimits of
their size. -/
theorem exists_isPresentableTensor_const : ∃ x : smallSpaces.{w} _⦋0⦌,
    IsIso (fibration (const x : Δ[0] ⟶ smallSpaces.{w})).proj ∧
      (∀ κ : Cardinal.{w}, IsCardinalCompact x κ) ∧ IsGeneratingPoint x ∧
        ∀ C : Empty → SSet.{w + 1},
          IsPresentableTensor C (const x : piObj C ⟶ smallSpaces.{w}) := by
  let C : Empty → SSet.{w + 1} := isEmptyElim
  have hC (n) : Unique ((piObj C).obj n) := inferInstanceAs (Unique (∀ j : Empty, (C j).obj n))
  have : ∀ j, Quasicategory (C j) := isEmptyElim
  obtain ⟨h₁⟩ := nonempty_isTerminal (piObj C) fun n ↦ ⟨hC n⟩
  obtain ⟨h₂⟩ := nonempty_isTerminal (piObj C).op fun n ↦
    ⟨inferInstanceAs (Unique ((piObj C).obj _))⟩
  obtain ⟨h₃⟩ := nonempty_isTerminal (twistedArrow (piObj C)) fun n ↦
    ⟨inferInstanceAs (Unique ((piObj C).obj _))⟩
  obtain ⟨x, hx, hx', hx'', h⟩ := exists_isUniversal_const (piObj C) h₁ h₂ h₃
  refine ⟨x, hx, hx', hx'', fun C' ↦ ?_⟩
  obtain rfl : C = C' := Subsingleton.elim _ _
  exact isUniversal_pi_of_isEmpty (fun j ↦ .ofSSet smallShape.{w, w + 1} (C j)) h

/-- The quasicategory of spaces is `κ`-presentable for every regular cardinal `κ`. -/
theorem cardinalPresentableObjects {κ : Cardinal.{w}} (hκ : κ.IsRegular) :
    cardinalPresentableObjects.{w, w + 1} κ ⟨smallSpaces.{w}, inferInstance⟩ := by
  let C : Empty → SSet.{w + 1} := isEmptyElim
  have hC (n) : Unique ((piObj C).obj n) := inferInstanceAs (Unique (∀ j : Empty, (C j).obj n))
  have : ∀ j, Quasicategory (C j) := isEmptyElim
  have := small_sigma (piObj C)
  obtain ⟨h⟩ := nonempty_isTerminal (piObj C).op fun n ↦
    ⟨inferInstanceAs (Unique ((piObj C).obj _))⟩
  have := presheaves.isCardinalAccessible (piObj C) hκ
  exact ⟨(isCategoricalEquivalence_evalAt (piObj C) h
    (opObjEquiv.symm default)).isCardinalAccessible κ, inferInstance⟩

/-- **Small spaces are compact.** For a regular cardinal `κ`, a space with fewer than `κ`
nondegenerate simplices is a `κ`-compact object of the quasicategory of spaces. -/
theorem isCardinalCompact_of_hasCardinalLT {κ : Cardinal.{w}} (hκ : κ.IsRegular)
    (x : smallSpaces.{w} _⦋0⦌)
    (hx : HasCardinalLT ((fibration (const x : Δ[0] ⟶ smallSpaces.{w})).total : SSet).N κ) :
    IsCardinalCompact x κ := by
  have : Fact κ.IsRegular := ⟨hκ⟩
  have := HasColimitsOfSize.hasCardinalFilteredColimits.{w, w + 1} smallSpaces.{w} κ
  obtain ⟨p, -, hp, hp', -⟩ := exists_isPresentableTensor_const.{w}
  exact hp' x hx (IsCardinalCompact · κ) (hp κ) fun _ hK _ _ h hc ↦ .of_isColimit hK h hc

end smallSpaces

/-- **Uniqueness of the unit.** Every tensor product of the empty family of presentable
quasicategories is categorically equivalent to the quasicategory of spaces. -/
theorem IsPresentableTensor.exists_isCategoricalEquivalence_smallSpaces {C : Empty → SSet.{w + 1}}
    {E : QCat.{w + 1}} (hE : cocompleteObjects.{w} E) {m : piObj C ⟶ E.obj}
    (hm : IsPresentableTensor C m) :
    ∃ f : (⟨smallSpaces.{w}, inferInstance⟩ : QCat.{w + 1}) ⟶ E, IsCategoricalEquivalence f ∧
      PreservesColimitsOfSize.{w, w + 1} f.hom := by
  obtain ⟨x, -, -, -, hx⟩ := smallSpaces.exists_isPresentableTensor_const.{w}
  have : ∀ j, Quasicategory (C j) := isEmptyElim
  obtain ⟨f, hf, hf', -⟩ := (hx C).exists_isCategoricalEquivalence
    (hX := piObj.quasicategory C) (B := ⟨smallSpaces.{w}, inferInstance⟩)
    (m := ObjectProperty.homMk (const x))
    (smallSpaces.cardinalPresentableObjects Cardinal.isRegular_aleph0).cocompleteObjects hE
    (m' := ObjectProperty.homMk m) hm
  exact ⟨f, hf, (preservesColimitsOfShapes_smallShape_iff _).1 hf'⟩

end SSet

end
