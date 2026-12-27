/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.GabrielUlmer
public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.PresentableTensor
public import TauCeti.AlgebraicTopology.Quasicategory.RexFunctors.TensorHom
import TauCeti.AlgebraicTopology.Quasicategory.CatInfty.Equivalence
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.Functors
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexSmallModel

/-!
# The internal hom of `κ`-presentable quasicategories

Let `κ` be an uncountable regular cardinal and `C` a `κ`-presentable quasicategory. By Gabriel–Ulmer
duality, the tensor-hom adjunction for the quasicategory `C^κ` of `κ`-compact objects gives an
adjunction `C ⊗ - ⊣ Hom_κ(C, -)` on the quasicategory `PrLCardinal κ` of `κ`-presentable
quasicategories. The `κ`-compact objects of `Hom_κ(C, D)` are the functors `C^κ ⟶ D^κ` that preserve
`κ`-small colimits, so that `Hom_κ(C, D)` is `Ind_κ` of the quasicategory of these functors.

## Main definitions

* `SSet.gabrielUlmer hκ`: the equivalence `PrLCardinal κ ≌ RexCardinal κ`.
* `SSet.prLIhomFunctor hκ hC`: the functor `Hom_κ(C, -)`.

## Main results

* `SSet.exists_isEquivalence_prLIhomFunctor`: the value of `Hom_κ(C, -)` at `D` is any
  `κ`-presentable quasicategory with `κ`-compact objects `rexFunctors κ C^κ D^κ`.
* `SSet.exists_adjunction_prLIhomFunctor`: the tensor-hom adjunction.

## References

* P. Scholze, *Geometry and Higher Category Theory*, Proposition 3.8.
-/

public section

universe w' w

open CategoryTheory SimplicialNerve MonoidalCategory Bicategory Simplicial

namespace SSet

open QCat HomotopyCategory
open ColimitSketch hiding mk

variable {κ : Cardinal.{w}}

/-- **Gabriel–Ulmer duality** as an equivalence in the bicategory of quasicategories. -/
noncomputable def gabrielUlmer (hκ : κ.IsRegular) :
    (⟨PrLCardinal.{w, w + 1} κ, inferInstance⟩ : QCat) ≌
      ⟨RexCardinal.{w, w + 1} κ, inferInstance⟩ :=
  ((isCategoricalEquivalence_iff_exists_equivalence _).1
    (isCategoricalEquivalence_compactObjectsFunctor hκ)).choose

lemma gabrielUlmer_hom (hκ : κ.IsRegular) :
    (gabrielUlmer hκ).hom = ObjectProperty.homMk (compactObjectsFunctor.{w, w + 1} κ) :=
  ((isCategoricalEquivalence_iff_exists_equivalence _).1
    (isCategoricalEquivalence_compactObjectsFunctor hκ)).choose_spec

/-- Isomorphic functors take isomorphic values. -/
private lemma nonempty_iso_app {X Y : QCat} {F G : X ⟶ Y} (α : F ≅ G) (x : X.obj _⦋0⦌) :
    Nonempty (mk (F.hom.app _ x) ≅ mk (G.hom.app _ x)) := by
  obtain ⟨a, ha⟩ := exists_isEquivalence_of_iso α
  exact nonempty_iso_mk_iff.2 ⟨(a.map (evalAt x Y.obj)).ofEq (evalAt_app_ihomObj₀Equiv_symm _ _)
    (evalAt_app_ihomObj₀Equiv_symm _ _), (Edge.isEquivalence_ofEq_iff _ _).2 (ha.map _)⟩

private lemma nonempty_iso_map {X Y : QCat} (F : X ⟶ Y) {x y : X.obj _⦋0⦌}
    (h : Nonempty (mk x ≅ mk y)) : Nonempty (mk (F.hom.app _ x) ≅ mk (F.hom.app _ y)) :=
  h.map (mapHomotopyCategory F.hom).mapIso

private lemma nonempty_iso_rexVertex {A B : QCat.{w + 1}} (hA : IsRexObject κ A)
    (hB : IsRexObject κ B) {f : A ⟶ B} (hf : IsCategoricalEquivalence f) :
    Nonempty (mk (CatInftyΔ.vertex _ _ A hA : RexCardinal.{w, w + 1} κ _⦋0⦌) ≅
      mk (CatInftyΔ.vertex _ _ B hB)) :=
  nonempty_iso_mk_iff.2 ⟨_, isEquivalence_edgeEquiv_rexCardinal hf hA hB⟩

private lemma nonempty_iso_prLVertex {C D : QCat.{w + 1}}
    (hC : cardinalPresentableObjects.{w, w + 1} κ C)
    (hD : cardinalPresentableObjects.{w, w + 1} κ D) {f : C ⟶ D}
    (hf : IsCategoricalEquivalence f) :
    Nonempty (mk (CatInftyΔ.vertex _ _ C hC : PrLCardinal.{w, w + 1} κ _⦋0⦌) ≅
      mk (CatInftyΔ.vertex _ _ D hD)) := by
  have h {X Y : QCat.{w + 1}} (G : X ⟶ Y) (hG : IsCategoricalEquivalence G) :
      preservesColimitsAndCompactObjects.{w, w + 1} κ G := by
    obtain ⟨_, _, ⟨a⟩, _⟩ := hG.exists_mutual_adjunction
    exact ⟨preservesSmallColimits_of_adjunction.{w, w + 1} a,
      fun x hx ↦ hG.isCardinalCompact_obj x κ⟩
  exact nonempty_iso_mk_iff.2 ⟨_, CatInftyΔ.isEquivalence_edgeEquiv_symm _ _ hC hD hf (h _ hf) h⟩

variable (hκ : κ.IsRegular)

private lemma gabrielUlmer_app {D : QCat.{w + 1}}
    (hD : cardinalPresentableObjects.{w, w + 1} κ D) :
    (gabrielUlmer hκ).hom.hom.app _ (CatInftyΔ.vertex _ _ D hD) =
      CatInftyΔ.vertex _ _ (compactPart D κ) hD.isRexObject_compactPart := by
  rw [gabrielUlmer_hom]
  exact compactObjectsFunctor_app_vertex κ hD

/-- The inverse of Gabriel–Ulmer duality takes `A` to any `κ`-presentable quasicategory whose
`κ`-compact objects are equivalent to `A`. -/
private lemma nonempty_iso_gabrielUlmer_inv_app {A M : QCat.{w + 1}} (hA : IsRexObject κ A)
    (hM : cardinalPresentableObjects.{w, w + 1} κ M) {f : A ⟶ compactPart M κ}
    (hf : IsCategoricalEquivalence f) :
    Nonempty (mk ((gabrielUlmer hκ).inv.hom.app _ (CatInftyΔ.vertex _ _ A hA)) ≅
      mk (CatInftyΔ.vertex _ _ M hM)) := by
  obtain ⟨i⟩ := nonempty_iso_map (gabrielUlmer hκ).inv
    (nonempty_iso_rexVertex hA hM.isRexObject_compactPart hf)
  obtain ⟨j⟩ := nonempty_iso_app (gabrielUlmer hκ).unit (CatInftyΔ.vertex _ _ M hM)
  rw [← gabrielUlmer_app hκ hM] at i
  exact ⟨i ≪≫ j.symm⟩

variable {C : QCat.{w + 1}} (hC : cardinalPresentableObjects.{w, w + 1} κ C)

/-- **The internal hom of `κ`-presentable quasicategories.** The functor `Hom_κ(C, -)` on
`PrLCardinal κ` that corresponds to `rexFunctors κ C^κ -` under Gabriel–Ulmer duality. -/
noncomputable def prLIhomFunctor : (⟨PrLCardinal.{w, w + 1} κ, inferInstance⟩ : QCat) ⟶
    ⟨PrLCardinal.{w, w + 1} κ, inferInstance⟩ :=
  ((gabrielUlmer hκ).hom ≫ rexIhomFunctor hκ hC.isRexObject_compactPart) ≫ (gabrielUlmer hκ).inv

/-- **The values of the internal hom.** Let `C`, `D` and `M` be `κ`-presentable quasicategories. If
the `κ`-compact objects of `M` are equivalent to the functors `C^κ ⟶ D^κ` that preserve `κ`-small
colimits, then `Hom_κ(C, D)` is equivalent to `M`. -/
theorem exists_isEquivalence_prLIhomFunctor {D M : QCat.{w + 1}}
    (hD : cardinalPresentableObjects.{w, w + 1} κ D)
    (hM : cardinalPresentableObjects.{w, w + 1} κ M)
    {f : (⟨rexFunctors κ (compactPart C κ).obj (compactPart D κ).obj, inferInstance⟩ : QCat) ⟶
      compactPart M κ} (hf : IsCategoricalEquivalence f) :
    ∃ e : Edge ((prLIhomFunctor hκ hC).hom.app _ (CatInftyΔ.vertex _ _ D hD))
      (CatInftyΔ.vertex _ _ M hM), e.IsEquivalence := by
  refine nonempty_iso_mk_iff.1 ((congrArg (fun x ↦ Nonempty (HomotopyCategory.mk x ≅ _)) ?_).mpr
    (nonempty_iso_gabrielUlmer_inv_app hκ
      (hC.isRexObject_compactPart.rexFunctors hκ hD.isRexObject_compactPart) hM hf))
  refine congrArg (fun x ↦ (gabrielUlmer hκ).inv.hom.app _ x) ?_
  refine (congrArg (fun x ↦ (rexIhomFunctor hκ hC.isRexObject_compactPart).hom.app _ x)
    (gabrielUlmer_app hκ hD)).trans ?_
  exact simplicialNerveMap_app_vertexEquiv_symm (rexIhom hκ hC.isRexObject_compactPart) _

/-- There is a `κ`-presentable quasicategory `M` whose `κ`-compact objects are the functors
`C^κ ⟶ D^κ` that preserve `κ`-small colimits, and `Hom_κ(C, D)` is equivalent to it. -/
theorem exists_isCategoricalEquivalence_prLIhomFunctor {D : QCat.{w + 1}}
    (hD : cardinalPresentableObjects.{w, w + 1} κ D) :
    ∃ (M : QCat.{w + 1}) (hM : cardinalPresentableObjects.{w, w + 1} κ M)
      (f : (⟨rexFunctors κ (compactPart C κ).obj (compactPart D κ).obj, inferInstance⟩ : QCat) ⟶
        compactPart M κ), IsCategoricalEquivalence f ∧
      ∃ e : Edge ((prLIhomFunctor hκ hC).hom.app _ (CatInftyΔ.vertex _ _ D hD))
        (CatInftyΔ.vertex _ _ M hM), e.IsEquivalence := by
  obtain ⟨M, hM, f, hf⟩ := (hC.isRexObject_compactPart.rexFunctors hκ
    hD.isRexObject_compactPart).exists_isCategoricalEquivalence_compactPart hκ
  exact ⟨M, hM, f, hf, exists_isEquivalence_prLIhomFunctor hκ hC hD hM hf⟩

/-- Let `E` be the tensor product of `C` and `D`. Then `E` is equivalent to a quasicategory `E₁`
whose `κ`-compact objects are equivalent to the tensor product `T` of `C^κ` and `D^κ`. -/
private lemma exists_tensor (hκ' : Cardinal.aleph0 < κ) (hκ : κ.IsRegular) {C D E : QCat.{w + 1}}
    (hC : cardinalPresentableObjects.{w, w + 1} κ C)
    (hD : cardinalPresentableObjects.{w, w + 1} κ D)
    (hE : cardinalPresentableObjects.{w, w + 1} κ E) {m : piObj (fun j ↦ (![C, D] j).obj) ⟶ E.obj}
    (hm : IsPresentableTensor _ m) :
    ∃ (E₁ : QCat.{w + 1}) (_ : cardinalPresentableObjects.{w, w + 1} κ E₁) (f : E₁ ⟶ E)
      (_ : IsCategoricalEquivalence f) (T : QCat.{w + 1}) (_ : IsRexObject κ T)
      (k : (compactPart C κ).obj ⊗ (compactPart D κ).obj ⟶ T.obj) (_ : IsLocalEquivalence
        (X := (ofSSet (RexTensor.shape.{w, w + 1} κ) (compactPart C κ).obj).prod
          (ofSSet _ (compactPart D κ).obj)) (Y := ofSSet _ T.obj) k)
      (g : T ⟶ compactPart E₁ κ), IsCategoricalEquivalence g := by
  have hK := RexTensor.isCardinalShapeFamily_shape.{w, w + 1} κ
  let B : Fin 2 → QCat.{w + 1} := ![C, D]
  have hB : ∀ j, cardinalPresentableObjects.{w, w + 1} κ (B j) := by
    intro j
    fin_cases j
    exacts [hC, hD]
  obtain ⟨E₁, hE₁, m₁, m', -, hm₁, hm'⟩ := exists_isPresentableTensor hκ' hκ B hB
  -- Both `E₁` and `E` are the tensor product.
  obtain ⟨f, hf, -⟩ := IsUniversal.exists_isCategoricalEquivalence
    (X := .pi fun j ↦ .ofSSet smallShape.{w, w + 1} (B j).obj)
    (hX := inferInstanceAs (Quasicategory (piObj fun j ↦ (B j).obj)))
    (m := ObjectProperty.homMk m₁) (m' := ObjectProperty.homMk m) hm₁ hE₁.cocompleteObjects
    hE.cocompleteObjects hm
  -- The tensor product of the quasicategories of compact objects.
  obtain ⟨T, ⟨hT, hT'⟩, k, hk⟩ := (RexTensor.hasTensors.{w, w + 1} hκ').exists_isLocalEquivalence
    (fun j ↦ (compactPart (B j) κ).obj) fun j ↦ ⟨inferInstance, (hB j).isRexObject_compactPart⟩
  obtain ⟨g, hg, -⟩ := IsUniversal.exists_isCategoricalEquivalence
    (X := .pi fun j ↦ .ofSSet (RexTensor.shape.{w, w + 1} κ) (compactPart (B j) κ).obj)
    (hX := inferInstanceAs (Quasicategory (piObj fun j ↦ (compactPart (B j) κ).obj)))
    (P := cardinalCocompleteObjects κ) (B := ⟨T, hT⟩)
    (m := ObjectProperty.homMk k) (m' := ObjectProperty.homMk m')
    (hk.isUniversal ((hK.hasColimitsOfShapes_iff _).2 hT'.hasCardinalSmallColimits)
      fun D hD ↦ (hK.hasColimitsOfShapes_iff _).2 hD) hT'.hasCardinalSmallColimits
    hE₁.isRexObject_compactPart.hasCardinalSmallColimits hm'
  exact ⟨E₁, hE₁, f, hf, ⟨T, hT⟩, hT', _, (isLocalEquivalence_finTwo fun j ↦
    .ofSSet (RexTensor.shape.{w, w + 1} κ) (compactPart (B j) κ).obj).comp hk, g, hg⟩

/-- **The tensor-hom adjunction for `κ`-presentable quasicategories.** Let `κ` be an uncountable
regular cardinal. The functor `Hom_κ(C, -)` has a left adjoint. Its value at `D` is the tensor
product of `C` and `D` in presentable quasicategories. -/
theorem exists_adjunction_prLIhomFunctor (hκ' : Cardinal.aleph0 < κ) :
    ∃ T, Nonempty (T ⊣ prLIhomFunctor hκ hC) ∧ ∀ {D E : QCat.{w + 1}}
      (hD : cardinalPresentableObjects.{w, w + 1} κ D)
      (hE : cardinalPresentableObjects.{w, w + 1} κ E)
      {m : piObj (fun j ↦ (![C, D] j).obj) ⟶ E.obj}, IsPresentableTensor _ m →
        ∃ e : Edge (T.hom.app _ (CatInftyΔ.vertex _ _ D hD)) (CatInftyΔ.vertex _ _ E hE),
          e.IsEquivalence := by
  obtain ⟨L, ⟨adj⟩, hL⟩ := exists_adjunction_rexIhom.{w} hκ hC.isRexObject_compactPart hκ'
  refine ⟨(gabrielUlmer hκ).hom ≫ L ≫ (gabrielUlmer hκ).inv,
    ⟨(gabrielUlmer hκ).adj.comp (adj.comp (Equivalence.mkOfAdjointifyCounit
      (gabrielUlmer hκ).counit.symm (gabrielUlmer hκ).unit.symm).adj)⟩, fun {D E} hD hE m hm ↦ ?_⟩
  obtain ⟨E₁, hE₁, f, hf, T, hT, k, hk, g, hg⟩ := exists_tensor hκ' hκ hC hD hE hm
  obtain ⟨e, he⟩ := hL (RexTensor.isCardinalShapeFamily_shape.{w, w + 1} κ)
    hD.isRexObject_compactPart hT hk
  obtain ⟨i₁⟩ := nonempty_iso_map (gabrielUlmer hκ).inv (nonempty_iso_mk_iff.2 ⟨e, he⟩)
  obtain ⟨i₂⟩ := nonempty_iso_gabrielUlmer_inv_app hκ hT hE₁ hg
  obtain ⟨i₃⟩ := nonempty_iso_prLVertex hE₁ hE hf
  refine nonempty_iso_mk_iff.1
    ((congrArg (fun x ↦ Nonempty (HomotopyCategory.mk x ≅ _)) ?_).mpr ⟨i₁ ≪≫ i₂ ≪≫ i₃⟩)
  exact congrArg (fun x ↦ (gabrielUlmer hκ).inv.hom.app _ (L.hom.app _ x)) (gabrielUlmer_app hκ hD)

end SSet

end
