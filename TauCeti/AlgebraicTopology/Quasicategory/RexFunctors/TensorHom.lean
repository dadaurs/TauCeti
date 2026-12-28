/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.Binary
public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexTensor
public import TauCeti.AlgebraicTopology.Quasicategory.RexFunctors.InternalHom
import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.Criterion
import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.Uniqueness
import TauCeti.AlgebraicTopology.Quasicategory.RexFunctors.Currying
import TauCeti.AlgebraicTopology.SimplicialNerve.Comma

/-!
# The tensor-hom adjunction for quasicategories with `κ`-small colimits

Let `κ` be an uncountable regular cardinal and `A` an essentially small quasicategory with
`κ`-small colimits. We prove that the functor `rexFunctors κ A -` from `RexCardinal κ` to itself has
a left adjoint, whose value at `T` is the tensor product of `A` and `T`.

## Main results

* `SSet.rlp_rexIhom_map_eHomWhiskerRight`: for a tensor product `E` of `A` and `T`, the map
  `Map(E, Y) ⟶ Map(T, rexFunctors κ A Y)` of mapping spaces is a trivial fibration.
* `SSet.exists_isInitialVertex_comma_rexIhom`: the tensor product is a universal arrow from `T` to
  the functor `rexFunctors κ A -`.
* `SSet.exists_adjunction_rexIhom`: the adjunction.

## References

* J. Lurie, *Higher Algebra*, §4.8.1.
* P. Scholze, *Geometry and Higher Category Theory*, Lecture III.
-/

public section

universe w' w

open CategoryTheory SimplicialCategory SimplicialNerve MonoidalCategory MonoidalClosed
  MorphismProperty Opposite Simplicial

namespace SSet

open CatInftyΔ QCat ColimitSketch

variable {κ : Cardinal.{w}}

section

variable {ι : Type w'} {K : ι → SSet.{w + 1}} (hK : IsCardinalShapeFamily κ K)

/-- The mapping spaces of `RexSimplicial κ` are the cores of the quasicategories of functors that
preserve `κ`-small colimits. -/
private lemma exists_coreIso {X Y : QCat.{w + 1}} (hX : IsRexObject κ X) (hY : IsRexObject κ Y)
    {S : ((ihom X.obj).obj Y.obj).Subcomplex} (hS : S = rexFunctors κ X.obj Y.obj) :
    ∃ e : sHom (rexMk X hX) (rexMk Y hY) ≅ ((S : SSet).core : SSet),
      e.hom ≫ (S : SSet).core.ι ≫ S.ι = rexι hX hY := by
  obtain rfl := hS.trans (functorsOfProperty_preservesCardinalSmallColimits_eq κ X Y).symm
  exact ⟨_, sHomIso_hom_ι_ι (IsRexObject κ) (preservesCardinalSmallColimits κ) hX hY⟩

include hK in
private lemma functors_ofSSet_eq (X Y : SSet.{w + 1}) [Quasicategory X]
    [Quasicategory Y] [X.HasCardinalSmallColimits κ] :
    (ofSSet K X).functors Y = rexFunctors κ X Y :=
  congrArg (fullEnhancedSubcategory _) (funext fun _ ↦ propext
    (hK.preservesColimitsOfShapes_iff (X := X) _))

private lemma comp_eq_of_iso {S A S' A' F F' B B' G : SSet.{w + 1}} (e₁ : S ≅ A) (e₂ : S' ≅ A')
    {m : A ⟶ A'} {i : A ⟶ F} {i' : A' ⟶ F'} {s : F ⟶ F'} {j : F' ⟶ B} {l : B ⟶ G}
    {q : F ⟶ B'} {t : B' ⟶ G} {p : S ⟶ B'} {j' : S' ⟶ B} (hm : m ≫ i' = i ≫ s)
    (h : s ≫ j ≫ l = q ≫ t) (h₁ : e₁.hom ≫ i ≫ q = p) (h₂ : e₂.hom ≫ i' ≫ j = j') :
    (e₁.hom ≫ m ≫ e₂.inv) ≫ j' ≫ l = p ≫ t := by
  subst h₁ h₂
  simp [reassoc_of% hm, h]

private lemma comp_eq_of_comm {S₀ S₁ S₂ F₀ F₁ F₂ F₃ F₄ F₅ F₆ : SSet.{w + 1}} {f : S₀ ⟶ S₁}
    {g : S₁ ⟶ S₂} {j₀ : S₀ ⟶ F₀} {j₁ : S₁ ⟶ F₁} {j₂ : S₂ ⟶ F₂} {l₁ : F₁ ⟶ F₃} {l₂ : F₂ ⟶ F₄}
    {c : F₀ ⟶ F₅} {p : F₅ ⟶ F₃} {q : F₁ ⟶ F₂} {q' : F₃ ⟶ F₄} {t : F₅ ⟶ F₄} {a : F₀ ⟶ F₆}
    {b : F₆ ⟶ F₄} (h₁ : f ≫ j₁ ≫ l₁ = j₀ ≫ c ≫ p) (h₂ : g ≫ j₂ = j₁ ≫ q)
    (h₃ : q ≫ l₂ = l₁ ≫ q') (h₄ : p ≫ q' = t) (h₅ : c ≫ t = a ≫ b) :
    ((f ≫ g) ≫ j₂) ≫ l₂ = j₀ ≫ a ≫ b := by
  rw [Category.assoc, Category.assoc, reassoc_of% h₂, h₃, reassoc_of% h₁, h₄, h₅]

variable (hκ : κ.IsRegular) {A T E Y : QCat.{w + 1}} (hA : IsRexObject κ A) (hT : IsRexObject κ T)
  (hE : IsRexObject κ E) (hY : IsRexObject κ Y) {k : A.obj ⊗ T.obj ⟶ E.obj}

include hK hT in
private lemma exists_rlp (hk : IsLocalEquivalence (X := (ofSSet K A.obj).prod (ofSSet K T.obj))
      (Y := ofSSet K E.obj) k) :
    ∃ r : sHom (rexMk E hE) (rexMk Y hY) ⟶ sHom (rexMk T hT) (rexIhomObj hκ hA hY),
      (monomorphisms SSet).rlp r ∧ r ≫ rexι hT (hA.rexFunctors hκ hY) ≫
        (ihom _).map (rexFunctors κ A.obj Y.obj).ι =
          rexι hE hY ≫ (pre k).app Y.obj ≫ ihomCurry A.obj T.obj Y.obj := by
  have := hA.hasCardinalSmallColimits
  have := hT.hasCardinalSmallColimits
  have := hE.hasCardinalSmallColimits
  have := hY.hasCardinalSmallColimits
  have hQ : Quasicategory ((ofSSet K E.obj).functors Y.obj : SSet) :=
    (congrArg (fun S : ((ihom E.obj).obj Y.obj).Subcomplex ↦ Quasicategory (S : SSet))
      (functors_ofSSet_eq hK E.obj Y.obj)).mpr inferInstance
  obtain ⟨e₁, he₁⟩ := exists_coreIso hE hY (functors_ofSSet_eq hK E.obj Y.obj)
  obtain ⟨e₂, he₂⟩ := exists_coreIso hT (hA.rexFunctors hκ hY) rfl
  let r := hk.restrict ((hK.hasColimitsOfShapes_iff _).2 hY.hasCardinalSmallColimits)
  let c := rexFunctors.curryIso hK A.obj T.obj Y.obj
  have hr : (monomorphisms SSet).rlp (r ≫ c.hom) :=
    ((monomorphisms SSet).rlp.cancel_right_of_respectsIso _ _).2 (hk.rlp_restrict _)
  refine ⟨e₁.hom ≫ core.map (r ≫ c.hom) ≫ e₂.inv,
    ((monomorphisms SSet).rlp.cancel_left_of_respectsIso _ _).2
      (((monomorphisms SSet).rlp.cancel_right_of_respectsIso _ _).2
        (@rlp_core_map _ _ hQ _ _ hr)), ?_⟩
  have h₁ : (r ≫ c.hom) ≫ (rexFunctors κ T.obj _).ι ≫
      (ihom T.obj).map (rexFunctors κ A.obj Y.obj).ι =
        ((ofSSet K E.obj).functors Y.obj).ι ≫ (pre k).app Y.obj ≫ ihomCurry A.obj T.obj Y.obj := by
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (r ≫ ·) ((congrArg (c.hom ≫ ·) (rexFunctors.toIhom_eq (κ := κ)).symm).trans
      (rexFunctors.curryIso_hom_toIhom hK))).trans ?_
    refine (Category.assoc _ _ _).symm.trans ?_
    exact (congrArg (· ≫ ihomCurry A.obj T.obj Y.obj) (hk.restrict_ι _)).trans
      (Category.assoc _ _ _)
  exact comp_eq_of_iso e₁ e₂ (core.map_ι _) h₁ he₁ he₂

variable {hκ hA hT hE hY} in
include hK in
/-- **The tensor-hom adjunction on mapping spaces.** Let `k : A ⊗ T ⟶ E` exhibit `E` as the tensor
product of `A` and `T`, and let `m : T ⟶ rexFunctors κ A E` be the corresponding functor. Then
the map `Map(E, Y) ⟶ Map(T, rexFunctors κ A Y)` given by `m` is a trivial fibration. -/
theorem rlp_rexIhom_map_eHomWhiskerRight
    (hk : IsLocalEquivalence (X := (ofSSet K A.obj).prod (ofSSet K T.obj)) (Y := ofSSet K E.obj) k)
    (m : T ⟶ ⟨rexFunctors κ A.obj E.obj, inferInstance⟩)
    (hm : PreservesCardinalSmallColimits m.hom κ)
    (h : m.hom ≫ (rexFunctors κ A.obj E.obj).ι = curry k) :
    (monomorphisms SSet).rlp ((rexIhom hκ hA).map (rexMk E hE) (rexMk Y hY) ≫
      eHomWhiskerRight SSet (rexHom hT (hA.rexFunctors hκ hE) m hm) (rexIhomObj hκ hA hY)) := by
  obtain ⟨r, hr, hr'⟩ := exists_rlp hK hκ hA hT hE hY hk
  refine (congrArg (fun f ↦ (monomorphisms SSet).rlp f) ?_).mp hr
  have := Functor.preservesMonomorphisms_of_adjunction (ihom.adjunction T.obj)
  rw [← cancel_mono (rexι hT (hA.rexFunctors hκ hY)),
    ← cancel_mono ((ihom T.obj).map (rexFunctors κ A.obj Y.obj).ι)]
  refine (Category.assoc _ _ _).trans (hr'.trans (Eq.symm ?_))
  exact comp_eq_of_comm (rexIhom_map_rexι hκ hA hE hY)
    (eHomWhiskerRight_rexHom_rexι hT (hA.rexFunctors hκ hE) (hA.rexFunctors hκ hY) m hm)
    ((pre m.hom).naturality (rexFunctors κ A.obj Y.obj).ι).symm
    ((NatTrans.congr_app (pre_map _ _) _).symm.trans
      (congrArg (fun f ↦ (pre f).app ((ihom A.obj).obj Y.obj)) h))
    (curry_comp_pre_curry Y.obj k)

include hK in
/-- A functor `k : A ⊗ T ⟶ E` that preserves `κ`-small colimits in each variable is given by a
functor `T ⟶ rexFunctors κ A E` that preserves `κ`-small colimits. -/
lemma exists_rexFunctors_ι_eq_curry (hA : IsRexObject κ A) (hT : IsRexObject κ T)
    (hE : IsRexObject κ E)
    (hk : ((ofSSet K A.obj).prod (ofSSet K T.obj)).IsContinuous k) :
    ∃ m : T ⟶ ⟨rexFunctors κ A.obj E.obj, inferInstance⟩, PreservesCardinalSmallColimits m.hom κ ∧
      m.hom ≫ (rexFunctors κ A.obj E.obj).ι = curry k := by
  have := hA.hasCardinalSmallColimits
  have := hT.hasCardinalSmallColimits
  have := hE.hasCardinalSmallColimits
  obtain ⟨v, hv⟩ := exists_functors_vertex
    (X := (ofSSet K A.obj).prod (ofSSet K T.obj)) (D := E.obj) k hk
  let w := (rexFunctors.curryIso hK A.obj T.obj E.obj).hom.app _ v
  refine ⟨ObjectProperty.homMk (ihomObj₀Equiv _ _ w.val), rexFunctors.preserves w, ?_⟩
  refine (rexFunctors.ihomObj₀Equiv_toIhom_app w).symm.trans ?_
  have h : (rexFunctors.toIhom κ T.obj A.obj E.obj).app _ w =
      (ihomCurry A.obj T.obj E.obj).app _ ((ihomObj₀Equiv (A.obj ⊗ T.obj) E.obj).symm k) :=
    (congrArg (fun q ↦ q.app _ v) (rexFunctors.curryIso_hom_toIhom hK)).trans
      (congrArg (fun x ↦ (ihomCurry A.obj T.obj E.obj).app _ x) hv)
  rw [h, ihomObj₀Equiv_ihomCurry_app, Equiv.apply_symm_apply]

end

variable (hκ : κ.IsRegular) {A : QCat.{w + 1}} (hA : IsRexObject κ A)

/-- **The internal hom.** The functor `Y ↦ rexFunctors κ A Y` from `RexCardinal κ` to itself. -/
noncomputable abbrev rexIhomFunctor : (⟨RexCardinal.{w, w + 1} κ, inferInstance⟩ : QCat) ⟶
    ⟨RexCardinal.{w, w + 1} κ, inferInstance⟩ :=
  ObjectProperty.homMk (simplicialNerveMap (rexIhom hκ hA))

variable {hκ hA} in
/-- **The tensor product is a universal arrow.** Let `k : A ⊗ T ⟶ E` exhibit `E` as the tensor
product of `A` and `T`. Then `E` underlies an initial object of the quasicategory of arrows from
`T` to the functor `rexFunctors κ A -`. -/
theorem exists_isInitialVertex_comma_rexIhom {ι : Type w'} {K : ι → SSet.{w + 1}}
    (hK : IsCardinalShapeFamily κ K) {T E : QCat.{w + 1}} (hT : IsRexObject κ T)
    (hE : IsRexObject κ E) {k : A.obj ⊗ T.obj ⟶ E.obj}
    (hk : IsLocalEquivalence (X := (ofSSet K A.obj).prod (ofSSet K T.obj)) (Y := ofSSet K E.obj)
      k) :
    ∃ z : (comma (rexIhomFunctor hκ hA).hom ((vertexEquiv _).symm (rexMk T hT))) _⦋0⦌,
      IsInitialVertex z ∧ (comma.π _ _).app _ z = (vertexEquiv _).symm (rexMk E hE) := by
  obtain ⟨m, hm, h⟩ := exists_rexFunctors_ι_eq_curry hK hA hT hE (hk.isContinuous_comp
    ((hK.hasColimitsOfShapes_iff _).2 hE.hasCardinalSmallColimits) (f := 𝟙 _) fun _ _ hφ ↦ hφ)
  exact exists_isInitialVertex_comma (rexIhom hκ hA)
    (rexHom hT (hA.rexFunctors hκ hE) m hm) fun Y ↦
      rlp_rexIhom_map_eHomWhiskerRight (hY := Y.property) hK hk m hm h

/-- **Existence of tensor products of two factors.** -/
theorem IsRexObject.exists_isLocalEquivalence_prod (hκ : Cardinal.aleph0 < κ) {A T : QCat.{w + 1}}
    (hA : IsRexObject κ A) (hT : IsRexObject κ T) :
    ∃ (E : QCat.{w + 1}) (_ : IsRexObject κ E) (k : A.obj ⊗ T.obj ⟶ E.obj), IsLocalEquivalence
      (X := (ofSSet (RexTensor.shape.{w, w + 1} κ) A.obj).prod (ofSSet _ T.obj))
      (Y := ofSSet _ E.obj) k := by
  let B : Fin 2 → QCat.{w + 1} := ![A, T]
  obtain ⟨E, ⟨hE, hE'⟩, k, hk⟩ := (RexTensor.hasTensors.{w, w + 1} hκ).exists_isLocalEquivalence
    (fun j ↦ (B j).obj) fun j ↦ ⟨inferInstance, by fin_cases j; exacts [hA, hT]⟩
  exact ⟨⟨E, hE⟩, hE', _, (isLocalEquivalence_finTwo fun j ↦
    ofSSet (RexTensor.shape.{w, w + 1} κ) (B j).obj).comp hk⟩

/-- **The tensor-hom adjunction.** Let `κ` be an uncountable regular cardinal. The functor
`rexFunctors κ A -` from `RexCardinal κ` to itself has a left adjoint. It sends `T` to the tensor
product of `A` and `T`. -/
theorem exists_adjunction_rexIhom (hκ' : Cardinal.aleph0 < κ) :
    ∃ L, Nonempty (Bicategory.Adjunction L (rexIhomFunctor hκ hA)) ∧
      ∀ {ι : Type w'} {K : ι → SSet.{w + 1}} (_ : IsCardinalShapeFamily κ K) {T E : QCat.{w + 1}}
        (hT : IsRexObject κ T) (hE : IsRexObject κ E) {k : A.obj ⊗ T.obj ⟶ E.obj},
        IsLocalEquivalence (X := (ofSSet K A.obj).prod (ofSSet K T.obj)) (Y := ofSSet K E.obj) k →
          ∃ e : Edge (L.hom.app _ ((vertexEquiv _).symm (rexMk T hT)))
            ((vertexEquiv _).symm (rexMk E hE)), e.IsEquivalence := by
  obtain ⟨L, ⟨adj⟩⟩ := exists_adjunction_of_forall_isInitialVertex (rexIhomFunctor hκ hA)
    fun b ↦ by
      obtain ⟨T, rfl⟩ := (vertexEquiv _).symm.surjective b
      obtain ⟨E, hE, k, hk⟩ := hA.exists_isLocalEquivalence_prod hκ' T.property
      obtain ⟨z, hz, -⟩ := exists_isInitialVertex_comma_rexIhom (hκ := hκ) (hA := hA)
        (RexTensor.isCardinalShapeFamily_shape.{w, w + 1} κ) T.property hE hk
      exact ⟨z, hz⟩
  refine ⟨L, ⟨adj⟩, fun hK T E hT hE k hk ↦ ?_⟩
  obtain ⟨z, hz, hz'⟩ := adj.exists_isInitialVertex_comma ((vertexEquiv _).symm (rexMk T hT))
  obtain ⟨z₁, hz₁, hz₁'⟩ := exists_isInitialVertex_comma_rexIhom (hκ := hκ) (hA := hA) hK hT hE hk
  obtain ⟨e⟩ := hz.nonempty_edge z₁
  obtain ⟨i⟩ := hz.nonempty_invStruct hz₁ e
  rw [← hz', ← hz₁']
  exact ⟨e.map _, i.isEquivalence.map _⟩

end SSet

end
