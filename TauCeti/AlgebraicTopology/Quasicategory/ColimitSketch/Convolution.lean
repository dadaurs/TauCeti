/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.MonoidAlgebra
public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.MonoidUniversal
public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.ProductContinuity
public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.Universal

/-!
# The convolution product

Let `C` be a category with finite products, and let `W` be a class of cones in the nerve of `Cᵒᵖ`
which is preserved by the functors `T ↦ T × R`. Let `Q` be a class of quasicategories with small
colimits which is invariant under equivalences, and closed under the formation of the
quasicategories `Fun_W(C, D)` of functors `C ⟶ D` that take the opposites of the cones in `W` to
colimit cocones. Let `m : C ⟶ A` be universal among such functors with values in the members of `Q`,
where `A` belongs to `Q`.

We show that `A` is a commutative algebra in the `∞`-operad of the members of `Q` and the functors
which preserve small colimits in each variable, and that the operations of this algebra extend the
products in `C` along `m`. This is the convolution product; for the sheaves on a site it is
the localization of the Day convolution.

## Main definitions

* `SSet.QCat.carrierClass Q`: the class of simplicial sets which underlie the members of `Q`.

## Main results

* `SSet.ColimitSketch.IsUniversal.exists_tensor`: the products in `C` extend along `m` to functors
  `A ^ S ⟶ A` which preserve small colimits in each variable.
* `SSet.ColimitSketch.IsUniversal.exists_commAlgebra`: these functors are the operations of a
  commutative algebra.

## References

* J. Lurie, *Higher Algebra*, §2.2.6, §4.8.1 and Proposition 4.8.1.10.
-/

public section

universe w' w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite Simplicial
  SimplicialCategory SimplicialNerve TauCeti

namespace SSet

open MultilinearOperators HomotopyCategory IsMultilinearMonoid

attribute [local instance] uliftCategory

/-- The class of simplicial sets which underlie the members of a class of quasicategories. -/
@[expose]
def QCat.carrierClass (Q : ObjectProperty QCat.{u}) (Z : SSet.{u}) : Prop :=
  ∃ h : Z.Quasicategory, Q ⟨Z, h⟩

/-- A class of quasicategories with colimits of given shapes gives such a class of simplicial
sets. -/
lemma QCat.isColimitClass_carrierClass {ι : Type w'} {K : ι → SSet.{u}}
    {Q : ObjectProperty QCat.{u}} (hQ : ∀ D, Q D → HasColimitsOfShapes K D.obj) :
    IsColimitClass K (carrierClass Q) where
  quasicategory hX := hX.choose
  hasColimitsOfShapes hX := hQ _ hX.choose_spec

namespace ColimitSketch.IsUniversal

variable {C : Type (w + 1)} [Category.{w} C] [Limits.HasFiniteProducts C]
  {W : ConeClass (nerve Cᵒᵖ)} {Q : ObjectProperty QCat.{w + 1}} {A : SSet.{w + 1}}
  {m : (nerve Cᵒᵖ).op ⟶ A}

/-- **Products extend along a universal functor.** The product of a finite family of objects of `C`
extends to a functor `A ^ S ⟶ A` which preserves small colimits in each variable. -/
theorem exists_tensor [A.Quasicategory] (hm : IsUniversal (X := ofCones.{w} W) Q m)
    (hA : Q ⟨A, inferInstance⟩)
    (hQ : ∀ ⦃D D' : QCat.{w + 1}⦄ (f : D ⟶ D'), QCat.IsCategoricalEquivalence f → (Q D ↔ Q D'))
    (hQ' : ∀ D, Q D → HasColimitsOfShapes smallShape.{w, w + 1} D.obj)
    (hX : ∀ D, Q D → Q ⟨(ofCones.{w} W).functors D.obj, inferInstance⟩)
    {S : Type} [Finite S] [DecidableEq S]
    (hW : ∀ (R : S → C) (j : S) ⦃J : SSet.{w + 1}⦄ (q : J ⟶ nerve Cᵒᵖ), ∀ e ∈ W q,
      ∃ q' : J ⟶ nerve Cᵒᵖ, ∃ e' ∈ W q', (slice.objEquiv e').val =
        (slice.objEquiv e).val ≫ nerveMap (partialProduct R j).op) :
    ∃ T : (piObj fun _ : S ↦ A) ⟶ A,
      (ColimitSketch.pi fun _ : S ↦ .ofSSet smallShape.{w, w + 1} A).IsContinuous T ∧
      EquivalentFunctors (piObj.map (fun _ : S ↦ m) ≫ T) (nerveProductOp C S ≫ m) :=
  (IsRestrictionEquivalence.pi hQ hQ' (fun _ ↦ hX)
    (fun _ _ hD ↦ hm.isRestrictionEquivalence hD) hA).2.exists_equivalentFunctors
      fun i φ hφ ↦ hm.isContinuous i (φ ≫ nerveProductOp C S) (ofCones_rel_nerveProductOp hW hφ)

/-- **The convolution product.** The quasicategory `A` is a commutative algebra in the `∞`-operad of
the members of `Q` and the functors which preserve small colimits in each variable. More precisely,
there are such an algebra `R` and equivalences `e n` from the sequence `(A, …, A)` to `R⟨n⟩` over the
identity of `⟨n⟩`. Under these equivalences, the operation of `R` given by a map `β` of finite
pointed sets is each morphism over `β` whose components extend the products in `C` along `m`. -/
theorem exists_commAlgebra [A.Quasicategory] (hm : IsUniversal (X := ofCones.{w} W) Q m)
    [IsColimitClass smallShape.{w, w + 1} (QCat.carrierClass Q)] (hA : QCat.carrierClass Q A)
    (hQ : ∀ ⦃D D' : QCat.{w + 1}⦄ (f : D ⟶ D'), QCat.IsCategoricalEquivalence f → (Q D ↔ Q D'))
    (hQ' : ∀ D, Q D → HasColimitsOfShapes smallShape.{w, w + 1} D.obj)
    (hX : ∀ D, Q D → Q ⟨(ofCones.{w} W).functors D.obj, inferInstance⟩)
    [Limits.HasInitial C]
    (hW : ∀ {S : Type} [Finite S] [DecidableEq S] (R : S → C) (j : S) ⦃J : SSet.{w + 1}⦄
      (q : J ⟶ nerve Cᵒᵖ), ∀ e ∈ W q, ∃ q' : J ⟶ nerve Cᵒᵖ, ∃ e' ∈ W q',
        (slice.objEquiv e').val =
          (slice.objEquiv e).val ≫ nerveMap (partialProduct R j).op) :
    ∃ (R : (InfinityOperad.commAlgebras (projection
        (toFinPointed smallShape.{w, w + 1} (QCat.carrierClass Q))) : SSet) _⦋0⦌)
      (e : ∀ n : FinPointed.{w + 2}, Edge
        ((vertexEquiv _).symm (constantSequence smallShape.{w, w + 1} hA (.mk n.len)))
        ((ihomOver.obj₀Equiv R.val).val.app _ (nerveEquiv.symm n))),
      (∀ n, (e n).IsEquivalence) ∧
      (∀ n, ((e n).map (projection
        (toFinPointed smallShape.{w, w + 1} (QCat.carrierClass Q)))).edge =
          (nerve.edgeMk (𝟙 (FinPointed.mk.{w + 2} n.len))).edge) ∧
      ∀ ⦃a b : FinPointed.{w + 2}⦄ (β : a ⟶ b)
        (g : constantSequence smallShape.{w, w + 1} hA (.mk a.len) ⟶
          constantSequence smallShape.{w, w + 1} hA (.mk b.len)),
        g.1 = .mk β.toFun β.map_zero →
        (∀ l, EquivalentFunctors (piObj.map (fun _ : FinPointed.Hom.Over g.1 l ↦ m) ≫ functor g l)
          (nerveProductOp C (FinPointed.Hom.Over g.1 l) ≫ m)) →
        homMk (e a) ≫ homMk ((nerve.edgeMk β).map (ihomOver.obj₀Equiv R.val).val) =
          homMk (edgeMk g) ≫ homMk (e b) := by
  let M := FinPointed.productMonoid.{w, w + 1} C
  let c := nerve.opOpIso.{w, w + 1} C
  let v : M.obj (.mk 1) ⟶ (nerve Cᵒᵖ).op := FinPointed.productMonoid.evalOne.{w, w + 1} C ≫ c.hom
  -- Finite products of `m` are universal.
  have hpi (D : QCat.{w + 1}) (hD : Q D) (S : Type) [Finite S] :=
    (IsRestrictionEquivalence.pi hQ hQ' (J := S) (fun _ ↦ hX)
      (fun _ _ hD ↦ hm.isRestrictionEquivalence hD) hD).2
  -- The operations are given by products.
  have hv {n k : FinPointed.{w + 1}} (β : n ⟶ k) (l : Fin k.len) : EquivalentFunctors
      (M.map β ≫ M.map (FinPointed.ρ l) ≫ v)
        (fiberLift (X := ofCones.{w} W) v β l ≫ nerveProductOp C _) := by
    have h := (FinPointed.productMonoid.equivalentFunctors_operation.{w, w + 1} C β l).comp_right
      c.hom
    exact (EquivalentFunctors.of_eq rfl).trans (h.trans (.of_eq (lift_opOpIso_nerveProductOp
      fun i : FinPointed.Hom.Over β l ↦ M.map (FinPointed.ρ i.val) ≫
        FinPointed.productMonoid.evalOne.{w, w + 1} C).symm))
  have hM : IsMultilinearMonoid smallShape.{w, w + 1} (v ≫ m) := by
    classical
    refine .of_isRestrictionEquivalence (X := ofCones.{w} W) v m
      (fun S _ ↦ hpi ⟨A, _⟩ hA.choose_spec S) fun n k β l ↦ ⟨nerveProductOp C _, ?_, hv β l⟩
    exact fun i φ hφ ↦ hm.isContinuous i (φ ≫ nerveProductOp C _)
      (ofCones_rel_nerveProductOp hW hφ)
  have hn (n : FinPointed.{w + 1}) :
      IsCatEquiv (piObj.lift fun i ↦ M.map (FinPointed.ρ (n := n) i) ≫ v) := by
    let c' : (piObj fun _ : Fin n.len ↦ nerve C) ≅ piObj fun _ : Fin n.len ↦ (nerve Cᵒᵖ).op :=
      { hom := piObj.map fun _ ↦ c.hom
        inv := piObj.map fun _ ↦ c.inv
        hom_inv_id := piObj.hom_ext fun i ↦ congrArg (piObj.proj (fun _ ↦ nerve C) i ≫ ·)
          c.hom_inv_id
        inv_hom_id := piObj.hom_ext fun i ↦ congrArg (piObj.proj (fun _ ↦ (nerve Cᵒᵖ).op) i ≫ ·)
          c.inv_hom_id }
    refine (isCatEquiv_iff_of_comm_iso (Iso.refl (M.obj n)) c' ?_).1
      (FinPointed.productMonoid.isCatEquiv_components.{w, w + 1} C n)
    rfl
  have ha : (nerve Cᵒᵖ).op.IsInitialVertex (c.hom.app _ (nerveEquiv.symm (⊥_ C))) :=
    (isInitialVertex_iff_of_iso c _).2 ((nerve.isInitialVertex_iff _).2
      ⟨Limits.initialIsInitial⟩)
  have : (ofCones.{w} W).carrier.Quasicategory :=
    inferInstanceAs (nerve Cᵒᵖ).op.Quasicategory
  obtain ⟨R, e, he, he', h⟩ := hM.exists_commAlgebra hA fun n k α l D hD ↦ by
    obtain ⟨_, hD⟩ := hD
    exact isWeakHomotopyEquivalence_toMultilinearOver_fiberProjections (X := ofCones.{w} W) v m
      (fun S _ ↦ hpi ⟨D, _⟩ hD S) ha (hn _) α l
  refine ⟨R, e, he, he', fun a b β g hg hg' ↦ h β g ⟨hg, fun l ↦ ?_⟩⟩
  exact ((hg' l).comp_left (fiberLift (X := ofCones.{w} W) v g.1 l)).trans
    (((hv g.1 l).comp_right m).symm.trans
      (.of_eq (congrArg (fun f ↦ M.map f ≫ M.map (FinPointed.ρ l) ≫ v ≫ m) hg)))

end ColimitSketch.IsUniversal

end SSet

end
