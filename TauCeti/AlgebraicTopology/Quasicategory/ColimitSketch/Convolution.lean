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
* `SSet.ColimitSketch.IsConvolutionAlgebra`: the commutative algebras whose operations extend the
  products in `C`.

## Main results

* `SSet.ColimitSketch.IsUniversal.exists_tensor`: the products in `C` extend along `m` to functors
  `A ^ S ⟶ A` which preserve small colimits in each variable.
* `SSet.ColimitSketch.IsUniversal.exists_commAlgebra`: `A` is a convolution algebra.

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

end ColimitSketch.IsUniversal

namespace ColimitSketch

section

variable (C : Type (w + 1)) [Category.{w} C] [Limits.HasFiniteProducts C]

/-- The functor from the value at `⟨1⟩` of the monoid given by the products in `C` to the opposite of
the nerve of `Cᵒᵖ`. -/
noncomputable abbrev productEval : (FinPointed.productMonoid.{w, w + 1} C).obj (.mk 1) ⟶ (nerve Cᵒᵖ).op :=
  FinPointed.productMonoid.evalOne.{w, w + 1} C ≫ (nerve.opOpIso.{w, w + 1} C).hom

/-- The operations of the monoid given by the products in `C` are products. -/
lemma equivalentFunctors_productEval {n k : FinPointed.{w + 1}} (β : n ⟶ k) (l : Fin k.len) :
    EquivalentFunctors ((FinPointed.productMonoid.{w, w + 1} C).map β ≫
      (FinPointed.productMonoid.{w, w + 1} C).map (FinPointed.ρ l) ≫ productEval C)
        (piObj.lift (fun i : FinPointed.Hom.Over β l ↦
          (FinPointed.productMonoid.{w, w + 1} C).map (FinPointed.ρ i.val) ≫ productEval C) ≫
            nerveProductOp C _) := by
  have h := (FinPointed.productMonoid.equivalentFunctors_operation.{w, w + 1} C β l).comp_right
    (nerve.opOpIso.{w, w + 1} C).hom
  exact (EquivalentFunctors.of_eq rfl).trans (h.trans (.of_eq (lift_opOpIso_nerveProductOp
    fun i : FinPointed.Hom.Over β l ↦ (FinPointed.productMonoid.{w, w + 1} C).map
      (FinPointed.ρ i.val) ≫ FinPointed.productMonoid.evalOne.{w, w + 1} C).symm))

end

namespace IsUniversal

variable {C : Type (w + 1)} [Category.{w} C] [Limits.HasFiniteProducts C]
  {W : ConeClass (nerve Cᵒᵖ)} {Q : ObjectProperty QCat.{w + 1}} {A : SSet.{w + 1}}
  {m : (nerve Cᵒᵖ).op ⟶ A}

/-- The products in `C` induce multilinear operations on `A`. -/
theorem isMultilinearMonoid [A.Quasicategory] (hm : IsUniversal (X := ofCones.{w} W) Q m)
    (hA : Q ⟨A, inferInstance⟩)
    (hQ : ∀ ⦃D D' : QCat.{w + 1}⦄ (f : D ⟶ D'), QCat.IsCategoricalEquivalence f → (Q D ↔ Q D'))
    (hQ' : ∀ D, Q D → HasColimitsOfShapes smallShape.{w, w + 1} D.obj)
    (hX : ∀ D, Q D → Q ⟨(ofCones.{w} W).functors D.obj, inferInstance⟩)
    (hW : ∀ {S : Type} [Finite S] [DecidableEq S] (R : S → C) (j : S) ⦃J : SSet.{w + 1}⦄
      (q : J ⟶ nerve Cᵒᵖ), ∀ e ∈ W q, ∃ q' : J ⟶ nerve Cᵒᵖ, ∃ e' ∈ W q',
        (slice.objEquiv e').val =
          (slice.objEquiv e).val ≫ nerveMap (partialProduct R j).op) :
    IsMultilinearMonoid smallShape.{w, w + 1} (productEval C ≫ m) := by
  classical
  refine .of_isRestrictionEquivalence (X := ofCones.{w} W) (productEval C) m
    (fun S _ ↦ (IsRestrictionEquivalence.pi hQ hQ' (J := S) (fun _ ↦ hX)
      (fun _ _ hD ↦ hm.isRestrictionEquivalence hD) hA).2)
    fun n k β l ↦ ⟨nerveProductOp C _, ?_, equivalentFunctors_productEval C β l⟩
  exact fun i φ hφ ↦ hm.isContinuous i (φ ≫ nerveProductOp C _)
    (ofCones_rel_nerveProductOp hW hφ)

/-- Functors on powers of `C` which are multilinear over `A` are given by multilinear functors on
the powers of `A`. -/
theorem isWeakHomotopyEquivalence_toMultilinearOver [A.Quasicategory]
    (hm : IsUniversal (X := ofCones.{w} W) Q m)
    (hQ : ∀ ⦃D D' : QCat.{w + 1}⦄ (f : D ⟶ D'), QCat.IsCategoricalEquivalence f → (Q D ↔ Q D'))
    (hQ' : ∀ D, Q D → HasColimitsOfShapes smallShape.{w, w + 1} D.obj)
    (hX : ∀ D, Q D → Q ⟨(ofCones.{w} W).functors D.obj, inferInstance⟩) [Limits.HasInitial C]
    {n k : FinPointed.{w + 1}} (α : n ⟶ k) (l : Fin k.len) {D : SSet.{w + 1}}
    (hD : QCat.carrierClass Q D) :
    IsWeakHomotopyEquivalence (toMultilinearOver smallShape.{w, w + 1} D
      (fiberProjections (M := FinPointed.productMonoid.{w, w + 1} C) (productEval C ≫ m) α l)) := by
  let M := FinPointed.productMonoid.{w, w + 1} C
  let c := nerve.opOpIso.{w, w + 1} C
  have hn : IsCatEquiv (piObj.lift fun i ↦ M.map (FinPointed.ρ (n := n) i) ≫ productEval C) := by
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
  obtain ⟨_, hD⟩ := hD
  exact isWeakHomotopyEquivalence_toMultilinearOver_fiberProjections (X := ofCones.{w} W)
    (productEval C) m (fun S _ ↦ (IsRestrictionEquivalence.pi hQ hQ' (J := S) (fun _ ↦ hX)
      (fun _ _ hD ↦ hm.isRestrictionEquivalence hD) hD).2) ha hn α l

/-- A morphism whose components extend the products in `C` represents the operations of the monoid
given by these products. -/
lemma represents [IsColimitClass smallShape.{w, w + 1} (QCat.carrierClass Q)]
    (hA : QCat.carrierClass Q A) {a b : FinPointed.{w + 1}} (β : a ⟶ b)
    (g : constantSequence smallShape.{w, w + 1} hA a ⟶ constantSequence smallShape.{w, w + 1} hA b)
    (hg : g.1 = β) (hg' : ∀ l, EquivalentFunctors
      (piObj.map (fun _ : FinPointed.Hom.Over g.1 l ↦ m) ≫ functor g l)
        (nerveProductOp C (FinPointed.Hom.Over g.1 l) ≫ m)) :
    Represents (M := FinPointed.productMonoid.{w, w + 1} C) (productEval C ≫ m) hA β g := by
  subst hg
  exact ⟨rfl, fun l ↦ ((hg' l).comp_left (piObj.lift fun i : FinPointed.Hom.Over g.1 l ↦
    (FinPointed.productMonoid.{w, w + 1} C).map (FinPointed.ρ i.val) ≫ productEval C)).trans
      ((equivalentFunctors_productEval C g.1 l).comp_right m).symm⟩

end IsUniversal

/-- **Convolution algebras.** Let `m : C ⟶ A` be a functor to an object `A` of the class `Q`. A
commutative algebra `R` in the `∞`-operad of the members of `Q` and the functors which preserve
small colimits in each variable, with equivalences `e n` from the sequence `(A, …, A)` to `R⟨n⟩` over
the identity of `⟨n⟩`, is a convolution algebra if its operations extend the products in `C`: under
these equivalences, the operation of `R` given by a map `β` of finite pointed sets is each
morphism over `β` whose components extend the products in `C` along `m`. -/
structure IsConvolutionAlgebra {C : Type (w + 1)} [Category.{w} C] [Limits.HasFiniteProducts C]
    {Q : ObjectProperty QCat.{w + 1}} {A : SSet.{w + 1}} (m : (nerve Cᵒᵖ).op ⟶ A)
    [IsColimitClass smallShape.{w, w + 1} (QCat.carrierClass Q)] (hA : QCat.carrierClass Q A)
    (R : (InfinityOperad.commAlgebras (projection
        (toFinPointed smallShape.{w, w + 1} (QCat.carrierClass Q))) : SSet) _⦋0⦌)
    (e : ∀ n : FinPointed.{w + 2}, Edge
      ((vertexEquiv _).symm (constantSequence smallShape.{w, w + 1} hA (.mk n.len)))
      ((ihomOver.obj₀Equiv R.val).val.app (op ⦋0⦌) (nerveEquiv.symm n))) : Prop where
  isEquivalence (n) : (e n).IsEquivalence
  map_projection_edge (n) : ((e n).map (projection
    (toFinPointed smallShape.{w, w + 1} (QCat.carrierClass Q)))).edge =
      (nerve.edgeMk (𝟙 (FinPointed.mk.{w + 2} n.len))).edge
  homMk_comp_homMk ⦃a b : FinPointed.{w + 2}⦄ (β : a ⟶ b)
    (g : constantSequence smallShape.{w, w + 1} hA (.mk a.len) ⟶
      constantSequence smallShape.{w, w + 1} hA (.mk b.len)) (hg : g.1 = .mk β.toFun β.map_zero)
    (hg' : ∀ l, EquivalentFunctors
      (piObj.map (fun _ : FinPointed.Hom.Over g.1 l ↦ m) ≫ functor g l)
        (nerveProductOp C (FinPointed.Hom.Over g.1 l) ≫ m)) :
    homMk (e a) ≫ homMk ((nerve.edgeMk β).map (ihomOver.obj₀Equiv R.val).val) =
      homMk (edgeMk g) ≫ homMk (e b)

namespace IsUniversal

variable {C : Type (w + 1)} [Category.{w} C] [Limits.HasFiniteProducts C]
  {W : ConeClass (nerve Cᵒᵖ)} {Q : ObjectProperty QCat.{w + 1}} {A : SSet.{w + 1}}
  {m : (nerve Cᵒᵖ).op ⟶ A}

/-- **The convolution product.** The quasicategory `A` is a commutative algebra in the `∞`-operad of
the members of `Q` and the functors which preserve small colimits in each variable, whose operations
extend the products in `C` along `m`. -/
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
    ∃ R e, IsConvolutionAlgebra m hA R e := by
  obtain ⟨R, e, he, he', h⟩ := (hm.isMultilinearMonoid hA.choose_spec hQ hQ' hX
    hW).exists_commAlgebra hA fun n k α l D hD ↦
      hm.isWeakHomotopyEquivalence_toMultilinearOver hQ hQ' hX α l hD
  exact ⟨R, e, he, he', fun a b β g hg hg' ↦ h β g (represents hA _ g hg hg')⟩

end IsUniversal

end ColimitSketch

end SSet

end
