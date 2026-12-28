/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.Convolution
public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.MonoidFamily

/-!
# Maps of convolution algebras

Let `C` be a category with finite products, and let `m : C ⟶ A` and `m' : C ⟶ A'` be universal
functors for two classes of cones, with values in the members of a class `Q` of quasicategories with
small colimits. Then `A` and `A'` are commutative algebras, and their operations extend the products
in `C`. Let `L : A ⟶ A'` be a functor which preserves small colimits, with `m ≫ L = m'`. We show
that `L` underlies a map of commutative algebras. So `L` is a symmetric monoidal functor for the
convolution products, with all higher coherences.

This applies if `A` consists of the sheaves on a site, and `A'` is a localization of `A`.

## Main definitions

* `SSet.IsMultilinearMonoid.constantSequenceMap`: the morphism `(L, …, L)`.

## Main results

* `SSet.ColimitSketch.IsUniversal.exists_family_commAlgebras`: diagrams of convolution algebras.
* `SSet.ColimitSketch.IsUniversal.exists_edge_commAlgebras`: the map of algebras given by `L`.

## References

* J. Lurie, *Higher Algebra*, Proposition 2.2.1.9 and §4.8.1.
-/

public section

universe w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite Simplicial
  SimplicialCategory SimplicialNerve TauCeti

namespace SSet

open MultilinearOperators HomotopyCategory IsMultilinearMonoid

attribute [local instance] uliftCategory

/-- A projection, followed by a functor which preserves colimits, is multilinear if there is only
one variable. -/
lemma ColimitSketch.isContinuous_proj_comp {ι : Type*} {K : ι → SSet.{w}} {S : Type}
    [Subsingleton S] {A : S → SSet.{w}} {A' : SSet.{w}} (i : S) {L : A i ⟶ A'}
    (hL : PreservesColimitsOfShapes K L) :
    (ColimitSketch.pi fun j ↦ .ofSSet K (A j)).IsContinuous (piObj.proj A i ≫ L) := by
  have h := (mem_multilinear_obj_zero_iff _).1 (projSimplex_mem (K := K) A i (op ⦋0⦌))
  exact ((congrArg (ColimitSketch.IsContinuous _) (ihomObj₀Equiv_projSimplex A i)).mp h).comp hL

/-- The morphism `(L, …, L) : (A, …, A) ⟶ (A', …, A')` over the identity of `⟨n⟩`, for a functor `L`
which preserves colimits. -/
@[expose]
def IsMultilinearMonoid.constantSequenceMap {ι : Type*} {K : ι → SSet.{w}} {P : SSet.{w} → Prop}
    {A A' : SSet.{w}} (hA : P A) (hA' : P A') {L : A ⟶ A'} (hL : PreservesColimitsOfShapes K L)
    (n : FinPointed.{w}) : constantSequence K hA n ⟶ constantSequence K hA' n :=
  ⟨𝟙 n, fun l ↦ ⟨(ihomObj₀Equiv _ _).symm
    (piObj.proj (fun _ : FinPointed.Hom.Over (𝟙 n) l ↦ A) ⟨l, rfl⟩ ≫ L),
      (mem_multilinear_obj_zero_iff _).2 ((congrArg (ColimitSketch.IsContinuous _)
        (Equiv.apply_symm_apply _ _)).mpr (ColimitSketch.isContinuous_proj_comp
          (S := FinPointed.Hom.Over (𝟙 n) (show Fin n.len from l)) ⟨l, rfl⟩ hL))⟩⟩

namespace ColimitSketch.IsUniversal

variable {C : Type (w + 1)} [Category.{w} C] [Limits.HasFiniteProducts C] [Limits.HasInitial C]
  {Q : ObjectProperty QCat.{w + 1}} [IsColimitClass smallShape.{w, w + 1} (QCat.carrierClass Q)]

/-- **Diagrams of convolution algebras.** Let `m i : C ⟶ A i` be universal functors for classes of
cones `W i`, indexed by the objects of a category `J`, and suppose that for each morphism `f` of `J`
there is a functor `L f : A i ⟶ A j` which preserves small colimits with `m i ≫ L f = m j`. Then
each functor `E` from a category `I` to `J` lifts to a functor from `I` to the commutative algebras,
which takes `i` to the convolution algebra `A (E i)`, and a morphism `f` to a map of algebras which
is given by `L (E f)`. -/
theorem exists_family_commAlgebras {J : Type (w + 2)} [Category.{w + 1} J]
    {W : J → ConeClass (nerve Cᵒᵖ)} {A : J → SSet.{w + 1}} [∀ i, (A i).Quasicategory]
    {m : ∀ i, (nerve Cᵒᵖ).op ⟶ A i}
    (hm : ∀ i, IsUniversal (X := ofCones.{w} (W i)) Q (m i)) (hA : ∀ i, QCat.carrierClass Q (A i))
    (hQ : ∀ ⦃D D' : QCat.{w + 1}⦄ (f : D ⟶ D'), QCat.IsCategoricalEquivalence f → (Q D ↔ Q D'))
    (hQ' : ∀ D, Q D → HasColimitsOfShapes smallShape.{w, w + 1} D.obj)
    (hX : ∀ i D, Q D → Q ⟨(ofCones.{w} (W i)).functors D.obj, inferInstance⟩)
    (hW : ∀ i {S : Type} [Finite S] [DecidableEq S] (R : S → C) (j : S) ⦃J : SSet.{w + 1}⦄
      (q : J ⟶ nerve Cᵒᵖ), ∀ e ∈ W i q, ∃ q' : J ⟶ nerve Cᵒᵖ, ∃ e' ∈ W i q',
        (slice.objEquiv e').val =
          (slice.objEquiv e).val ≫ nerveMap (partialProduct R j).op)
    {L : ∀ ⦃i j : J⦄, (i ⟶ j) → (A i ⟶ A j)}
    (hL : ∀ ⦃i j : J⦄ (f : i ⟶ j), PreservesColimitsOfShapes smallShape.{w, w + 1} (L f))
    (hmL : ∀ ⦃i j : J⦄ (f : i ⟶ j), m i ≫ L f = m j)
    {I : Type (w + 2)} [SmallCategory I] (E : I ⥤ J) :
    ∃ (F : nerve I ⟶ InfinityOperad.commAlgebras (projection
        (toFinPointed smallShape.{w, w + 1} (QCat.carrierClass Q))))
      (e : ∀ (i : I) (n : FinPointed.{w + 2}), Edge
        ((vertexEquiv _).symm (constantSequence smallShape.{w, w + 1} (hA (E.obj i)) (.mk n.len)))
        ((ihomOver.obj₀Equiv (F.app (op ⦋0⦌) (nerveEquiv.symm i)).val).val.app (op ⦋0⦌)
          (nerveEquiv.symm n))),
      (∀ i, IsConvolutionAlgebra (m (E.obj i)) (hA (E.obj i))
        (F.app (op ⦋0⦌) (nerveEquiv.symm i)) (e i)) ∧
      ∀ ⦃i j : I⦄ (f : i ⟶ j) (n : FinPointed.{w + 2}),
        homMk (e i n) ≫ homMk ((((nerve.edgeMk f).map F).map
          (InfinityOperad.commAlgebras.eval _ n)).ofEq
            (InfinityOperad.commAlgebras.eval_app _ _) (InfinityOperad.commAlgebras.eval_app _ _)) =
              homMk (edgeMk (constantSequenceMap (hA _) (hA _) (hL (E.map f)) (.mk n.len))) ≫
                homMk (e j n) := by
  let M := FinPointed.productMonoid.{w, w + 1} C
  have hM (i : J) : IsMultilinearMonoid smallShape.{w, w + 1} (productEval C ≫ m i) :=
    (hm i).isMultilinearMonoid (hA i).choose_spec hQ hQ' (hX i) (hW i)
  have hmL' ⦃i j : J⦄ (f : i ⟶ j) :
      (productEval C ≫ m i) ≫ L f = productEval C ≫ m j :=
    (Category.assoc _ _ _).trans (congrArg (productEval C ≫ ·) (hmL f))
  have hM' ⦃i j : J⦄ (f : i ⟶ j) :
      IsMultilinearAlong smallShape.{w, w + 1} (productEval C ≫ m i) (productEval C ≫ m j) := by
    have h := (hM i).isMultilinearAlong_comp (hL f)
    rwa [hmL' f] at h
  obtain ⟨F, e, he, he', h, h'⟩ := IsMultilinearAlong.exists_commAlgebras hM' hA
    (fun i n k α l D hD ↦
      (hm i).isWeakHomotopyEquivalence_toMultilinearOver hQ hQ' (hX i) α l hD) E
  refine ⟨F, e, fun i ↦ ⟨he i, he' i, fun a b β g hg hg' ↦ h i β g
    (represents (hA (E.obj i)) _ g hg hg')⟩, fun i j f n ↦ h' f n _ ⟨rfl, fun l ↦
      EquivalentFunctors.of_eq ?_⟩⟩
  have h₀ : functor (constantSequenceMap (K := smallShape.{w, w + 1}) (hA (E.obj i)) (hA (E.obj j))
      (hL (E.map f)) (.mk n.len)) l = piObj.proj _ ⟨l, rfl⟩ ≫ L (E.map f) :=
    Equiv.apply_symm_apply _ _
  refine (congrArg (_ ≫ ·) h₀).trans ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ L (E.map f))
    (piObj.lift_proj _ _)).trans ?_)
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (hmL' (E.map f))).trans ?_)
  exact (Category.id_comp _).symm.trans (congrArg (· ≫ _) (M.map_id _).symm)

section Pair

variable {A A' : SSet.{w + 1}}

/-- The family with two members. -/
private def pairObj (A A' : SSet.{w + 1}) : Fin 2 → SSet.{w + 1} :=
  Fin.cases A fun _ ↦ A'

/-- The functors to the members of a pair. -/
private def pairHom {T : SSet.{w + 1}} (m : T ⟶ A) (m' : T ⟶ A') : ∀ i, T ⟶ pairObj A A' i :=
  Fin.cases m fun _ ↦ m'

/-- The functor between the members of a pair. -/
private def pairMap (L : A ⟶ A') : ∀ i j : Fin 2, i ≤ j → (pairObj A A' i ⟶ pairObj A A' j) :=
  Fin.cases (Fin.cases (fun _ ↦ 𝟙 A) fun _ _ ↦ L) fun i ↦
    Fin.cases (fun h ↦ absurd h (by simp)) fun _ _ ↦ 𝟙 A'

/-- **Maps of convolution algebras.** Let `m : C ⟶ A` and `m' : C ⟶ A'` be universal functors for
classes of cones `W` and `W'`, and let `L : A ⟶ A'` be a functor which preserves small colimits,
with `m ≫ L = m'`. Then there are convolution algebras `R` and `R'` on `A` and `A'`, and a map
of commutative algebras `a : R ⟶ R'` which is given at `⟨n⟩` by the family of functors
`(L, …, L)`. In particular, for `n = 1`, the functor underlying `a` is `L`. -/
theorem exists_edge_commAlgebras [A.Quasicategory] [A'.Quasicategory]
    {W W' : ConeClass (nerve Cᵒᵖ)} {m : (nerve Cᵒᵖ).op ⟶ A} {m' : (nerve Cᵒᵖ).op ⟶ A'}
    (hm : IsUniversal (X := ofCones.{w} W) Q m) (hm' : IsUniversal (X := ofCones.{w} W') Q m')
    (hA : QCat.carrierClass Q A) (hA' : QCat.carrierClass Q A')
    (hQ : ∀ ⦃D D' : QCat.{w + 1}⦄ (f : D ⟶ D'), QCat.IsCategoricalEquivalence f → (Q D ↔ Q D'))
    (hQ' : ∀ D, Q D → HasColimitsOfShapes smallShape.{w, w + 1} D.obj)
    (hX : ∀ D, Q D → Q ⟨(ofCones.{w} W).functors D.obj, inferInstance⟩)
    (hX' : ∀ D, Q D → Q ⟨(ofCones.{w} W').functors D.obj, inferInstance⟩)
    (hW : ∀ {S : Type} [Finite S] [DecidableEq S] (R : S → C) (j : S) ⦃J : SSet.{w + 1}⦄
      (q : J ⟶ nerve Cᵒᵖ), ∀ e ∈ W q, ∃ q' : J ⟶ nerve Cᵒᵖ, ∃ e' ∈ W q',
        (slice.objEquiv e').val = (slice.objEquiv e).val ≫ nerveMap (partialProduct R j).op)
    (hW' : ∀ {S : Type} [Finite S] [DecidableEq S] (R : S → C) (j : S) ⦃J : SSet.{w + 1}⦄
      (q : J ⟶ nerve Cᵒᵖ), ∀ e ∈ W' q, ∃ q' : J ⟶ nerve Cᵒᵖ, ∃ e' ∈ W' q',
        (slice.objEquiv e').val = (slice.objEquiv e).val ≫ nerveMap (partialProduct R j).op)
    {L : A ⟶ A'} (hL : PreservesColimitsOfShapes smallShape.{w, w + 1} L) (hmL : m ≫ L = m') :
    ∃ R e R' e' a, IsConvolutionAlgebra m hA R e ∧ IsConvolutionAlgebra m' hA' R' e' ∧
      ∀ n : FinPointed.{w + 2},
        homMk (e n) ≫ homMk (((show Edge (X := InfinityOperad.commAlgebras (projection
          (toFinPointed smallShape.{w, w + 1} (QCat.carrierClass Q)))) R R' from a).map
          (InfinityOperad.commAlgebras.eval _ n)).ofEq
            (InfinityOperad.commAlgebras.eval_app _ _) (InfinityOperad.commAlgebras.eval_app _ _)) =
              homMk (edgeMk (constantSequenceMap hA hA' hL (.mk n.len))) ≫ homMk (e' n) := by
  let W₂ : Fin 2 → ConeClass (nerve Cᵒᵖ) := Fin.cases W fun _ ↦ W'
  have : ∀ i, (pairObj A A' i).Quasicategory :=
    Fin.cases ‹A.Quasicategory› fun _ ↦ ‹A'.Quasicategory›
  have h₁ : ∀ i, IsUniversal (X := ofCones.{w} (W₂ i)) Q (pairHom m m' i) :=
    Fin.cases hm fun _ ↦ hm'
  have h₂ : ∀ i, QCat.carrierClass Q (pairObj A A' i) := Fin.cases hA fun _ ↦ hA'
  have h₃ : ∀ i D, Q D → Q ⟨(ofCones.{w} (W₂ i)).functors D.obj, inferInstance⟩ :=
    Fin.cases hX fun _ ↦ hX'
  have h₄ : ∀ i {S : Type} [Finite S] [DecidableEq S] (R : S → C) (j : S) ⦃J : SSet.{w + 1}⦄
      (q : J ⟶ nerve Cᵒᵖ), ∀ e ∈ W₂ i q, ∃ q' : J ⟶ nerve Cᵒᵖ, ∃ e' ∈ W₂ i q',
        (slice.objEquiv e').val = (slice.objEquiv e).val ≫ nerveMap (partialProduct R j).op :=
    Fin.cases hW fun _ ↦ hW'
  have h₅ : ∀ i j (h : i ≤ j),
      PreservesColimitsOfShapes smallShape.{w, w + 1} (pairMap L i j h) :=
    Fin.cases (Fin.cases (fun _ _ _ hφ ↦ hφ) fun _ _ ↦ hL) fun i ↦
      Fin.cases (fun h ↦ absurd h (by simp)) fun _ _ _ _ hφ ↦ hφ
  have h₆ : ∀ i j (h : i ≤ j), pairHom m m' i ≫ pairMap L i j h = pairHom m m' j :=
    Fin.cases (Fin.cases (fun _ ↦ Category.comp_id m) fun _ _ ↦ hmL) fun i ↦
      Fin.cases (fun h ↦ absurd h (by simp)) fun _ _ ↦ Category.comp_id m'
  let J := ULift.{w + 2} (AsSmall.{w + 1} (Fin 2))
  let E : AsSmall.{w + 2} (Fin 2) ⥤ J := AsSmall.down ⋙ AsSmall.up ⋙ ULift.upFunctor
  let G : J ⥤ Fin 2 := ULift.downFunctor ⋙ AsSmall.down
  obtain ⟨F, e, h, h'⟩ := exists_family_commAlgebras (J := J) (A := fun i ↦ pairObj A A' (G.obj i))
    (W := fun i ↦ W₂ (G.obj i)) (m := fun i ↦ pairHom m m' (G.obj i))
    (fun i ↦ h₁ (G.obj i)) (fun i ↦ h₂ (G.obj i)) hQ hQ' (fun i ↦ h₃ (G.obj i))
    (fun i ↦ h₄ (G.obj i)) (L := fun i j f ↦ pairMap L _ _ (leOfHom (G.map f)))
    (fun i j f ↦ h₅ _ _ _) (fun i j f ↦ h₆ _ _ _) E
  exact ⟨_, e (AsSmall.up.obj 0), _, e (AsSmall.up.obj 1),
    (nerve.edgeMk (AsSmall.up.map (homOfLE (Fin.zero_le 1)))).map F,
    h (AsSmall.up.obj 0), h (AsSmall.up.obj 1),
      h' (AsSmall.up.map (homOfLE (Fin.zero_le 1)))⟩

end Pair

end ColimitSketch.IsUniversal

end SSet

end
