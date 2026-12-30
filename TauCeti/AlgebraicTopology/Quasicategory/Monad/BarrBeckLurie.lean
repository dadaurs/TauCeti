/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Monad.Comparison
public import TauCeti.AlgebraicTopology.Quasicategory.SplitDiagram
import TauCeti.AlgebraicTopology.Quasicategory.CardinalSmallColimit
import TauCeti.AlgebraicTopology.Quasicategory.FullyFaithful.ColimitGeneration
import TauCeti.AlgebraicTopology.Quasicategory.Limit.Shapes
import TauCeti.AlgebraicTopology.Quasicategory.Monad.Resolution

/-!
# The Barr–Beck–Lurie theorem

Let `F ⊣ G` be an adjunction of quasicategories, with `F : C ⟶ D`, let `T` be the homotopy coherent
monad on `C` with underlying endofunctor `F ≫ G`, and let `K : D ⟶ T.algebras` be the comparison
functor. The Barr–Beck–Lurie theorem states that `K` is a categorical equivalence if and only if

* `G` is conservative, and
* every simplicial object of `D` whose image under `G` is split has a colimit, and `G` preserves it.

These conditions are the structure `SSet.IsBarrBeck`. Coherent monads and their algebras are those
of Riehl and Verity: a monad is a strict action of the nerve of the category of finite ordinals, and
its algebras are the equivariant maps out of the nerve of the category of ordinals with a top
element.

## Strategy of the proof

The forgetful functor `U : T.algebras ⟶ C` satisfies the conditions, because colimits of split
simplicial objects are preserved by every functor and `U` creates the colimits that are preserved by
the powers of the monad. The conditions are invariant under equivalences.

Conversely, every algebra is the colimit of a `U`-split simplicial diagram of free algebras. A free
algebra is of the form `K (F c)`, and `K` is fully faithful on maps out of `F c`. If `G` satisfies
the conditions then `K` is conservative, and lifts of these diagrams to `D` have colimits that `K`
preserves. By `SSet.QCat.isCategoricalEquivalence_of_exists_isColimitCocone`, the functor `K` is a
categorical equivalence.

## Main definitions

* `SSet.IsBarrBeck`: the conditions of the Barr–Beck–Lurie theorem.

## Main results

* `SSet.CoherentMonad.isBarrBeck_forget`: the forgetful functor satisfies the conditions.
* `SSet.CoherentMonad.isCategoricalEquivalence_iff_isBarrBeck`: the criterion for a functor to the
  algebras over a coherent monad.
* `CategoryTheory.Bicategory.Adjunction.exists_coherentMonad_isCategoricalEquivalence_iff`: the
  Barr–Beck–Lurie theorem for an adjunction.

## References

* J. Lurie, *Higher Algebra*, Theorem 4.7.3.5.
* E. Riehl and D. Verity, *Homotopy coherent adjunctions and the formal theory of monads*,
  Adv. Math. 286 (2016), 802–888, §7.
* The Golden Library (`formal-math-library/quantum-topology`, Apache 2.0) contains a proof for
  algebra objects of the monoidal quasicategory of endofunctors, in
  `Canon/InfinityCat/BarrBeckLurie`.
-/

public section

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory MonoidalClosed SSet SSet.QCat
  SSet.HomotopyCategory

namespace SSet

/-- A functor `G : D ⟶ C` of quasicategories *satisfies the Barr–Beck condition* if it is
conservative, every simplicial object `p` of `D` such that `p ≫ G` is split has a colimit, and `G`
preserves the colimits of these simplicial objects. -/
structure IsBarrBeck {C D : SSet.{u}} (G : D ⟶ C) : Prop where
  /-- `G` is conservative. -/
  isEquivalence_of_map ⦃x y : D _⦋0⦌⦄ (e : Edge x y) : (e.map G).IsEquivalence → e.IsEquivalence
  /-- `G`-split simplicial objects have a colimit. -/
  exists_isColimitCocone (p : simplicialShape.{u} ⟶ D) : IsSplitSimplicialObject (p ≫ G) →
    ∃ φ : join simplicialShape.{u} Δ[0] ⟶ D, join.inl _ _ ≫ φ = p ∧ IsColimitCocone φ
  /-- `G` preserves the colimits of `G`-split simplicial objects. -/
  isColimitCocone_comp (φ : join simplicialShape.{u} Δ[0] ⟶ D) :
    IsSplitSimplicialObject ((join.inl _ _ ≫ φ) ≫ G) → IsColimitCocone φ → IsColimitCocone (φ ≫ G)

namespace CoherentMonad

variable {C D : QCat.{u}} {T : CoherentMonad C.obj} {K : D.obj ⟶ T.algebras} {G : D.obj ⟶ C.obj}

/-- A cocone of algebras under a simplicial object whose underlying simplicial object is split is a
colimit cocone if the underlying cocone is. -/
theorem algebras.isColimitCocone_of_isSplitSimplicialObject
    {φ : join simplicialShape.{u} Δ[0] ⟶ T.algebras}
    (hφ : IsSplitSimplicialObject (join.inl _ _ ≫ φ ≫ T.forget))
    (h : IsColimitCocone (φ ≫ T.forget)) : IsColimitCocone φ :=
  algebras.isColimitCocone_of_forall_pow fun c ↦ by
    rw [← Category.assoc]
    exact IsSplitSimplicialObject.isColimitCocone_comp hφ h _

/-- **The forgetful functor of algebras satisfies the Barr–Beck condition.** -/
theorem isBarrBeck_forget (T : CoherentMonad C.obj) : IsBarrBeck T.forget where
  isEquivalence_of_map _ _ e := (algebras.isEquivalence_map_forget_iff e).1
  exists_isColimitCocone p hp := by
    obtain ⟨ψ, hψ, hψ'⟩ := hp.exists_isColimitCocone
    obtain ⟨φ, hφ, -, hφ'⟩ := algebras.exists_isColimitCocone_of_forall_pow p ψ hψ fun c ↦
      IsSplitSimplicialObject.isColimitCocone_comp (hψ ▸ hp) hψ' _
    exact ⟨φ, hφ, hφ'⟩
  isColimitCocone_comp φ hp hφ := by
    obtain ⟨ψ, hψ, hψ'⟩ := hp.exists_isColimitCocone
    obtain ⟨φ', h, h', h''⟩ := algebras.exists_isColimitCocone_of_forall_pow _ ψ hψ fun c ↦
      IsSplitSimplicialObject.isColimitCocone_comp (hψ ▸ hp) hψ' _
    exact h''.comp_of_comp hφ h (h' ▸ hψ')

end CoherentMonad

/-- The Barr–Beck condition is invariant under categorical equivalences of the source. -/
theorem IsBarrBeck.comp_of_isCategoricalEquivalence {C D E : QCat.{u}} {G : E.obj ⟶ C.obj}
    (hG : IsBarrBeck G) {K : D ⟶ E} (hK : IsCategoricalEquivalence K) :
    IsBarrBeck (K.hom ≫ G) := by
  have := hK.isFullyFaithful
  have key (p : simplicialShape.{u} ⟶ D.obj) (hp : IsSplitSimplicialObject (p ≫ K.hom ≫ G)) :
      ∃ φ : join simplicialShape.{u} Δ[0] ⟶ D.obj, join.inl _ _ ≫ φ = p ∧ IsColimitCocone φ ∧
        IsColimitCocone (φ ≫ K.hom) := by
    obtain ⟨d, hd, hd'⟩ := hK.exists_isColimit p ((exists_isColimitCocone_iff _).1
      (hG.exists_isColimitCocone (p ≫ K.hom) (by rwa [Category.assoc])))
    exact ⟨_, (coslice.objEquiv d).property, (isColimitCocone_iff d).2 hd,
      (isColimitCocone_comp_iff d K.hom _).2 hd'⟩
  refine ⟨fun _ _ e he ↦ ?_, fun p hp ↦ ?_, fun φ hp hφ ↦ ?_⟩
  · exact (Edge.isEquivalence_map_iff_of_isFullyFaithful K.hom e).1
      (hG.isEquivalence_of_map _ ((Edge.isEquivalence_iff_of_edge_eq rfl).1 he))
  · obtain ⟨φ, h, h', -⟩ := key p hp
    exact ⟨φ, h, h'⟩
  · obtain ⟨φ', h, h', h''⟩ := key _ hp
    rw [← Category.assoc]
    refine hG.isColimitCocone_comp _ (by simpa only [Category.assoc] using hp) ?_
    exact h'.comp_of_comp hφ h h''

namespace CoherentMonad

variable {C D : QCat.{u}} {T : CoherentMonad C.obj} {G : D.obj ⟶ C.obj}

/-- An equivalence has an inverse, which is an equivalence. -/
private lemma exists_isEquivalence_inv {X : SSet.{u}} [X.Quasicategory] {x y : X _⦋0⦌}
    {e : X.Edge x y} (he : e.IsEquivalence) : ∃ e' : X.Edge y x, e'.IsEquivalence := by
  have := e.isEquivalence_iff_isIso_homotopyCategoryHomMk.1 he
  obtain ⟨e', he'⟩ := homMk_surjective (inv (homMk e))
  exact ⟨e', e'.isEquivalence_iff_isIso_homotopyCategoryHomMk.2 (he' ▸ inferInstance)⟩

/-- Postcomposition acts on functors by composition. -/
private lemma post_app {X Y Z : SSet.{u}} (p : X ⟶ Y) (q : Y ⟶ Z) :
    ((ihom X).map q).app _ ((ihomObj₀Equiv _ _).symm p) = (ihomObj₀Equiv _ _).symm (p ≫ q) := by
  rw [Equiv.eq_symm_apply, ihomObj₀Equiv_ihom_map_app, Equiv.apply_symm_apply]

/-- **The Barr–Beck–Lurie criterion.** Let `T` be a homotopy coherent monad on `C` and `K : D ⟶
T.algebras` a functor. Suppose that every free algebra is equivalent to an object `K x` such that
`K` induces weak homotopy equivalences on the mapping spaces out of `x`. Then `K` is a categorical
equivalence if and only if the composite `D ⟶ T.algebras ⟶ C` satisfies the Barr–Beck condition. -/
theorem isCategoricalEquivalence_iff_isBarrBeck (K : D ⟶ (⟨T.algebras, inferInstance⟩ : QCat.{u}))
    (hK : ∀ c : C.obj _⦋0⦌, ∃ (x : D.obj _⦋0⦌)
      (e : (T.algebras : SSet).Edge (T.free.app _ c) (K.hom.app _ x)), e.IsEquivalence ∧
        ∀ d, IsWeakHomotopyEquivalence (rightMappingSpace.map x d K.hom)) :
    IsCategoricalEquivalence K ↔ IsBarrBeck (K.hom ≫ T.forget) := by
  refine ⟨fun h ↦ T.isBarrBeck_forget.comp_of_isCategoricalEquivalence h, fun h ↦ ?_⟩
  refine isCategoricalEquivalence_of_exists_isColimitCocone K (fun _ _ e he ↦
    h.isEquivalence_of_map e ((Edge.isEquivalence_iff_of_edge_eq rfl).1 (he.map T.forget)))
    fun y ↦ ?_
  obtain ⟨φ, hφ, hy, hfree, S, hS⟩ := algebras.exists_isColimitCocone_free y
  refine ⟨_, φ, hφ, by rw [hy, Equiv.apply_symm_apply], fun k ↦ ?_, fun L e he ↦ ?_⟩
  · obtain ⟨n, hc⟩ := hfree k
    obtain ⟨x, e, he, hx⟩ := hK ((T.pow n).app _ (T.forget.app _ y))
    obtain ⟨e', he'⟩ := exists_isEquivalence_inv he
    exact ⟨x, e'.ofEq rfl (by rw [← hc, NatTrans.comp_app_apply]),
      (Edge.isEquivalence_ofEq_iff _ _).2 he', hx⟩
  · -- The underlying simplicial object of `L` is equivalent to that of the resolution.
    obtain ⟨e', he'⟩ := exists_isEquivalence_inv (he.map ((ihom _).map T.forget))
    have hs : IsSplitSimplicialObject (L ≫ K.hom ≫ T.forget) := by
      refine IsSplitSimplicialObject.of_isEquivalence (p := join.inl _ _ ≫ φ ≫ T.forget)
        ((isSplitSimplicialObject_iff _).2 ⟨S, hS.symm⟩) (e'.ofEq ?_ ?_)
        ((Edge.isEquivalence_ofEq_iff _ _).2 he')
      · exact (post_app _ _).trans (congrArg _ (Category.assoc _ _ _))
      · exact (post_app _ _).trans (congrArg _ (Category.assoc _ _ _))
    obtain ⟨ψ, rfl, hψ⟩ := h.exists_isColimitCocone L hs
    refine ⟨ψ, rfl, hψ, algebras.isColimitCocone_of_isSplitSimplicialObject ?_ ?_⟩
    · simpa only [Category.assoc] using hs
    · rw [Category.assoc]
      exact h.isColimitCocone_comp ψ hs hψ

end CoherentMonad

end SSet

namespace CategoryTheory.Bicategory.Adjunction

variable {C D : QCat.{u}} {F : C ⟶ D} {G : D ⟶ C}

/-- **The Barr–Beck–Lurie theorem** (HA 4.7.3.5). Let `F ⊣ G` be an adjunction of quasicategories.
There are a homotopy coherent monad `T` with underlying endofunctor `F ≫ G` and a functor `K` from
`D` to the algebras over `T`, whose composite with the forgetful functor is `G`, such that `K (F c)`
is equivalent to the free algebra on `c`, and such that `K` is a categorical equivalence if and only
if `G` is conservative, `D` has colimits of `G`-split simplicial objects, and `G` preserves them. -/
theorem exists_coherentMonad_isCategoricalEquivalence_iff (adj : Bicategory.Adjunction F G) :
    ∃ (T : CoherentMonad C.obj) (K : D ⟶ (⟨T.algebras, inferInstance⟩ : QCat.{u})),
      T.endofunctor = F.hom ≫ G.hom ∧ K.hom ≫ T.forget = G.hom ∧
      (∀ c : C.obj _⦋0⦌, ∃ e : (T.algebras : SSet).Edge (T.free.app _ c)
        (K.hom.app _ (F.hom.app _ c)), e.IsEquivalence) ∧
      (IsCategoricalEquivalence K ↔ IsBarrBeck G.hom) := by
  obtain ⟨T, K, hT, hK, h⟩ := adj.exists_coherentMonad
  refine ⟨T, ObjectProperty.homMk K, hT, hK, fun c ↦ (h c).1, ?_⟩
  rw [CoherentMonad.isCategoricalEquivalence_iff_isBarrBeck]
  · exact iff_of_eq (congrArg IsBarrBeck hK)
  · intro c
    obtain ⟨⟨e, he⟩, h'⟩ := h c
    exact ⟨_, e, he, h'⟩

end CategoryTheory.Bicategory.Adjunction
