/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.CoCartesianTransformation
public import TauCeti.AlgebraicTopology.Quasicategory.Limit.Presentation
public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexBarrBeck
public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexPresentation
import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.Criterion
import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.SimplicialUniversalArrow
import TauCeti.AlgebraicTopology.SimplicialNerve.Comma

/-!
# Quasicategories with `κ`-small colimits are monadic over Cat∞

Let `κ` be an uncountable cardinal. The forgetful functor from the quasicategory of small
quasicategories with `κ`-small colimits to Cat∞ has a left adjoint, the free completion under
`κ`-small colimits. By the Barr–Beck–Lurie theorem, `RexCardinal κ` is the quasicategory of algebras
over the resulting monad.

## Main definitions

* `SSet.IsFreeCompletion K k`: the map `k : X ⟶ B` exhibits `B` as the free completion of `X`
  under colimits of the shapes `K`.

## Main results

* `SSet.exists_isFreeCompletion`: existence of free completions.
* `SSet.exists_adjunction_rexForget`: the left adjoint of the forgetful functor.
* `SSet.exists_coherentMonad_isCategoricalEquivalence_rexForget`: monadicity.

## References

* P. Scholze, *Geometry and Higher Category Theory*, Theorem 2.9.
* J. Lurie, *Higher Topos Theory*, Proposition 5.3.6.2.
-/

public section

open CategoryTheory MonoidalClosed MorphismProperty SimplicialCategory SimplicialNerve Simplicial
  SSet.QCat

universe w

namespace SSet

variable {κ : Cardinal.{w}}

/-- A map `k : X ⟶ B` exhibits `B` as the *free completion of `X` under colimits of the shapes `K`*
if it presents `B` by the generators `X` without relations. -/
abbrev IsFreeCompletion {ι : Type w} (K : ι → SSet.{w}) {X B : SSet.{w}} (k : X ⟶ B) : Prop :=
  IsColimitPresentation K (fun _ _ ↦ False) k

/-- Every small simplicial set has a free completion. -/
theorem exists_isFreeCompletion {ι : Type w} [Small.{w} ι] (K : ι → SSet.{w}) (X : SSet.{w}) :
    ∃ (B : SSet.{w}) (k : X ⟶ B), IsFreeCompletion K k := by
  obtain ⟨L, ⟨e⟩⟩ := exists_iso_uliftFunctor_obj.{w, w} X
  obtain ⟨B, k, hk⟩ := exists_isColimitPresentation.{w, w} K L (fun _ _ ↦ False)
  refine ⟨_, e.inv ≫ SSet.uliftFunctor.{w, w}.map k, hk.quasicategory, hk.hasColimitsOfShapes,
    fun _ h ↦ h.elim, fun Y S _ _ p _ hY hp s t w _ ht ↦ ?_⟩
  obtain ⟨l, hl, hl', hl''⟩ := hk.exists_lift p hY hp (e.hom ≫ s) t
    (by rw [Category.assoc, w, Category.assoc, e.hom_inv_id_assoc]) (fun _ _ h ↦ h.elim) ht
  exact ⟨l, by rw [Category.assoc, hl, e.inv_hom_id_assoc], hl', hl''⟩

section Adjunction

variable {ι : Type w} {K : ι → SSet.{w}} (hK : IsCardinalShapeFamily κ K) {X B : QCat.{w}}
  (hB : IsRexObject.{w, w} κ B) (k : X ⟶ B)

/-- The simplicial functor underlying the forgetful functor. -/
private noncomputable abbrev incl (κ : Cardinal.{w}) :
    EnrichedFunctor SSet.{w} (RexSimplicial.{w, w} κ) CatInftyΔ.{w} :=
  inclusion (fun X ↦ IsRexObject.{w, w} κ (CatInftyΔ.toQCat.obj X))
    ((preservesCardinalSmallColimits κ).inverseImage CatInftyΔ.toQCat)

/-- The unit of the free completion as a morphism of the simplicial presentation of Cat∞. -/
private noncomputable def unitHom : CatInftyΔ.ofQCat X ⟶ (incl κ).obj (rexMk B hB) :=
  ObjectProperty.homMk (InducedCategory.homMk k.hom)

private lemma incl_map_eHomWhiskerRight (Y : RexSimplicial.{w, w} κ) :
    ((incl κ).map (rexMk B hB) Y ≫ eHomWhiskerRight SSet (unitHom hB k) ((incl κ).obj Y)) ≫
      CatInftyΔ.forget.map _ _ = rexι hB Y.property ≫ (pre k.hom).app Y.obj.obj.obj.toSSet := by
  have h := CatInftyΔ.eHomWhiskerRight_comp_map CatInftyΔ.forget (unitHom hB k) k.hom
    (CoreEnriched.eHomEquiv_ι _) ((incl κ).obj Y)
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (h.trans
    (congrArg (_ ≫ ·) (eHomWhiskerRight_eq k.hom _)))).trans ?_)
  exact (Category.assoc _ _ _).symm

include hK in
private lemma rlp_incl_map (hk : IsFreeCompletion K k.hom) (Y : RexSimplicial.{w, w} κ) :
    (monomorphisms SSet.{w}).rlp ((incl κ).map (rexMk B hB) Y ≫
      eHomWhiskerRight SSet (unitHom hB k) ((incl κ).obj Y)) := by
  rintro S T i hi
  have : Mono i := hi
  refine ⟨fun {v t} sq ↦ ?_⟩
  obtain ⟨l, hl, hl'⟩ := hk.exists_comp_rexι_comp_pre_eq hK hB Y.property i
    (t ≫ CatInftyΔ.forget.map _ _) v
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ CatInftyΔ.forget.map _ _) sq.w).symm.trans
      ((Category.assoc _ _ _).trans (congrArg (v ≫ ·) (incl_map_eHomWhiskerRight hB k Y)))))
    (fun _ _ _ h ↦ h.elim) fun x ↦ (Edge.edge_mem_core_iff _).1 (t.app _ x).property
  refine ⟨⟨⟨l, hl, ?_⟩⟩⟩
  refine (cancel_mono (CatInftyΔ.forget.map _ _)).1 ((Category.assoc _ _ _).trans ?_)
  exact (congrArg (l ≫ ·) (incl_map_eHomWhiskerRight hB k Y)).trans hl'

end Adjunction

/-- The forgetful functor as a morphism of quasicategories. -/
noncomputable abbrev rexForgetFunctor (κ : Cardinal.{w}) :
    (⟨RexCardinal.{w, w} κ, inferInstance⟩ : QCat.{w + 1}) ⟶ ⟨catInfty.{w}, inferInstance⟩ :=
  ObjectProperty.homMk (rexForget κ)

/-- The free completion is a universal arrow. -/
theorem exists_isInitialVertex_comma_rexForget {ι : Type w} {K : ι → SSet.{w}}
    (hK : IsCardinalShapeFamily κ K) {X B : QCat.{w}} (hB : IsRexObject.{w, w} κ B) {k : X ⟶ B}
    (hk : IsFreeCompletion K k.hom) :
    ∃ z : (comma (rexForget κ) ((vertexEquiv _).symm (CatInftyΔ.ofQCat X))) _⦋0⦌,
      IsInitialVertex z ∧ (comma.π _ _).app _ z = (vertexEquiv _).symm (rexMk B hB) :=
  exists_isInitialVertex_comma (incl κ) (unitHom hB k) (rlp_incl_map hK hB k hk)

/-- The forgetful functor on vertices. -/
lemma rexForget_app_vertexEquiv_symm {B : QCat.{w}} (hB : IsRexObject.{w, w} κ B) :
    (rexForget κ).app _ ((vertexEquiv _).symm (rexMk B hB)) =
      (vertexEquiv _).symm (CatInftyΔ.ofQCat B) :=
  simplicialNerveMap_app_vertexEquiv_symm (incl κ) _

/-- The edge of Cat∞ given by a free completion is a universal arrow. -/
theorem isUniversalArrow_of_isFreeCompletion {ι : Type w} {K : ι → SSet.{w}}
    (hK : IsCardinalShapeFamily κ K) {X B : QCat.{w}} (hB : IsRexObject.{w, w} κ B) {k : X ⟶ B}
    (hk : IsFreeCompletion K k.hom) {c : catInfty.{w} _⦋0⦌} {d : RexCardinal.{w, w} κ _⦋0⦌}
    (m : Edge c ((rexForget κ).app _ d)) (hc : c = (vertexEquiv _).symm (CatInftyΔ.ofQCat X))
    (hd : d = (vertexEquiv _).symm (rexMk B hB))
    (hm : m.edge = (edgeMk (ObjectProperty.homMk (InducedCategory.homMk k.hom) :
      CatInftyΔ.ofQCat X ⟶ CatInftyΔ.ofQCat B)).edge) :
    IsUniversalArrow (rexForget κ) m := by
  subst hc hd
  convert isUniversalArrow_edgeMk (incl κ) (unitHom hB k) (rlp_incl_map hK hB k hk)
  exact Edge.ext (hm.trans (arrowMk_edge (incl κ) (unitHom hB k)).symm)

/-- **The free completion under `κ`-small colimits.** For an uncountable cardinal `κ`, the forgetful
functor from quasicategories with `κ`-small colimits to Cat∞ has a left adjoint. Its value at `X` is
the free completion of `X` under `κ`-small colimits. -/
theorem exists_adjunction_rexForget (hκ : Cardinal.aleph0 < κ) :
    ∃ L, Nonempty (Bicategory.Adjunction L (rexForgetFunctor κ)) ∧
      ∀ {ι : Type w} {K : ι → SSet.{w}} (_ : IsCardinalShapeFamily κ K) {X B : QCat.{w}}
        (hB : IsRexObject.{w, w} κ B) {k : X ⟶ B}, IsFreeCompletion K k.hom →
          ∃ e : Edge (L.hom.app _ ((vertexEquiv _).symm (CatInftyΔ.ofQCat X)))
            ((vertexEquiv _).symm (rexMk B hB)), e.IsEquivalence := by
  obtain ⟨L, ⟨adj⟩⟩ := exists_adjunction_of_forall_isInitialVertex (rexForgetFunctor κ)
    fun b ↦ by
      obtain ⟨X, rfl⟩ := (vertexEquiv _).symm.surjective b
      obtain ⟨ι, K, hK⟩ := exists_isCardinalShapeFamily.{w, w} κ
      have := hK.small
      obtain ⟨B, k, hk⟩ := exists_isFreeCompletion K X.obj.toSSet
      have := hk.quasicategory
      have := (hK.hasColimitsOfShapes_iff _).1 hk.hasColimitsOfShapes
      let B' : QCat.{w} := ⟨B, inferInstance⟩
      let k' : CatInftyΔ.toQCat.obj X ⟶ B' := ObjectProperty.homMk k
      obtain ⟨z, hz, -⟩ := exists_isInitialVertex_comma_rexForget hK
        (isRexObject_of_hasCardinalSmallColimits hκ B') (k := k') hk
      exact ⟨z, hz⟩
  refine ⟨L, ⟨adj⟩, fun hK X B hB k hk ↦ ?_⟩
  obtain ⟨z, hz, hz'⟩ := adj.exists_isInitialVertex_comma
    ((vertexEquiv _).symm (CatInftyΔ.ofQCat X))
  obtain ⟨z₁, hz₁, hz₁'⟩ := exists_isInitialVertex_comma_rexForget hK hB hk
  obtain ⟨e⟩ := hz.nonempty_edge z₁
  obtain ⟨i⟩ := hz.nonempty_invStruct hz₁ e
  rw [← hz', ← hz₁']
  exact ⟨e.map _, i.isEquivalence.map _⟩

/-- **Quasicategories with `κ`-small colimits are monadic over Cat∞.** Let `κ` be an uncountable
cardinal. There are a coherent monad `T` on Cat∞ and an equivalence from `RexCardinal κ` to the
quasicategory of algebras over `T`, compatible with the forgetful functors. The endofunctor of
`T` is the free completion under `κ`-small colimits. -/
theorem exists_coherentMonad_isCategoricalEquivalence_rexForget (hκ : Cardinal.aleph0 < κ) {L}
    (adj : Bicategory.Adjunction L (rexForgetFunctor κ)) :
    ∃ (T : CoherentMonad catInfty.{w}) (E : (⟨RexCardinal.{w, w} κ, inferInstance⟩ : QCat.{w + 1}) ⟶
        ⟨T.algebras, inferInstance⟩), T.endofunctor = L.hom ≫ rexForget κ ∧
      E.hom ≫ T.forget = rexForget κ ∧ IsCategoricalEquivalence E := by
  obtain ⟨T, E, hT, hE, -, h⟩ := adj.exists_coherentMonad_isCategoricalEquivalence_iff
  exact ⟨T, E, hT, hE, h.2 (isBarrBeck_rexForget hκ)⟩

end SSet
