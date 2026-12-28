/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Monad.AlgebraColimits
public import TauCeti.AlgebraicTopology.Quasicategory.Monad.OfAdjunction
public import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.FullyFaithful
import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.Op

/-!
# The coherent monad of an adjunction and the comparison functor

Let `F ⊣ G` be an adjunction of quasicategories, with `F : C ⟶ D`. This file constructs a homotopy
coherent monad `T` on `C` whose underlying endofunctor is `F ≫ G`, and a functor `K` from `D` to the
algebras over `T` whose composite with the forgetful functor is `G`; both equalities are strict. The
functor `K` sends `F c` to the free algebra on `c`, and induces weak homotopy equivalences
`Hom(F c, d) ⟶ Hom(K (F c), K d)`.

The monad and `K` come from `SSet.exists_coherentMonad`. The map from the free algebra on `c` to
`K (F c)` is the adjunct of the unit `c ⟶ G (F c)`. Its underlying map is the composite
`G (F c) ⟶ G (F (G (F c))) ⟶ G (F c)` of the unit and the action, which is invertible because the
action is a terminal arrow.

## Main results

* `CategoryTheory.Bicategory.Adjunction.exists_coherentMonad`: the coherent monad of an adjunction
  and the comparison functor.

## References

* J. Lurie, *Higher Algebra*, §4.7.3.
* E. Riehl and D. Verity, *Homotopy coherent adjunctions and the formal theory of monads*,
  Adv. Math. 286 (2016), 802–888.
-/

public section

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  SSet SSet.QCat SSet.Homotopy SSet.HomotopyCategory

namespace CategoryTheory.Bicategory.Adjunction

variable {C D : QCat.{u}} {F : C ⟶ D} {G : D ⟶ C} (adj : Bicategory.Adjunction F G)

/-- The unit of the adjunction of homotopy categories is given by the components of any homotopy
representing the unit. -/
lemma mapHomotopyCategory_unit_app_eq_component (H : Homotopy (𝟙 C.obj) (F.hom ≫ G.hom))
    (hH : homotopyClass₂ (f := 𝟙 C) (g := F ≫ G) H = adj.unit) (x : C.obj _⦋0⦌) :
    adj.mapHomotopyCategory.unit.app (HomotopyCategory.mk x) = homMk (H.component x) := by
  have he := Homotopy.homotopyCategoryMap₂_homotopyClass₂_app (f := 𝟙 C) (g := F ≫ G) H x
  rw [hH] at he
  erw [mapHomotopyCategory_unit, NatTrans.comp_app, NatTrans.comp_app, eqToHom_app, eqToHom_app, he]
  exact (Category.id_comp _).trans (Category.comp_id _)

/-- The counit of the adjunction of homotopy categories is given by the components of any homotopy
representing the counit. -/
lemma mapHomotopyCategory_counit_app_eq_component (J : Homotopy (G.hom ≫ F.hom) (𝟙 D.obj))
    (hJ : homotopyClass₂ (f := G ≫ F) (g := 𝟙 D) J = adj.counit) (x : D.obj _⦋0⦌) :
    adj.mapHomotopyCategory.counit.app (HomotopyCategory.mk x) = homMk (J.component x) := by
  have he := Homotopy.homotopyCategoryMap₂_homotopyClass₂_app (f := G ≫ F) (g := 𝟙 D) J x
  rw [hJ] at he
  erw [mapHomotopyCategory_counit, NatTrans.comp_app, NatTrans.comp_app, eqToHom_app, eqToHom_app,
    he]
  exact (Category.id_comp _).trans (Category.comp_id _)

private lemma isIso_comp_of_edge_eq {X : SSet.{u}} {x y z x' y' z' : X _⦋0⦌}
    {e : X.Edge x y} {f : X.Edge y z} {e' : X.Edge x' y'} {f' : X.Edge y' z'}
    (he : e.edge = e'.edge) (hf : f.edge = f'.edge) (h : IsIso (homMk e ≫ homMk f)) :
    IsIso (homMk e' ≫ homMk f') := by
  obtain rfl : x = x' := by rw [← e.src_eq, ← e'.src_eq, he]
  obtain rfl : y = y' := by rw [← e.tgt_eq, ← e'.tgt_eq, he]
  obtain rfl : z = z' := by rw [← f.tgt_eq, ← f'.tgt_eq, hf]
  obtain rfl : e = e' := Edge.ext he
  obtain rfl : f = f' := Edge.ext hf
  exact h

private lemma ihomEval_ihomPre {X Y K : SSet.{u}} {Δ : SimplexCategoryᵒᵖ}
    (h : ((ihom X).obj Y).obj Δ) (y : ((ihom Y).obj K).obj Δ) (x : X.obj Δ) :
    ihomEval x (ihomEval y ((SSet.ihomPre K X Y).app Δ h)) = ihomEval (ihomEval x h) y := by
  rw [SSet.ihomPre_eq, ihomEval_curry]
  exact (ihomEval_curry _ _ _).trans rfl

/-- The component at `c` of the unit of precomposition. -/
private lemma evalAt_component {H : Homotopy (𝟙 C.obj) (F.hom ≫ G.hom)}
    {H' : Homotopy (𝟙 _) ((pre G.hom).app C.obj ≫ (pre F.hom).app C.obj)}
    (h : ((ihomEdgeEquiv _ _).symm H').edge =
        (SSet.ihomPre C.obj _ _).app _ ((ihomEdgeEquiv _ _).symm H).edge)
    (y : ((ihom C.obj).obj C.obj) _⦋0⦌) (c : C.obj _⦋0⦌) :
    (evalAt c _).app _ (H'.component y).edge =
      (ihomObj₀Equiv _ _ y).app _ (H.component c).edge := by
  rw [H'.component_eq_ofEq_map_evalAt, H.component_eq_ofEq_map_evalAt]
  have α : op ⦋0⦌ ⟶ op ⦋1⦌ := (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op
  change (evalAt c _).app _ ((evalAt y _).app _ ((ihomEdgeEquiv _ _).symm H').edge) =
    (ihomObj₀Equiv _ _ y).app _ ((evalAt c _).app _ ((ihomEdgeEquiv _ _).symm H).edge)
  rw [h, ihomEval_const_vertex, ihomEval_const_vertex, ihomEval_const_vertex, ihomEval_ihomPre,
    const_app_eq_map y α, const_app_eq_map c α, const_app_eq_map c α,
    ← ihomEval_map_ihomObj₀Equiv_symm (ihomObj₀Equiv _ _ y) α, Equiv.symm_apply_apply]

/-- Let `(U, l)` be a terminal pair of an endofunctor `U` of `C` and a transformation `l` from
`G ≫ U` to `G`, where `G` is right adjoint to `F`. Then the composite of `U η_c` and `l_{F c}`,
where `η` is the unit of the adjunction, is an isomorphism in the homotopy category. -/
private lemma isIso_of_isTerminalVertex
    {z : (leftComma ((pre G.hom).app C.obj) ((ihomObj₀Equiv _ _).symm G.hom)) _⦋0⦌}
    (hz : (leftComma ((pre G.hom).app C.obj) ((ihomObj₀Equiv _ _).symm G.hom)).IsTerminalVertex z)
    (a : ((ihom D.obj).obj C.obj).Edge (((pre G.hom).app C.obj).app _ ((leftComma.π _ _).app _ z))
          ((ihomObj₀Equiv _ _).symm G.hom)) (ha : homMk a = homMk (leftComma.leg z))
    (c : C.obj _⦋0⦌) :
    ∃ (η : C.obj.Edge c (G.hom.app _ (F.hom.app _ c)))
      (_ : adj.mapHomotopyCategory.unit.app (HomotopyCategory.mk c) = homMk η),
      ∀ {x y w : C.obj _⦋0⦌} (e : C.obj.Edge x y) (f : C.obj.Edge y w),
        e.edge = (ihomObj₀Equiv _ _ ((leftComma.π _ _).app _ z)).app _ η.edge →
        f.edge = (evalAt (F.hom.app _ c) _).app _ a.edge → IsIso (homMk e ≫ homMk f) := by
  obtain ⟨H, H', hH, hH', h⟩ := adj.exists_homotopy_precompose_unit C
  refine ⟨H.component c, adj.mapHomotopyCategory_unit_app_eq_component H hH c,
    fun e f he hf ↦ ?_⟩
  let y := (leftComma.π _ _).app _ z
  have h₁ := (adj.precompose C).isIso_homMk_comp_homMk_leg_map hz (H'.component y)
    ((adj.precompose C).mapHomotopyCategory_unit_app_eq_component H' hH' y)
  have h₂ : homMk ((leftComma.leg z).map ((pre F.hom).app C.obj)) =
      homMk (a.map ((pre F.hom).app C.obj)) :=
    congrArg (SSet.mapHomotopyCategory ((pre F.hom).app C.obj)).map ha.symm
  have h₃ : IsIso (homMk (H'.component y) ≫ homMk (a.map ((pre F.hom).app C.obj))) :=
    h₂ ▸ h₁
  have h₄ := Functor.map_isIso (SSet.mapHomotopyCategory (evalAt c C.obj))
    (homMk (H'.component y) ≫ homMk (a.map ((pre F.hom).app C.obj)))
  rw [CategoryTheory.Functor.map_comp] at h₄
  refine isIso_comp_of_edge_eq (e := (H'.component y).map (evalAt c C.obj))
    (f := (a.map ((pre F.hom).app C.obj)).map (evalAt c C.obj)) ?_ ?_ h₄
  · exact (evalAt_component h y c).trans he.symm
  · have := ConcreteCategory.congr_hom
      (NatTrans.congr_app (pre_app_comp_evalAt F.hom c C.obj) (op ⦋1⦌)) a.edge
    rw [hf, Edge.map_edge, Edge.map_edge]
    exact this

open SSet.CoherentMonad SSet.rightMappingSpace

private lemma component_counitHomotopy_edge {X : SSet.{u}} (T : CoherentMonad X)
    (B : (T.algebras : SSet) _⦋0⦌) :
    (T.counitHomotopy.component B).edge = algebras.glueRight.app _
      (AlgebraShape.counitEdge, (T.algebras : SSet).σ 0 B) := by
  rw [component_edge, counitHomotopy_h, σ_zero_eq_yonedaEquiv_const, SSet.yonedaEquiv_comp]
  exact (simplexFamily_app (algebras.glueRight (T := T)) AlgebraShape.counitEdge
    (SSet.yonedaEquiv (const B)) (SSet.yonedaEquiv (𝟙 Δ[1]))).trans
      (congrArg (fun s ↦ algebras.glueRight.app _ (s, _))
        (Functor.map_id_apply (AlgebraShape.pointed.{u} : SSet) _ _))

private lemma isIso_mapClass_comp_precompClass (c : C.obj _⦋0⦌) (d : D.obj _⦋0⦌)
    (η : Edge c (G.hom.app _ (F.hom.app _ c)))
    (hη : adj.mapHomotopyCategory.unit.app (HomotopyCategory.mk c) = homMk η) :
    IsIso (mapClass (F.hom.app _ c) d G.hom ≫ precompClass (G.hom.app _ d) (homMk η)) := by
  rw [mapClass_def, precompClass_homMk, ← SpacesΔ.homotopyClass_comp,
    SpacesΔ.isIso_homotopyClass_iff]
  exact adj.isWeakHomotopyEquivalence_map_comp_precomp c d η hη

private lemma isIso_mapClass_comp {X Y Z : SSet.{u}} [X.Quasicategory] [Y.Quasicategory]
    [Z.Quasicategory] {K : X ⟶ Y} {U : Y ⟶ Z} {G : X ⟶ Z} (hG : K ≫ U = G) (x d : X _⦋0⦌)
    {c : Z _⦋0⦌} (η : Z.Edge c (G.app _ x))
    (h : IsIso (mapClass x d G ≫ precompClass (G.app _ d) (homMk η))) :
    IsIso (mapClass x d K ≫ mapClass (K.app _ x) (K.app _ d) U ≫
      precompClass (U.app _ (K.app _ d)) (homMk (η.ofEq rfl
        (ConcreteCategory.congr_hom (NatTrans.congr_app hG _) x).symm))) := by
  subst hG
  rw [mapClass_comp, Category.assoc] at h
  exact h

include adj in
/-- **The coherent monad of an adjunction.** Let `F ⊣ G` be an adjunction of quasicategories `C` and
`D`. Then there are a coherent monad `T` on `C` with underlying functor `F ≫ G` and a functor `K`
from `D` to the quasicategory of algebras over `T` which lifts `G`. Moreover `K` sends `F c` to an
algebra equivalent to the free algebra on `c`, and it is fully faithful on maps out of `F c`. -/
theorem exists_coherentMonad :
    ∃ (T : CoherentMonad C.obj) (K : D.obj ⟶ T.algebras),
      T.endofunctor = F.hom ≫ G.hom ∧ K ≫ T.forget = G.hom ∧ ∀ c : C.obj _⦋0⦌,
        (∃ θ : (T.algebras : SSet).Edge (T.free.app _ c) (K.app _ (F.hom.app _ c)),
          θ.IsEquivalence) ∧
        ∀ d : D.obj _⦋0⦌,
          IsWeakHomotopyEquivalence (rightMappingSpace.map (F.hom.app _ c) d K) := by
  obtain ⟨z, hz, hz'⟩ := exists_isTerminalVertex_leftComma_of_adjunction (adj.precompose C)
    ((ihomObj₀Equiv _ _).symm G.hom)
  obtain ⟨T, K, hT, hK, a, ha, hKa⟩ := SSet.exists_coherentMonad hz
  have hT' : T.endofunctor = F.hom ≫ G.hom := by
    rw [hT]
    exact (congrArg (ihomObj₀Equiv _ _) (hz'.trans (pre_app_app_ihomObj₀Equiv_symm _ _))).trans
      (Equiv.apply_symm_apply _ _)
  refine ⟨T, K, hT', hK, fun c ↦ ?_⟩
  obtain ⟨η, hη, H⟩ := adj.isIso_of_isTerminalVertex hz a ha c
  let B := K.app _ (F.hom.app _ c)
  have hB : T.forget.app _ B = G.hom.app _ (F.hom.app _ c) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hK _) _
  let η' : C.obj.Edge c (T.forget.app _ B) := η.ofEq rfl hB.symm
  let fa := T.freeForgetAdjunction
  let θ : HomotopyCategory.mk (T.free.app _ c) ⟶ HomotopyCategory.mk B :=
    homMk (η'.map T.free) ≫ homMk (T.counitHomotopy.component B)
  have hθ : fa.mapHomotopyCategory.homEquiv (HomotopyCategory.mk c) (HomotopyCategory.mk B) θ =
      homMk η' := by
    refine (CategoryTheory.Adjunction.homEquiv_apply_eq _ _ _).2
      (.trans ?_ (CategoryTheory.Adjunction.homEquiv_counit _ _ _ _).symm)
    exact congrArg (homMk (η'.map T.free) ≫ ·) (fa.mapHomotopyCategory_counit_app_eq_component _
      T.freeForgetAdjunction_counit.symm B).symm
  have hθ' : IsIso θ := by
    have h : IsIso ((SSet.mapHomotopyCategory T.forget).map θ) := by
      rw [CategoryTheory.Functor.map_comp]
      refine H ((η'.map T.free).map T.forget) ((T.counitHomotopy.component B).map T.forget) ?_ ?_
      · rw [← hT]
        exact ConcreteCategory.congr_hom (NatTrans.congr_app T.free_comp_forget _) η.edge
      · rw [Edge.map_edge, component_counitHomotopy_edge, algebras.forget_glueRight]
        have h := hKa (D.obj.σ 0 (F.hom.app _ c))
        rw [ihomEval_const_vertex, const_app_eq_map _ (SimplexCategory.σ 0).op]
        refine .trans (congrArg (fun x ↦ algebras.eval.app _ (AlgebraShape.counitEdge.val, x)) ?_) h
        exact (NatTrans.naturality_apply K (SimplexCategory.σ 0).op _).symm
    exact isIso_of_reflects_iso θ (SSet.mapHomotopyCategory T.forget)
  refine ⟨?_, fun d ↦ ?_⟩
  · obtain ⟨t, ht⟩ := homMk_surjective θ
    exact ⟨t, t.isEquivalence_iff_isIso_homotopyCategoryHomMk.2 (ht ▸ hθ')⟩
  -- Maps out of `K (F c)` are computed by the free algebra on `c`.
  have h₁ : IsIso (mapClass B (K.app _ d) T.forget ≫
      precompClass (T.forget.app _ (K.app _ d)) (homMk η')) := by
    let u : HomotopyCategory.mk c ⟶ HomotopyCategory.mk (T.forget.app _ (T.free.app _ c)) :=
      homMk (T.unitHomotopy.component c)
    have hu' := fa.mapHomotopyCategory_unit_app_eq_component _ T.freeForgetAdjunction_unit.symm c
    have h : IsIso (mapClass (T.free.app _ c) (K.app _ d) T.forget ≫
        precompClass (T.forget.app _ (K.app _ d)) u) :=
      fa.isIso_mapClass_comp_precompClass c (K.app _ d) _ hu'
    let θ' : HomotopyCategory.mk (T.forget.app _ (T.free.app _ c)) ⟶
      HomotopyCategory.mk (T.forget.app _ B) := (SSet.mapHomotopyCategory T.forget).map θ
    have hu : homMk η' = u ≫ θ' :=
      hθ.symm.trans ((CategoryTheory.Adjunction.homEquiv_unit _ _ _ _).trans
        (congrArg (· ≫ θ') hu'))
    have hn : mapClass B (K.app _ d) T.forget ≫ precompClass (T.forget.app _ (K.app _ d)) θ' =
        precompClass (K.app _ d) θ ≫ mapClass (T.free.app _ c) (K.app _ d) T.forget :=
      mapClass_precompClass (K.app _ d) T.forget θ
    rw [hu, precompClass_comp, reassoc_of% hn]
    exact IsIso.comp_isIso' inferInstance h
  have h₂ : IsIso (mapClass (F.hom.app _ c) d K ≫ mapClass B (K.app _ d) T.forget ≫
      precompClass (T.forget.app _ (K.app _ d)) (homMk η')) := by
    exact isIso_mapClass_comp hK _ _ _ (adj.isIso_mapClass_comp_precompClass c d η hη)
  rw [← isIso_mapClass_iff]
  exact IsIso.of_isIso_comp_right _ (mapClass B (K.app _ d) T.forget ≫
      precompClass (T.forget.app _ (K.app _ d)) (homMk η'))

end CategoryTheory.Bicategory.Adjunction
