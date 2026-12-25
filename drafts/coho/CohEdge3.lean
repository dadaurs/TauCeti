module
public import Sq3
public import PushZero3
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Leray.Edge.Basic
@[expose] public section
open CategoryTheory Limits Opposite AlgebraicGeometry TopologicalSpace
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
universe u
noncomputable section
namespace AlgebraicGeometry.Scheme.Modules
variable {E X Z Y : Scheme.{u}} {e : E ⟶ X} {q : E ⟶ Z} {f : X ⟶ Y} {i : Z ⟶ Y}

lemma cohomologyMap_comp_apply' {X : Scheme.{u}} {M N P : X.Modules} (a : M ⟶ N) (b : N ⟶ P)
    (n : ℕ) (x : Cohomology M n) :
    cohomologyMap (a ≫ b) n x = cohomologyMap b n (cohomologyMap a n x) := by
  rw [cohomologyMap_eq, cohomologyMap_eq, cohomologyMap_eq, Functor.map_comp]
  exact CategoryTheory.Sheaf.H.map_comp_apply _ _ _

/-- the edge map `Hⁿ(S, g_* N) ⟶ Hⁿ(T, N)` -/
def cohomologyEdge {S T : Scheme.{u}} (g : T ⟶ S) (N : T.Modules) (n : ℕ) :
    Cohomology ((pushforward g).obj N) n →+ Cohomology N n :=
  (cohomologyMap ((pullbackPushforwardAdjunction g).counit.app N) n).comp
    (g.cohomologyPullback _ n)

theorem cohomologyEdge_apply {S T : Scheme.{u}} (g : T ⟶ S) (N : T.Modules) (n : ℕ)
    (x : Cohomology ((pushforward g).obj N) n) : cohomologyEdge g N n x =
      cohomologyMap ((pullbackPushforwardAdjunction g).counit.app N) n
        (g.cohomologyPullback _ n x) := rfl

theorem cohomologyEdge_naturality {S T : Scheme.{u}} (g : T ⟶ S) {N N' : T.Modules} (a : N ⟶ N')
    (n : ℕ) (x : Cohomology ((pushforward g).obj N) n) :
    cohomologyEdge g N' n (cohomologyMap ((pushforward g).map a) n x) =
      cohomologyMap a n (cohomologyEdge g N n x) := by
  rw [cohomologyEdge_apply, cohomologyEdge_apply, g.cohomologyPullback_cohomologyMap,
    ← cohomologyMap_comp_apply', ← cohomologyMap_comp_apply']
  exact congrArg (cohomologyMap · n _) ((pullbackPushforwardAdjunction g).counit.naturality a)

/-- the edge map after the map induced by `φ : M ⟶ g_* N` is pullback followed by the adjoint -/
theorem cohomologyEdge_cohomologyMap {S T : Scheme.{u}} (g : T ⟶ S) {M : S.Modules}
    {N : T.Modules} (φ : M ⟶ (pushforward g).obj N) (n : ℕ) (x : Cohomology M n) :
    cohomologyEdge g N n (cohomologyMap φ n x) =
      cohomologyMap (((pullbackPushforwardAdjunction g).homEquiv _ _).symm φ) n
        (g.cohomologyPullback M n x) := by
  rw [cohomologyEdge_apply, g.cohomologyPullback_cohomologyMap, ← cohomologyMap_comp_apply',
    Adjunction.homEquiv_counit]

theorem cohomologyEdge_cohomologyMap_res {S T : Scheme.{u}} (g : T ⟶ S) (M : S.Modules) (n : ℕ)
    (x : Cohomology M n) :
    cohomologyEdge g ((pullback g).obj M) n (cohomologyMap (res g M) n x) =
      g.cohomologyPullback M n x := by
  have h : ((pullbackPushforwardAdjunction g).homEquiv _ _).symm (res g M) = 𝟙 _ :=
    (Equiv.symm_apply_eq _).2 (Adjunction.homEquiv_id _ _).symm
  rw [cohomologyEdge_cohomologyMap, h, cohomologyMap_id]
  rfl

/-- the comparison `g⁻¹ g_* N ⟶ g^* g_* N` takes the counit to the counit -/
theorem toSheafPullbackComparison_comp_counit {S T : Scheme.{u}} (g : T ⟶ S) (N : T.Modules) :
    (g.toSheafPullbackComparison.app ((pushforward g).obj N)) ≫
      (toSheaf T).map ((pullbackPushforwardAdjunction g).counit.app N) =
      ((Opens.map g.base).sheafAdjunctionContinuous AddCommGrpCat.{u}
        (Opens.grothendieckTopology S) (Opens.grothendieckTopology T)).counit.app
          ((toSheaf T).obj N) := by
  let adj := (Opens.map g.base).sheafAdjunctionContinuous AddCommGrpCat.{u}
    (Opens.grothendieckTopology S) (Opens.grothendieckTopology T)
  refine (adj.homEquiv _ _).injective ?_
  refine (adj.homEquiv_unit _ _ _).trans (Eq.trans ?_ ((adj.homEquiv_unit _ _ _).trans
    (adj.right_triangle_components ((toSheaf T).obj N))).symm)
  rw [Functor.map_comp]
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (g.toSheafPullbackComparison_unit ((pushforward g).obj N)).symm).trans ?_)
  exact ((toSheaf S).map_comp _ _).symm.trans ((congrArg (toSheaf S).map
    ((pullbackPushforwardAdjunction g).right_triangle_components N)).trans
      ((toSheaf S).map_id _))

theorem cohomologyEdge_bijective {S T : Scheme.{u}} (g : T ⟶ S) (N : T.Modules)
    (hN : ∀ n : ℕ, IsZero ((g.higherDirectImage (n + 1)).obj N)) (n : ℕ) :
    Function.Bijective (cohomologyEdge g N n) := by
  have h := CategoryTheory.Sheaf.H.lerayEdge_sheafAdjunctionContinuous_bijective
    (Opens.map g.base) (J := Opens.grothendieckTopology S) (K := Opens.grothendieckTopology T)
    (fun m ↦ isZero_rightDerived_push g N (m + 1) (hN m)) n
  refine (congrArg Function.Bijective (funext fun x ↦ ?_)).mpr h
  have hc : (g.toSheafPullbackComparison.app ((pushforward g).obj N)) ≫
      (toSheaf T).map ((pullbackPushforwardAdjunction g).counit.app N) =
      ((Opens.map g.base).sheafAdjunctionContinuous AddCommGrpCat.{u}
        (Opens.grothendieckTopology S) (Opens.grothendieckTopology T)).counit.app
          ((toSheaf T).obj N) := toSheafPullbackComparison_comp_counit g N
  rw [cohomologyEdge_apply, Scheme.Hom.cohomologyPullback_apply, cohomologyMap_eq]
  exact ((CategoryTheory.Sheaf.H.map_comp_apply _ _ _).symm.trans
    (congrArg (fun φ ↦ CategoryTheory.Sheaf.H.map φ n _) hc)).trans
      (CategoryTheory.Sheaf.H.lerayEdge_apply _ _ _).symm

/-- pullback on cohomology around a commutative square -/
theorem cohomologyMap_squareIso_cohomologyPullback (w : e ≫ f = q ≫ i) (M : Y.Modules) (n : ℕ)
    (x : Cohomology M n) :
    cohomologyMap (squareIso w M).hom n (q.cohomologyPullback _ n (i.cohomologyPullback M n x)) =
      e.cohomologyPullback _ n (f.cohomologyPullback M n x) := by
  have hcongr {S T : Scheme.{u}} {g g' : T ⟶ S} (h : g = g') (M : S.Modules)
      (x : Cohomology M n) : cohomologyMap ((pullbackCongr h).hom.app M) n
        (g.cohomologyPullback M n x) = g'.cohomologyPullback M n x := by
    subst h
    have h : (pullbackCongr (rfl : g = g)).hom.app M = 𝟙 _ := by simp [pullbackCongr]
    rw [h, cohomologyMap_id]
    rfl
  have h : (squareIso w M).hom = (pullbackComp q i).hom.app M ≫
      (pullbackCongr w.symm).hom.app M ≫ (pullbackComp e f).inv.app M :=
    pullbackCompIsoOfCommSq_hom_app _ _
  rw [h, cohomologyMap_comp_apply', cohomologyMap_comp_apply', ← Scheme.Hom.cohomologyPullback_comp,
    hcongr, Scheme.Hom.cohomologyPullback_comp, ← cohomologyMap_comp_apply', Iso.hom_inv_id_app,
    cohomologyMap_id]
  rfl

theorem cohomologyEdge_resSquare (w : e ≫ f = q ≫ i) (P : Y.Modules) (n : ℕ)
    (x : Cohomology ((pushforward i).obj ((pullback i).obj P)) n) :
    cohomologyMap (squareIso w P).hom n (q.cohomologyPullback _ n (cohomologyEdge i _ n x)) =
      cohomologyEdge e _ n (cohomologyMap
        (((pullbackPushforwardAdjunction f).homEquiv _ _).symm (resSquare w P)) n
          (f.cohomologyPullback _ n x)) := by
  have h := pullbackPushforwardAdjunction_homEquiv_symm_homEquiv_symm_of_comm w
    (𝟙 ((pushforward i).obj ((pullback i).obj P)))
    (res q ((pullback i).obj P) ≫ (pushforward q).map (squareIso w P).hom)
  have hq : ((pullbackPushforwardAdjunction q).homEquiv _ _).symm
      (res q ((pullback i).obj P) ≫ (pushforward q).map (squareIso w P).hom) =
        (squareIso w P).hom :=
    (Equiv.symm_apply_eq _).2 (Adjunction.homEquiv_unit _ _ _ _).symm
  have hi : ((pullbackPushforwardAdjunction i).homEquiv _ _).symm
      (𝟙 ((pushforward i).obj ((pullback i).obj P))) =
        (pullbackPushforwardAdjunction i).counit.app _ :=
    (Adjunction.homEquiv_counit _ _ _ _).trans
      ((congrArg (· ≫ _) ((pullback i).map_id _)).trans (Category.id_comp _))
  rw [Category.id_comp, hq, hi] at h
  replace h : ((pullbackPushforwardAdjunction e).homEquiv _ _).symm
      (((pullbackPushforwardAdjunction f).homEquiv _ _).symm (resSquare w P)) =
      (squareIso w _).inv ≫ (pullback q).map ((pullbackPushforwardAdjunction i).counit.app _) ≫
        (squareIso w P).hom :=
    h.trans (by simp only [Iso.app_inv, pullbackCompIsoOfCommSq_inv_app, Category.assoc])
  rw [cohomologyEdge_cohomologyMap, h, ← cohomologyMap_squareIso_cohomologyPullback w,
    ← cohomologyMap_comp_apply', Iso.hom_inv_id_assoc, cohomologyMap_comp_apply',
    cohomologyEdge_apply, q.cohomologyPullback_cohomologyMap]
  rfl
end AlgebraicGeometry.Scheme.Modules
#print axioms AlgebraicGeometry.Scheme.Modules.cohomologyEdge_bijective
#print axioms AlgebraicGeometry.Scheme.Modules.cohomologyEdge_resSquare
