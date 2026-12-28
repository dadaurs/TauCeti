/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Adjunction
public import TauCeti.AlgebraicTopology.Quasicategory.RightFibration.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.TwistedArrow.Basic
import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.MappingSpace
import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.UniversalArrow
import TauCeti.AlgebraicTopology.Quasicategory.Comma.TwistedArrow
import TauCeti.AlgebraicTopology.Quasicategory.RightFibration.Detection
import TauCeti.AlgebraicTopology.Quasicategory.RightFibration.TerminalComparison
import TauCeti.AlgebraicTopology.SimplicialSet.TwistedArrow.LeftFibration
import TauCeti.AlgebraicTopology.SimplicialSet.TwistedArrow.Op

/-!
# Adjunctions and twisted arrows

Let `F : A ⟶ B` be a functor of quasicategories with right adjoint `G`. The left fibrations over
`Aᵒᵖ ⊗ B` with fibres `Map_B(F a, b)` and `Map_A(a, G b)` are the base changes of the twisted arrow
simplicial sets of `B` and `A`. We construct a map between them over `Aᵒᵖ ⊗ B` which is a weak
homotopy equivalence on all fibres. It takes an arrow `g : F a ⟶ b` to the composite of `G g` with
the unit `a ⟶ G (F a)`.

## Main results

* `CategoryTheory.Bicategory.Adjunction.exists_fiberwise_twistedArrow`

## References

* J. Lurie, *Higher Topos Theory*, Proposition 5.2.2.8.
-/

public section

universe u

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory

open SSet SSet.QCat SSet.HomotopyCategory SSet.twistedArrow

namespace CategoryTheory.Bicategory.Adjunction

/-- The component of the opposite of a homotopy is the opposite of the component. -/
private lemma opObjEquiv_op_component_edge {X Y : SSet.{u}} {f g : X ⟶ Y} (H : Homotopy f g)
    (x : X.op _⦋0⦌) : opObjEquiv (H.op.component x).edge = (H.component (opObjEquiv x)).edge := by
  rw [Homotopy.component_edge, Homotopy.component_edge, Homotopy.op_h]
  refine congrArg (H.h.app (Opposite.op ⦋1⦌)) (Prod.ext ?_ ?_)
  · exact congrArg (fun k : ⦋1⦌ ⟶ ⦋0⦌ ↦ X.map k.op (opObjEquiv x)) (Subsingleton.elim _ _)
  · exact SSet.stdSimplex.ext _ _ fun i ↦ by fin_cases i <;> rfl

private lemma exists_vertex {X Y Z T : SSet.{u}} {f : X ⟶ Y} {g : X ⟶ Z} {h : Y ⟶ T} {k : Z ⟶ T}
    (sq : IsPullback f g h k) (y : Y _⦋0⦌) (z : Z _⦋0⦌) (hyz : h.app _ y = k.app _ z) :
    ∃ x : X _⦋0⦌, f.app _ x = y ∧ g.app _ x = z :=
  ((Limits.Types.isPullback_iff _ _ _ _).1
    (sq.map ((CategoryTheory.evaluation _ _).obj (op ⦋0⦌)))).2.2 y z hyz

/-- Let `H` be a homotopy from the identity of `A` to `f ≫ g`. An arrow `p : f a ⟶ d` has an adjoint
arrow `a ⟶ g d`, the composite of `H a : a ⟶ g (f a)` and `g p`. This is natural in `a` and `d`. -/
private lemma exists_adjoint_arrow {A B : SSet.{u}} [A.Quasicategory] {f : A ⟶ B} {g : B ⟶ A}
    (H : Homotopy (𝟙 A) (f ≫ g)) {E : SSet.{u}} {k : E ⟶ twistedArrow B} {q : E ⟶ A.op ⊗ B}
    (h : k ≫ proj B = q ≫ (opFunctor.map f ⊗ₘ 𝟙 B)) :
    ∃ θ : E ⟶ twistedArrow A, θ ≫ proj A = q ≫ (𝟙 A.op ⊗ₘ g) ∧
      ∀ (x : E _⦋0⦌) (a : A _⦋0⦌) (d : B _⦋0⦌), q.app _ x = (opObjEquiv.symm a, d) →
        ∀ (p : Edge (f.app _ a) d) (p' : Edge a (g.app _ d)), p.edge = objEquiv (k.app _ x) →
          p'.edge = objEquiv (θ.app _ x) →
            homMk p' = homMk ((H.component a).ofEq rfl rfl) ≫ homMk (p.map g) := by
  let K : E ⊗ Δ[1] ⟶ A.op ⊗ A :=
    lift ((q ≫ fst _ _) ▷ Δ[1] ≫ H.op.h) (fst _ _ ≫ q ≫ snd _ _ ≫ g)
  have hleft : k ≫ left B = q ≫ fst _ _ ≫ opFunctor.map f := by simpa using congr($h ≫ fst _ _)
  have hright : k ≫ right B = q ≫ snd _ _ := by simpa using congr($h ≫ snd _ _)
  have hK₀ : (k ≫ map g) ≫ proj A = ι₀ ≫ K := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [K, Category.assoc, lift_fst, map_left, reassoc_of% hleft, ι₀_comp_assoc, H.op.h₀,
        Functor.map_comp]
    · simp [K, map_right, reassoc_of% hright]
  have hK₁ : ι₁ ≫ K = q ≫ (𝟙 A.op ⊗ₘ g) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [K, Category.assoc, lift_fst, ι₁_comp_assoc, H.op.h₁, tensorHom_fst,
        CategoryTheory.Functor.map_id, Category.comp_id]
    · simp [K]
  have sq : CommSq (k ≫ map g) ι₀ (proj A) K := ⟨hK₀⟩
  have := (leftAnodyneExtensions_ι₀ E).hasLiftingProperty (proj A)
  refine ⟨ι₁ ≫ sq.lift, by rw [Category.assoc, sq.fac_right, hK₁], fun x a d hx p p' hp hp' ↦ ?_⟩
  let H' : Homotopy (k ≫ map g) (ι₁ ≫ sq.lift) := Homotopy.mk' sq.lift sq.fac_left rfl
  have key {Z : SSet.{u}} (π : A.op ⊗ A ⟶ Z) : (proj A ≫ π).app _ (H'.component x).edge =
      SSet.yonedaEquiv (lift (const x) (𝟙 Δ[1]) ≫ K ≫ π) := by
    rw [Homotopy.component_edge, ← SSet.yonedaEquiv_comp, Category.assoc]
    exact congrArg (fun t ↦ SSet.yonedaEquiv (lift (const x) (𝟙 Δ[1]) ≫ t))
      ((Category.assoc _ _ _).symm.trans congr($(sq.fac_right) ≫ π))
  have hx₁ : (q ≫ fst _ _).app _ x = opObjEquiv.symm a :=
    congrArg (fun p : (A.op ⊗ B : SSet) _⦋0⦌ ↦ p.1) hx
  have hx₂ : (q ≫ snd _ _).app _ x = d := congrArg (fun p : (A.op ⊗ B : SSet) _⦋0⦌ ↦ p.2) hx
  have h₁ := homMk_eq_of_edge (H'.component x) (f := p.map g) (f' := p')
    (l := (H.component a).ofEq rfl rfl) (r := Edge.id (g.app _ d)) (congrArg (g.app _) hp) hp' ?_ ?_
  · rw [h₁, homMk_id, Category.comp_id]
  · change (H.component (opObjEquiv (opObjEquiv.symm a))).edge = _
    rw [← opObjEquiv_op_component_edge, Homotopy.component_edge]
    refine congrArg opObjEquiv (Eq.trans ?_ (key (fst _ _)).symm)
    rw [lift_fst, ← hx₁]
    refine congrArg SSet.yonedaEquiv ?_
    simp [-Homotopy.op_h]
  · refine Eq.trans ?_ (key (snd _ _)).symm
    rw [lift_snd, ← yonedaEquiv_const_one, ← hx₂]
    refine congrArg SSet.yonedaEquiv ?_
    simp

variable {C D : QCat.{u}} {F : C ⟶ D} {G : D ⟶ C} (adj : Bicategory.Adjunction F G)

include adj in
/-- **An adjunction identifies the mapping spaces naturally in both variables.** Let `F ⊣ G` be an
adjunction between quasicategories `C` and `D`. There is a map over `Cᵒᵖ ⊗ D` from the left
fibration with fibres `Map_D(F c, d)` to the left fibration with fibres `Map_C(c, G d)` which is a
weak homotopy equivalence on all fibres. -/
theorem exists_fiberwise_twistedArrow {E₁ E₂ : SSet.{u}} {k₁ : E₁ ⟶ twistedArrow C.obj}
    {q₁ : E₁ ⟶ C.obj.op ⊗ D.obj} (sq₁ : IsPullback k₁ q₁ (proj C.obj) (𝟙 C.obj.op ⊗ₘ G.hom))
    {k₂ : E₂ ⟶ twistedArrow D.obj} {q₂ : E₂ ⟶ C.obj.op ⊗ D.obj}
    (sq₂ : IsPullback k₂ q₂ (proj D.obj) (opFunctor.map F.hom ⊗ₘ 𝟙 D.obj)) :
    ∃ (θ : E₂ ⟶ E₁) (hθ : θ ≫ q₁ = q₂),
      ∀ s : (C.obj.op ⊗ D.obj : SSet) _⦋0⦌, IsWeakHomotopyEquivalence (fiber.map θ hθ s) := by
  obtain ⟨H, hH⟩ := Homotopy.homotopyClass₂_surjective (f := 𝟙 C) (g := F ≫ G) adj.unit
  obtain ⟨θ₀, hθ₀, hθ₀'⟩ := exists_adjoint_arrow (f := F.hom) (g := G.hom) H sq₂.w
  let θ : E₂ ⟶ E₁ := sq₁.lift θ₀ q₂ hθ₀
  have hθ₁ : θ ≫ k₁ = θ₀ := sq₁.lift_fst _ _ _
  have hθ : θ ≫ q₁ = q₂ := sq₁.lift_snd _ _ _
  refine ⟨θ, hθ, fun ⟨a', d⟩ ↦ ?_⟩
  -- Restrict to `{a'} × D`.
  let c : C.obj _⦋0⦌ := opObjEquiv a'
  let j : D.obj ⟶ C.obj.op ⊗ D.obj := lift (const (opObjEquiv.symm c)) (𝟙 _)
  have sqR₁ : IsPullback (pullback.fst q₁ j) (pullback.snd q₁ j) q₁ j := .of_hasPullback _ _
  have sqR₂ : IsPullback (pullback.fst q₂ j) (pullback.snd q₂ j) q₂ j := .of_hasPullback _ _
  have hj₁ : j ≫ (𝟙 C.obj.op ⊗ₘ G.hom) = lift (const (opObjEquiv.symm c)) G.hom := by
    simp [j]
  have hj₂ : j ≫ (opFunctor.map F.hom ⊗ₘ 𝟙 D.obj) =
      lift (const (opObjEquiv.symm (F.hom.app _ c))) (𝟙 _) := by
    simp only [j, lift_map, Category.comp_id, const_comp]
    rfl
  have sq₁' := sqR₁.paste_horiz sq₁
  have sq₂' := sqR₂.paste_horiz sq₂
  rw [hj₁] at sq₁'
  rw [hj₂] at sq₂'
  let ρ : pullback q₂ j ⟶ pullback q₁ j := sqR₁.lift (pullback.fst q₂ j ≫ θ) (pullback.snd q₂ j)
    (by rw [Category.assoc, hθ, sqR₂.w])
  have hρ₁ : ρ ≫ pullback.fst q₁ j = pullback.fst q₂ j ≫ θ := sqR₁.lift_fst _ _ _
  have hρ₂ : ρ ≫ pullback.snd q₁ j = pullback.snd q₂ j := sqR₁.lift_snd _ _ _
  obtain ⟨e, he₁, he₂⟩ := exists_vertex sq₂' (idVertex (F.hom.app _ c)) (F.hom.app _ c)
    ((proj_app_idVertex _).trans (lift_const_app_zero _ _ _).symm)
  have he : IsInitialVertex e := isInitialVertex_of_isPullback_left sq₂' (by rw [he₁]; rfl)
  obtain ⟨z, hz, hzπ, hzη⟩ := adj.exists_isInitialVertex_comma_of_unit c (H.component c) (by
    rw [← hH]
    symm
    exact Homotopy.homotopyCategoryMap₂_homotopyClass₂_app (f := 𝟙 C) (g := F ≫ G) H c)
  have hx : (pullback.fst q₁ j ≫ k₁).app _ (ρ.app _ e) =
      θ₀.app _ ((pullback.fst q₂ j).app _ e) := by
    rw [← hθ₁]
    exact congr(($(hρ₁) ≫ k₁).app _ e)
  have hρe : (pullback.snd q₁ j).app _ (ρ.app _ e) = F.hom.app _ c :=
    congr($(hρ₂).app _ e).trans he₂
  have he' : IsInitialVertex (ρ.app _ e) := by
    have hxe : q₂.app _ ((pullback.fst q₂ j).app _ e) = (opObjEquiv.symm c, F.hom.app _ c) := by
      refine congr($(sqR₂.w).app _ e).trans ((congrArg (j.app _) he₂).trans ?_)
      exact lift_const_app_zero _ _ _
    have hy : (proj C.obj).app _ (θ₀.app _ ((pullback.fst q₂ j).app _ e)) =
        (opObjEquiv.symm c, G.hom.app _ (F.hom.app _ c)) :=
      congr($(hθ₀).app _ ((pullback.fst q₂ j).app _ e)).trans
        (congrArg ((𝟙 C.obj.op ⊗ₘ G.hom).app _) hxe)
    let f : Edge c (G.hom.app _ (F.hom.app _ c)) :=
      (arrow (θ₀.app _ ((pullback.fst q₂ j).app _ e))).ofEq
        (congrArg (fun p : (C.obj.op ⊗ C.obj : SSet) _⦋0⦌ ↦ opObjEquiv p.1) hy)
        (congrArg (fun p : (C.obj.op ⊗ C.obj : SSet) _⦋0⦌ ↦ p.2) hy)
    refine isInitialVertex_of_isPullback sq₁' hρe (f := f)
      (congrArg twistedArrow.objEquiv hx).symm hz hzπ (f' := (H.component c).ofEq rfl rfl) ?_ ?_
    · refine hzη.symm.trans ?_
      rw [slice.leg_edge, comma.leg_edge, comma.objEquiv_cone_coe]
    · refine (hθ₀' _ c _ hxe (Edge.id _) f
        ((Edge.id_edge _).trans (congrArg twistedArrow.objEquiv he₁.symm)) (arrow_edge _)).trans
          ((congrArg (_ ≫ ·) ?_).trans (Category.comp_id _))
      rw [Edge.map_id]
      exact homMk_id _
  have : LeftFibration (pullback.snd q₁ j) := .of_isPullback sq₁'
  have : LeftFibration (pullback.snd q₂ j) := .of_isPullback sq₂'
  have key := (fiber.isWeakHomotopyEquivalence_map_iff_of_isPullback θ hθ sqR₂ sqR₁ ρ hρ₂ hρ₁ d).2
    (LeftFibration.isWeakHomotopyEquivalence_fiber_map_of_isInitialVertex hρ₂ he he' d)
  rwa [lift_const_app_zero] at key

end CategoryTheory.Bicategory.Adjunction
