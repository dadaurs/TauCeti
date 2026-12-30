/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.SectionCategory
public import TauCeti.AlgebraicTopology.Quasicategory.LiftOver
public import TauCeti.AlgebraicTopology.Quasicategory.ModuleFamily.ExtensionProperty
public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.NatTrans
public import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Equivalence

/-!
# Restrictions of sections along two functors

Let `Y` be a diagram of quasicategories on `I`, and let `μ : F ⟶ G` be a natural transformation of
functors `I' ⥤ I`. A section `b` of the unstraightening of `Y` which sends all edges to coCartesian
edges has the property that its restriction along `G` is the image under `Y(μ)` of its restriction
along `F`, up to equivalence. We prove the relative version for a morphism `φ : c ⟶ b`, where the
section `c` comes from a diagram on which `μ` acts by identities. For the proof we restrict to the
cylinder `I' × [1]`.

## Main definitions

* `SSet.cylinder W`: the functor on `I' × A` given by a diagram of functors `I' ⥤ I`.
* `SSet.SectionCategory.cylinderLift`: the section over the cylinder.

## Main results

* `SSet.SectionCategory.agreeUpToTarget_map_restrict`

## References

* J. Lurie, *Higher Topos Theory*, §§3.1.2 and 3.3.3.
-/

public section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

open scoped Prod

namespace SSet

open Functor.weightedNerve LiftCategory

variable {I I' I'' : Type u} [SmallCategory I] [SmallCategory I'] [SmallCategory I'']

variable {A : Type u} [SmallCategory A]

/-- The functor `I' × A ⥤ I` given by a diagram `W : A ⥤ (I' ⥤ I)` of functors. -/
@[expose, simps]
def cylinder (W : A ⥤ I' ⥤ I) : I' × A ⥤ I where
  obj x := (W.obj x.2).obj x.1
  map {x y} f := (W.map f.2).app x.1 ≫ (W.obj y.2).map f.1
  map_id _ := by simp
  map_comp _ _ := by simp

/-- The transformation from the functor `I' × A ⥤ I` given by a cocone of functors. -/
@[expose, simps]
def cylinderTransformation {W : A ⥤ I' ⥤ I} {G : I' ⥤ I} (Λ : W ⟶ (Functor.const A).obj G) :
    cylinder W ⟶ CategoryTheory.Prod.fst I' A ⋙ G where
  app x := (Λ.app x.2).app x.1
  naturality x y f := by
    have h := congrArg (fun α ↦ NatTrans.app α x.1) (Λ.naturality f.2)
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Λ.app y.2).naturality f.1)).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ G.map f.1) ?_)))
    exact h.trans (Category.comp_id _)

/-- The restriction of a cylinder to an object of `A`. -/
lemma sectL_cylinder (W : A ⥤ I' ⥤ I) (a : A) :
    CategoryTheory.Prod.sectL I' a ⋙ cylinder W = W.obj a := by
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) fun x y f ↦ ?_
  change (W.map (𝟙 a)).app x ≫ (W.obj a).map f = 𝟙 _ ≫ (W.obj a).map f ≫ 𝟙 _
  rw [CategoryTheory.Functor.map_id]
  simp

/-- Composition with a map over the identity of the base. -/
lemma LiftCategory.arrow_over_eq_push {X X' S K : SSet.{u}} {p : X ⟶ S} {p' : X' ⟶ S}
    [InnerFibration p] {r : K ⟶ S} (F : X ⟶ X') (w : F ≫ p' = p ≫ 𝟙 S) (hr : r ≫ 𝟙 S = r)
    {a b : LiftCategory p r} (φ : a ⟶ b) :
    Arrow.mk ((over F w hr).map φ) =
      Arrow.mk ((push F (w.trans (Category.comp_id p)) r).map φ) := by
  obtain ⟨H, hH, rfl⟩ := exists_homClass_eq φ
  rw [over_map_homClass, push_map_homClass]
  exact arrow_homClass_eq rfl rfl _ _ rfl

namespace SectionCategory

variable {Y : I ⥤ SSet.{u}} [∀ i, Quasicategory (Y.obj i)]

/-- Restrictions of diagrams of quasicategories are diagrams of quasicategories. -/
instance quasicategory_comp_obj (F : I' ⥤ I) (i : I') : Quasicategory ((F ⋙ Y).obj i) :=
  inferInstanceAs (Quasicategory (Y.obj (F.obj i)))

/-- The identity acts as the identity. -/
lemma arrow_map_id {a b : SectionCategory Y} (φ : a ⟶ b) :
    Arrow.mk ((map (𝟙 Y)).map φ) = Arrow.mk φ :=
  congrArg Arrow.mk (push_id_map φ)

omit [∀ i, Quasicategory (Y.obj i)] in
/-- The images of restrictions along equal functors. -/
lemma arrow_map_restrict_congr {F F' : I' ⥤ I} (h : F = F') {Z : I' ⥤ SSet.{u}} (g : F ⋙ Y ⟶ Z)
    (g' : F' ⋙ Y ⟶ Z) (hg : ∀ i, g.app i = eqToHom (congrArg Y.obj
      (CategoryTheory.Functor.congr_obj h i)) ≫ g'.app i) {a b : SectionCategory Y} (φ : a ⟶ b) :
    Arrow.mk ((map g).map ((restrict F Y).map φ)) =
      Arrow.mk ((map g').map ((restrict F' Y).map φ)) := by
  subst h
  obtain rfl : g = g' := NatTrans.ext (funext fun i ↦ (hg i).trans (Category.id_comp _))
  rfl

/-- The section over the cylinder, as a lift of the projection. -/
noncomputable def cylinderLift {W : A ⥤ I' ⥤ I} {G : I' ⥤ I} (Λ : W ⟶ (Functor.const A).obj G)
    (Y : I ⥤ SSet.{u}) : SectionCategory Y ⥤
      LiftCategory (π (G ⋙ Y)) (nerveMap (CategoryTheory.Prod.fst I' A)) :=
  restrict (cylinder W) Y ⋙ map (Functor.whiskerRight (cylinderTransformation Λ) Y) ⋙
    over (baseChange (G ⋙ Y) (CategoryTheory.Prod.fst I' A)) (baseChange_π _)
      (Category.id_comp _)

/-- Restriction of a composite with the projection along a section of the projection. -/
lemma arrow_precomp_over_baseChange {C : Type u} [SmallCategory C] {Z : I' ⥤ SSet.{u}}
    [∀ i, Quasicategory (Z.obj i)] (P : C ⥤ I') (s : I' ⥤ C)
    {c d : SectionCategory (P ⋙ Z)} (φ : c ⟶ d) (hi : nerveMap s ≫ nerveMap P = 𝟙 (nerve I'))
    (e : s ⋙ P ⋙ Z ⟶ Z)
    (h : baseChange (P ⋙ Z) s ≫ baseChange Z P = Functor.weightedNerve.map e) :
    Arrow.mk ((precomp (nerveMap s) (π Z) hi).map ((over (baseChange Z P) (baseChange_π P)
      (Category.id_comp (nerveMap P))).map φ)) =
        Arrow.mk ((map e).map ((restrict s (P ⋙ Z)).map φ)) := by
  refine (arrow_precomp_over_eq (baseChange Z P) (baseChange_π P) (Category.id_comp _)
    (isPullback_baseChange (P ⋙ Z) s) (nerveMap s) (r' := 𝟙 _)
      (by rw [Category.comp_id, Category.id_comp]) (b' := 𝟙 _) (Functor.weightedNerve.map e)
        (by rw [Category.comp_id, map_π]) h (Category.id_comp _) hi φ).trans ?_
  exact arrow_over_eq_push _ _ _ _

/-- The ends of the section over the cylinder. -/
lemma arrow_precomp_cylinderLift {W : A ⥤ I' ⥤ I} {G : I' ⥤ I}
    (Λ : W ⟶ (Functor.const A).obj G) (a : A) {c d : SectionCategory Y} (φ : c ⟶ d) :
    Arrow.mk ((precomp (nerveMap (CategoryTheory.Prod.sectL I' a)) (π (G ⋙ Y)) rfl).map
      ((cylinderLift Λ Y).map φ)) =
        Arrow.mk ((map (Functor.whiskerRight (Λ.app a) Y)).map ((restrict (W.obj a) Y).map φ)) := by
  let s := CategoryTheory.Prod.sectL I' a
  refine (arrow_precomp_over_baseChange (Z := G ⋙ Y) (CategoryTheory.Prod.fst I' A) s _ rfl
    (𝟙 (G ⋙ Y)) rfl).trans ?_
  refine (arrow_map_id _).trans ((arrow_restrict_map s
    (Functor.whiskerRight (cylinderTransformation Λ) Y) _).trans ?_)
  refine ((map (Functor.whiskerRight (Functor.whiskerLeft (CategoryTheory.Prod.sectL I' a)
    (cylinderTransformation Λ)) Y)).arrow_map_eq (arrow_restrict_restrict (cylinder W)
      (CategoryTheory.Prod.sectL I' a) φ)).trans ?_
  exact arrow_map_restrict_congr (sectL_cylinder W a) _ _ (fun _ ↦ (Category.id_comp _).symm) φ

/-- The inclusions of the ends of a cylinder. -/
@[expose, simps]
def sectLTransformation (I' : Type u) [SmallCategory I'] {a₀ a₁ : A} (e : a₀ ⟶ a₁) :
    CategoryTheory.Prod.sectL I' a₀ ⟶ CategoryTheory.Prod.sectL I' a₁ where
  app i := 𝟙 i ×ₘ e
  naturality _ _ _ := Prod.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((Category.id_comp _).trans (Category.comp_id _).symm)

lemma nerveHomotopy_sectLTransformation_h_comp {a₀ a₁ : A} (e : a₀ ⟶ a₁) :
    (sectLTransformation I' e).nerveHomotopy.h ≫ nerveMap (CategoryTheory.Prod.fst I' A) =
      fst _ _ ≫ 𝟙 (nerve I') := by
  rw [← NatTrans.nerveHomotopy_whiskerRight_h]
  exact NatTrans.nerveHomotopy_id_h (𝟭 I')

/-- The inclusions of the ends of a cylinder, as a morphism of lifts. -/
noncomputable def sectLHom (I' : Type u) [SmallCategory I'] {a₀ a₁ : A} (e : a₀ ⟶ a₁) :
    LiftCategory.of (nerveMap (CategoryTheory.Prod.sectL I' a₀))
      (rfl : _ ≫ nerveMap (CategoryTheory.Prod.fst I' A) = 𝟙 (nerve I')) ⟶
        .of (nerveMap (CategoryTheory.Prod.sectL I' a₁)) rfl :=
  homClass (sectLTransformation I' e).nerveHomotopy (nerveHomotopy_sectLTransformation_h_comp e)

/-- A morphism of lifts over a cylinder whose source is constant along the cylinder, and whose
target sends the edges in the direction of the cylinder to equivalences, has the same restrictions
to the ends, up to an isomorphism of the targets. -/
lemma agreeUpToTarget_precomp_sectL {Z : I' ⥤ SSet.{u}} [∀ i, Quasicategory (Z.obj i)]
    {x y : LiftCategory (π Z) (nerveMap (CategoryTheory.Prod.fst I' A))} (γ : x ⟶ y)
    {a₀ a₁ : A} (e : a₀ ⟶ a₁) {z : nerve I' ⟶ Z.weightedNerve}
    (hx : x.val = nerveMap (CategoryTheory.Prod.fst I' A) ≫ z)
    (hy : ∀ i : I', ((nerve.edgeMk (𝟙 i ×ₘ e : (i, a₀) ⟶ (i, a₁))).map y.val).IsCoCartesian
      (π Z)) :
    AgreeUpToTarget
      ((precomp (nerveMap (CategoryTheory.Prod.sectL I' a₀)) (π Z) (r' := 𝟙 _) rfl).map γ)
      ((precomp (nerveMap (CategoryTheory.Prod.sectL I' a₁)) (π Z) (r' := 𝟙 _) rfl).map γ) := by
  have := innerFibration_of_isStrictSegal (nerveMap (CategoryTheory.Prod.fst I' A))
  have h := push_map_comp_precomp_map γ (sectLHom I' e)
  have h₀ : (push x.val x.property (𝟙 _)).obj (.of (nerveMap (CategoryTheory.Prod.sectL I' a₀))
      (rfl : _ ≫ nerveMap (CategoryTheory.Prod.fst I' A) = 𝟙 (nerve I'))) =
        (push x.val x.property (𝟙 _)).obj (.of (nerveMap (CategoryTheory.Prod.sectL I' a₁)) rfl) :=
    Subtype.ext (by rw [push_obj_val, push_obj_val, hx]; rfl)
  have h₁ : (push x.val x.property (𝟙 _)).map (sectLHom I' e) = eqToHom h₀ := by
    rw [sectLHom, push_map_homClass]
    refine homClass_eq_eqToHom _ _ _ ?_
    rw [Homotopy.postcomp_h]
    change _ ≫ x.val = fst _ _ ≫ nerveMap (CategoryTheory.Prod.sectL I' a₀) ≫ x.val
    rw [hx, ← Category.assoc, nerveHomotopy_sectLTransformation_h_comp]
    rfl
  have h₂ : IsIso ((push y.val y.property (𝟙 _)).map (sectLHom I' e)) := by
    rw [sectLHom, push_map_homClass]
    refine isIso_homClass _ _ fun k ↦ ?_
    obtain ⟨i, rfl⟩ := nerveEquiv.symm.surjective k
    have h₃ : ((sectLTransformation I' e).nerveHomotopy.component (nerveEquiv.symm i)).edge =
        (nerve.edgeMk (𝟙 i ×ₘ e : (i, a₀) ⟶ (i, a₁))).edge := by
      refine (Homotopy.component_edge _ _).trans (Eq.trans ?_
        (NatTrans.nerveHomotopy_h_app_verticalEdge (sectLTransformation I' e) i))
      exact (SSet.yonedaEquiv_comp _ _).trans (congrArg _ (yonedaEquiv_lift_const_id _))
    refine (Edge.isEquivalence_iff_of_edge_eq
      (e := (nerve.edgeMk (𝟙 i ×ₘ e : (i, a₀) ⟶ (i, a₁))).map y.val) ?_).1 ?_
    · refine Eq.trans ?_ (congrArg Edge.edge (Homotopy.component_postcomp _ y.val _)).symm
      exact (Edge.map_edge _ _).trans ((congrArg (y.val.app _) h₃.symm).trans
        (Edge.map_edge _ _).symm)
    · refine (Edge.isEquivalence_iff_isCoCartesian_and_isEquivalence_map _ (π Z)).2 ⟨hy i, ?_⟩
      refine (Edge.isEquivalence_iff_of_edge_eq
        (e := (nerve.edgeMk (𝟙 i ×ₘ e : (i, a₀) ⟶ (i, a₁))).map
          (nerveMap (CategoryTheory.Prod.fst I' A)))
          ?_).1 ?_
      · refine (Edge.map_edge _ _).trans (Eq.trans ?_ ((Edge.map_edge _ _).trans
          (congrArg ((π Z).app _) (Edge.map_edge _ _))).symm)
        exact (ConcreteCategory.congr_hom (NatTrans.congr_app y.property (op ⦋1⦌)) _).symm
      · refine (Edge.isEquivalence_iff_of_edge_eq ?_).1 (Edge.isEquivalence_id (nerveEquiv.symm i))
        refine (congrArg Edge.edge (nerve.edgeMk_id i)).symm.trans ?_
        exact ((congrArg Edge.edge (nerve.edgeMk_map_nerveMap (CategoryTheory.Prod.fst I' A)
          (𝟙 i ×ₘ e : (i, a₀) ⟶ (i, a₁)))).trans (Edge.ofEq_edge _ _ _)).symm
  rw [h₁] at h
  exact ⟨h₀, @asIso _ _ _ _ _ h₂, h.symm⟩

/-- A functor on a cylinder is constant along the cylinder if the transformations are identities. -/
lemma cylinder_comp_eq {I₀ : Type u} [SmallCategory I₀] {W : A ⥤ I' ⥤ I} {G : I' ⥤ I}
    (Λ : W ⟶ (Functor.const A).obj G) (K : I ⥤ I₀) (hW : ∀ a, W.obj a ⋙ K = G ⋙ K)
    (hΛ : ∀ a i, K.map ((Λ.app a).app i) = eqToHom (CategoryTheory.Functor.congr_obj (hW a) i)) :
    cylinder W ⋙ K = CategoryTheory.Prod.fst I' A ⋙ G ⋙ K := by
  refine CategoryTheory.Functor.ext (fun x ↦ CategoryTheory.Functor.congr_obj (hW x.2) x.1)
    fun x y f ↦ ?_
  have h₁ := congrArg K.map (congrArg (fun α ↦ NatTrans.app α x.1) (Λ.naturality f.2))
  simp only [NatTrans.comp_app, Functor.const_obj_map, NatTrans.id_app] at h₁
  replace h₁ : K.map ((W.map f.2).app x.1) ≫ K.map ((Λ.app y.2).app x.1) =
    K.map ((Λ.app x.2).app x.1) := (K.map_comp _ _).symm.trans (h₁.trans
      (congrArg K.map (Category.comp_id _)))
  rw [hΛ, hΛ] at h₁
  have h₂ : K.map ((W.map f.2).app x.1) = eqToHom ((CategoryTheory.Functor.congr_obj (hW x.2)
      x.1).trans (CategoryTheory.Functor.congr_obj (hW y.2) x.1).symm) := by
    rw [← cancel_mono (eqToHom (CategoryTheory.Functor.congr_obj (hW y.2) x.1)), h₁,
      eqToHom_trans]
  have h₃ := CategoryTheory.Functor.congr_hom (hW y.2) f.1
  refine (K.map_comp _ _).trans ((congrArg₂ (· ≫ ·) h₂ h₃).trans ?_)
  rw [← Category.assoc, eqToHom_trans]
  rfl

omit [∀ i, Quasicategory (Y.obj i)] in
/-- The section over a cylinder given by the image of a section which is constant along the
cylinder. -/
lemma cylinderLift_obj_val {I₀ : Type u} [SmallCategory I₀] {V : I₀ ⥤ SSet.{u}}
    [∀ i, Quasicategory (V.obj i)] {W : A ⥤ I' ⥤ I} {G : I' ⥤ I}
    (Λ : W ⟶ (Functor.const A).obj G) (K : I ⥤ I₀) (hW : ∀ a, W.obj a ⋙ K = G ⋙ K)
    (hΛ : ∀ a i, K.map ((Λ.app a).app i) = eqToHom (CategoryTheory.Functor.congr_obj (hW a) i))
    (f : K ⋙ V ⟶ Y) (a : SectionCategory V) :
    ((cylinderLift Λ Y).obj ((map f).obj ((restrict K V).obj a))).val =
      nerveMap (CategoryTheory.Prod.fst I' A) ≫
        ((map (Functor.whiskerLeft G f)).obj ((restrict (G ⋙ K) V).obj a)).val := by
  let M := cylinder W
  let P := CategoryTheory.Prod.fst I' A
  let Λ' := Functor.whiskerRight (cylinderTransformation Λ) Y
  have h₁ : Arrow.mk ((map Λ').map ((restrict M Y).map ((map f).map ((restrict K V).map (𝟙 a))))) =
      Arrow.mk ((map (Functor.whiskerLeft M f ≫ Λ')).map ((restrict (M ⋙ K) V).map (𝟙 a))) :=
    ((map Λ').arrow_map_eq (arrow_restrict_map M f _)).trans ((arrow_map_map _ _ _).trans
      ((map _).arrow_map_eq (arrow_restrict_restrict K M _)))
  have h₂ : Arrow.mk ((map (Functor.whiskerLeft M f ≫ Λ')).map ((restrict (M ⋙ K) V).map (𝟙 a))) =
      Arrow.mk ((map (Functor.whiskerLeft P (Functor.whiskerLeft G f))).map
        ((restrict (P ⋙ G ⋙ K) V).map (𝟙 a))) := by
    refine arrow_map_restrict_congr (cylinder_comp_eq Λ K hW hΛ) _ _ (fun x ↦ ?_) _
    refine (f.naturality ((Λ.app x.2).app x.1)).symm.trans (congrArg (· ≫ _) ?_)
    exact (congrArg V.map (hΛ x.2 x.1)).trans (eqToHom_map V _)
  have h₃ : Arrow.mk ((restrict P (G ⋙ Y)).map ((map (Functor.whiskerLeft G f)).map
      ((restrict (G ⋙ K) V).map (𝟙 a)))) = Arrow.mk ((map (Functor.whiskerLeft P
        (Functor.whiskerLeft G f))).map ((restrict (P ⋙ G ⋙ K) V).map (𝟙 a))) :=
    (arrow_restrict_map P _ _).trans ((map _).arrow_map_eq (arrow_restrict_restrict (G ⋙ K) P _))
  have h₄ := congrArg (fun φ : Arrow _ ↦ φ.left.val) (h₁.trans (h₂.trans h₃.symm))
  exact (congrArg (· ≫ baseChange (G ⋙ Y) P) h₄).trans
    (baseChange_obj_val_comp (isPullback_baseChange (G ⋙ Y) P) (nerveMap P) (r := 𝟙 _) (r' := 𝟙 _)
      (by rw [Category.comp_id, Category.id_comp]) _)

/-- The target of the section over a cylinder has coCartesian edges in the direction of the
cylinder. -/
lemma isCoCartesian_map_cylinderLift {W : A ⥤ I' ⥤ I} {G : I' ⥤ I}
    (Λ : W ⟶ (Functor.const A).obj G) {b : SectionCategory Y} (hb : IsCoCartesianLift (π Y) b.val)
    {x y : I' × A} (e : x ⟶ y) :
    ((nerve.edgeMk e).map ((cylinderLift Λ Y).obj b).val).IsCoCartesian (π (G ⋙ Y)) := by
  let P := CategoryTheory.Prod.fst I' A
  let Λ' : cylinder W ⋙ Y ⟶ P ⋙ G ⋙ Y := Functor.whiskerRight (cylinderTransformation Λ) Y
  have h₁ := isCoCartesian_map_baseChange (isPullback_baseChange Y (cylinder W))
    (nerveMap (cylinder W)) (r := 𝟙 _) (r' := 𝟙 _) (by rw [Category.comp_id, Category.id_comp])
      (a := b) (nerve.edgeMk e) (hb _)
  have h₂ := (mapCoCartesianFunctor Λ').isCoCartesian_map _ h₁
  have h₃ := (Edge.isCoCartesian_iff_map_of_isPullback (isPullback_baseChange (G ⋙ Y) P) _).1 h₂
  refine h₃.of_edge_eq ?_
  rw [mapCoCartesianFunctor_hom]
  rfl

attribute [local instance] uliftCategory

/-- **Restrictions along two functors.** Let `μ : F ⟶ G` be a natural transformation, and let
`φ : c ⟶ b` be a morphism of sections of a diagram `Y`, where `b` sends all edges to coCartesian
edges, and where `c` is the image of a section which is constant along `μ`. Then the image under
`Y(μ)` of the restriction of `φ` along `F` agrees with the restriction of `φ` along `G`, up to an
isomorphism of the targets. -/
theorem agreeUpToTarget_map_restrict {I₀ : Type u} [SmallCategory I₀] {V : I₀ ⥤ SSet.{u}}
    [∀ i, Quasicategory (V.obj i)] {F G : I' ⥤ I} (μ : F ⟶ G) (K : I ⥤ I₀)
    (hFG : F ⋙ K = G ⋙ K)
    (hμ : ∀ i, K.map (μ.app i) = eqToHom (CategoryTheory.Functor.congr_obj hFG i))
    (f : K ⋙ V ⟶ Y) (a : SectionCategory V) {b : SectionCategory Y}
    (hb : IsCoCartesianLift (π Y) b.val) (φ : (map f).obj ((restrict K V).obj a) ⟶ b) :
    AgreeUpToTarget ((map (Functor.whiskerRight μ Y)).map ((restrict F Y).map φ))
      ((restrict G Y).map φ) := by
  let J : ULiftHom.{u} (ULift.{u} (Fin 2)) ⥤ Fin 2 := ULiftHom.down ⋙ ULift.downFunctor
  let W := J ⋙ ComposableArrows.mk₁ μ
  let Λ : W ⟶ (Functor.const _).obj G :=
    { app a := (ComposableArrows.mk₁ μ).map (homOfLE (Fin.le_last (J.obj a)))
      naturality a b g := by
        refine (((ComposableArrows.mk₁ μ).map_comp (J.map g)
          (homOfLE (Fin.le_last (J.obj b)))).symm.trans ?_).trans (Category.comp_id _).symm
        exact congrArg _ (Subsingleton.elim _ _) }
  let a₀ : ULiftHom.{u} (ULift.{u} (Fin 2)) := ULiftHom.up.obj (.up 0)
  let a₁ : ULiftHom.{u} (ULift.{u} (Fin 2)) := ULiftHom.up.obj (.up 1)
  let e : a₀ ⟶ a₁ := ULiftHom.up.map (homOfLE (show (ULift.up 0 : ULift.{u} (Fin 2)) ≤ .up 1 from
    Fin.zero_le _))
  have hW (a) : W.obj a ⋙ K = G ⋙ K ∧ ∀ i, ∃ h, K.map ((Λ.app a).app i) = eqToHom h := by
    have key (j : Fin 2) : (ComposableArrows.mk₁ μ).obj j ⋙ K = G ⋙ K ∧ ∀ i, ∃ h, K.map
        (((ComposableArrows.mk₁ μ).map (homOfLE (Fin.le_last j))).app i) = eqToHom h :=
      match j with
      | 0 => ⟨hFG, fun i ↦ ⟨_, hμ i⟩⟩
      | 1 => ⟨rfl, fun i ↦ ⟨rfl, K.map_id _⟩⟩
    exact key (J.obj a)
  have h := agreeUpToTarget_precomp_sectL ((cylinderLift Λ Y).map φ) e
    (cylinderLift_obj_val Λ K (fun a ↦ (hW a).1) (fun a i ↦ ((hW a).2 i).choose_spec) f a)
      fun i ↦ isCoCartesian_map_cylinderLift Λ hb _
  refine (AgreeUpToTarget.of_arrow_eq (arrow_precomp_cylinderLift Λ a₀ φ).symm).trans (h.trans
    ((AgreeUpToTarget.of_arrow_eq (arrow_precomp_cylinderLift Λ a₁ φ)).trans (.of_arrow_eq ?_)))
  have h₁ : Functor.whiskerRight (Λ.app a₁) Y = 𝟙 (G ⋙ Y) :=
    (congrArg (Functor.whiskerRight · Y) ((ComposableArrows.mk₁ μ).map_id 1)).trans
      (Functor.whiskerRight_id' _)
  rw [h₁]
  exact arrow_map_id _

end SectionCategory

end SSet

end
