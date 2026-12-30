/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.FiberwiseEquivalence
public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.StrictModel
public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.WeightedNerve
public import TauCeti.AlgebraicTopology.Quasicategory.StrictDiagram.HomotopyPullback
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Equivalence
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.BaseChange
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Comparison

/-!
# Strict natural transformations to the strict model

Let `Φ : C ⥤ SSet` be a diagram of quasicategories, let `q : E ⟶ N(C)` be a coCartesian fibration,
and let `G : ∫ Φ ⟶ E` be a map over `N(C)` which preserves coCartesian edges. A point `x` of
`Φ c` gives a coCartesian section `(f : c ⟶ c') ↦ (c', f_! x)` of `∫ Φ` over `c / C`. Its image
under `G` is a point of the strict model of `q` at `c`. In this way, `G` gives a strict natural
transformation from `Φ` to the strict model of `q`. If `G` is an equivalence on the fibres, then the
natural transformation is a levelwise equivalence.

## Main definitions

* `CategoryTheory.Functor.weightedNerve.underCone Φ c`: the map `N(c / C) × Φ c ⟶ ∫ Φ`.
* `SSet.strictModel.lift G`: the natural transformation.

## Main results

* `SSet.strictModel.isLevelwiseEquivalence_lift`

## References

* J. Lurie, *Higher Topos Theory*, §3.2.5 and Proposition 3.2.5.18.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite Simplicial SSet

variable {C : Type u} [SmallCategory C]

namespace CategoryTheory.Functor.weightedNerve

variable {Φ Ψ : C ⥤ SSet.{u}}

private lemma map_const_constProj {B : Type u} [SmallCategory B] {X Y : SSet.{u}} (g : X ⟶ Y) :
    map ((Functor.const B).map g) ≫ constProj B Y = constProj B X ≫ g :=
  NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun s ↦ by simp)

private lemma baseChange_constProj {B B' : Type u} [SmallCategory B] [SmallCategory B']
    (U : B' ⥤ B) (X : SSet.{u}) :
    baseChange ((Functor.const B).obj X) U ≫ constProj B X = constProj B' X :=
  NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun s ↦ by
    exact ((constProj_app (B := B) X _).trans rfl).trans (constProj_app (B := B') X s).symm)

variable (Φ) in
/-- The value of `Φ` at `c` maps to the restriction of `Φ` to the category under `c`. -/
@[expose, simps]
def constUnder (c : C) : (Functor.const (Under c)).obj (Φ.obj c) ⟶ Under.forget c ⋙ Φ where
  app f := Φ.map f.hom
  naturality f g φ := by
    refine (Category.id_comp _).trans ?_
    rw [Functor.comp_map, Under.forget_map, ← Φ.map_comp, Under.w]

variable (Φ) in
/-- The map `N(c / C) × Φ c ⟶ ∫ Φ` which sends `(f : c ⟶ c', x)` to `(c', f_! x)`. -/
noncomputable def underCone (c : C) : nerve (Under c) ⊗ Φ.obj c ⟶ Φ.weightedNerve :=
  (β_ _ _).hom ≫ (constIso (Under c) (Φ.obj c)).inv ≫ map (constUnder Φ c) ≫
    baseChange Φ (Under.forget c)

lemma underCone_def (c : C) : underCone Φ c = (β_ _ _).hom ≫ (constIso (Under c) (Φ.obj c)).inv ≫
    map (constUnder Φ c) ≫ baseChange Φ (Under.forget c) := (rfl)

@[reassoc (attr := simp)]
lemma underCone_π (c : C) : underCone Φ c ≫ π Φ = fst _ _ ≫ nerveMap (Under.forget c) := by
  rw [underCone, Category.assoc, Category.assoc, Category.assoc, baseChange_π, map_π_assoc,
    ← constIso_hom_snd_assoc, Iso.inv_hom_id_assoc, braiding_hom_snd_assoc]

@[reassoc]
lemma whiskerLeft_underCone (α : Φ ⟶ Ψ) (c : C) :
    nerve (Under c) ◁ α.app c ≫ underCone Ψ c = underCone Φ c ≫ map α := by
  have h : map ((Functor.const (Under c)).map (α.app c)) ≫ (constIso (Under c) (Ψ.obj c)).hom =
      (constIso (Under c) (Φ.obj c)).hom ≫ α.app c ▷ _ :=
    CartesianMonoidalCategory.hom_ext _ _
      (by rw [Category.assoc, Category.assoc, constIso_hom_fst, whiskerRight_fst,
        constIso_hom_fst_assoc, map_const_constProj])
      (by rw [Category.assoc, Category.assoc, constIso_hom_snd, whiskerRight_snd,
        constIso_hom_snd, map_π])
  rw [← Iso.eq_comp_inv, Category.assoc, ← Iso.inv_comp_eq] at h
  have h' : (Functor.const (Under c)).map (α.app c) ≫ constUnder Ψ c =
      constUnder Φ c ≫ Functor.whiskerLeft (Under.forget c) α :=
    NatTrans.ext (funext fun f ↦ (α.naturality f.hom).symm)
  rw [underCone, underCone, BraidedCategory.braiding_naturality_right_assoc]
  simp only [Category.assoc]
  rw [← map_whiskerLeft_baseChange, ← map_comp_assoc, ← h', map_comp_assoc, reassoc_of% h]

/-- The cones are natural in the object `c`. -/
@[reassoc]
lemma whiskerRight_underCone {c c' : C} (f : c ⟶ c') :
    nerveMap (Under.map f) ▷ _ ≫ underCone Φ c = nerve (Under c') ◁ Φ.map f ≫ underCone Φ c' := by
  have h₁ : baseChange ((Functor.const (Under c)).obj (Φ.obj c)) (Under.map f) ≫
      (constIso (Under c) (Φ.obj c)).hom =
        (constIso (Under c') (Φ.obj c)).hom ≫ _ ◁ nerveMap (Under.map f) :=
    CartesianMonoidalCategory.hom_ext _ _
      (by rw [Category.assoc, Category.assoc, constIso_hom_fst, whiskerLeft_fst,
        constIso_hom_fst, baseChange_constProj])
      (by rw [Category.assoc, Category.assoc, constIso_hom_snd, whiskerLeft_snd,
        constIso_hom_snd_assoc]
          exact baseChange_π _)
  have h₂ : map ((Functor.const (Under c')).map (Φ.map f)) ≫
      (constIso (Under c') (Φ.obj c')).hom =
      (constIso (Under c') (Φ.obj c)).hom ≫ Φ.map f ▷ _ :=
    CartesianMonoidalCategory.hom_ext _ _
      (by rw [Category.assoc, Category.assoc, constIso_hom_fst, whiskerRight_fst,
        constIso_hom_fst_assoc, map_const_constProj])
      (by rw [Category.assoc, Category.assoc, constIso_hom_snd, whiskerRight_snd,
        constIso_hom_snd, map_π])
  rw [← Iso.eq_comp_inv, Category.assoc, ← Iso.inv_comp_eq] at h₁ h₂
  rw [underCone, underCone, BraidedCategory.braiding_naturality_left_assoc,
    BraidedCategory.braiding_naturality_right_assoc, ← reassoc_of% h₁, ← reassoc_of% h₂]
  congr 2
  have h : Functor.whiskerLeft (Under.map f) (constUnder Φ c) =
      (Functor.const (Under c')).map (Φ.map f) ≫ constUnder Φ c' :=
    NatTrans.ext (funext fun g ↦ Φ.map_comp f g.hom)
  exact congrArg (· ≫ baseChange Φ (Under.forget c')) (congrArg map h)

/-- The cone sends the arrows of `c / C` to coCartesian edges. -/
lemma isCoCartesian_map_underCone [∀ c, Quasicategory (Φ.obj c)] {c : C} (x : (Φ.obj c) _⦋0⦌)
    {a b : (nerve (Under c)) _⦋0⦌} (e : Edge a b) :
    (e.map (CartesianMonoidalCategory.lift (𝟙 _) (SSet.const x) ≫ underCone Φ c)).IsCoCartesian
      (π Φ) := by
  have : ∀ g : Under c, Quasicategory (((Functor.const (Under c)).obj (Φ.obj c)).obj g) :=
    fun _ ↦ inferInstanceAs (Quasicategory (Φ.obj c))
  have : ∀ g : Under c, Quasicategory ((Under.forget c ⋙ Φ).obj g) :=
    fun g ↦ inferInstanceAs (Quasicategory (Φ.obj g.right))
  let r : nerve (Under c) ⟶ ((Functor.const (Under c)).obj (Φ.obj c)).weightedNerve :=
    CartesianMonoidalCategory.lift (SSet.const x) (𝟙 _) ≫ (constIso (Under c) (Φ.obj c)).inv
  have h₁ : (e.map r).IsCoCartesian (π _) := by
    have sq : IsPullback (constIso (Under c) (Φ.obj c)).hom (π _) (snd _ _) (𝟙 _) :=
      .of_horiz_isIso ⟨by rw [constIso_hom_snd, Category.comp_id]⟩
    refine Edge.IsCoCartesian.of_isPullback (sq := sq) ?_
    refine (Edge.isCoCartesian_snd_iff _).2 ((Edge.isEquivalence_iff_of_edge_eq ?_).1
      (Edge.isEquivalence_id x))
    rw [Edge.map_edge, Edge.map_edge, Edge.map_edge, ← NatTrans.comp_app_apply,
      ← NatTrans.comp_app_apply, Category.assoc, Iso.inv_hom_id_assoc, lift_fst, const_app_one]
  have h₂ := (Edge.isCoCartesian_iff_map_of_isPullback
    (isPullback_baseChange Φ (Under.forget c)) _).1
      ((mapCoCartesianFunctor (constUnder Φ c)).isCoCartesian_map _ h₁)
  refine h₂.of_edge_eq ?_
  rw [Edge.map_edge, Edge.map_edge, Edge.map_edge, Edge.map_edge, ← NatTrans.comp_app_apply,
    ← NatTrans.comp_app_apply, mapCoCartesianFunctor_hom]
  refine congrArg (fun F : nerve (Under c) ⟶ Φ.weightedNerve ↦ F.app (op ⦋1⦌) e.edge) ?_
  rw [underCone, ← Category.assoc (CartesianMonoidalCategory.lift _ _) (β_ _ _).hom,
    lift_braiding_hom]
  simp only [r, Category.assoc]

/-- The identity of `c`, as a vertex of `N(c / C)`. -/
abbrev underId (c : C) : (nerve (Under c)) _⦋0⦌ := nerveEquiv.symm (Under.mk (𝟙 c))

/-- The value of the cone at the identity of `c` is the inclusion of `Φ c`. -/
@[reassoc]
lemma lift_const_underCone (c : C) :
    CartesianMonoidalCategory.lift (SSet.const (underId c)) (𝟙 _) ≫
      underCone Φ c = ι Φ c := by
  have h : ι ((Functor.const (Under c)).obj (Φ.obj c)) (Under.mk (𝟙 c)) ≫
      (constIso (Under c) (Φ.obj c)).hom =
        CartesianMonoidalCategory.lift (𝟙 (Φ.obj c)) (SSet.const (underId c)) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, constIso_hom_fst]
      refine Eq.trans ?_ (lift_fst _ _).symm
      exact NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun s ↦
        (constProj_app (B := Under c) _ _).trans (ι_app_fib_last
          (Φ := (Functor.const (Under c)).obj (Φ.obj c)) (n := n.unop.len) (Under.mk (𝟙 c)) s))
    · rw [Category.assoc, constIso_hom_snd, ι_π]
      exact (lift_snd _ _).symm
  rw [underCone, ← Category.assoc (CartesianMonoidalCategory.lift _ _) (β_ _ _).hom,
    lift_braiding_hom, ← h, Category.assoc, Iso.hom_inv_id_assoc, ι_map_assoc, constUnder_app,
    ι_baseChange]
  exact (congrArg (· ≫ ι Φ c) (Φ.map_id c)).trans (Category.id_comp _)

end CategoryTheory.Functor.weightedNerve

namespace SSet.strictModel

open CategoryTheory.Functor.weightedNerve

variable {Φ Ψ : C ⥤ SSet.{u}} {E Z : SSet.{u}} {q : E ⟶ nerve C}

section Universal

variable (q) in
/-- The universal family of coCartesian sections over the category under `c`. -/
@[expose]
def universal (c : C) : nerve (Under c) ⊗ (strictModel q).obj c ⟶ E :=
  coCartesianLifts.universal q (nerveMap (Under.forget c))

/-- Maps to the strict model are determined by the corresponding families of sections. -/
lemma hom_ext {c : C} {f g : Z ⟶ (strictModel q).obj c}
    (h : nerve (Under c) ◁ f ≫ universal q c = nerve (Under c) ◁ g ≫ universal q c) : f = g :=
  coCartesianLifts.hom_ext (φ := nerveMap (Under.forget c)) h

/-- The map to the strict model given by a family of coCartesian sections. -/
def homMk {c : C} (g : nerve (Under c) ⊗ Z ⟶ E)
    (hg : g ≫ q = fst _ _ ≫ nerveMap (Under.forget c))
    (hg' : ∀ (z : Z _⦋0⦌) ⦃x y : (nerve (Under c)) _⦋0⦌⦄ (e : Edge x y),
      (e.map (CartesianMonoidalCategory.lift (𝟙 _) (const z) ≫ g)).IsCoCartesian q) :
    Z ⟶ (strictModel q).obj c :=
  coCartesianLifts.homEquiv.symm ⟨g, hg, hg'⟩

@[reassoc (attr := simp)]
lemma whiskerLeft_homMk_universal {c : C} (g : nerve (Under c) ⊗ Z ⟶ E) (hg hg') :
    nerve (Under c) ◁ homMk (q := q) g hg hg' ≫ universal q c = g :=
  (coCartesianLifts.homEquiv_coe _).symm.trans
    (congrArg Subtype.val (Equiv.apply_symm_apply _ _))

@[reassoc]
lemma whiskerLeft_map_universal {c c' : C} (f : c ⟶ c') :
    nerve (Under c') ◁ (strictModel q).map f ≫ universal q c' =
      nerveMap (Under.map f) ▷ _ ≫ universal q c :=
  coCartesianLifts.whiskerLeft_restrict_universal (q := q)
    (φ := nerveMap (Under.forget c)) (nerveMap (Under.map f)) rfl

@[reassoc]
lemma eval_ι (c : C) : eval q c ≫ (fiber q _).ι =
    CartesianMonoidalCategory.lift (const (underId c)) (𝟙 _) ≫ universal q c :=
  coCartesianLifts.eval_ι (φ := nerveMap (Under.forget c)) (underId c) rfl

end Universal

/-- **Strict natural transformations to the strict model.** A map `G : ∫ Φ ⟶ E` over the nerve of
`C` which preserves coCartesian edges gives a natural transformation from `Φ` to the strict model of
`q`. -/
noncomputable def lift [∀ c, Quasicategory (Φ.obj c)] (G : CoCartesianFunctor (π Φ) q) :
    Φ ⟶ strictModel q where
  app c := homMk (underCone Φ c ≫ G.hom) (by rw [Category.assoc, G.hom_comp, underCone_π])
    fun x _ _ e ↦ (G.isCoCartesian_map _ (isCoCartesian_map_underCone x e)).of_edge_eq (by
        rw [Edge.map_edge, Edge.map_edge, Edge.map_edge, ← NatTrans.comp_app_apply,
          Category.assoc])
  naturality c c' f := by
    refine hom_ext ?_
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, whiskerLeft_homMk_universal,
      MonoidalCategory.whiskerLeft_comp, Category.assoc, whiskerLeft_map_universal,
      whisker_exchange_assoc, whiskerLeft_homMk_universal, whiskerRight_underCone_assoc]

variable [∀ c, Quasicategory (Φ.obj c)] [∀ c, Quasicategory (Ψ.obj c)]

/-- The family of coCartesian sections which defines the natural transformation. -/
@[reassoc (attr := simp)]
lemma whiskerLeft_lift_universal (G : CoCartesianFunctor (π Φ) q) (c : C) :
    nerve (Under c) ◁ (lift G).app c ≫ universal q c = underCone Φ c ≫ G.hom := by
  dsimp only [lift]
  rw [whiskerLeft_homMk_universal]

/-- The natural transformation is compatible with maps of diagrams. -/
@[reassoc]
lemma comp_lift (α : Φ ⟶ Ψ) (G : CoCartesianFunctor (π Ψ) q) :
    α ≫ lift G = lift ((mapCoCartesianFunctor α).comp G) := by
  refine NatTrans.ext (funext fun c ↦ hom_ext ?_)
  rw [NatTrans.comp_app, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    whiskerLeft_lift_universal, whiskerLeft_lift_universal, whiskerLeft_underCone_assoc,
    CoCartesianFunctor.comp_hom, mapCoCartesianFunctor_hom]

/-- The natural transformation followed by evaluation at the identity is `G`. -/
@[reassoc]
lemma lift_app_eval_ι (G : CoCartesianFunctor (π Φ) q) (c : C) :
    (lift G).app c ≫ eval q c ≫ (fiber q _).ι = ι Φ c ≫ G.hom := by
  have h : (lift G).app c ≫ CartesianMonoidalCategory.lift (const (underId c)) (𝟙 _) =
      CartesianMonoidalCategory.lift (const (underId c)) (𝟙 _) ≫
        nerve (Under c) ◁ (lift G).app c := by
    rw [lift_whiskerLeft, Category.id_comp, CartesianMonoidalCategory.comp_lift, comp_const,
      Category.comp_id]
  rw [eval_ι, reassoc_of% h, whiskerLeft_lift_universal, lift_const_underCone_assoc]

/-- If `G` is an equivalence on the fibres, then the natural transformation to the strict model is a
levelwise equivalence. -/
theorem isLevelwiseEquivalence_lift [CoCartesianFibration q] {G : CoCartesianFunctor (π Φ) q}
    (hG : G.IsFiberwiseEquivalence) : IsLevelwiseEquivalence (lift G) := by
  refine ⟨inferInstance, inferInstance, fun c ↦ ?_⟩
  let v : (nerve C) _⦋0⦌ := nerveEquiv.symm c
  have : Quasicategory (fiber q v : SSet) := inferInstance
  have : Quasicategory (fiber (π Φ) v : SSet) := inferInstance
  refine .of_comp_right (Z := ⟨fiber q v, inferInstance⟩)
    (g := ObjectProperty.homMk (eval q c)) (.of_rlp_monomorphisms (rlp_eval q c)) ?_
  have h : (lift G).app c ≫ eval q c = (fiberIso Φ c).inv ≫ G.fiberMap v := by
    refine (cancel_mono (fiber q v).ι).1 ?_
    rw [Category.assoc, Category.assoc, fiber.map_ι]
    exact (lift_app_eval_ι G c).trans (fiberIso_inv_ι_assoc _ _).symm
  refine (congrArg QCat.IsCategoricalEquivalence (ObjectProperty.hom_ext _ h)).mpr
    (QCat.IsCategoricalEquivalence.comp (Y := ⟨fiber (π Φ) v, inferInstance⟩)
      (f := ObjectProperty.homMk (fiberIso Φ c).inv) ?_ (hG _))
  exact @QCat.IsCategoricalEquivalence.of_isIso ⟨Φ.obj c, inferInstance⟩
    ⟨fiber (π Φ) v, inferInstance⟩
    (ObjectProperty.homMk (fiberIso Φ c).inv) ⟨ObjectProperty.homMk (fiberIso Φ c).hom,
      ObjectProperty.hom_ext _ (fiberIso Φ c).inv_hom_id,
      ObjectProperty.hom_ext _ (fiberIso Φ c).hom_inv_id⟩

end SSet.strictModel

end
