/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.ArrowPushforward

/-!
# Pushforwards along arrows in the total space of a diagram

Let `Φ : C ⥤ SSet` be a diagram. A point `x` of `Φ a` and an arrow `f : a ⟶ d` have the point `f_!
x` of `Φ d`. This defines a map from the pairs `(x, f)` to `∫ Φ`, which is the identity on the pairs
`(x, 𝟙)`. If the values of `Φ` are quasicategories, then it is a family of pushforwards in the sense
of `SSet.IsArrowPushforward`.

We conclude that strict natural transformations to strict models are compatible with functors of
coCartesian fibrations up to equivalence: for `G : ∫ Φ ⟶ E`, the functor `∫ Φ ⟶ ∫ S` induced by the
strict transformation `Φ ⟶ S` to the strict model `S` of `E` is given by the pushforwards
`(x, f) ↦ G (f_! x)`.

## Main definitions and results

* `SSet.arrowCone Φ`: the map `(x, f) ↦ f_! x`.
* `SSet.isArrowPushforward_arrowCone`.
* `SSet.strictModel.map_lift`: the functor induced by the strict transformation.
* `SSet.strictModel.exists_homotopy_map_lift`: for a functor `G : ∫ Φ ⟶ ∫ X`, the functor induced by
  the strict transformation is equivalent to `G`.

## References

* J. Lurie, *Higher Topos Theory*, §3.2.5 and Proposition 3.2.5.18.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite Simplicial
open CategoryTheory.Functor

namespace SSet

variable {C : Type u} [SmallCategory C]

section ArrowOver

variable {d d' : C}

private lemma toOver_congr {J : Type} [SmallCategory J] {S : J ⥤ C} {f f' : ∀ j, S.obj j ⟶ d}
    (hf : ∀ {i j : J} (g : i ⟶ j), S.map g ≫ f j = f i) (h : ∀ j, f j = f' j) :
    CategoryTheory.Functor.toOver S d f hf = CategoryTheory.Functor.toOver S d f'
      (fun {i j} g ↦ by rw [← h, ← h, hf]) := by
  obtain rfl : f = f' := funext h
  rfl

/-- The composites of a string of arrows `a_i ⟶ b_i` with a string of arrows `b_i ⟶ d`. -/
private def arrowOverObj {n : ℕ} (A : ComposableArrows (Arrow C) n)
    (t : ComposableArrows (Over d) n)
    (h : A ⋙ Arrow.rightFunc = t ⋙ Over.forget d) : ComposableArrows (Over d) n :=
  CategoryTheory.Functor.toOver (A ⋙ Arrow.leftFunc) d
    (fun i ↦ (A.obj i).hom ≫ eqToHom (Functor.congr_obj h i) ≫ (t.obj i).hom) (fun {i j} f ↦ by
      have h₁ : (A.map f).right = eqToHom (Functor.congr_obj h i) ≫ (t.map f).left ≫
        eqToHom (Functor.congr_obj h j).symm := Functor.congr_hom h f
      have h₂ := Over.w (t.map f)
      have h₃ : (A.map f).left ≫ (A.obj j).hom = (A.obj i).hom ≫ (A.map f).right :=
        Arrow.w (A.map f)
      rw [Functor.comp_map]
      refine (reassoc_of% h₃) _ |>.trans ?_
      rw [h₁, Category.assoc, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
        h₂])

variable {V V' : SSet.{u}}

private lemma app_eq {z : V ⟶ nerve (Arrow C)} {t : V ⟶ nerve (Over d)}
    (h : z ≫ nerveMap Arrow.rightFunc = t ≫ nerve.overForget d) {n : SimplexCategoryᵒᵖ}
    (x : V.obj n) : (z.app n x : ComposableArrows (Arrow C) _) ⋙ Arrow.rightFunc =
      (t.app n x : ComposableArrows (Over d) _) ⋙ Over.forget d := by
  have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app h n) x
  rw [NatTrans.comp_app_apply, NatTrans.comp_app_apply, nerve.overForget_app] at h₁
  exact h₁

/-- The composite of a family of arrows `a ⟶ b` with a family of arrows `b ⟶ d`. -/
def arrowOver (z : V ⟶ nerve (Arrow C)) (t : V ⟶ nerve (Over d))
    (h : z ≫ nerveMap Arrow.rightFunc = t ≫ nerve.overForget d) : V ⟶ nerve (Over d) where
  app n := ↾fun x ↦ arrowOverObj (n := n.unop.len) (z.app n x) (t.app n x) (app_eq h x)
  naturality n m f := ConcreteCategory.hom_ext _ _ fun x ↦ by
    have key {A A' : ComposableArrows (Arrow C) m.unop.len} (hA : A = A')
        {r r' : ComposableArrows (Over d) m.unop.len} (hr : r = r')
        (h₁ : A ⋙ Arrow.rightFunc = r ⋙ Over.forget d)
        (h₂ : A' ⋙ Arrow.rightFunc = r' ⋙ Over.forget d) :
        arrowOverObj A r h₁ = arrowOverObj A' r' h₂ := by
      subst hA hr
      rfl
    have hz := z.naturality_apply f x
    have ht := t.naturality_apply f x
    exact key hz ht (app_eq h (V.map f x)) (by
      have h₁ := app_eq h (V.map f x)
      rwa [hz, ht] at h₁)

private lemma arrowOver_app (z : V ⟶ nerve (Arrow C)) (t : V ⟶ nerve (Over d))
    (h : z ≫ nerveMap Arrow.rightFunc = t ≫ nerve.overForget d) {n : ℕ} (x : V _⦋n⦌)
    {A : ComposableArrows (Arrow C) n} (hA : z.app _ x = A) {r : ComposableArrows (Over d) n}
    (hr : t.app _ x = r) (h' : A ⋙ Arrow.rightFunc = r ⋙ Over.forget d) :
    (arrowOver z t h).app _ x = arrowOverObj A r h' := by
  subst hA hr
  rfl

@[reassoc]
lemma arrowOver_overForget (z : V ⟶ nerve (Arrow C)) (t : V ⟶ nerve (Over d))
    (h : z ≫ nerveMap Arrow.rightFunc = t ≫ nerve.overForget d) :
    arrowOver z t h ≫ nerve.overForget d = z ≫ nerveMap Arrow.leftFunc :=
  NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ nerve.overForget_app d _)

lemma comp_arrowOver (v : V' ⟶ V) (z : V ⟶ nerve (Arrow C)) (t : V ⟶ nerve (Over d))
    (h : z ≫ nerveMap Arrow.rightFunc = t ≫ nerve.overForget d) :
    v ≫ arrowOver z t h = arrowOver (v ≫ z) (v ≫ t) (by rw [Category.assoc, h, Category.assoc]) :=
  (rfl)

lemma arrowOver_congr {z z' : V ⟶ nerve (Arrow C)} (hz : z = z') {t t' : V ⟶ nerve (Over d)}
    (ht : t = t') (h : z ≫ nerveMap Arrow.rightFunc = t ≫ nerve.overForget d) :
    arrowOver z t h = arrowOver z' t' (hz ▸ ht ▸ h) := by
  subst hz ht
  rfl

lemma arrowOver_map (z : V ⟶ nerve (Arrow C)) (t : V ⟶ nerve (Over d))
    (h : z ≫ nerveMap Arrow.rightFunc = t ≫ nerve.overForget d) (f : d ⟶ d') :
    arrowOver z t h ≫ nerveMap (Over.map f) = arrowOver z (t ≫ nerveMap (Over.map f))
      (by rw [h, Category.assoc, nerveMap_overMap_comp_overForget]) := by
  refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
  refine Eq.trans (b := CategoryTheory.Functor.toOver
    ((z.app n x : ComposableArrows (Arrow C) _) ⋙ Arrow.leftFunc) d'
      (fun i ↦ (((z.app n x : ComposableArrows (Arrow C) _).obj i).hom ≫
        eqToHom (Functor.congr_obj (app_eq h x) i) ≫
          ((t.app n x : ComposableArrows (Over d) _).obj i).hom) ≫ f) ?_) rfl ?_
  · intro i j g
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ f)
      (Over.w ((arrowOverObj _ _ (app_eq h x)).map g)))
  · exact toOver_congr _ fun i ↦ (Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (Category.assoc _ _ _))

lemma arrowOver_id (w : V ⟶ nerve C) (t : V ⟶ nerve (Over d)) (h : w = t ≫ nerve.overForget d) :
    arrowOver (w ≫ nerveMap idArrow) t (by rw [← h]; exact Category.comp_id w) = t := by
  subst h
  refine NatTrans.ext (funext fun ⟨⟨n⟩⟩ ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
  let r : ComposableArrows (Over d) n := t.app _ x
  refine (arrowOver_app _ t _ x (A := (r ⋙ Over.forget d) ⋙ idArrow) (r := r) ?_ rfl rfl).trans ?_
  · exact congrArg ((nerveMap idArrow).app (op ⦋n⦌))
      (nerve.overForget_app (n := op ⦋n⦌) d (t.app _ x))
  · refine (toOver_congr (f' := fun i ↦ (r.obj i).hom)
      (fun g ↦ Over.w ((arrowOverObj ((r ⋙ Over.forget d) ⋙ idArrow) r rfl).map g))
      fun i ↦ ?_).trans rfl
    exact (Category.id_comp _).trans (Category.id_comp _)

end ArrowOver

section Cone

variable (Φ : C ⥤ SSet.{u})

private lemma snd_right (d : C) :
    (pullback.fst (arrowSourceSnd (weightedNerve.π Φ) ≫ nerveMap Arrow.rightFunc)
      (nerve.overForget d) ≫ arrowSourceSnd _) ≫ nerveMap Arrow.rightFunc =
        pullback.snd _ _ ≫ nerve.overForget d := by
  rw [Category.assoc, pullback.condition]

/-- The values of the map `(x, f) ↦ f_! x`. -/
private noncomputable def arrowConeApp (d : C) :
    (overPullback (arrowSourceSnd (weightedNerve.π Φ) ≫ nerveMap Arrow.rightFunc)).obj d ⟶
      Φ.obj d :=
  weightedNerve.push (pullback.fst _ (nerve.overForget d) ≫ arrowSourceFst _)
    (arrowOver (pullback.fst _ _ ≫ arrowSourceSnd _) (pullback.snd _ _) (snd_right Φ d)) (by
      rw [arrowOver_overForget, Category.assoc, Category.assoc, pullback.condition])

/-- **Pushforwards along arrows.** The map `(x, f) ↦ f_! x` from the pairs of a point `x` of `Φ a`
and an arrow `f : a ⟶ d` to `∫ Φ`. -/
noncomputable def arrowCone : arrowSource (weightedNerve.π Φ) ⟶ Φ.weightedNerve :=
  weightedNerve.ofPush (arrowSourceSnd _ ≫ nerveMap Arrow.rightFunc)
    { app := arrowConeApp Φ
      naturality d d' f := by
        have h₁ := weightedNerve.push_comp_map (Φ := Φ)
          (pullback.fst (arrowSourceSnd (weightedNerve.π Φ) ≫ nerveMap Arrow.rightFunc)
            (nerve.overForget d) ≫ arrowSourceFst _)
          (arrowOver (pullback.fst _ _ ≫ arrowSourceSnd _) (pullback.snd _ _) (snd_right Φ d)) (by
            rw [arrowOver_overForget, Category.assoc, Category.assoc, pullback.condition]) f
        refine Eq.trans ?_ h₁.symm
        refine (weightedNerve.comp_push _ _ _ _).trans (weightedNerve.push_congr₂ ?_ ?_ _)
        · rw [← Category.assoc, overPullback_map_fst]
        · rw [comp_arrowOver, arrowOver_map]
          exact arrowOver_congr (by rw [← Category.assoc, overPullback_map_fst])
            (overPullback_map_snd _ f) _ }

@[reassoc (attr := simp)]
lemma arrowCone_π :
    arrowCone Φ ≫ weightedNerve.π Φ = arrowSourceSnd _ ≫ nerveMap Arrow.rightFunc :=
  weightedNerve.ofPush_π _ _

variable {Φ}

/-- The characterization of the map `(x, f) ↦ f_! x`. -/
lemma push_comp_arrowCone {V : SSet.{u}} {d : C} (v : V ⟶ arrowSource (weightedNerve.π Φ))
    (t : V ⟶ nerve (Over d))
    (h : (v ≫ arrowSourceSnd _) ≫ nerveMap Arrow.rightFunc = t ≫ nerve.overForget d) :
    weightedNerve.push (v ≫ arrowCone Φ) t (by rw [Category.assoc, arrowCone_π, ← h,
      Category.assoc]) = weightedNerve.push (v ≫ arrowSourceFst _)
        (arrowOver (v ≫ arrowSourceSnd _) t h) (by
          rw [arrowOver_overForget, Category.assoc, Category.assoc, pullback.condition]) := by
  refine (weightedNerve.push_comp_ofPush _ _ v t
    ((Category.assoc _ _ _).symm.trans h)).trans ?_
  refine (weightedNerve.comp_push _ _ _ _).trans (weightedNerve.push_congr₂ ?_ ?_ _)
  · rw [← Category.assoc, pullback.lift_fst]
  · rw [comp_arrowOver]
    exact arrowOver_congr (by rw [← Category.assoc, pullback.lift_fst]) (pullback.lift_snd _ _ _) _

/-- Pushforward along identities is the identity. -/
@[reassoc (attr := simp)]
lemma arrowSourceId_arrowCone : arrowSourceId (weightedNerve.π Φ) ≫ arrowCone Φ = 𝟙 _ := by
  refine weightedNerve.hom_ext_push ?_ fun n v d t ht ↦ ?_
  · rw [Category.assoc, arrowCone_π, arrowSourceId_snd_assoc, Category.id_comp]
    exact Category.comp_id _
  · have ht' : v ≫ weightedNerve.π Φ = t ≫ nerve.overForget d := by
      rw [← ht, Category.assoc, arrowCone_π, arrowSourceId_snd_assoc]
      exact congrArg (v ≫ ·) (Category.comp_id _).symm
    have h₀ : (v ≫ arrowSourceId (weightedNerve.π Φ)) ≫ arrowSourceSnd _ =
        (v ≫ weightedNerve.π Φ) ≫ nerveMap idArrow := by
      rw [Category.assoc, arrowSourceId_snd, Category.assoc]
    refine (weightedNerve.push_congr₂ (Category.assoc _ _ _).symm rfl _).trans
      ((push_comp_arrowCone _ t ?_).trans (weightedNerve.push_congr₂ ?_ ?_ _))
    · rw [h₀, ← ht']
      exact Category.comp_id (Y := nerve C) (v ≫ weightedNerve.π Φ)
    · rw [Category.assoc, arrowSourceId_fst]
    · exact (arrowOver_congr h₀ rfl _).trans (arrowOver_id _ _ ht')

/-- Pushforward along arrows is natural in the diagram. -/
@[reassoc]
lemma arrowSourceMap_arrowCone {Ψ : C ⥤ SSet.{u}} (α : Φ ⟶ Ψ) :
    arrowSourceMap (weightedNerve.map α) (weightedNerve.map_π α) ≫ arrowCone Ψ =
      arrowCone Φ ≫ weightedNerve.map α := by
  refine weightedNerve.hom_ext_push (by
    rw [Category.assoc, arrowCone_π, arrowSourceMap_snd_assoc, Category.assoc, weightedNerve.map_π,
      arrowCone_π]) fun n v d t ht ↦ ?_
  have ht₀ : (v ≫ arrowSourceSnd (weightedNerve.π Φ)) ≫ nerveMap Arrow.rightFunc =
      t ≫ nerve.overForget d := by
    rw [← ht, Category.assoc, Category.assoc, arrowCone_π, arrowSourceMap_snd_assoc]
  have h₁ : (v ≫ arrowSourceMap (weightedNerve.map α) (weightedNerve.map_π α)) ≫
      arrowSourceSnd (weightedNerve.π Ψ) = v ≫ arrowSourceSnd (weightedNerve.π Φ) := by
    rw [Category.assoc, arrowSourceMap_snd]
  have h₂ : (v ≫ arrowSourceMap (weightedNerve.map α) (weightedNerve.map_π α)) ≫
      arrowSourceFst (weightedNerve.π Ψ) =
        (v ≫ arrowSourceFst (weightedNerve.π Φ)) ≫ weightedNerve.map α := by
    rw [Category.assoc, arrowSourceMap_fst, Category.assoc]
  refine (weightedNerve.push_congr₂ (Category.assoc _ _ _).symm rfl _).trans
    ((push_comp_arrowCone _ t (by rw [h₁, ht₀])).trans ?_)
  refine Eq.trans ?_ (weightedNerve.push_congr₂ (Category.assoc _ _ _) rfl
    (by rw [Category.assoc, weightedNerve.map_π, Category.assoc, arrowCone_π, ← Category.assoc,
      ht₀]))
  rw [← weightedNerve.push_comp_app _ _ (by
    rw [Category.assoc, arrowCone_π, ← Category.assoc, ht₀]), push_comp_arrowCone _ _ ht₀,
    weightedNerve.push_comp_app]
  exact weightedNerve.push_congr₂ h₂ (arrowOver_congr h₁ rfl _) _

/-- The simplices of the cone under `b`. -/
private lemma underCone_app {b : C} {n : ℕ} (u : ComposableArrows (Under b) n)
    (y : (Φ.obj b) _⦋n⦌) :
    ∃ s : weightedNerve.Simplex Φ n, (weightedNerve.underCone Φ b).app (op ⦋n⦌) (u, y) = s ∧
      ∃ h : s.base = u ⋙ Under.forget b, s.fib (Fin.last n) =
        (Φ.map ((u.obj (Fin.last n)).hom ≫ eqToHom (Functor.congr_obj h (Fin.last n)).symm)).app _
          y := by
  let w : ((Functor.const (Under b)).obj (Φ.obj b)).weightedNerve _⦋n⦌ :=
    (weightedNerve.constIso (Under b) (Φ.obj b)).inv.app _ (y, u)
  have h₁ : (weightedNerve.constIso (Under b) (Φ.obj b)).hom.app _ w = (y, u) := by
    refine (NatTrans.comp_app_apply _ _ _ _).symm.trans ?_
    rw [Iso.inv_hom_id]
    rfl
  have h₂ : w.base = u := (weightedNerve.π_app (n := op ⦋n⦌) w).symm.trans
    ((ConcreteCategory.congr_hom (NatTrans.congr_app
    (weightedNerve.constIso_hom_snd (B := Under b) (Φ.obj b)) (op ⦋n⦌)) w).symm.trans
      (congrArg Prod.snd h₁))
  have h₃ : w.fib (Fin.last n) = y := ((weightedNerve.constProj_app (B := Under b) (Φ.obj b)
    (n := op ⦋n⦌) w).symm.trans (ConcreteCategory.congr_hom (NatTrans.congr_app
      (weightedNerve.constIso_hom_fst (B := Under b) (Φ.obj b)) (op ⦋n⦌)) w).symm).trans
        (congrArg Prod.fst h₁)
  refine ⟨(weightedNerve.baseChange Φ (Under.forget b)).app (op ⦋n⦌)
    ((weightedNerve.map (weightedNerve.constUnder Φ b)).app (op ⦋n⦌) w), ?_, ?_, ?_⟩
  · rw [weightedNerve.underCone_def]
    rfl
  · exact congrArg (· ⋙ Under.forget b) h₂
  · clear_value w
    subst h₂ h₃
    refine Eq.trans ?_ (congrArg (fun f ↦ (Φ.map f).app _ _) (Category.comp_id _).symm)
    rfl

private lemma map_app_map_app {a b c : C} (f : a ⟶ b) (g : b ⟶ c) {n : SimplexCategoryᵒᵖ}
    (x : (Φ.obj a).obj n) :
    (Φ.map g).app n ((Φ.map f).app n x) = (Φ.map (f ≫ g)).app n x := by
  rw [Φ.map_comp]
  rfl

/-- **Comparison with the cones.** For a string `a ⟶ b` and a string of arrows `b ⟶ d`, pushing
forward along `a ⟶ b` and then along `b ⟶ d` is pushing forward along the composite. -/
@[reassoc]
lemma whiskerLeft_push_underCone (b : C) :
    nerve (Under b) ◁ weightedNerve.push (pullback.fst (weightedNerve.π Φ) (nerve.overForget b))
      (pullback.snd _ _) pullback.condition ≫ weightedNerve.underCone Φ b =
        arrowPair (weightedNerve.π Φ) b ≫ arrowCone Φ := by
  refine weightedNerve.hom_ext_push ?_ fun n v d t ht ↦ ?_
  · rw [Category.assoc, weightedNerve.underCone_π, whiskerLeft_fst_assoc, Category.assoc,
      arrowCone_π, arrowPair_snd_assoc, arrowComp_right, whiskerLeft_fst_assoc]
  · have ht' : ((v ≫ arrowPair (weightedNerve.π Φ) b) ≫ arrowSourceSnd _) ≫
        nerveMap Arrow.rightFunc = t ≫ nerve.overForget d := by
      rw [← ht, Category.assoc, Category.assoc, Category.assoc, arrowPair_snd_assoc,
        arrowComp_right, whiskerLeft_fst_assoc, weightedNerve.underCone_π, whiskerLeft_fst_assoc]
    refine Eq.trans ?_ ((weightedNerve.push_congr₂ (Category.assoc _ _ _).symm rfl _).trans
      (push_comp_arrowCone _ t ht')).symm
    refine NatTrans.ext (funext fun ⟨⟨m⟩⟩ ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
    let u : ComposableArrows (Under b) m := (v.app _ x).1
    let y : ((overPullback (weightedNerve.π Φ)).obj b) _⦋m⦌ := (v.app _ x).2
    let z : weightedNerve.Simplex Φ m := (pullback.fst _ (nerve.overForget b)).app _ y
    let r₀ : ComposableArrows (Over b) m := (pullback.snd (weightedNerve.π Φ) _).app _ y
    let r : ComposableArrows (Over d) m := t.app _ x
    have h₀ : z.base = r₀ ⋙ Over.forget b := by
      have h := ConcreteCategory.congr_hom (NatTrans.congr_app
        (pullback.condition (f := weightedNerve.π Φ) (g := nerve.overForget b)) (op ⦋m⦌)) y
      exact ((weightedNerve.π_app (Φ := Φ) (n := op ⦋m⦌) z).symm.trans h).trans
        (nerve.overForget_app (n := op ⦋m⦌) b r₀)
    have h₁ : u ⋙ Under.forget b = r ⋙ Over.forget d := by
      have h := ConcreteCategory.congr_hom (NatTrans.congr_app ht (op ⦋m⦌)) x
      rw [Category.assoc, weightedNerve.underCone_π, whiskerLeft_fst_assoc] at h
      exact h.trans (nerve.overForget_app (n := op ⦋m⦌) d r)
    obtain ⟨s, hs, hs', hs''⟩ := underCone_app (Φ := Φ) u ((weightedNerve.push
      (pullback.fst (weightedNerve.π Φ) (nerve.overForget b))
        (pullback.snd _ _) pullback.condition).app _ y)
    refine (weightedNerve.push_app _ t _ x (s := s) hs (r := r) rfl (hs'.trans h₁)).trans ?_
    let A : ComposableArrows (Arrow C) m := (arrowComp b).app (op ⦋m⦌) (u, r₀)
    have hA : ((v ≫ arrowPair (weightedNerve.π Φ) b) ≫ arrowSourceSnd _).app (op ⦋m⦌) x = A := by
      rw [Category.assoc, arrowPair_snd]
      rfl
    have hz : ((v ≫ arrowPair (weightedNerve.π Φ) b) ≫ arrowSourceFst _).app (op ⦋m⦌) x = z := by
      rw [Category.assoc, arrowPair_fst]
      rfl
    refine Eq.trans ?_ (weightedNerve.push_app _ _ _ x (s := z) hz
      (r := arrowOverObj A r h₁) (arrowOver_app _ t _ x hA rfl h₁) h₀).symm
    rw [hs'', weightedNerve.push_app _ _ _ y (s := z) rfl (r := r₀) rfl h₀]
    refine (congrArg _ (map_app_map_app _ _ (z.fib (Fin.last m)))).trans
      ((map_app_map_app _ _ (z.fib (Fin.last m))).trans
        (congrArg (fun f ↦ (Φ.map f).app (op ⦋m⦌) (z.fib (Fin.last m))) ?_))
    refine Eq.trans (b := eqToHom (Functor.congr_obj h₀ (Fin.last m)) ≫
      ((r₀.obj (Fin.last m)).hom ≫ (u.obj (Fin.last m)).hom) ≫
        eqToHom (Functor.congr_obj h₁ (Fin.last m)) ≫ (r.obj (Fin.last m)).hom) ?_ rfl
    simp only [Category.assoc, eqToHom_trans_assoc]

private lemma nerve_σ {D : Type u} [SmallCategory D] (F : ComposableArrows D 0) :
    (nerve D).σ 0 F = (Functor.const (Fin 2)).obj (F.obj 0) := by
  obtain ⟨c, rfl⟩ := nerveEquiv.symm.surjective F
  exact CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ HEq.rfl

/-- A string of arrows out of `b` is a string in the category under `b`. -/
private lemma exists_arrowComp_app {b : C} {n : ℕ} (A : ComposableArrows (Arrow C) n)
    (h : A ⋙ Arrow.leftFunc = (Functor.const _).obj b) :
    ∃ u : ComposableArrows (Under b) n, (arrowComp b).app (op ⦋n⦌)
      (u, (Functor.const _).obj (Over.mk (𝟙 b))) = A := by
  let g (i : Fin (n + 1)) : b ⟶ (A.obj i).right :=
    eqToHom (Functor.congr_obj h i).symm ≫ (A.obj i).hom
  have hg {i j : Fin (n + 1)} (f : i ⟶ j) : g i ≫ (A.map f).right = g j := by
    have h₁ : (A.map f).left = eqToHom (Functor.congr_obj h i) ≫ 𝟙 b ≫
      eqToHom (Functor.congr_obj h j).symm := Functor.congr_hom h f
    have h₂ : (A.map f).left ≫ (A.obj j).hom = (A.obj i).hom ≫ (A.map f).right :=
      Arrow.w (A.map f)
    dsimp only [g]
    rw [Category.assoc, ← h₂, h₁]
    simp
  refine ⟨CategoryTheory.Functor.toUnder (A ⋙ Arrow.rightFunc) b g hg, ?_⟩
  let G : Fin (n + 1) ⥤ Arrow C := CategoryTheory.Functor.prod'
    (CategoryTheory.Functor.toUnder (A ⋙ Arrow.rightFunc) b g hg)
      ((Functor.const (Fin (n + 1))).obj (Over.mk (𝟙 b))) ⋙ underOverComp b
  change G = A
  have h₀ (i : Fin (n + 1)) : G.obj i = A.obj i :=
    Arrow.ext (Functor.congr_obj h i).symm rfl
      ((Category.id_comp (g i)).trans (congrArg (_ ≫ ·) (Category.comp_id _).symm))
  refine CategoryTheory.Functor.ext h₀ fun i j f ↦ Arrow.hom_ext _ _ ?_ ?_
  · have h₁ : (A.map f).left =
        eqToHom ((Functor.congr_obj h i).trans (Functor.congr_obj h j).symm) :=
      (Functor.congr_hom h f).trans ((congrArg (_ ≫ ·) (Category.id_comp _)).trans
        (eqToHom_trans _ _))
    rw [Arrow.comp_left, Arrow.comp_left, Arrow.eqToHom_left, Arrow.eqToHom_left, h₁,
      eqToHom_trans, eqToHom_trans]
    exact (eqToHom_refl b rfl).symm
  · rw [Arrow.comp_right, Arrow.comp_right, Arrow.eqToHom_right, Arrow.eqToHom_right]
    exact ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- Pushforward along arrows sends the edges `(x, f) ⟶ (x, f ≫ g)` to coCartesian edges. -/
theorem isArrowPushforward_arrowCone [∀ c, Quasicategory (Φ.obj c)] :
    IsArrowPushforward (weightedNerve.π Φ) (arrowCone Φ) where
  comp_eq := arrowCone_π Φ
  isCoCartesian {z z'} e he := by
    let x := (arrowSourceFst (weightedNerve.π Φ)).app _ z
    let A : ComposableArrows (Arrow C) 1 := (arrowSourceSnd (weightedNerve.π Φ)).app _ e.edge
    let b : C := ((weightedNerve.π Φ).app _ x : ComposableArrows C 0).obj 0
    have hA : A ⋙ Arrow.leftFunc = (Functor.const _).obj b := by
      have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app
        (pullback.condition (f := weightedNerve.π Φ) (g := nerveMap Arrow.leftFunc)) (op ⦋1⦌))
          e.edge
      refine Eq.trans h₁.symm ((congrArg ((weightedNerve.π Φ).app _) he).trans ?_)
      refine (σ_naturality_apply (weightedNerve.π Φ) 0 x).trans ?_
      exact nerve_σ _
    obtain ⟨u, hu⟩ := exists_arrowComp_app A hA
    let t : (nerve (Over b)) _⦋0⦌ := nerveEquiv.symm (Over.mk (𝟙 b))
    obtain ⟨p, hp, hp'⟩ : ∃ p : ((overPullback (weightedNerve.π Φ)).obj b) _⦋0⦌,
        (pullback.fst (weightedNerve.π Φ) (nerve.overForget b)).app _ p = x ∧
          (pullback.snd (weightedNerve.π Φ) (nerve.overForget b)).app _ p = t := by
      refine Types.exists_of_isPullback ((IsPullback.of_hasPullback (weightedNerve.π Φ)
        (nerve.overForget b)).map ((evaluation _ _).obj (op ⦋0⦌))) x t ?_
      exact nerveEquiv.injective (congrArg nerveEquiv
        (nerve.overForget_app (n := op ⦋0⦌) b t)).symm
    let y := (weightedNerve.push (pullback.fst (weightedNerve.π Φ) (nerve.overForget b))
      (pullback.snd _ _) pullback.condition).app _ p
    let c : Edge (X := nerve (Under b)) _ _ := Edge.mk' u
    refine (weightedNerve.isCoCartesian_map_underCone y c).of_edge_eq ?_
    have h₁ : e.edge = (arrowPair (weightedNerve.π Φ) b).app (op ⦋1⦌)
        (u, ((overPullback (weightedNerve.π Φ)).obj b).σ 0 p) := by
      refine FunctorToTypes.pullback_app_ext ?_ ?_
      · refine he.trans (Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app
          (arrowPair_fst (weightedNerve.π Φ) b) (op ⦋1⦌)) _).symm)
        exact (congrArg _ hp.symm).trans (σ_naturality_apply (pullback.fst _ _) 0 p).symm
      · refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app
          (arrowPair_snd (weightedNerve.π Φ) b) (op ⦋1⦌)) _).symm
        refine hu.symm.trans (congrArg (fun r ↦ (arrowComp b).app (op ⦋1⦌) (u, r)) ?_)
        exact ((σ_naturality_apply (pullback.snd _ _) 0 p).trans ((congrArg _ hp').trans
          (nerve_σ (D := Over b) t))).symm
    let w : (nerve (Under b) ⊗ (overPullback (weightedNerve.π Φ)).obj b) _⦋1⦌ :=
      (u, ((overPullback (weightedNerve.π Φ)).obj b).σ 0 p)
    have h₂ := ConcreteCategory.congr_hom (NatTrans.congr_app
      (whiskerLeft_push_underCone (Φ := Φ) b) (op ⦋1⦌)) w
    rw [Edge.map_edge, Edge.map_edge, h₁]
    refine Eq.trans ?_ h₂
    refine congrArg (fun r ↦ (weightedNerve.underCone Φ b).app (op ⦋1⦌) (u, r)) ?_
    exact (const_app_one (W := nerve (Under b)) y u).trans
      ((Edge.id_edge y).trans (σ_naturality_apply _ 0 p).symm)

end Cone

section Comparison

variable {Φ X : C ⥤ SSet.{u}} {W E E' : SSet.{u}} {w : W ⟶ nerve C} {q : E ⟶ nerve C}
  {q' : E' ⟶ nerve C}

/-- Pushforwards along arrows are preserved by functors which preserve coCartesian edges. -/
lemma IsArrowPushforward.comp_coCartesianFunctor {T : arrowSource w ⟶ E}
    (hT : IsArrowPushforward q T) (G : CoCartesianFunctor q q') :
    IsArrowPushforward q' (T ≫ G.hom) where
  comp_eq := by rw [Category.assoc, G.hom_comp, hT.comp_eq]
  isCoCartesian e he := (G.isCoCartesian_map _ (hT.isCoCartesian e he)).of_edge_eq (by
    rw [Edge.map_edge, Edge.map_edge, Edge.map_edge, ← NatTrans.comp_app_apply])

variable [∀ c, Quasicategory (Φ.obj c)] [∀ c, Quasicategory (X.obj c)]

/-- The strict natural transformation given by a functor `G` is given by the pushforwards along
arrows `(x, f) ↦ G (f_! x)`. -/
lemma strictModel.map_lift (G : CoCartesianFunctor (weightedNerve.π Φ) q) :
    weightedNerve.map (strictModel.lift G) =
      (isArrowPushforward_arrowCone.comp_coCartesianFunctor G).functor := by
  refine IsArrowPushforward.eq_functor _ (weightedNerve.map_π _) fun b ↦ ?_
  rw [← weightedNerve.push_comp_app _ _ pullback.condition, MonoidalCategory.whiskerLeft_comp,
    Category.assoc, strictModel.whiskerLeft_lift_universal, whiskerLeft_push_underCone_assoc]

/-- **The strict natural transformation recovers the functor.** Let `G` be a functor from `∫ Φ` to
`∫ X` over the nerve of `C` which preserves coCartesian edges. After composition with the canonical
equivalence from `∫ X` to the total space of its strict model, `G` is equivalent over `C` to the
functor induced by the strict natural transformation of `G`. If `V ⟶ Φ` is a natural transformation
which gives a monomorphism `∫ V ⟶ ∫ Φ`, and `G` restricts to the functor induced by a natural
transformation `V ⟶ X`, then the equivalence can be chosen constant on `∫ V`. -/
theorem strictModel.exists_homotopy_map_lift
    (G : CoCartesianFunctor (weightedNerve.π Φ) (weightedNerve.π X)) {V : C ⥤ SSet.{u}}
    (m : V ⟶ Φ) [Mono (weightedNerve.map m)] (f : V ⟶ X)
    (h : weightedNerve.map m ≫ G.hom = weightedNerve.map f) :
    ∃ K : Homotopy (weightedNerve.map (strictModel.lift G))
        (G.hom ≫ weightedNerve.map (strictModel.lift (.id (weightedNerve.π X)))),
      K.h ≫ weightedNerve.π _ = fst _ _ ≫ weightedNerve.π Φ ∧
        (∀ x, (K.component x).IsEquivalence) ∧ weightedNerve.map m ▷ _ ≫ K.h =
          fst _ _ ≫ weightedNerve.map m ≫ weightedNerve.map (strictModel.lift G) := by
  rw [strictModel.map_lift, strictModel.map_lift,
    IsArrowPushforward.comp_functor _ G.hom G.hom_comp]
  refine IsArrowPushforward.exists_homotopy_functor_of_comp_eq _ _ ?_ _ (weightedNerve.map_π m) ?_
  swap
  · have h₁ : arrowSourceMap (weightedNerve.map m) (weightedNerve.map_π m) ≫
        arrowSourceMap G.hom G.hom_comp =
          arrowSourceMap (weightedNerve.map f) (weightedNerve.map_π f) := by
      ext1
      · rw [Category.assoc, arrowSourceMap_fst, arrowSourceMap_fst_assoc, h, arrowSourceMap_fst]
      · rw [Category.assoc, arrowSourceMap_snd, arrowSourceMap_snd, arrowSourceMap_snd]
    rw [arrowSourceMap_arrowCone_assoc, h, reassoc_of% h₁, arrowSourceMap_arrowCone_assoc,
      CoCartesianFunctor.id_hom]
    exact congrArg (arrowCone V ≫ ·) (Category.comp_id _).symm
  have h : arrowSourceId (weightedNerve.π Φ) ≫ arrowSourceMap G.hom G.hom_comp =
      G.hom ≫ arrowSourceId (weightedNerve.π X) := by
    ext1
    · rw [Category.assoc, arrowSourceMap_fst, arrowSourceId_fst_assoc, Category.assoc,
        arrowSourceId_fst, Category.comp_id]
    · rw [Category.assoc, arrowSourceMap_snd, Category.assoc]
      refine (arrowSourceId_snd _).trans (Eq.trans ?_ (congrArg (G.hom ≫ ·)
        (arrowSourceId_snd (weightedNerve.π X)).symm))
      rw [G.hom_comp_assoc]
  rw [arrowSourceId_arrowCone_assoc, reassoc_of% h, arrowSourceId_arrowCone_assoc]
  rw [CoCartesianFunctor.id_hom]
  exact (Category.comp_id G.hom).symm

end Comparison

end SSet

end
