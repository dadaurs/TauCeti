/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CoherentTower.PathHomotopy
public import TauCeti.AlgebraicTopology.Quasicategory.CoherentTower.Sequence
public import TauCeti.AlgebraicTopology.Quasicategory.MapCategory.TwoMorphism
public import TauCeti.CategoryTheory.Bicategory.Tower.Basic
import TauCeti.AlgebraicTopology.Quasicategory.CategoricalEquivalence.Postcomposition
import TauCeti.AlgebraicTopology.Quasicategory.CoherentTower.Last
import TauCeti.AlgebraicTopology.Quasicategory.CoherentTower.Limit
import TauCeti.AlgebraicTopology.Quasicategory.CoherentTower.Restriction
import TauCeti.AlgebraicTopology.Quasicategory.MapCategory.Tower

/-!
# The coherent limit of a tower in the bicategory of quasicategories

The coherent limit of a tower `R n : X (n + 1) ⟶ X n` of quasicategories is a cone over this tower
in the bicategory of quasicategories. We show that it is a weak limit at every quasicategory `K`: a
functor from `K` to the coherent limit is given, up to natural equivalence, by functors to the
`X n` which are compatible up to specified 2-isomorphisms, and two functors are equivalent if their
components are equivalent compatibly with these 2-isomorphisms.

For the second statement, the limit is written as the limit of the finite stages of the tower, whose
transition maps are categorical fibrations. The `n`-th finite stage is equivalent to `X n`.

## Main definitions and results

* `SSet.QCat.omega`: the coherent limit of a tower of quasicategories.
* `SSet.QCat.omegaCone`: the cone.
* `SSet.QCat.isWeakLimitAt_omegaCone`: the universal property.
-/

public section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
  Bicategory

namespace SSet.QCat

open coherentIso SectionDiagram

variable {X : ℕ → QCat.{u}} (R : ∀ n, X (n + 1) ⟶ X n)

/-- The coherent limit of a tower of quasicategories, as a quasicategory. -/
@[expose]
noncomputable def omega : QCat.{u} :=
  ⟨(SectionDiagram.omega (fun n ↦ (X n).obj) fun n ↦ (R n).hom).sections, inferInstance⟩

/-- The projections of the coherent limit. -/
@[expose]
noncomputable def omegaProj (n : ℕ) : omega R ⟶ X n :=
  ObjectProperty.homMk ((SectionDiagram.omega (fun n ↦ (X n).obj) fun n ↦ (R n).hom).ev n)

/-- The natural equivalences which are part of a point of the coherent limit, as a homotopy. -/
noncomputable def omegaHomotopy (n : ℕ) :
    Homotopy (omegaProj R n).hom (omegaProj R (n + 1) ≫ R n).hom :=
  .mk' (pathHomotopy ((SectionDiagram.omega (fun n ↦ (X n).obj) fun n ↦ (R n).hom).step n)).h
    ((Homotopy.h₀ _).trans (step_source _ _)) ((Homotopy.h₁ _).trans (step_target _ _))

lemma omegaHomotopy_h (n : ℕ) : (omegaHomotopy R n).h = (pathHomotopy
    ((SectionDiagram.omega (fun n ↦ (X n).obj) fun n ↦ (R n).hom).step n)).h := (rfl)

instance isIso_homotopyClass₂_omegaHomotopy (n : ℕ) : IsIso (omegaHomotopy R n).homotopyClass₂ :=
  (isIso_homotopyClass₂_iff_isIso_cls _).2
    (MapCategory.isIso_cls_of_h_eq (omegaHomotopy_h R n).symm (isIso_cls_pathHomotopy _))

/-- The coherent limit of a tower of quasicategories is a cone over this tower in the bicategory of
quasicategories. -/
@[expose, simps]
noncomputable def omegaCone : TowerCone R (omega R) where
  π := omegaProj R
  iso n := (asIso (omegaHomotopy R n).homotopyClass₂).symm

private lemma homotopyClass₂_comp_eqToHom {K Y : QCat.{u}} {f g f' g' : K ⟶ Y} (hf : f = f')
    (hg : g = g') {H : Homotopy f.hom g.hom} {H' : Homotopy f'.hom g'.hom} (h : H.h = H'.h) :
    H.homotopyClass₂ ≫ eqToHom hg = eqToHom hf ≫ H'.homotopyClass₂ := by
  subst hf hg
  obtain rfl : H = H' := RelativeMorphism.Homotopy.ext h
  simp

private lemma comp_eq_of_eqToHom {B : Type*} [Bicategory B] {K O Y Z : B} (f : K ⟶ O) {p : O ⟶ Z}
    {p' : O ⟶ Y} {r : Y ⟶ Z} (S : p ≅ p' ≫ r) {c : K ⟶ Y} {d : K ⟶ Z} (v : c ≫ r ≅ d)
    (hb : f ≫ p = d) (ha : f ≫ p' = c)
    (h : f ◁ S.hom ≫ (Bicategory.associator _ _ _).inv ≫ eqToHom (congrArg (· ≫ r) ha) = eqToHom hb ≫ v.inv) :
    eqToHom ha ▷ r ≫ v.hom = ((Bicategory.associator _ _ _).hom ≫ f ◁ S.inv) ≫ eqToHom hb := by
  subst hb ha
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp, Bicategory.id_whiskerRight] at h ⊢
  rw [← cancel_mono v.inv, Iso.hom_inv_id, ← h]
  simp

private lemma whisker_comp_eq {B : Type*} [Bicategory B] {K O Y Z : B} {f g : K ⟶ O} {p : O ⟶ Z}
    {p' : O ⟶ Y} {r : Y ⟶ Z} (S : p ≅ p' ≫ r) (t : f ≫ p' ⟶ g ≫ p') (u : f ≫ p ⟶ g ≫ p)
    (h : t ▷ r ≫ (Bicategory.associator _ _ _).hom ≫ g ◁ S.inv =
      ((Bicategory.associator _ _ _).hom ≫ f ◁ S.inv) ≫ u) :
    f ◁ S.hom ≫ (Bicategory.associator _ _ _).inv ≫ t ▷ r ≫ (Bicategory.associator _ _ _).hom =
      u ≫ g ◁ S.hom := by
  have : t ▷ r ≫ (Bicategory.associator _ _ _).hom =
      (((Bicategory.associator _ _ _).hom ≫ f ◁ S.inv) ≫ u) ≫ g ◁ S.hom := by
    rw [← h]
    simp
  rw [this]
  simp

private lemma cls_comp_cls_eq_of_equivalent {K : QCat.{u}} {f g : K ⟶ omega R} {n : ℕ}
    {T : Homotopy (f ≫ omegaProj R n).hom (g ≫ omegaProj R n).hom}
    {T' : Homotopy (f ≫ omegaProj R (n + 1)).hom (g ≫ omegaProj R (n + 1)).hom}
    (h : T'.homotopyClass₂ ▷ R n ≫ (((omegaCone R).precomp g).iso n).hom =
      (((omegaCone R).precomp f).iso n).hom ≫ T.homotopyClass₂) :
    MapCategory.cls ((omegaHomotopy R n).precomp f.hom) ≫ MapCategory.cls (T'.postcomp (R n).hom) =
      MapCategory.cls T ≫ MapCategory.cls ((omegaHomotopy R n).precomp g.hom) := by
  have h' := whisker_comp_eq ((omegaCone R).iso n).symm _ _ h
  have h'' : f ◁ (omegaHomotopy R n).homotopyClass₂ ≫ T'.homotopyClass₂ ▷ R n =
      T.homotopyClass₂ ≫ g ◁ (omegaHomotopy R n).homotopyClass₂ := by
    refine Eq.trans ?_ h'
    refine congrArg (_ ≫ ·) (Eq.symm ?_)
    refine (congrArg₂ (fun a b ↦ a ≫ _ ≫ b) (associator_inv_eq_id _ _ _)
      (associator_hom_eq_id _ _ _)).trans ?_
    exact (Category.id_comp _).trans (Category.comp_id _)
  have h₁ (f : K ⟶ omega R) : (toMapCategory K (X n)).map (f ◁ (omegaHomotopy R n).homotopyClass₂) =
      MapCategory.cls ((omegaHomotopy R n).precomp f.hom) :=
    (congrArg _ (Homotopy.homotopyClass₂_precomp _ f).symm).trans
      (toMapCategory_map_homotopyClass₂ _)
  have h₂ : (toMapCategory K (X n)).map (T'.homotopyClass₂ ▷ R n) =
      MapCategory.cls (T'.postcomp (R n).hom) :=
    (congrArg _ (Homotopy.homotopyClass₂_postcomp _ _).symm).trans
      (toMapCategory_map_homotopyClass₂ _)
  refine (congrArg₂ (· ≫ ·) (h₁ f) h₂).symm.trans (((toMapCategory K (X n)).map_comp _ _).symm.trans
    ((congrArg (toMapCategory K (X n)).map h'').trans (((toMapCategory K (X n)).map_comp _ _).trans
      (congrArg₂ (· ≫ ·) (toMapCategory_map_homotopyClass₂ T) (h₁ g)))))

private theorem exists_lift (K : QCat.{u}) (d : TowerCone R K) :
    ∃ f : K ⟶ omega R, ((omegaCone R).precomp f).Equivalent d := by
  choose H hH using fun n ↦ Homotopy.homotopyClass₂_surjective (d.iso n).inv
  choose p h₀ h₁ hp using fun n ↦ exists_pathHomotopy_h_eq (H n)
    ((isIso_homotopyClass₂_iff_isIso_cls (H n)).1 (by
      rw [hH]
      exact (d.iso n).isIso_inv))
  let F : (SectionDiagram.omega (fun n ↦ (X n).obj) fun n ↦ (R n).hom).Family K.obj :=
    ⟨fun n ↦ (d.π n).hom, p, h₀, h₁⟩
  let f : K ⟶ omega R := ObjectProperty.homMk F.lift
  have hf (n : ℕ) : f ≫ omegaProj R n = d.π n := by
    ext1
    exact F.lift_ev n
  refine ⟨f, fun n ↦ eqToIso (hf n), fun n ↦ ?_⟩
  have key := homotopyClass₂_comp_eqToHom (hf n) (congrArg (· ≫ R n) (hf (n + 1)))
    (H := (omegaHomotopy R n).precomp f.hom) (H' := H n) (by
      rw [Homotopy.precomp_h, ← hp, omegaHomotopy_h]
      exact (pathHomotopy_comp_h _ _).symm.trans
        (congrArg (fun p ↦ (pathHomotopy p).h) (F.lift_step n)))
  refine comp_eq_of_eqToHom f ((omegaCone R).iso n).symm (d.iso n) (hf n)
    (hf (n + 1)) ?_
  refine Eq.trans ?_ (key.trans (congrArg (eqToHom (hf n) ≫ ·) (hH n)))
  refine congrArg₂ (· ≫ ·) (Homotopy.homotopyClass₂_precomp _ f).symm ?_
  exact (congrArg (· ≫ _) (associator_inv_eq_id _ _ _)).trans (Category.id_comp _)

open MapCategory in
private lemma cls_postcomp_eq {K Z Z' X₀ X₁ : SSet.{u}} [Quasicategory X₀] (r : Z ⟶ Z')
    (e₀ : Z' ⟶ X₀) (e₁ : Z ⟶ X₁) (ρ : X₁ ⟶ X₀) (σ : Homotopy (r ≫ e₀) (e₁ ≫ ρ)) {p q : K ⟶ Z}
    (hσ : IsIso (cls (σ.precomp q))) (P : Homotopy p q) (P' : Homotopy (p ≫ r) (q ≫ r))
    (T₁ : Homotopy (p ≫ e₁) (q ≫ e₁)) (T₀ : Homotopy (p ≫ r ≫ e₀) (q ≫ r ≫ e₀))
    (h₁ : cls (P.postcomp e₁) = cls T₁) (h₀ : cls (P'.postcomp e₀) = cls T₀)
    (h : cls (σ.precomp p) ≫ cls (T₁.postcomp ρ) = cls T₀ ≫ cls (σ.precomp q))
    (he : Function.Injective ((post K e₀).map : (of (p ≫ r) ⟶ of (q ≫ r)) → _)) :
    cls (P.postcomp r) = cls P' := by
  apply he
  rw [post_map_cls, post_map_cls]
  refine Eq.trans ?_ h₀.symm
  have h₂ : cls ((P.postcomp r).postcomp e₀) = cls (P.postcomp (r ≫ e₀)) :=
    cls_congr (by simp only [Homotopy.postcomp_h, Category.assoc])
  have h₃ : cls (P.postcomp (e₁ ≫ ρ)) = cls (T₁.postcomp ρ) := by
    have := congrArg (post K ρ).map h₁
    rw [post_map_cls, post_map_cls] at this
    exact (cls_congr (by simp only [Homotopy.postcomp_h, Category.assoc])).trans this
  refine h₂.trans ((cancel_mono (cls (σ.precomp q))).1 ?_)
  rw [← h, ← h₃]
  exact (cls_precomp_comp_cls_postcomp σ P).symm

open MapCategory in
private theorem nonempty_iso (K : QCat.{u}) (f g : K ⟶ omega R)
    (h : ((omegaCone R).precomp f).Equivalent ((omegaCone R).precomp g)) : Nonempty (f ≅ g) := by
  obtain ⟨θ, hθ⟩ := h
  choose T hT using fun n ↦ Homotopy.homotopyClass₂_surjective (θ n).hom
  let X' (n : ℕ) : SSet.{u} := (X n).obj
  let R' (n : ℕ) : X' (n + 1) ⟶ X' n := (R n).hom
  let evl (n : ℕ) : (segment X' R' n).sections ⟶ X' n := (segment X' R' n).ev (Fin.last n)
  have hevl (n : ℕ) : truncate X' R' n ≫ evl n = (omegaProj R n).hom :=
    truncate_ev X' R' n (Fin.last n)
  have hpost (n : ℕ) (p q : K.obj ⟶ (segment X' R' n).sections) :
      Function.Bijective ((post K.obj (evl n)).map : (of p ⟶ of q) → _) := by
    have : (mapHomotopyCategory ((ihom K.obj).map (evl n))).IsEquivalence :=
      ((isCategoricalEquivalence_ev_last X' R' n).ihom_map K.obj).isEquivalence_mapHomotopyCategory
    exact bijective_post_map (Functor.FullyFaithful.ofFullyFaithful _) p q
  have : ∀ n, (post K.obj (evl n)).Full := fun n ↦ ⟨(hpost n _ _).2⟩
  have : ∀ n, (post K.obj (evl n)).Faithful := fun n ↦ ⟨fun h ↦ (hpost n _ _).1 h⟩
  have hf (f : K ⟶ omega R) (n : ℕ) :
      (f.hom ≫ truncate X' R' n) ≫ evl n = (f ≫ omegaProj R n).hom :=
    congrArg (f.hom ≫ ·) (hevl n)
  let T' (n : ℕ) : Homotopy ((f.hom ≫ truncate X' R' n) ≫ evl n)
      ((g.hom ≫ truncate X' R' n) ≫ evl n) :=
    .mk' (T n).h ((T n).h₀.trans (hf f n).symm) ((T n).h₁.trans (hf g n).symm)
  have hT' (n : ℕ) : IsIso (cls (T' n)) := by
    refine isIso_cls_of_h_eq (H := T n) rfl ((isIso_homotopyClass₂_iff_isIso_cls (T n)).1 ?_)
    rw [hT]
    exact (θ n).isIso_hom
  choose P hP using fun n ↦ (show ∃ P, cls (Homotopy.postcomp P (evl n)) = cls (T' n) by
    obtain ⟨φ, hφ⟩ := (hpost n _ _).2 (cls (T' n))
    obtain ⟨P, rfl⟩ := cls_surjective φ
    exact ⟨P, (post_map_cls _ _).symm.trans hφ⟩)
  have hP' (n : ℕ) : IsIso (cls (P n)) := by
    have : IsIso ((post K.obj (evl n)).map (cls (P n))) := by
      rw [post_map_cls, hP]
      exact hT' n
    exact isIso_of_reflects_iso _ (post K.obj (evl n))
  have hr (f : K ⟶ omega R) (n : ℕ) : (f.hom ≫ truncate X' R' (n + 1)) ≫
      restrict X' R' n.le_succ = f.hom ≫ truncate X' R' n :=
    congrArg (f.hom ≫ ·) (truncate_restrict X' R' n.le_succ)
  let P' (n : ℕ) : Homotopy ((f.hom ≫ truncate X' R' (n + 1)) ≫ restrict X' R' n.le_succ)
      ((g.hom ≫ truncate X' R' (n + 1)) ≫ restrict X' R' n.le_succ) :=
    .mk' (P n).h ((P n).h₀.trans (hr f n).symm) ((P n).h₁.trans (hr g n).symm)
  have key (n : ℕ) : cls ((P (n + 1)).postcomp (restrict X' R' n.le_succ)) = cls (P' n) := by
    let σ : Homotopy (restrict X' R' n.le_succ ≫ evl n) (evl (n + 1) ≫ R' n) :=
      .mk' (pathHomotopy ((segment X' R' (n + 1)).step (Fin.last n))).h
        (((pathHomotopy _).h₀.trans (step_source _ _)).trans
          (restrict_ev X' R' n.le_succ (Fin.last n)).symm)
        ((pathHomotopy _).h₁.trans (step_target _ _))
    have hσ (f : K ⟶ omega R) : ((omegaHomotopy R n).precomp f.hom).h =
        (σ.precomp (f.hom ≫ truncate X' R' (n + 1))).h := by
      rw [Homotopy.precomp_h, Homotopy.precomp_h, omegaHomotopy_h]
      refine (pathHomotopy_comp_h _ _).symm.trans (Eq.trans ?_ (pathHomotopy_comp_h _ _))
      exact congrArg (fun p ↦ (pathHomotopy (f.hom ≫ p)).h)
        (truncate_step X' R' (n + 1) (Fin.last n)).symm
    refine cls_postcomp_eq (restrict X' R' n.le_succ) (evl n) (evl (n + 1)) (R' n) σ ?_ (P (n + 1))
      (P' n) (T' (n + 1)) (.mk' (T n).h ((T n).h₀.trans ?_) ((T n).h₁.trans ?_)) (hP (n + 1)) ?_ ?_
      (hpost n _ _).1
    · refine isIso_cls_of_h_eq (hσ g) ?_
      rw [← pre_map_cls]
      have := (isIso_homotopyClass₂_iff_isIso_cls _).1 (isIso_homotopyClass₂_omegaHomotopy R n)
      exact @Functor.map_isIso _ _ _ _ _ _ (pre g.hom (X' n)) _ this
    · exact (hf f n).symm.trans (congrArg (· ≫ evl n) (hr f n).symm)
    · exact (hf g n).symm.trans (congrArg (· ≫ evl n) (hr g n).symm)
    · exact cls_eq_of_h_eq (H := (P n).postcomp (evl n)) (J := T' n)
        (by simp only [Homotopy.postcomp_h, P', Homotopy.mk'_h]) rfl (hP n)
    · refine cls_comp_cls_eq_of_h_eq (hσ f) ?_ rfl (hσ g) (cls_comp_cls_eq_of_equivalent R
        (T := T n) (T' := T (n + 1)) ((congrArg₂
          (fun a b ↦ a ▷ R n ≫ _ = _ ≫ b) (hT (n + 1)) (hT n)).mpr (hθ n)))
      exact (Homotopy.postcomp_h (T (n + 1)) _).trans
        (Homotopy.postcomp_h (T' (n + 1)) (R' n)).symm
  have (n : ℕ) : CategoricalFibration ((segments X' R').map (homOfLE n.le_succ).op) :=
    categoricalFibration_restrict_succ X' R' n
  obtain ⟨φ, -⟩ := exists_iso_of_isLimit (truncationIsLimit X' R') (f := f.hom) (g := g.hom)
    (fun n ↦ @asIso _ _ _ _ _ (hP' n)) fun n ↦ by
      refine Eq.trans ?_ (eqToHom_comp_cls_comp_eqToHom (H' := P' n) (hr f n) (hr g n).symm rfl
        rfl).symm
      exact (post_map_cls _ _).trans (key n)
  exact ⟨(toMapCategory K (omega R)).preimageIso φ⟩

/-- **The universal property of the coherent limit of a tower.** The coherent limit is a weak limit
at every quasicategory. -/
theorem isWeakLimitAt_omegaCone (K : QCat.{u}) :
    (omegaCone R).IsWeakLimitAt fun X (_ : K ⟶ X) ↦ True where
  exists_lift d _ := (exists_lift R K d).imp fun _ h ↦ ⟨trivial, h⟩
  nonempty_iso f g _ _ := nonempty_iso R K f g

end SSet.QCat

end
