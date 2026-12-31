/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.EndAlgebra.ExtensionTransformation
public import TauCeti.AlgebraicTopology.Quasicategory.LeftFibration.InitialVertex
import TauCeti.AlgebraicTopology.Quasicategory.HomotopyCategory.Lifting
import TauCeti.AlgebraicTopology.SimplicialSet.WeaklyContractible

/-!
# Initial objects of the undercategories of the endomorphism functor
-/

public section

universe u w

open CategoryTheory Limits Opposite Simplicial TauCeti CartesianMonoidalCategory
  MonoidalCategory SSet.InfinityOperad

open scoped Prod

namespace SSet

open QCat MultilinearOperators SimplexIndex HomotopyCategory
open MapCategory (cls isIso_cls_iff)
open commAlgebras (toSection toSection_const transpose exists_transpose arrow_restrict_transpose
  arrow_transpose_congr)
open Functor.weightedNerve (π)
open SectionCategory (act restrict)

section Homotopy

open MapCategory

private lemma homMk_eq_of_edge_eq {Y : SSet.{u}} {x y x' y' : Y _⦋0⦌} (hx : x = x') (hy : y = y')
    {e₁ e₂ : Edge x y} {e₁' e₂' : Edge x' y'} (h₁ : e₁.edge = e₁'.edge) (h₂ : e₂.edge = e₂'.edge)
    (h : homMk e₁ = homMk e₂) : homMk e₁' = homMk e₂' := by
  subst hx hy
  obtain rfl := Edge.ext h₁
  obtain rfl := Edge.ext h₂
  exact h

/-- Homotopies between maps out of a point are determined by the class of their value. -/
private lemma cls_eq_of_component {N Y : SSet.{u}} [Y.Quasicategory] (hN : IsTerminal N)
    {f g : N ⟶ Y} {H H' : Homotopy f g} (x : N _⦋0⦌)
    (h : homMk (H.component x) = homMk (H'.component x)) : cls H = cls H' := by
  have := isIso_evalAt_of_isTerminal hN x Y
  have : IsIso (ObjectProperty.homMk (evalAt x Y) :
      (⟨(ihom N).obj Y, inferInstance⟩ : QCat) ⟶ ⟨Y, inferInstance⟩) :=
    ⟨ObjectProperty.homMk (inv (evalAt x Y)), ObjectProperty.hom_ext _ (IsIso.hom_inv_id (evalAt x Y)),
      ObjectProperty.hom_ext _ (IsIso.inv_hom_id (evalAt x Y))⟩
  have : IsFullyFaithful (evalAt x Y) := (QCat.IsCategoricalEquivalence.of_isIso
    (X := ⟨(ihom N).obj Y, inferInstance⟩) (Y := ⟨Y, inferInstance⟩)
      (ObjectProperty.homMk (evalAt x Y))).isFullyFaithful
  refine cls_eq_iff.2 (homMk_eq_of_homMk_map_eq (evalAt x Y) ?_)
  refine homMk_eq_of_edge_eq ?_ ?_ ?_ ?_ h
  · exact (evalAt_app_ihomObj₀Equiv_symm x f).symm
  · exact (evalAt_app_ihomObj₀Equiv_symm x g).symm
  · rw [ihomEdgeEquiv_symm_map_evalAt_edge, Homotopy.component_edge]
  · rw [ihomEdgeEquiv_symm_map_evalAt_edge, Homotopy.component_edge]

private lemma cls_comp_eqToHom_eq {N Y : SSet.{u}} [Y.Quasicategory] (hN : IsTerminal N)
    (x : N _⦋0⦌) {f g g' : N ⟶ Y} (hg : g = g') {H : Homotopy f g} {H' : Homotopy f g'}
    {a b : Y _⦋0⦌} (ha : a = f.app _ x) (hb : b = g'.app _ x) {e e' : Edge a b}
    (h₁ : e.edge = (H.component x).edge) (h₂ : e'.edge = (H'.component x).edge)
    (h : homMk e = homMk e') : cls H ≫ eqToHom (congrArg of hg) = cls H' := by
  subst hg
  exact (Category.comp_id _).trans (cls_eq_of_component hN x (homMk_eq_of_edge_eq ha hb h₁ h₂ h))

variable {T J K B : SSet.{u}} {κ : T ⟶ J} {l : J ⟶ K} {R : K ⟶ B} {R' : J ⟶ B} {A : B _⦋0⦌}

private lemma exists_cls_comp_eq [B.Quasicategory] (ρ : Homotopy R' (l ≫ R))
    (hρ : ∀ x, (ρ.component x).IsEquivalence) {n : T ⟶ K} (hn : κ ≫ l = n)
    (τ : Homotopy (const A) (n ≫ R)) :
    ∃ α : Homotopy (const A) (κ ≫ R'), cls α ≫ cls (ρ.precomp κ : Homotopy (κ ≫ R') ((κ ≫ l) ≫ R)) =
      cls τ ≫ eqToHom (congrArg (· ≫ R) hn.symm) := by
  subst hn
  have : IsIso (cls (ρ.precomp κ : Homotopy (κ ≫ R') ((κ ≫ l) ≫ R))) :=
    (isIso_cls_iff _).2 fun x ↦ by
      rw [Homotopy.component_precomp]
      exact hρ _
  obtain ⟨α, hα⟩ := cls_surjective (cls τ ≫
    inv (cls (ρ.precomp κ : Homotopy (κ ≫ R') ((κ ≫ l) ≫ R))))
  exact ⟨α, by rw [hα, Category.assoc, IsIso.inv_hom_id, Category.comp_id]; exact
    (Category.comp_id _).symm⟩

private lemma cls_precomp_eq {ρ : Homotopy R' (l ≫ R)} {n : T ⟶ K} (hn : κ ≫ l = n)
    {τ : Homotopy (const A) (n ≫ R)} {α : Homotopy (const A) (κ ≫ R')}
    (hα : cls α ≫ cls (ρ.precomp κ : Homotopy (κ ≫ R') ((κ ≫ l) ≫ R)) =
      cls τ ≫ eqToHom (congrArg (· ≫ R) hn.symm)) {Z : SSet.{u}} (z : Z ⟶ T) :
    cls (α.precomp z : Homotopy (const A) ((z ≫ κ) ≫ R')) ≫
      cls (ρ.precomp (z ≫ κ) : Homotopy ((z ≫ κ) ≫ R') (((z ≫ κ) ≫ l) ≫ R)) =
        cls (τ.precomp z : Homotopy (const A) ((z ≫ n) ≫ R)) ≫
          eqToHom (congrArg (z ≫ · ≫ R) hn.symm) := by
  subst hn
  refine Eq.trans ?_ (Category.comp_id _).symm
  have h₁ : cls ((ρ.precomp κ : Homotopy (κ ≫ R') ((κ ≫ l) ≫ R)).precomp z) =
      cls (ρ.precomp (z ≫ κ) : Homotopy ((z ≫ κ) ≫ R') (((z ≫ κ) ≫ l) ≫ R)) :=
    cls_congr (by
      simp only [Homotopy.precomp_h]
      exact (comp_whiskerRight_assoc _ _ _ _).symm)
  refine (congrArg₂ (· ≫ ·) (pre_map_cls z α).symm ((pre_map_cls z _).trans h₁).symm).trans ?_
  refine ((pre z B).map_comp _ _).symm.trans ?_
  exact (congrArg (pre z B).map (hα.trans (Category.comp_id _))).trans (pre_map_cls z τ)

private lemma exists_homotopy_of_cls {ρ : Homotopy R' (l ≫ R)} {n : T ⟶ K} (hn : κ ≫ l = n)
    {τ : Homotopy (const A) (n ≫ R)} {α : Homotopy (const A) (κ ≫ R')}
    (hα : cls α ≫ cls (ρ.precomp κ : Homotopy (κ ≫ R') ((κ ≫ l) ≫ R)) =
      cls τ ≫ eqToHom (congrArg (· ≫ R) hn.symm)) {z : T ⟶ T} {n₀ : T ⟶ K} (hz : z ≫ n = n₀)
    {c : Homotopy (const A) (n₀ ≫ R)} (hc : c.h = z ▷ Δ[1] ≫ τ.h)
    (t : Homotopy ((z ≫ κ) ≫ l) (κ ≫ l))
    (ht : (cls (α.precomp z : Homotopy (const A) ((z ≫ κ) ≫ R')) ≫
      cls (ρ.precomp (z ≫ κ) : Homotopy ((z ≫ κ) ≫ R') (((z ≫ κ) ≫ l) ≫ R))) ≫
        cls (t.postcomp R) = cls α ≫ cls (ρ.precomp κ : Homotopy (κ ≫ R') ((κ ≫ l) ≫ R))) :
    ∃ t' : Homotopy n₀ n, homMk ((ihomEdgeEquiv _ _).symm c) ≫
      homMk ((ihomEdgeEquiv _ _).symm (t'.postcomp R)) = homMk ((ihomEdgeEquiv _ _).symm τ) := by
  have h := cls_precomp_eq hn hα z
  subst hn hz
  refine ⟨t, ?_⟩
  have h' : cls c ≫ cls (t.postcomp R) = cls τ := by
    refine Eq.trans ?_ (ht.trans (hα.trans (Category.comp_id _)))
    refine congrArg (· ≫ _) (Eq.trans ?_ (h.trans (Category.comp_id _)).symm)
    exact cls_congr (hc.trans (Homotopy.precomp_h _ _).symm)
  rw [← cls_hom, ← cls_hom, ← cls_hom, ← h']
  rfl

/-- The object given by an arrow, in terms of homotopies on a point. -/
private lemma exists_vertex [B.Quasicategory] {N E₀ : SSet.{u}} (hN : IsTerminal N) (y : N _⦋0⦌)
    {k₀ : E₀ ⟶ K} {τ : Homotopy (const A : E₀ ⟶ B) (k₀ ≫ R)}
    (hτ : ∀ {x : K _⦋0⦌} (η : Edge A (R.app _ x)), ∃ (w : E₀ _⦋0⦌) (η' : Edge A (R.app _ x)),
      k₀.app _ w = x ∧ η'.edge = (τ.component w).edge ∧ homMk η' = homMk η) {x : K _⦋0⦌}
    (γ : Homotopy (const A : N ⟶ B) (const x ≫ R)) :
    ∃ (w : E₀ _⦋0⦌) (hw : k₀.app _ w = x), ∀ {z : N ⟶ E₀} (hz : z = const w)
      {H : Homotopy (const A) (z ≫ k₀ ≫ R)} (_ : H.h = z ▷ Δ[1] ≫ τ.h),
        cls H ≫ eqToHom (by rw [hz, ← Category.assoc, const_comp, hw]) = cls γ := by
  have h₀ : (const x ≫ R : N ⟶ B).app _ y = R.app _ x := by simp
  have h₀' : (const A : N ⟶ B).app _ y = A := by simp
  obtain ⟨w, η', rfl, h₁, h₂⟩ := hτ ((γ.component y).ofEq h₀' h₀)
  refine ⟨w, rfl, fun {z} hz {H} hH ↦ ?_⟩
  subst hz
  refine cls_comp_eqToHom_eq hN y (by rw [← Category.assoc, const_comp]) h₀'.symm h₀.symm ?_
    (Edge.ofEq_edge (γ.component y) h₀' h₀) h₂
  refine h₁.trans (Eq.symm ?_)
  have h₃ : H.h = (τ.precomp (const w : N ⟶ E₀)).h := hH.trans (Homotopy.precomp_h _ _).symm
  refine (Homotopy.component_edge _ _).trans ((congrArg (fun r ↦ yonedaEquiv (lift (const y) (𝟙 Δ[1]) ≫ r)) h₃).trans ?_)
  exact (Homotopy.component_edge _ _).symm.trans
    ((congrArg Edge.edge (Homotopy.component_precomp τ (const w) y)).trans
      (congrArg (fun v ↦ (τ.component v).edge) (by simp : (const w : N ⟶ E₀).app _ y = w)))

private lemma cls_comp_eqToHom_congr {Z E₀ : SSet.{u}} [B.Quasicategory] {k₀ : E₀ ⟶ K}
    {τ : Homotopy (const A : E₀ ⟶ B) (k₀ ≫ R)} {f f' : Z ⟶ E₀} (hf : f = f')
    {H : Homotopy (const A) (f ≫ k₀ ≫ R)} (hH : H.h = f ▷ Δ[1] ≫ τ.h)
    {H' : Homotopy (const A) (f' ≫ k₀ ≫ R)} (hH' : H'.h = f' ▷ Δ[1] ≫ τ.h) {g : Z ⟶ B}
    (h : f ≫ k₀ ≫ R = g) (h' : f' ≫ k₀ ≫ R = g) :
    cls H ≫ eqToHom (congrArg of h) = cls H' ≫ eqToHom (congrArg of h') := by
  subst hf
  exact congrArg (· ≫ _) (cls_congr (hH.trans hH'.symm))

private lemma exists_homotopy_h_eq {Z E₀ : SSet.{u}} {k₀ : E₀ ⟶ K}
    (τ : Homotopy (const A : E₀ ⟶ B) (k₀ ≫ R)) (f : Z ⟶ E₀) {g : Z ⟶ B} (h : f ≫ k₀ ≫ R = g) :
    ∃ H : Homotopy (const A) g, H.h = f ▷ Δ[1] ≫ τ.h := by
  subst h
  exact ⟨τ.precomp f, Homotopy.precomp_h _ _⟩

end Homotopy

section Transpose

private lemma agreeUpToTarget_restrict_sectL {I T N : Type u} [SmallCategory I] [SmallCategory T]
    [SmallCategory N] {Y : I × T ⥤ SSet.{u}} [∀ i, Quasicategory (Y.obj i)] (t₀ : T) (y : N) {a b : SectionCategory Y} (χ : a ⟶ b)
    {a' b' : SectionCategory (CategoryTheory.Prod.sectL I t₀ ⋙ Y)} (φ : a' ⟶ b')
    (h : AgreeUpToTarget ((restrict ((𝟭 I).prod ((Functor.const N).obj t₀)) Y).map χ)
      ((restrict (CategoryTheory.Prod.fst I N) (CategoryTheory.Prod.sectL I t₀ ⋙ Y)).map φ)) :
    AgreeUpToTarget φ ((restrict (CategoryTheory.Prod.sectL I t₀) Y).map χ) := by
  have (i : I) : Quasicategory ((CategoryTheory.Prod.sectL I t₀ ⋙ Y).obj i) :=
    inferInstanceAs (Quasicategory (Y.obj (i, t₀)))
  have h₁ := h.symm.map (restrict (CategoryTheory.Prod.sectL I y)
    (CategoryTheory.Prod.fst I N ⋙ CategoryTheory.Prod.sectL I t₀ ⋙ Y))
  have h₂ := SectionCategory.arrow_restrict_restrict ((𝟭 I).prod ((Functor.const N).obj t₀))
    (CategoryTheory.Prod.sectL I y) χ
  have h₃ := SectionCategory.arrow_restrict_restrict (CategoryTheory.Prod.fst I N)
    (CategoryTheory.Prod.sectL I y) φ
  exact (AgreeUpToTarget.of_arrow_eq
    ((SectionCategory.arrow_restrict_id φ).symm.trans h₃.symm)).trans
      (h₁.trans (.of_arrow_eq h₂))

variable {J T N : Type u} [SmallCategory J] [SmallCategory T] [SmallCategory N]
  {V : FinPointed.{u} ⥤ SSet.{u}} [∀ n, Quasicategory (V.obj n)]
  {X : FinPointed.{u} × J ⥤ SSet.{u}} [∀ l, Quasicategory (X.obj l)]
  {f : CategoryTheory.Prod.fst FinPointed.{u} J ⋙ V ⟶ X} {R : nerve J ⟶ commAlgebras (π V)}
  {u : SectionCategory X} {ε : (SectionCategory.map f).obj (toSection R) ⟶ u}

private lemma agreeUpToTarget_restrict_transpose (k : T ⥤ J) (t₀ : T) (y : N)
    {A : (commAlgebras (π V) : SSet) _⦋0⦌} (α : Homotopy (const A) (nerveMap k ≫ R))
    {β : Homotopy (const A) (nerveMap ((Functor.const N).obj t₀ ⋙ k) ≫ R)}
    (hβ : cls (α.precomp (nerveMap ((Functor.const N).obj t₀)) :
      Homotopy (const A) (nerveMap ((Functor.const N).obj t₀ ⋙ k) ≫ R)) = cls β)
    {x b : SectionCategory (CategoryTheory.Prod.sectL FinPointed.{u} t₀ ⋙
      (𝟭 FinPointed.{u}).prod k ⋙ X)} {φ : x ⟶ b}
    (hφ : AgreeUpToTarget (transpose ε ((Functor.const N).obj t₀ ⋙ k) β)
      ((restrict (CategoryTheory.Prod.fst FinPointed.{u} N)
        (CategoryTheory.Prod.sectL FinPointed.{u} t₀ ⋙ (𝟭 FinPointed.{u}).prod k ⋙ X)).map φ)) :
    AgreeUpToTarget φ ((restrict (CategoryTheory.Prod.sectL FinPointed.{u} t₀)
      ((𝟭 FinPointed.{u}).prod k ⋙ X)).map (transpose ε k α)) := by
  have h₁ := arrow_restrict_transpose (ε := ε) k ((Functor.const N).obj t₀) α
  have h₂ := arrow_transpose_congr (ε := ε) ((Functor.const N).obj t₀ ⋙ k) (Φ := const A)
    (Φ' := const A) rfl (hβ.trans (Category.id_comp (cls β)).symm)
  exact agreeUpToTarget_restrict_sectL t₀ y _ φ
    ((AgreeUpToTarget.of_arrow_eq (h₁.trans h₂)).trans hφ)

end Transpose

private lemma nerveMap_const_comp_lastVertex {D : Type (w + 1)} [SmallCategory D]
    {K : SSet.{w + 1}} (x : K _⦋0⦌) :
    nerveMap ((Functor.const D).obj (SimplexIndex.vertex x)) ≫ lastVertex K = const x := by
  rw [nerveMap_const, const_comp, nerve.objEquiv_symm_eq]
  exact congrArg const (lastVertex_app_vertex x)

namespace UniversalPresentableFamily

variable {κ : Cardinal.{w}} {hκ : κ.IsRegular} {hκ' : Cardinal.aleph0 < κ}
  (S : UniversalPresentableFamily hκ hκ') {c : S.base _⦋0⦌} {E₀ : SSet.{w + 1}}

theorem exists_homotopy_of_hasExtensionProperty
    {R : (cosliceModel S.base c : SSet.{w + 1}) ⟶ commAlgebras (π (S.member c))}
    {R' : nerve (SimplexIndex (cosliceModel S.base c : SSet.{w + 1})) ⟶
      commAlgebras (π (S.member c))}
    (ρ : Homotopy R' (lastVertex _ ≫ R)) (hρ : ∀ x, (ρ.component x).IsEquivalence)
    {u : SectionCategory (coneFamily S.family.functor (cone c))}
    {ε : (SectionCategory.map (coneMap S.family.functor (coneVertex c))).obj (toSection R') ⟶ u}
    (hu : IsCoCartesianLift (π _) u.val) (hε : SectionCategory.IsUniversal ε)
    {k₀ : E₀ ⟶ (cosliceModel S.base c : SSet.{w + 1})}
    {A : (commAlgebras (π (S.member c)) : SSet) _⦋0⦌} (τ : Homotopy (const A) (k₀ ≫ R))
    (w₀ : E₀ _⦋0⦌)
    {m : S.member c ⟶ monoidFamily.member (coneFamily S.family.functor (cone c))
      (vertex (k₀.app _ w₀))}
    (hm : ∀ n, m.app n =
      (coneMap S.family.functor (coneVertex c)).app (n, vertex (k₀.app _ w₀)))
    (hm' : HasConservativeRightAdjoint.{w} (C := ⟨(S.member c).obj (.mk 1), inferInstance⟩)
      (D := ⟨(monoidFamily.member (coneFamily S.family.functor (cone c))
        (vertex (k₀.app _ w₀))).obj (.mk 1), inferInstance⟩)
          (ObjectProperty.homMk (m.app (.mk 1))))
    {F : CoCartesianFunctor (π (S.member c))
      (π (monoidFamily.member (coneFamily S.family.functor (cone c)) (vertex (k₀.app _ w₀))))}
    (hF : F.hom = Functor.weightedNerve.map m) {a : SectionCategory (S.member c)}
    (hA : (ihomOver.obj₀Equiv A.val).val = a.val)
    {b : SectionCategory (monoidFamily.member (coneFamily S.family.functor (cone c))
      (vertex (k₀.app _ w₀)))}
    {φ : (LiftCategory.push F.hom F.hom_comp (𝟙 _)).obj a ⟶ b} (h : F.HasExtensionProperty φ)
    (hb : IsCoCartesianLift (π _) b.val) {D : Type (w + 1)} [SmallCategory D] (y : D)
    (β : Homotopy (const A) (nerveMap ((Functor.const D).obj (vertex (k₀.app _ w₀))) ≫ R'))
    (hβ : cls β ≫
      cls (ρ.precomp (nerveMap ((Functor.const D).obj (vertex (k₀.app _ w₀))))) =
        cls (τ.precomp (const w₀) : Homotopy (const A) (const w₀ ≫ k₀ ≫ R)) ≫
          eqToHom (by
            rw [← Category.assoc, const_comp, ← Category.assoc, nerveMap_const_comp_lastVertex]))
    (hφ : AgreeUpToTarget (transpose ε ((Functor.const D).obj (vertex (k₀.app _ w₀))) β)
      ((restrict (CategoryTheory.Prod.fst FinPointed.{w + 1} D)
        (monoidFamily.member (coneFamily S.family.functor (cone c))
          (vertex (k₀.app _ w₀)))).map φ)) :
    ∃ (c' : Homotopy (const A : nerve (SimplexIndex E₀) ⟶ _) (const (k₀.app _ w₀) ≫ R))
      (_ : c'.h = (const w₀ : _ ⟶ E₀) ▷ Δ[1] ≫ τ.h)
      (t : Homotopy (const (k₀.app _ w₀)) (lastVertex E₀ ≫ k₀)),
        homMk ((ihomEdgeEquiv _ _).symm c') ≫ homMk ((ihomEdgeEquiv _ _).symm (t.postcomp R)) =
          homMk ((ihomEdgeEquiv _ _).symm (τ.precomp (lastVertex E₀))) := by
  obtain ⟨α, hα⟩ := exists_cls_comp_eq ρ hρ (nerveMap_map_lastVertex k₀) (τ.precomp (lastVertex E₀))
  have h₁ := cls_precomp_eq (nerveMap_map_lastVertex k₀) hα
    (nerveMap ((Functor.const D).obj (vertex w₀)))
  have h₂ : cls (α.precomp (nerveMap ((Functor.const D).obj (vertex w₀))) :
      Homotopy (const A) (nerveMap ((Functor.const D).obj (vertex w₀) ⋙ SimplexIndex.map k₀) ≫ R'))
        = cls β := by
    have : IsIso (cls (ρ.precomp (nerveMap ((Functor.const D).obj (vertex (k₀.app _ w₀)))))) :=
      (isIso_cls_iff _).2 fun x ↦ by
        rw [Homotopy.component_precomp]
        exact hρ _
    refine (cancel_mono (cls (ρ.precomp
      (nerveMap ((Functor.const D).obj (vertex (k₀.app _ w₀))))))).1 (h₁.trans (Eq.trans ?_ hβ.symm))
    have h₅ := nerveMap_const_comp_lastVertex (D := D) w₀
    refine cls_comp_eqToHom_congr h₅ (τ := τ) ?_ (Homotopy.precomp_h _ _)
      (congrArg (nerveMap ((Functor.const D).obj (vertex w₀)) ≫ · ≫ R)
        (nerveMap_map_lastVertex k₀).symm)
      ((congrArg (· ≫ k₀ ≫ R) h₅).symm.trans
        (congrArg (nerveMap ((Functor.const D).obj (vertex w₀)) ≫ · ≫ R)
          (nerveMap_map_lastVertex k₀).symm))
    refine (Homotopy.precomp_h _ _).trans ((congrArg (_ ≫ ·) (Homotopy.precomp_h _ _)).trans ?_)
    exact (comp_whiskerRight_assoc _ _ _ _).symm
  have h₃ := agreeUpToTarget_restrict_transpose (ε := ε) (SimplexIndex.map k₀) (vertex w₀) y α h₂ hφ
  obtain ⟨t, ht⟩ := S.exists_transformation_of_hasExtensionProperty ρ hu hε (SimplexIndex.map k₀)
    (vertex w₀) (m := m) hm hm' hF hA h hb α h₃
  have h₄ : (const w₀ : nerve (SimplexIndex E₀) ⟶ E₀) ≫ k₀ = const (k₀.app _ w₀) := const_comp _ _
  obtain ⟨c', hc'⟩ := exists_homotopy_h_eq τ (const w₀ : nerve (SimplexIndex E₀) ⟶ E₀)
    (congrArg (· ≫ R) h₄)
  refine ⟨c', hc', exists_homotopy_of_cls (nerveMap_map_lastVertex k₀) hα
    (z := nerveMap ((Functor.const (SimplexIndex E₀)).obj (vertex w₀)))
    ((congrArg (· ≫ k₀) (nerveMap_const_comp_lastVertex w₀)).trans h₄) ?_ t ht⟩
  rw [hc', Homotopy.precomp_h, ← nerveMap_const_comp_lastVertex, comp_whiskerRight, Category.assoc]

end UniversalPresentableFamily

end SSet

end
