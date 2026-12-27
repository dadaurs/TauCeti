/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialNerve.Colimit
import TauCeti.AlgebraicTopology.SimplicialNerve.ElementsSection
import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Prod

/-!
# Families of strict cocones in the simplicial nerve

Let `C` be a simplicial category, and let `D` and `W` be ordinary categories. A functor
`T : D⁺ ⥤ W⁺ ⥤ C`, where `D⁺` and `W⁺` are obtained by adding terminal objects, is a strict diagram
of cocones on `W` with a cocone. We construct the diagram of cocones it gives in the simplicial
nerve of `C`: a map from the cone on the nerve of `D` to the simplicial set of maps
`Λ ⋆ Δ[0] ⟶ N(C)`, for a map `Λ ⟶ N(W)`.

## Main definitions

* `CategoryTheory.SimplicialNerve.nerveCurry T`: the map `N(A) ⟶ Fun(N(B), N(C))` given by a functor
  `T : A ⥤ B ⥤ C`.
* `CategoryTheory.SimplicialNerve.strictFamily ρ T`: the family of cocones.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial
  Opposite SSet

universe v u

namespace CategoryTheory.SimplicialNerve

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

section

variable {A B : Type (max u v)} [SmallCategory A] [SmallCategory B] (T : A ⥤ B ⥤ C)

/-- The map `N(A) ⟶ Fun(N(B), N(C))` given by a functor `T : A ⥤ B ⥤ C`. -/
noncomputable def nerveCurry : nerve A ⟶ (ihom (nerve B)).obj (SimplicialNerve C) :=
  curry ((nerve.prodIso B A).inv ≫ nerveToSimplicialNerve (Functor.uncurry.obj T.flip))

lemma nerveCurry_evalAt (b : B) : nerveCurry T ≫ evalAt (nerveEquiv.symm b) _ =
    nerveToSimplicialNerve (T.flip.obj b) := by
  let F : A ⥤ B × A := (Functor.const A).obj b |>.prod' (𝟭 A)
  have hF : F ⋙ Functor.uncurry.obj T.flip = T.flip.obj b :=
    Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ by simp [F]
  let x : (nerve B) _⦋0⦌ := nerveEquiv.symm b
  have h : lift (const x) (𝟙 (nerve A)) ≫ (nerve.prodIso B A).inv = nerveMap F := by
    rw [Iso.comp_inv_eq]
    ext1
    · rw [lift_fst, Category.assoc, nerve.prodIso_hom_fst]
      rfl
    · rw [lift_snd, Category.assoc, nerve.prodIso_hom_snd]
      rfl
  have h' : nerveCurry T ≫ evalAt x _ = _ := curry_evalAt x _
  refine h'.trans ((Category.assoc _ _ _).symm.trans ?_)
  rw [h, nerveMap_comp_nerveToSimplicialNerve, hF]

lemma ihomObj₀Equiv_nerveCurry_app (a : A) :
    ihomObj₀Equiv _ _ ((nerveCurry T).app _ (nerveEquiv.symm a)) =
      nerveToSimplicialNerve (T.obj a) := by
  let F : B ⥤ B × A := (𝟭 B).prod' ((Functor.const B).obj a)
  have hF : F ⋙ Functor.uncurry.obj T.flip = T.obj a :=
    Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ by simp [F]
  have h : lift (𝟙 (nerve B)) (const (nerveEquiv.symm a)) ≫ (nerve.prodIso B A).inv =
      nerveMap F := by
    rw [Iso.comp_inv_eq]
    ext1
    · rw [lift_fst, Category.assoc, nerve.prodIso_hom_fst]
      rfl
    · rw [lift_snd, Category.assoc, nerve.prodIso_hom_snd]
      rfl
  refine (ihomObj₀Equiv_app _ _).trans ((congrArg (_ ≫ ·) (uncurry_curry _)).trans
    ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ nerveToSimplicialNerve (Functor.uncurry.obj T.flip)) h).trans
        (congrArg nerveToSimplicialNerve hF))))

end

section

variable {D W : Type (max u v)} [SmallCategory D] [SmallCategory W] {Λ : SSet.{max u v}}
  (ρ : Λ ⟶ nerve W) (T : WithTerminal D ⥤ WithTerminal W ⥤ C)

/-- The map from the cone on `N(D)` to the simplicial set of maps `Λ ⋆ Δ[0] ⟶ N(C)` given by a
strict diagram of cocones. -/
noncomputable def strictFamily :
    join (nerve D) Δ[0] ⟶ (ihom (join Λ Δ[0])).obj (SimplicialNerve C) :=
  nerve.joinWithTerminal D ≫ nerveCurry T ≫
    (pre (join.map ρ (𝟙 _) ≫ nerve.joinWithTerminal W)).app _

/-- The values of the family at a vertex of `Λ ⋆ Δ[0]` are given by a strict cocone on `D`. -/
lemma strictFamily_evalAt (v : (join Λ Δ[0]) _⦋0⦌) :
    strictFamily ρ T ≫ evalAt v _ = nerve.joinWithTerminal D ≫ nerveToSimplicialNerve (T.flip.obj
      (nerveEquiv ((join.map ρ (𝟙 _) ≫ nerve.joinWithTerminal W).app _ v))) := by
  rw [strictFamily, Category.assoc, Category.assoc, pre_app_comp_evalAt]
  exact congrArg (_ ≫ ·) ((congrArg (nerveCurry T ≫ evalAt · _)
    (nerveEquiv.symm_apply_apply _).symm).trans (nerveCurry_evalAt T _))

/-- The members of the family are the strict cocones given by the functors `T.obj d`. -/
lemma ihomObj₀Equiv_strictFamily_app (x : (join (nerve D) Δ[0]) _⦋0⦌) :
    ihomObj₀Equiv _ _ ((strictFamily ρ T).app _ x) =
      strictCocone ρ (T.obj (nerveEquiv ((nerve.joinWithTerminal D).app _ x))) := by
  let y := (nerve.joinWithTerminal D).app _ x
  have h : (strictFamily ρ T).app _ x = ((pre (join.map ρ (𝟙 _) ≫ nerve.joinWithTerminal W)).app
    _).app _ ((nerveCurry T).app _ y) := rfl
  rw [h]
  obtain ⟨g, hg⟩ := (ihomObj₀Equiv _ _).symm.surjective ((nerveCurry T).app _ y)
  rw [← hg, pre_app_app_ihomObj₀Equiv_symm, Equiv.apply_symm_apply, (Equiv.symm_apply_eq _).1 hg,
    Category.assoc]
  exact congrArg (join.map ρ (𝟙 _) ≫ nerve.joinWithTerminal W ≫ ·) ((
    congrArg (fun z ↦ ihomObj₀Equiv _ _ ((nerveCurry T).app _ z))
    (nerveEquiv.symm_apply_apply y).symm).trans (ihomObj₀Equiv_nerveCurry_app T _))

/-- The members of the family over the vertices of `N(D)`. -/
lemma ihomObj₀Equiv_inl_strictFamily_app (d : D) :
    ihomObj₀Equiv _ _ ((join.inl _ Δ[0] ≫ strictFamily ρ T).app _ (nerveEquiv.symm d)) =
      strictCocone ρ (T.obj (.of d)) := by
  let x : (nerve D) _⦋0⦌ := nerveEquiv.symm d
  refine (ihomObj₀Equiv_strictFamily_app ρ T ((join.inl _ Δ[0]).app _ x)).trans ?_
  have h : (nerve.joinWithTerminal D).app _ ((join.inl _ Δ[0]).app _ x) =
      nerveEquiv.symm (.of d) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app nerve.inl_joinWithTerminal (op ⦋0⦌)) x
  exact congrArg (fun a ↦ strictCocone ρ (T.obj a))
    ((congrArg nerveEquiv h).trans (nerveEquiv.apply_symm_apply _))

/-- The member of the family over the cone point. -/
lemma ihomObj₀Equiv_strictFamily_app_inr :
    ihomObj₀Equiv _ _ ((strictFamily ρ T).app _ (SSet.yonedaEquiv (join.inr _ Δ[0]))) =
      strictCocone ρ (T.obj .star) := by
  refine (ihomObj₀Equiv_strictFamily_app ρ T _).trans ?_
  have h : (nerve.joinWithTerminal D).app _ (SSet.yonedaEquiv (join.inr _ Δ[0])) =
      nerveEquiv.symm .star := by
    rw [← SSet.yonedaEquiv_comp, nerve.inr_joinWithTerminal]
    exact (congrArg SSet.yonedaEquiv (SSet.yonedaEquiv_symm_zero _).symm).trans
      (SSet.yonedaEquiv.apply_symm_apply _)
  exact congrArg (fun a ↦ strictCocone ρ (T.obj a))
    ((congrArg nerveEquiv h).trans (nerveEquiv.apply_symm_apply _))

omit [SmallCategory D] in
/-- The vertices of a strict cocone are the values of the functor. -/
lemma strictCocone_app_vertex (S : WithTerminal W ⥤ C) (v : (join Λ Δ[0]) _⦋0⦌) :
    (strictCocone ρ S).app _ v = (vertexEquiv C).symm (S.obj
      (nerveEquiv ((join.map ρ (𝟙 _) ≫ nerve.joinWithTerminal W).app _ v))) := by
  refine Eq.trans ?_ (nerveToSimplicialNerve_app_vertex S _)
  exact congrArg ((nerveToSimplicialNerve S).app _) (nerveEquiv.symm_apply_apply _).symm

/-- The diagram underlying a strict cocone. -/
lemma inl_comp_strictCocone (S : WithTerminal W ⥤ C) :
    join.inl Λ Δ[0] ≫ strictCocone ρ S =
      ρ ≫ nerveToSimplicialNerve (WithTerminal.incl ⋙ S) := by
  rw [strictCocone, join.inl_map_assoc, nerve.inl_joinWithTerminal_assoc,
    nerveMap_comp_nerveToSimplicialNerve]

/-- The vertices of the diagram underlying a strict cocone. -/
lemma inl_comp_strictCocone_app_vertex (S : WithTerminal W ⥤ C) (v : Λ _⦋0⦌) :
    (join.inl Λ Δ[0] ≫ strictCocone ρ S).app _ v =
      (vertexEquiv C).symm (S.obj (.of (nerveEquiv (ρ.app _ v)))) := by
  rw [inl_comp_strictCocone]
  refine Eq.trans ?_ (nerveToSimplicialNerve_app_vertex (WithTerminal.incl ⋙ S) _)
  exact congrArg ((nerveToSimplicialNerve _).app _) (nerveEquiv.symm_apply_apply _).symm

/-- The cone point of a strict cocone. -/
lemma yonedaEquiv_inr_comp_strictCocone (S : WithTerminal W ⥤ C) :
    SSet.yonedaEquiv (join.inr Λ Δ[0] ≫ strictCocone ρ S) = (vertexEquiv C).symm (S.obj .star) := by
  rw [strictCocone, join.inr_map_assoc, Category.id_comp, nerve.inr_joinWithTerminal_assoc]
  have h : (const (nerveEquiv.symm WithTerminal.star) : Δ[0] ⟶ _) ≫ nerveToSimplicialNerve S =
      const ((vertexEquiv C).symm (S.obj .star)) :=
    (const_comp _ _).trans (congrArg const (nerveToSimplicialNerve_app_vertex S _))
  rw [h, ← SSet.yonedaEquiv_symm_zero, Equiv.apply_symm_apply]

/-- The vertices of the members of the family. -/
lemma yonedaEquiv_comp_inl_comp_ihomObj₀Equiv_strictFamily (d : D) {y : Δ[0] ⟶ Λ} {x : W}
    (hy : y ≫ ρ = const (nerveEquiv.symm x)) :
    SSet.yonedaEquiv (y ≫ join.inl _ _ ≫ ihomObj₀Equiv _ _
      ((join.inl _ Δ[0] ≫ strictFamily ρ T).app _ (nerveEquiv.symm d))) =
        (vertexEquiv C).symm ((T.obj (.of d)).obj (.of x)) := by
  have hz : SSet.yonedaEquiv (y ≫ ρ) = nerveEquiv.symm x :=
    (congrArg SSet.yonedaEquiv (hy.trans (SSet.yonedaEquiv_symm_zero _).symm)).trans
      (Equiv.apply_symm_apply _ _)
  rw [ihomObj₀Equiv_inl_strictFamily_app, SSet.yonedaEquiv_comp, inl_comp_strictCocone_app_vertex,
    ← SSet.yonedaEquiv_comp, hz, Equiv.apply_symm_apply]

end

end CategoryTheory.SimplicialNerve
