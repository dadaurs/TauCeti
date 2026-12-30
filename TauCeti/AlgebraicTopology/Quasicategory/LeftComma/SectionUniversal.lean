/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.LeftComma.ArrowDiagram
public import TauCeti.AlgebraicTopology.Quasicategory.SectionTransport

/-!
# Universal arrows in the homotopy categories of lifts

Let `f : Y ⟶ X` be a natural transformation of diagrams of quasicategories on `I`, and let `x` be a
compatible family of vertices of `X`. A section `s` of the unstraightening of the diagram of comma
quasicategories of `f` over `x` with terminal values gives a section `r` of the unstraightening of
`Y` and a morphism `ε` from the image of `r` to the section `x`. We state the universal property of
`ε` in the homotopy categories of lifts: for each functor `G : I' ⥤ I` the restriction of `ε` along
`G` is a universal arrow.

## Main results

* `SSet.arrowComma.exists_universalLift`

## References

* J. Lurie, *Higher Topos Theory*, §§4.3.1 and 5.2.4.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial
  Opposite Functor.weightedNerve

namespace SSet

open LiftCategory HomotopyCategory

namespace LiftCategory

variable {X Y B K : SSet.{u}} {p : X ⟶ B} {q : Y ⟶ B} {r : K ⟶ B}

private lemma homMk_eq_eqToHom_comp {V : SSet.{u}} {x x' y : V _⦋0⦌} {e : Edge x y}
    {e' : Edge x' y} (hx : x = x') (h : e.edge = e'.edge) :
    homMk e = eqToHom (congrArg HomotopyCategory.mk hx) ≫ homMk e' := by
  subst hx
  obtain rfl := Edge.ext h
  simp

private lemma comp_eqToHom_comp_eq {D : Type*} [Category* D] {a a' b b' d : D} (h : a = a')
    (h' : b = b') (φ : a ⟶ b) (e : b ⟶ d) (e' : b' ⟶ d) (h'' : a' = a)
    (he : e' = eqToHom h'.symm ≫ e) :
    (eqToHom h'' ≫ φ ≫ eqToHom h') ≫ e' = eqToHom h.symm ≫ φ ≫ e := by
  subst h h' he
  simp

private lemma eqToHom_comp_injective {D : Type*} [Category* D] {a a' b : D} (h : a = a')
    {φ ψ : a' ⟶ b} (hφ : eqToHom h ≫ φ = eqToHom h ≫ ψ) : φ = ψ := by
  subst h
  simpa using hφ

private lemma eqToHom_comp_eq {D : Type*} [Category* D] {a a' b : D} (h : a = a') (h' : a' = a)
    {φ : a' ⟶ b} {ψ : a ⟶ b} (hφ : φ = eqToHom h' ≫ ψ) : eqToHom h ≫ φ = ψ := by
  subst h
  simpa using hφ

/-- Bijectivity of a map of morphisms of lifts, from the corresponding statement for vertices of the
simplicial sets of lifts. -/
lemma bijective_push_map_comp (F : X ⟶ Y) (hF : F ≫ q = p) {a b : LiftCategory p r}
    {d : LiftCategory q r} (H : Homotopy ((push F hF r).obj b).val d.val)
    (hH : H.h ≫ q = fst _ _ ≫ r)
    (e : Edge ((ihomOver.map F hF r).app _ (ihomOver.obj₀Equiv.symm b)) (ihomOver.obj₀Equiv.symm d))
    (he : e.edge = yonedaEquiv (ihomOver.homEquiv.symm ⟨H.h, hH⟩))
    (h : Function.Bijective fun φ : HomotopyCategory.mk (ihomOver.obj₀Equiv.symm a) ⟶
      HomotopyCategory.mk (ihomOver.obj₀Equiv.symm b) ↦
        (mapHomotopyCategory (ihomOver.map F hF r)).map φ ≫ homMk e) :
    Function.Bijective fun φ : a ⟶ b ↦
      (push F hF r).map φ ≫ homClass (a := (push F hF r).obj b) (b := d) H hH := by
  have h₁ : (ihomOver.map F hF r).app _ (ihomOver.obj₀Equiv.symm b) =
      ihomOver.obj₀Equiv.symm ((push F hF r).obj b) := ihomOver.obj₀Equiv.injective
    (Subtype.ext (by rw [ihomOver.obj₀Equiv_map_app_coe, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply, push_obj_val]))
  have h₂ : (ihomOver.map F hF r).app _ (ihomOver.obj₀Equiv.symm a) =
      ihomOver.obj₀Equiv.symm ((push F hF r).obj a) := ihomOver.obj₀Equiv.injective
    (Subtype.ext (by rw [ihomOver.obj₀Equiv_map_app_coe, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply, push_obj_val]))
  have he' : homMk (homotopyEdge (a := (push F hF r).obj b) (b := d) H hH) =
      eqToHom (congrArg HomotopyCategory.mk h₁.symm) ≫ homMk e :=
    homMk_eq_eqToHom_comp h₁.symm (.trans (homotopyEdge_edge _ _) he.symm)
  have key (φ : a ⟶ b) : ((push F hF r).map φ ≫
      homClass (a := (push F hF r).obj b) (b := d) H hH).hom =
        eqToHom (congrArg HomotopyCategory.mk h₂.symm) ≫
          (mapHomotopyCategory (ihomOver.map F hF r)).map φ.hom ≫ homMk e :=
    comp_eqToHom_comp_eq (congrArg HomotopyCategory.mk h₂) _ _ _ _ _ ((homClass_hom H hH).trans he')
  refine ⟨fun φ φ' hφ ↦ InducedCategory.hom_ext (h.1 ?_), fun ψ ↦ ?_⟩
  · exact eqToHom_comp_injective _ ((key φ).symm.trans
      ((congrArg InducedCategory.Hom.hom hφ).trans (key φ')))
  · obtain ⟨φ, hφ⟩ := h.2 (eqToHom (congrArg HomotopyCategory.mk h₂) ≫ ψ.hom)
    refine ⟨InducedCategory.homMk φ, InducedCategory.hom_ext ((key _).trans ?_)⟩
    exact eqToHom_comp_eq _ _ hφ

end LiftCategory

namespace arrowComma

variable {I : Type u} [SmallCategory I] {Y X : I ⥤ SSet.{u}} (f : Y ⟶ X)
  (x : ∀ i, (X.obj i) _⦋0⦌) (hx : ∀ {i j : I} (g : i ⟶ j), (X.map g).app _ (x i) = x j)

/-- The families of vertices given by a compatible family of vertices are coCartesian. -/
lemma isCoCartesianLift_comp_map_vertexDiagram [∀ i, (X.obj i).Quasicategory] {K : SSet.{u}}
    (j : K ⟶ ((Functor.const I).obj (Δ[0] : SSet.{u})).weightedNerve) :
    IsCoCartesianLift (π X) (j ≫ map (vertexDiagram x hx)) := by
  intro m n e
  have (i : I) : Quasicategory (((Functor.const I).obj (Δ[0] : SSet.{u})).obj i) :=
    inferInstanceAs (Quasicategory (Δ[0] : SSet.{u}))
  have h : (e.map j).IsCoCartesian (π _) := (isCoCartesian_iff _).2 ?_
  · have h' := (mapCoCartesianFunctor (vertexDiagram x hx)).isCoCartesian_map (e.map j) h
    rw [mapCoCartesianFunctor_hom] at h'
    exact h'
  exact (Edge.isEquivalence_id (X := Δ[0]) (stdSimplex.obj₀Equiv.symm 0)).of_edge_eq
    (yonedaEquiv.symm.injective (stdSimplex.isTerminalObj₀.hom_ext _ _))

/-- **Universal arrows in the homotopy categories of lifts.** -/
theorem exists_universalLift [∀ i, (Y.obj i).Quasicategory] [∀ i, (X.obj i).Quasicategory]
    {s : nerve I ⟶ (leftComma.diagram f x hx).weightedNerve} (hs : s ≫ π _ = 𝟙 _)
    (hs' : ∀ k, IsTerminalVertexOver (π (leftComma.diagram f x hx)) (s.app _ k)) :
    ∃ (r : SectionCategory Y) (u : SectionCategory X) (ε : (SectionCategory.map f).obj r ⟶ u),
      r.val = s ≫ map (leftComma.diagramπ f x hx) ∧ IsCoCartesianLift (π X) u.val ∧
        ∀ {V : SSet.{u}} (p : V ⟶ nerve I) (c : LiftCategory (π Y) p), Function.Bijective
          fun φ : c ⟶ (precomp p (π Y) (Category.comp_id p)).obj r ↦
            (push (map f) (map_π f) p).map φ ≫ (precomp p (π X) (Category.comp_id p)).map ε := by
  let t : nerve I ⟶ (X ⋙ ihom Δ[1]).weightedNerve := s ≫ map (coconeArrowDiagram f x hx)
  have ht : t ≫ π _ = 𝟙 _ := by rw [Category.assoc, map_π, hs]
  let r : SectionCategory Y := .of (s ≫ map (leftComma.diagramπ f x hx))
    (by rw [Category.assoc, map_π, hs])
  let u : SectionCategory X := .of (t ≫ map (evalAtDiagram X (stdSimplex.obj₀Equiv.symm 1)))
    (by rw [Category.assoc, map_π, ht])
  have h₀ : t ≫ map (evalAtDiagram X (stdSimplex.obj₀Equiv.symm 0)) =
      s ≫ map (leftComma.diagramπ f x hx) ≫ map f := by
    rw [Category.assoc, ← map_comp, ← map_comp]
    exact congrArg (fun α ↦ s ≫ map α) (NatTrans.ext (funext fun i ↦
      (coconeArrow_evalAt_zero _).trans (leftComma.inl_coconeMap _ _)))
  let H : Homotopy ((SectionCategory.map f).obj r).val u.val :=
    .mk' (lift (snd _ _) (fst _ _ ≫ t) ≫ ev X Δ[1])
      (by
        refine Eq.trans ?_ (h₀.trans (Category.assoc _ _ _).symm)
        rw [comp_lift_assoc, ι₀_snd, ι₀_fst_assoc, map_evalAtDiagram, comp_lift_assoc, comp_const,
          Category.comp_id])
      (by
        refine Eq.trans ?_ (rfl : t ≫ map (evalAtDiagram X (stdSimplex.obj₀Equiv.symm 1)) = _)
        rw [comp_lift_assoc, ι₁_snd, ι₁_fst_assoc, map_evalAtDiagram, comp_lift_assoc, comp_const,
          Category.comp_id])
  have hH : H.h ≫ π X = fst _ _ ≫ 𝟙 _ := by
    rw [Homotopy.mk'_h, Category.assoc, ev_π, lift_snd_assoc, Category.assoc, ht]
  refine ⟨r, u, homClass H hH, rfl, ?_, fun {V} p c ↦ ?_⟩
  · have h₁ : u.val = (s ≫ map { app i := stdSimplex.isTerminalObj₀.from _
                                 naturality _ _ _ := stdSimplex.isTerminalObj₀.hom_ext _ _ }) ≫
        map (vertexDiagram x hx) := by
      rw [Category.assoc, ← map_comp]
      refine (Category.assoc _ _ _).trans ?_
      rw [← map_comp]
      exact congrArg (fun α ↦ s ≫ map α) (NatTrans.ext (funext fun i ↦
        (coconeArrow_evalAt_one _).trans
          (congrArg (stdSimplex.isTerminalObj₀.from _ ≫ ·) (leftComma.inr_coconeMap _ _))))
    rw [h₁]
    exact isCoCartesianLift_comp_map_vertexDiagram x hx _
  · rw [precomp_map_homClass]
    let b := (precomp p (π Y) (Category.comp_id p)).obj r
    let d := (precomp p (π X) (Category.comp_id p)).obj u
    let H' : Homotopy ((push (map f) (map_π f) p).obj b).val d.val := H.precomp p
    have hH' : H'.h ≫ π X = fst _ _ ≫ p := by
      rw [Homotopy.precomp_h, Category.assoc, hH, Category.comp_id, whiskerRight_fst]
    let e₀ := homotopyEdge (a := (push (map f) (map_π f) p).obj b) (b := d) H' hH'
    have h₁ : (ihomOver.map (map f) (map_π f) p).app _ (ihomOver.obj₀Equiv.symm b) =
        ihomOver.obj₀Equiv.symm ((push (map f) (map_π f) p).obj b) := ihomOver.obj₀Equiv.injective
      (Subtype.ext (by rw [ihomOver.obj₀Equiv_map_app_coe, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply, push_obj_val]))
    let e : Edge ((ihomOver.map (map f) (map_π f) p).app _ (ihomOver.obj₀Equiv.symm b))
        (ihomOver.obj₀Equiv.symm d) := .mk e₀.edge (e₀.src_eq.trans h₁.symm) e₀.tgt_eq
    have he : e.edge = yonedaEquiv (ihomOver.homEquiv.symm ⟨H'.h, hH'⟩) := homotopyEdge_edge _ _
    refine bijective_push_map_comp (map f) (map_π f) (a := c) (b := b) (d := d) H' hH' e he
      (bijective_of_section f x hx hs hs' p ?_ e ?_ _)
    · rw [Equiv.apply_symm_apply]
      rfl
    · rw [toPath_app_obj₀Equiv_symm, he, Equiv.symm_apply_apply]
      refine congrArg _ (congrArg _ (Subtype.ext ?_))
      refine Eq.trans ?_ (Homotopy.precomp_h _ _).symm
      rw [Homotopy.mk'_h, comp_lift_assoc, whiskerRight_snd, whiskerRight_fst_assoc]

end arrowComma

end SSet

end
