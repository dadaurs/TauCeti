/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Filtered.Basic
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Cone
public import TauCeti.CategoryTheory.Sites.Descent.PreDescentData

/-!
# Effective descent along a cofiltered limit of covers

Let `F` be a pseudofunctor on a category `C` and let `f a : X a ⟶ S` be a finite family of
morphisms of inverse systems in `C` indexed by a cofiltered category `J`, with cones `cS` and
`cX a` over the systems and a compatible family `fc a` of morphisms between their points. In
applications the cones are limit cones, so that the family `fc` is the limit of the families
`(f a).app j`. We show that `F` has effective descent relative to `fc` as soon as the pairwise
fibre products of the systems `X a` over `S` carry cones whose points are the fibre products of
the points of the cones `cX a` over the point of `cS`, and

* `F` satisfies descent of morphisms relative to `fc`;
* every object of `F` over the point of `cX a` is isomorphic to the pullback of an object over
  a stage;
* morphisms of `F` over the points of the cones over the pairwise fibre products, between
  pullbacks of objects over a stage, come from a later stage;
* morphisms of `F` over a stage of `X a` or of a triple fibre product which agree over the
  point of the cone agree over a later stage;
* every stage is refined by a stage `k` such that descent data relative to the family
  `(f a).app k` are effective.

Indeed, a descent datum relative to `fc` then consists of objects and of transition morphisms
which come from a stage, the identity and cocycle laws hold at a later stage
(`CategoryTheory.Pseudofunctor.PreDescentData.IsCocycleOver.exists_stage`), and the object
obtained by descent at a stage where descent data are effective pulls back to an object over the
point of `cS` inducing the given descent datum. No continuity of `F` at the point of `cS` is
used. The passage to a stage is
`CategoryTheory.Pseudofunctor.exists_toDescentData_obj_iso_of_cones`.

The statements below take as data the inverse systems of pairwise fibre products
`P a b` and of objects `Z a b c` through which triples of maps to the `X a` over `S` factor,
with cones `cP a b` and `cZ a b c` over them, compatible with all the maps, the point of
`cP a b` being the fibre product of the points of `cX a` and `cX b` over the point of `cS`.
The last two statements are the special case where `C` has pullbacks, for the
canonical systems `pullback (f a) (f b)` and
`pullback (pullback.snd (f a) (f b)) (pullback.fst (f b) (f c))` and the cones
`CategoryTheory.Limits.conePullback` over them, whose points are the fibre products of the cone
points; they are limit cones when the cones `cS` and `cX a` are
(`CategoryTheory.Limits.isLimitConePullback`).

## Main results

* `CategoryTheory.Pseudofunctor.exists_pullHom_eq_of_cone`: morphisms of `F` over the point of a
  cone come from a stage, for pullbacks of objects along maps factoring through a stage.
* `CategoryTheory.Pseudofunctor.PreDescentData.IsCocycleOver.exists_stage`: transition morphisms
  which satisfy the laws of a descent datum over the cone points satisfy them over a stage.
* `CategoryTheory.Pseudofunctor.exists_toDescentData_obj_iso_of_cones`: a descent datum relative
  to `fc` whose objects come from a stage is that of the pullback of an object over a stage.
* `CategoryTheory.Pseudofunctor.essSurj_toDescentData_of_cones`: every descent datum relative to
  `fc` is effective.
* `CategoryTheory.Pseudofunctor.isStackFor_ofArrows_of_cones`: `F` has effective descent
  relative to `fc`.
* `CategoryTheory.Pseudofunctor.isStackFor_ofArrows_of_conePullback`: the same statement for the
  canonical systems of fibre products in a category with pullbacks.
* `CategoryTheory.Pseudofunctor.isStackFor_singleton_of_conePullback`: the case of a single
  morphism of inverse systems.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), proof of Theorem 4.1.
* The Stacks Project, Lemma 32.10.2 (01ZR).
-/

public section

universe w' w t v' v u' u

open CategoryTheory Limits Opposite

namespace CategoryTheory.Pseudofunctor

open LocallyDiscreteOpToCat

variable {C : Type u} [Category.{v} C] {F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v', u'}}
  {J : Type w} [Category.{w'} J]

/-- If every morphism between the pullbacks to the point of a cone of two objects over a stage
comes from a later stage, then so does every morphism between pullbacks of objects along maps
factoring through a stage. -/
lemma exists_pullHom_eq_of_cone {P : J ⥤ C} {cP : Cone P}
    (hex : ∀ (j : J) (M N : F.obj (.mk (op (P.obj j))))
      (α : (F.map (cP.π.app j).op.toLoc).toFunctor.obj M ⟶
        (F.map (cP.π.app j).op.toLoc).toFunctor.obj N),
      ∃ (j' : J) (g : j' ⟶ j) (β : (F.map (P.map g).op.toLoc).toFunctor.obj M ⟶
        (F.map (P.map g).op.toLoc).toFunctor.obj N),
        pullHom β (cP.π.app j') (cP.π.app j) (cP.π.app j) (cP.w g) (cP.w g) = α)
    ⦃X₁ X₂ : C⦄ (M₁ : F.obj (.mk (op X₁))) (M₂ : F.obj (.mk (op X₂))) (j₀ : J)
    (q₁ : P.obj j₀ ⟶ X₁) (q₂ : P.obj j₀ ⟶ X₂) (u₁ : cP.pt ⟶ X₁) (u₂ : cP.pt ⟶ X₂)
    (hu₁ : cP.π.app j₀ ≫ q₁ = u₁) (hu₂ : cP.π.app j₀ ≫ q₂ = u₂)
    (α : (F.map u₁.op.toLoc).toFunctor.obj M₁ ⟶ (F.map u₂.op.toLoc).toFunctor.obj M₂) :
    ∃ (j : J) (g : j ⟶ j₀) (β : (F.map (P.map g ≫ q₁).op.toLoc).toFunctor.obj M₁ ⟶
        (F.map (P.map g ≫ q₂).op.toLoc).toFunctor.obj M₂),
      pullHom β (cP.π.app j) u₁ u₂ (by rw [← hu₁, cP.w_assoc]) (by rw [← hu₂, cP.w_assoc]) =
        α := by
  obtain ⟨j, g, b, hb⟩ := hex j₀ ((F.map q₁.op.toLoc).toFunctor.obj M₁)
    ((F.map q₂.op.toLoc).toFunctor.obj M₂)
    ((F.mapComp' q₁.op.toLoc (cP.π.app j₀).op.toLoc u₁.op.toLoc
        (by rw [← hu₁, op_comp, Quiver.Hom.comp_toLoc])).inv.toNatTrans.app M₁ ≫ α ≫
      (F.mapComp' q₂.op.toLoc (cP.π.app j₀).op.toLoc u₂.op.toLoc
        (by rw [← hu₂, op_comp, Quiver.Hom.comp_toLoc])).hom.toNatTrans.app M₂)
  let β : (F.map (P.map g ≫ q₁).op.toLoc).toFunctor.obj M₁ ⟶
      (F.map (P.map g ≫ q₂).op.toLoc).toFunctor.obj M₂ :=
    (F.mapComp' q₁.op.toLoc (P.map g).op.toLoc (P.map g ≫ q₁).op.toLoc
        (by rw [op_comp, Quiver.Hom.comp_toLoc])).hom.toNatTrans.app M₁ ≫ b ≫
      (F.mapComp' q₂.op.toLoc (P.map g).op.toLoc (P.map g ≫ q₂).op.toLoc
        (by rw [op_comp, Quiver.Hom.comp_toLoc])).inv.toNatTrans.app M₂
  refine ⟨j, g, β, ?_⟩
  have h₁ : cP.π.app j ≫ P.map g ≫ q₁ = u₁ := by rw [← hu₁, cP.w_assoc]
  have h₂ : cP.π.app j ≫ P.map g ≫ q₂ = u₂ := by rw [← hu₂, cP.w_assoc]
  rw [pullHom_comp _ _ (cP.π.app j) u₁ (cP.π.app j₀) u₂ h₁ (cP.w g) h₂,
    pullHom_comp _ _ (cP.π.app j) (cP.π.app j₀) (cP.π.app j₀) u₂ (cP.w g) (cP.w g) h₂,
    pullHom_mapComp'_hom, pullHom_mapComp'_inv, hb]
  · simp only [Category.assoc, Cat.Hom.hom_inv_id_toNatTrans_app_assoc,
      Cat.Hom.hom_inv_id_toNatTrans_app, Category.comp_id]
  all_goals rfl

variable [IsCofiltered J] {ι : Type t} [Finite ι]

section Cones

variable {S : J ⥤ C} {cS : Cone S} {X : ι → J ⥤ C} {cX : ∀ a, Cone (X a)}
  (f : ∀ a, X a ⟶ S) (fc : ∀ a, (cX a).pt ⟶ cS.pt)
  (hf : ∀ a j, (cX a).π.app j ≫ (f a).app j = fc a ≫ cS.π.app j)
  {P : ι → ι → J ⥤ C} {cP : ∀ a b, Cone (P a b)}
  (p₁ : ∀ a b, P a b ⟶ X a) (p₂ : ∀ a b, P a b ⟶ X b)
  (hP : ∀ a b j, IsPullback ((p₁ a b).app j) ((p₂ a b).app j) ((f a).app j) ((f b).app j))
  (p₁c : ∀ a b, (cP a b).pt ⟶ (cX a).pt) (p₂c : ∀ a b, (cP a b).pt ⟶ (cX b).pt)
  (hPc : ∀ a b, IsPullback (p₁c a b) (p₂c a b) (fc a) (fc b))
  (hp₁ : ∀ a b j, (cP a b).π.app j ≫ (p₁ a b).app j = p₁c a b ≫ (cX a).π.app j)
  (hp₂ : ∀ a b j, (cP a b).π.app j ≫ (p₂ a b).app j = p₂c a b ≫ (cX b).π.app j)
  {Z : ι → ι → ι → J ⥤ C} {cZ : ∀ a b c, Cone (Z a b c)}
  (z₁ : ∀ a b c, Z a b c ⟶ X a) (z₂ : ∀ a b c, Z a b c ⟶ X b) (z₃ : ∀ a b c, Z a b c ⟶ X c)
  (hz₁₂ : ∀ a b c j, (z₁ a b c).app j ≫ (f a).app j = (z₂ a b c).app j ≫ (f b).app j)
  (hz₂₃ : ∀ a b c j, (z₂ a b c).app j ≫ (f b).app j = (z₃ a b c).app j ≫ (f c).app j)
  (hZ : ∀ a b c j ⦃Y : C⦄ (y₁ : Y ⟶ (X a).obj j) (y₂ : Y ⟶ (X b).obj j)
    (y₃ : Y ⟶ (X c).obj j), y₁ ≫ (f a).app j = y₂ ≫ (f b).app j →
    y₂ ≫ (f b).app j = y₃ ≫ (f c).app j → ∃ φ : Y ⟶ (Z a b c).obj j,
      φ ≫ (z₁ a b c).app j = y₁ ∧ φ ≫ (z₂ a b c).app j = y₂ ∧ φ ≫ (z₃ a b c).app j = y₃)
  (z₁c : ∀ a b c, (cZ a b c).pt ⟶ (cX a).pt) (z₂c : ∀ a b c, (cZ a b c).pt ⟶ (cX b).pt)
  (z₃c : ∀ a b c, (cZ a b c).pt ⟶ (cX c).pt)
  (hz₁₂c : ∀ a b c, z₁c a b c ≫ fc a = z₂c a b c ≫ fc b)
  (hz₂₃c : ∀ a b c, z₂c a b c ≫ fc b = z₃c a b c ≫ fc c)
  (hz₁ : ∀ a b c j, (cZ a b c).π.app j ≫ (z₁ a b c).app j = z₁c a b c ≫ (cX a).π.app j)
  (hz₂ : ∀ a b c j, (cZ a b c).π.app j ≫ (z₂ a b c).app j = z₂c a b c ≫ (cX b).π.app j)
  (hz₃ : ∀ a b c j, (cZ a b c).π.app j ≫ (z₃ a b c).app j = z₃c a b c ≫ (cX c).π.app j)
  (hobj : ∀ a (M : F.obj (.mk (op (cX a).pt))),
    ∃ (j : J) (N : F.obj (.mk (op ((X a).obj j)))),
      Nonempty (M ≅ (F.map ((cX a).π.app j).op.toLoc).toFunctor.obj N))
  (hexP : ∀ a b (j : J) (M N : F.obj (.mk (op ((P a b).obj j))))
    (α : (F.map ((cP a b).π.app j).op.toLoc).toFunctor.obj M ⟶
      (F.map ((cP a b).π.app j).op.toLoc).toFunctor.obj N),
    ∃ (j' : J) (g : j' ⟶ j) (β : (F.map ((P a b).map g).op.toLoc).toFunctor.obj M ⟶
      (F.map ((P a b).map g).op.toLoc).toFunctor.obj N),
      pullHom β ((cP a b).π.app j') ((cP a b).π.app j) ((cP a b).π.app j) ((cP a b).w g)
        ((cP a b).w g) = α)
  (heqX : ∀ a (j : J) (M N : F.obj (.mk (op ((X a).obj j)))) (φ ψ : M ⟶ N),
    (F.map ((cX a).π.app j).op.toLoc).toFunctor.map φ =
      (F.map ((cX a).π.app j).op.toLoc).toFunctor.map ψ →
    ∃ (j' : J) (g : j' ⟶ j), (F.map ((X a).map g).op.toLoc).toFunctor.map φ =
      (F.map ((X a).map g).op.toLoc).toFunctor.map ψ)
  (heqZ : ∀ a b c (j : J) (M N : F.obj (.mk (op ((Z a b c).obj j)))) (φ ψ : M ⟶ N),
    (F.map ((cZ a b c).π.app j).op.toLoc).toFunctor.map φ =
      (F.map ((cZ a b c).π.app j).op.toLoc).toFunctor.map ψ →
    ∃ (j' : J) (g : j' ⟶ j), (F.map ((Z a b c).map g).op.toLoc).toFunctor.map φ =
      (F.map ((Z a b c).map g).op.toLoc).toFunctor.map ψ)
  (heff : ∀ j : J, ∃ (k : J) (_ : k ⟶ j), (F.toDescentData fun a ↦ (f a).app k).EssSurj)

section Transition

variable (DE : F.DescentData fc) {j₀ : J} {N : ∀ a, F.obj (.mk (op ((X a).obj j₀)))}
  (e : ∀ a, DE.obj a ≅ (F.map ((cX a).π.app j₀).op.toLoc).toFunctor.obj (N a))

/-- The transition morphisms of a descent datum `DE` for the family of the cone points, on the
fibre products of the cone points, read between the pullbacks of the objects `N a` over the
stage `j₀`. -/
private noncomputable def transitionHom (a b : ι) :
    (F.map (p₁c a b ≫ (cX a).π.app j₀).op.toLoc).toFunctor.obj (N a) ⟶
      (F.map (p₂c a b ≫ (cX b).π.app j₀).op.toLoc).toFunctor.obj (N b) :=
  (F.mapComp' ((cX a).π.app j₀).op.toLoc (p₁c a b).op.toLoc (p₁c a b ≫ (cX a).π.app j₀).op.toLoc
      (by rw [op_comp, Quiver.Hom.comp_toLoc])).hom.toNatTrans.app (N a) ≫
    (F.map (p₁c a b).op.toLoc).toFunctor.map (e a).inv ≫
    DE.hom (p₁c a b ≫ fc a) (p₁c a b) (p₂c a b) rfl (hPc a b).w.symm ≫
    (F.map (p₂c a b).op.toLoc).toFunctor.map (e b).hom ≫
    (F.mapComp' ((cX b).π.app j₀).op.toLoc (p₂c a b).op.toLoc
      (p₂c a b ≫ (cX b).π.app j₀).op.toLoc
      (by rw [op_comp, Quiver.Hom.comp_toLoc])).inv.toNatTrans.app (N b)

omit [IsCofiltered J] [Finite ι] in
/-- If transition morphisms at a stage `j` induce those of a descent datum `DE` on the fibre
products of the cone points, then their base change to the cone points is intertwined with the
transition morphisms of `DE`. -/
private lemma map_hom_comp_baseChangeHom {j : J} (u : j ⟶ j₀)
    {hom : ∀ a b, (F.map ((p₁ a b).app j ≫ (X a).map u).op.toLoc).toFunctor.obj (N a) ⟶
      (F.map ((p₂ a b).app j ≫ (X b).map u).op.toLoc).toFunctor.obj (N b)}
    (hhom : ∀ a b, pullHom (hom a b) ((cP a b).π.app j) (p₁c a b ≫ (cX a).π.app j₀)
      (p₂c a b ≫ (cX b).π.app j₀) (by rw [reassoc_of% hp₁, (cX a).w])
      (by rw [reassoc_of% hp₂, (cX b).w]) = transitionHom fc p₁c p₂c hPc DE e a b)
    (a b : ι) :
    (F.map (p₁c a b).op.toLoc).toFunctor.map (e a).hom ≫
      PreDescentData.baseChangeHom (fun a b ↦ hP a b j) hom (fun a ↦ hf a j)
        (fun a ↦ (cX a).w u) (p₁c a b ≫ fc a) (p₁c a b) (p₂c a b) rfl (hPc a b).w.symm =
      DE.hom (p₁c a b ≫ fc a) (p₁c a b) (p₂c a b) rfl (hPc a b).w.symm ≫
        (F.map (p₂c a b).op.toLoc).toFunctor.map (e b).hom := by
  rw [PreDescentData.baseChangeHom_eq _ hom _ _ _ _ _ rfl (hPc a b).w.symm _
      (p₁c a b ≫ (cX a).π.app j) (p₂c a b ≫ (cX b).π.app j) (p₁c a b ≫ (cX a).π.app j₀)
      (p₂c a b ≫ (cX b).π.app j₀) rfl rfl rfl rfl rfl,
    PreDescentData.restrict_eq_pullHom _ hom _ _ _ _ _ _ _ _ _ ((cP a b).π.app j)
      (hp₁ a b j) (hp₂ a b j), hhom a b]
  simp only [transitionHom, Category.assoc, Cat.Hom.inv_hom_id_toNatTrans_app_assoc,
    Cat.Hom.inv_hom_id_toNatTrans_app, Iso.hom_inv_id_map_assoc]
  exact congrArg (_ ≫ ·) (Category.comp_id _)

end Transition

include hexP in
/-- Finitely many morphisms over the fibre products of the cone points, between pullbacks of
objects over the stage `j₀`, come from one common stage. -/
private lemma exists_stage_pullHom_eq {j₀ : J} (N : ∀ a, F.obj (.mk (op ((X a).obj j₀))))
    (α : ∀ a b, (F.map (p₁c a b ≫ (cX a).π.app j₀).op.toLoc).toFunctor.obj (N a) ⟶
      (F.map (p₂c a b ≫ (cX b).π.app j₀).op.toLoc).toFunctor.obj (N b)) :
    ∃ (j : J) (u : j ⟶ j₀)
      (hom : ∀ a b, (F.map ((p₁ a b).app j ≫ (X a).map u).op.toLoc).toFunctor.obj (N a) ⟶
        (F.map ((p₂ a b).app j ≫ (X b).map u).op.toLoc).toFunctor.obj (N b)),
      ∀ a b, pullHom (hom a b) ((cP a b).π.app j) (p₁c a b ≫ (cX a).π.app j₀)
        (p₂c a b ≫ (cX b).π.app j₀) (by rw [reassoc_of% hp₁, (cX a).w])
        (by rw [reassoc_of% hp₂, (cX b).w]) = α a b := by
  have key (x : ι × ι) := exists_pullHom_eq_of_cone (hexP x.1 x.2) (N x.1) (N x.2) j₀
    ((p₁ x.1 x.2).app j₀) ((p₂ x.1 x.2).app j₀) _ _ (hp₁ x.1 x.2 j₀) (hp₂ x.1 x.2 j₀)
    (α x.1 x.2)
  choose jx gx β hβ using key
  obtain ⟨j, u, g', hg'⟩ := IsCofiltered.wideCospan gx
  have hu₁ (a b : ι) : (P a b).map (g' (a, b)) ≫ (P a b).map (gx (a, b)) ≫ (p₁ a b).app j₀ =
      (p₁ a b).app j ≫ (X a).map u := by
    rw [← Functor.map_comp_assoc, hg', (p₁ a b).naturality]
  have hu₂ (a b : ι) : (P a b).map (g' (a, b)) ≫ (P a b).map (gx (a, b)) ≫ (p₂ a b).app j₀ =
      (p₂ a b).app j ≫ (X b).map u := by
    rw [← Functor.map_comp_assoc, hg', (p₂ a b).naturality]
  refine ⟨j, u, fun a b ↦ pullHom (β (a, b)) ((P a b).map (g' (a, b))) _ _ (hu₁ a b) (hu₂ a b),
    fun a b ↦ ?_⟩
  rw [← hβ (a, b)]
  exact (pullHom_pullHom (β (a, b)) ((P a b).map (g' (a, b))) _ _ ((cP a b).π.app j) _ _
    (hu₁ a b) (hu₂ a b) _ _).trans (pullHom_congr _ ((cP a b).w (g' (a, b))) _ _ _ _)

include hz₁₂ hz₂₃ hZ hz₁₂c hz₂₃c hz₁ hz₂ hz₃ heqX heqZ in
/-- **The laws of a descent datum over the limit of an inverse system hold at a stage.** If
transition morphisms at a stage `j` of a finite family `f a : X a ⟶ S` of morphisms of inverse
systems satisfy the laws of a descent datum over the cone points, and morphisms of `F` over a
stage of `X a` or of the triple overlaps `Z a b c` which agree over the cone points agree at a
later stage, then the transition morphisms satisfy these laws over all sufficiently late
stages. -/
lemma PreDescentData.IsCocycleOver.exists_stage {j : J} {X₀ : ι → C}
    {t : ∀ a, (X a).obj j ⟶ X₀ a} {obj : ∀ a, F.obj (.mk (op (X₀ a)))}
    {hom : ∀ a b, (F.map ((p₁ a b).app j ≫ t a).op.toLoc).toFunctor.obj (obj a) ⟶
      (F.map ((p₂ a b).app j ≫ t b).op.toLoc).toFunctor.obj (obj b)}
    (hc : IsCocycleOver (fun a b ↦ hP a b j) hom fun a ↦ hf a j) :
    ∃ (k₀ : J) (v₀ : k₀ ⟶ j), ∀ ⦃k : J⦄ (n : k ⟶ k₀), IsCocycleOver (fun a b ↦ hP a b j) hom
      (p := S.map (n ≫ v₀)) fun a ↦ (f a).naturality (n ≫ v₀) := by
  -- The laws are equalities of morphisms over the stage `j`, which hold at later stages.
  have keyX (a : ι) := heqX a j _ _ _ _ (hc.map_restrict_self_eq a)
  have keyZ (x : ι × ι × ι) := heqZ x.1 x.2.1 x.2.2 j _ _ _ _
    (hc.map_restrict_comp_eq ((z₁ x.1 x.2.1 x.2.2).app j ≫ (f x.1).app j)
      ((z₁ x.1 x.2.1 x.2.2).app j) ((z₂ x.1 x.2.1 x.2.2).app j) ((z₃ x.1 x.2.1 x.2.2).app j) rfl
      (hz₁₂ x.1 x.2.1 x.2.2 j).symm
      ((hz₂₃ x.1 x.2.1 x.2.2 j).symm.trans (hz₁₂ x.1 x.2.1 x.2.2 j).symm) _ _ _ rfl rfl rfl
      ((cZ x.1 x.2.1 x.2.2).π.app j) (z₁c x.1 x.2.1 x.2.2 ≫ fc x.1) (z₁c x.1 x.2.1 x.2.2)
      (z₂c x.1 x.2.1 x.2.2) (z₃c x.1 x.2.1 x.2.2) rfl (hz₁₂c x.1 x.2.1 x.2.2).symm
      ((hz₂₃c x.1 x.2.1 x.2.2).symm.trans (hz₁₂c x.1 x.2.1 x.2.2).symm)
      (hz₁ x.1 x.2.1 x.2.2 j).symm (hz₂ x.1 x.2.1 x.2.2 j).symm (hz₃ x.1 x.2.1 x.2.2 j).symm)
  choose kX gX hgX using keyX
  choose kZ gZ hgZ using keyZ
  obtain ⟨k₁, v₁, m₁, hm₁⟩ := IsCofiltered.wideCospan gX
  obtain ⟨k₂, v₂, m₂, hm₂⟩ := IsCofiltered.wideCospan gZ
  obtain ⟨k₀, n₁, n₂, hn⟩ := IsCofiltered.cospan v₁ v₂
  refine ⟨k₀, n₁ ≫ v₁, fun k n ↦ ?_⟩
  have hvX (a : ι) : (n ≫ n₁ ≫ m₁ a) ≫ gX a = n ≫ n₁ ≫ v₁ := by simp only [Category.assoc, hm₁]
  have hvZ (x : ι × ι × ι) : (n ≫ n₂ ≫ m₂ x) ≫ gZ x = n ≫ n₁ ≫ v₁ := by
    simp only [Category.assoc, hm₂, hn]
  exact isCocycleOver_of_map_eq _ hom _
    (fun a ↦ map_eq_map_of_comp _ _ ((X a).map (gX a)) ((X a).map (n ≫ n₁ ≫ m₁ a))
      ((X a).map (n ≫ n₁ ≫ v₁)) (by rw [← Functor.map_comp, hvX]) (hgX a))
    (fun a b c ↦ (z₁ a b c).app j ≫ (f a).app j) (fun a b c ↦ (z₁ a b c).app j)
    (fun a b c ↦ (z₂ a b c).app j) (fun a b c ↦ (z₃ a b c).app j) (fun _ _ _ ↦ rfl)
    (fun a b c ↦ (hz₁₂ a b c j).symm)
    (fun a b c ↦ (hz₂₃ a b c j).symm.trans (hz₁₂ a b c j).symm)
    (fun a b c ↦ (Z a b c).map (n ≫ n₁ ≫ v₁)) (fun a b c ↦ (z₁ a b c).app k)
    (fun a b c ↦ (z₂ a b c).app k) (fun a b c ↦ (z₃ a b c).app k)
    (fun a b c ↦ ((z₁ a b c).naturality _).symm) (fun a b c ↦ ((z₂ a b c).naturality _).symm)
    (fun a b c ↦ ((z₃ a b c).naturality _).symm)
    (fun Y q' a b c y₁ y₂ y₃ h₁ h₂ h₃ ↦ hZ a b c k y₁ y₂ y₃ (h₁.trans h₂.symm)
      (h₂.trans h₃.symm))
    (fun a b c ↦ map_eq_map_of_comp _ _ ((Z a b c).map (gZ (a, b, c)))
      ((Z a b c).map (n ≫ n₂ ≫ m₂ (a, b, c))) ((Z a b c).map (n ≫ n₁ ≫ v₁))
      (by rw [← Functor.map_comp, hvZ]) (hgZ (a, b, c)))

include hf hP hPc hp₁ hp₂ hz₁₂ hz₂₃ hZ hz₁₂c hz₂₃c hz₁ hz₂ hz₃ hexP heqX heqZ heff

/-- **Descent data over the limit of an inverse system come from a stage.** Let `f a : X a ⟶ S`
be a finite family of morphisms of inverse systems indexed by a cofiltered category `J`, with
pairwise fibre products `P a b` and objects `Z a b c` through which triples of maps to the
`X a` over `S` factor, and let `cS`, `cX a`, `cP a b`, `cZ a b c` be cones over these systems,
compatible with all the maps (in applications, the limit cones). Assume that

* morphisms of `F` between pullbacks to the point of `cP a b` of objects over a stage come
  from a later stage;
* morphisms of `F` over a stage of `X a` or of `Z a b c` whose pullbacks to the points of
  `cX a` or `cZ a b c` agree have equal pullbacks to a later stage;
* every stage is refined by a stage where descent data for the family `f a` are effective.

Then a descent datum `D` for the family `fc a` of the cone points, each of whose objects is
isomorphic to the pullback of an object over a stage of `X a`, is isomorphic to the descent
datum of the pullback of an object over a stage of `S`. -/
theorem exists_toDescentData_obj_iso_of_cones (DE : F.DescentData fc) (j₀ : J)
    (N : ∀ a, F.obj (.mk (op ((X a).obj j₀))))
    (e : ∀ a, DE.obj a ≅ (F.map ((cX a).π.app j₀).op.toLoc).toFunctor.obj (N a)) :
    ∃ (k : J) (M : F.obj (.mk (op (S.obj k)))),
      Nonempty ((F.toDescentData fc).obj ((F.map (cS.π.app k).op.toLoc).toFunctor.obj M) ≅
        DE) := by
  -- The transition morphisms of `DE` come from a stage `j`.
  obtain ⟨j, u, hom, hhom⟩ := exists_stage_pullHom_eq p₁ p₂ p₁c p₂c hp₁ hp₂ hexP N
    (transitionHom fc p₁c p₂c hPc DE e)
  have hcomm := PreDescentData.baseChangeHom_comm_of_isPullback (fun a b ↦ hP a b j) hom
    (fun a ↦ hf a j) (fun a ↦ (cX a).w u) DE e hPc
    (map_hom_comp_baseChangeHom f fc hf p₁ p₂ hP p₁c p₂c hPc hp₁ hp₂ DE e u hhom)
  -- There they satisfy the laws of a descent datum over the cone points, as they are the
  -- transition morphisms of `DE`. So they satisfy these laws over a later stage `k`.
  have hc := PreDescentData.isCocycleOver_of_iso _ hom _ _ DE e hcomm
  obtain ⟨k₀, v₀, hv₀⟩ := hc.exists_stage f fc hf p₁ p₂ hP z₁ z₂ z₃ hz₁₂ hz₂₃ hZ z₁c z₂c z₃c hz₁₂c
    hz₂₃c hz₁ hz₂ hz₃ heqX heqZ
  obtain ⟨k, n, _⟩ := heff k₀
  have hk := hv₀ n
  have htk (a : ι) : (X a).map (n ≫ v₀) ≫ (X a).map u = (X a).map ((n ≫ v₀) ≫ u) :=
    ((X a).map_comp _ u).symm
  -- Glue at the stage `k` and compare over the cone point.
  exact ⟨k, (F.toDescentData fun a ↦ (f a).app k).objPreimage (hk.descentData htk),
    ⟨((DescentData.toDescentDataCompPullFunctorIso F fun a ↦ hf a k).app _).symm ≪≫
      (DescentData.pullFunctor F fun a ↦ hf a k).mapIso
        ((F.toDescentData fun a ↦ (f a).app k).objObjPreimageIso _) ≪≫
      PreDescentData.IsCocycleOver.pullFunctorObjIso (fun a ↦ hf a k) hk hc htk
        (fun a ↦ (cX a).w u) (cS.w (n ≫ v₀)) (fun a ↦ (cX a).w (n ≫ v₀)) ≪≫
      (PreDescentData.IsCocycleOver.descentDataIso _ hc DE e hcomm).symm⟩⟩

include hobj


/-- **Descent data over the limit of an inverse system of covers are effective.** Let
`f a : X a ⟶ S` be a finite family of morphisms of inverse systems indexed by a cofiltered
category `J`, with pairwise fibre products `P a b` and objects `Z a b c` through which triples
of maps to the `X a` over `S` factor, and let `cS`, `cX a`, `cP a b`, `cZ a b c` be cones over
these systems, compatible with all the maps, the point of `cP a b` being the fibre product of
the points of `cX a` and `cX b` over the point of `cS` (in applications, the limit cones).
Assume that

* every object of `F` over the point of `cX a` is isomorphic to the pullback of an object over
  a stage;
* morphisms of `F` between pullbacks to the point of `cP a b` of objects over a stage come
  from a later stage;
* morphisms of `F` over a stage of `X a` or of `Z a b c` whose pullbacks to the points of
  `cX a` or `cZ a b c` agree have equal pullbacks to a later stage;
* every stage is refined by a stage where descent data for the family `f a` are effective.

Then every descent datum for the family `fc a` of the cone points is effective. -/
theorem essSurj_toDescentData_of_cones : (F.toDescentData fc).EssSurj where
  mem_essImage DE := by
    classical
    choose jo No eo using fun a ↦ hobj a (DE.obj a)
    cases nonempty_fintype ι
    -- The objects of the descent datum come from one common stage `j₀`.
    obtain ⟨j₀, hj₀⟩ := IsCofiltered.inf_objs_exists (Finset.univ.image jo)
    have g (a : ι) : j₀ ⟶ jo a := (hj₀ (Finset.mem_image_of_mem _ (Finset.mem_univ a))).some
    obtain ⟨k, M, ⟨iso⟩⟩ := exists_toDescentData_obj_iso_of_cones f fc hf p₁ p₂ hP p₁c p₂c hPc
      hp₁ hp₂ z₁ z₂ z₃ hz₁₂ hz₂₃ hZ z₁c z₂c z₃c hz₁₂c hz₂₃c hz₁ hz₂ hz₃ hexP heqX heqZ heff DE j₀
      (fun a ↦ (F.map ((X a).map (g a)).op.toLoc).toFunctor.obj (No a))
      (fun a ↦ (eo a).some ≪≫ (Cat.Hom.toNatIso (F.mapComp' ((X a).map (g a)).op.toLoc
        ((cX a).π.app j₀).op.toLoc ((cX a).π.app (jo a)).op.toLoc
        (by rw [← (cX a).w (g a), op_comp, Quiver.Hom.comp_toLoc]))).app (No a))
    exact ⟨_, ⟨iso⟩⟩

/-- **Effective descent along the limit of an inverse system of covers.** In the situation of
`CategoryTheory.Pseudofunctor.essSurj_toDescentData_of_cones`, if `F` satisfies descent of
morphisms relative to the family `fc a` of the cone points, then it has effective descent
relative to this family. -/
theorem isStackFor_ofArrows_of_cones (hpre : F.IsPrestackFor (Presieve.ofArrows _ fc)) :
    F.IsStackFor (Presieve.ofArrows _ fc) := by
  have := essSurj_toDescentData_of_cones f fc hf p₁ p₂ hP p₁c p₂c hPc hp₁ hp₂ z₁ z₂ z₃ hz₁₂ hz₂₃
    hZ z₁c z₂c z₃c hz₁₂c hz₂₃c hz₁ hz₂ hz₃ hobj hexP heqX heqZ heff
  obtain ⟨hff⟩ := (F.isPrestackFor_ofArrows_iff fc).1 hpre
  have := hff.full
  have := hff.faithful
  exact (F.isStackFor_ofArrows_iff fc).2 { }

end Cones

/-! ### The canonical systems of fibre products -/

section Pullback

variable [HasPullbacks C] {S : J ⥤ C} {cS : Cone S}

/-- **Effective descent along the limit of an inverse system of covers**, in a category with
pullbacks. Let `f a : X a ⟶ S` be a finite family of morphisms of inverse systems indexed by a
cofiltered category `J`, and let `cS` and `cX a` be cones over these systems, compatible with a
family `fc a` of morphisms between their points (in applications, the limit cones). The fibre
products `pullback (f a) (f b)` and `pullback (pullback.snd (f a) (f b)) (pullback.fst (f b) (f c))`
of the systems carry the cones `CategoryTheory.Limits.conePullback`, whose points are the fibre
products of the points. Assume that

* `F` satisfies descent of morphisms relative to the family `fc a`;
* every object of `F` over the point of `cX a` is isomorphic to the pullback of an object over
  a stage;
* morphisms of `F` between pullbacks to the fibre product of the points of `cX a` and `cX b` of
  objects over a stage come from a later stage;
* morphisms of `F` over a stage of `X a` or of a triple fibre product whose pullbacks to the
  points of the cones agree have equal pullbacks to a later stage;
* every stage is refined by a stage where descent data for the family `f a` are effective.

Then `F` has effective descent relative to the family `fc a`. -/
theorem isStackFor_ofArrows_of_conePullback {X : ι → J ⥤ C} {cX : ∀ a, Cone (X a)}
    (f : ∀ a, X a ⟶ S) (fc : ∀ a, (cX a).pt ⟶ cS.pt)
    (hf : ∀ a j, (cX a).π.app j ≫ (f a).app j = fc a ≫ cS.π.app j)
    (hpre : F.IsPrestackFor (Presieve.ofArrows _ fc))
    (hobj : ∀ a (M : F.obj (.mk (op (cX a).pt))),
      ∃ (j : J) (N : F.obj (.mk (op ((X a).obj j)))),
        Nonempty (M ≅ (F.map ((cX a).π.app j).op.toLoc).toFunctor.obj N))
    (hexP : ∀ a b (j : J) (M N : F.obj (.mk (op ((pullback (f a) (f b)).obj j))))
      (α : (F.map ((conePullback (hf a) (hf b)).π.app j).op.toLoc).toFunctor.obj M ⟶
        (F.map ((conePullback (hf a) (hf b)).π.app j).op.toLoc).toFunctor.obj N),
      ∃ (j' : J) (g : j' ⟶ j)
        (β : (F.map ((pullback (f a) (f b)).map g).op.toLoc).toFunctor.obj M ⟶
          (F.map ((pullback (f a) (f b)).map g).op.toLoc).toFunctor.obj N),
        pullHom β ((conePullback (hf a) (hf b)).π.app j') ((conePullback (hf a) (hf b)).π.app j)
          ((conePullback (hf a) (hf b)).π.app j) ((conePullback (hf a) (hf b)).w g)
          ((conePullback (hf a) (hf b)).w g) = α)
    (heqX : ∀ a (j : J) (M N : F.obj (.mk (op ((X a).obj j)))) (φ ψ : M ⟶ N),
      (F.map ((cX a).π.app j).op.toLoc).toFunctor.map φ =
        (F.map ((cX a).π.app j).op.toLoc).toFunctor.map ψ →
      ∃ (j' : J) (g : j' ⟶ j), (F.map ((X a).map g).op.toLoc).toFunctor.map φ =
        (F.map ((X a).map g).op.toLoc).toFunctor.map ψ)
    (heqZ : ∀ a b c (j : J)
      (M N : F.obj (.mk (op ((pullback (pullback.snd (f a) (f b))
        (pullback.fst (f b) (f c))).obj j)))) (φ ψ : M ⟶ N),
      (F.map ((conePullback (conePullback_π_app_snd (hf a) (hf b))
          (conePullback_π_app_fst (hf b) (hf c))).π.app j).op.toLoc).toFunctor.map φ =
        (F.map ((conePullback (conePullback_π_app_snd (hf a) (hf b))
          (conePullback_π_app_fst (hf b) (hf c))).π.app j).op.toLoc).toFunctor.map ψ →
      ∃ (j' : J) (g : j' ⟶ j),
        (F.map ((pullback (pullback.snd (f a) (f b))
          (pullback.fst (f b) (f c))).map g).op.toLoc).toFunctor.map φ =
        (F.map ((pullback (pullback.snd (f a) (f b))
          (pullback.fst (f b) (f c))).map g).op.toLoc).toFunctor.map ψ)
    (heff : ∀ j : J, ∃ (k : J) (_ : k ⟶ j), (F.toDescentData fun a ↦ (f a).app k).EssSurj) :
    F.IsStackFor (Presieve.ofArrows _ fc) := by
  have hc (a b : ι) (j : J) : (pullback.fst (f a) (f b)).app j ≫ (f a).app j =
      (pullback.snd (f a) (f b)).app j ≫ (f b).app j := ((IsPullback.of_hasPullback _ _).app j).w
  have hc' (a b c : ι) (j : J) :
      (pullback.fst (pullback.snd (f a) (f b)) (pullback.fst (f b) (f c))).app j ≫
        (pullback.snd (f a) (f b)).app j =
      (pullback.snd (pullback.snd (f a) (f b)) (pullback.fst (f b) (f c))).app j ≫
        (pullback.fst (f b) (f c)).app j := ((IsPullback.of_hasPullback _ _).app j).w
  exact isStackFor_ofArrows_of_cones f fc hf
    (P := fun a b ↦ pullback (f a) (f b)) (cP := fun a b ↦ conePullback (hf a) (hf b))
    (fun a b ↦ pullback.fst (f a) (f b)) (fun a b ↦ pullback.snd (f a) (f b))
    (fun a b j ↦ (IsPullback.of_hasPullback _ _).app j)
    (fun a b ↦ pullback.fst (fc a) (fc b)) (fun a b ↦ pullback.snd (fc a) (fc b))
    (fun a b ↦ IsPullback.of_hasPullback _ _)
    (fun a b j ↦ conePullback_π_app_fst _ _ j) (fun a b j ↦ conePullback_π_app_snd _ _ j)
    (Z := fun a b c ↦ pullback (pullback.snd (f a) (f b)) (pullback.fst (f b) (f c)))
    (cZ := fun a b c ↦ conePullback (conePullback_π_app_snd (hf a) (hf b))
      (conePullback_π_app_fst (hf b) (hf c)))
    (fun a b c ↦ pullback.fst _ _ ≫ pullback.fst (f a) (f b))
    (fun a b c ↦ pullback.fst _ _ ≫ pullback.snd (f a) (f b))
    (fun a b c ↦ pullback.snd _ _ ≫ pullback.snd (f b) (f c))
    (fun a b c j ↦ by simp only [NatTrans.comp_app, Category.assoc, hc])
    (fun a b c j ↦ by
      simp only [NatTrans.comp_app, Category.assoc, ← hc b c, reassoc_of% hc' a b c j])
    (fun a b c j Y y₁ y₂ y₃ h₁₂ h₂₃ ↦ by
      refine ⟨((IsPullback.of_hasPullback (pullback.snd (f a) (f b))
        (pullback.fst (f b) (f c))).app j).lift
        (((IsPullback.of_hasPullback (f a) (f b)).app j).lift y₁ y₂ h₁₂)
        (((IsPullback.of_hasPullback (f b) (f c)).app j).lift y₂ y₃ h₂₃)
        (by rw [IsPullback.lift_snd, IsPullback.lift_fst]), ?_, ?_, ?_⟩ <;>
      simp only [NatTrans.comp_app, IsPullback.lift_fst_assoc, IsPullback.lift_snd_assoc,
        IsPullback.lift_fst, IsPullback.lift_snd])
    (fun a b c ↦ pullback.fst _ _ ≫ pullback.fst (fc a) (fc b))
    (fun a b c ↦ pullback.fst _ _ ≫ pullback.snd (fc a) (fc b))
    (fun a b c ↦ pullback.snd _ _ ≫ pullback.snd (fc b) (fc c))
    (fun a b c ↦ by rw [Category.assoc, Category.assoc, pullback.condition])
    (fun a b c ↦ by
      rw [Category.assoc, Category.assoc, ← pullback.condition (f := fc b) (g := fc c),
        pullback.condition_assoc])
    (fun a b c j ↦ by
      rw [NatTrans.comp_app, ← Category.assoc, conePullback_π_app_fst, Category.assoc,
        conePullback_π_app_fst, Category.assoc])
    (fun a b c j ↦ by
      rw [NatTrans.comp_app, ← Category.assoc, conePullback_π_app_fst, Category.assoc,
        conePullback_π_app_snd, Category.assoc])
    (fun a b c j ↦ by
      rw [NatTrans.comp_app, ← Category.assoc, conePullback_π_app_snd, Category.assoc,
        conePullback_π_app_snd, Category.assoc])
    hobj hexP heqX heqZ heff hpre

omit [Finite ι] in
/-- **Effective descent along the limit of an inverse system of covers**, for a single morphism
`f : X ⟶ S` of inverse systems in a category with pullbacks: the case of a one-member family of
`CategoryTheory.Pseudofunctor.isStackFor_ofArrows_of_conePullback`. -/
theorem isStackFor_singleton_of_conePullback {X : J ⥤ C} {cX : Cone X} (f : X ⟶ S)
    (fc : cX.pt ⟶ cS.pt) (hf : ∀ j, cX.π.app j ≫ f.app j = fc ≫ cS.π.app j)
    (hpre : F.IsPrestackFor (Presieve.singleton fc))
    (hobj : ∀ M : F.obj (.mk (op cX.pt)), ∃ (j : J) (N : F.obj (.mk (op (X.obj j)))),
      Nonempty (M ≅ (F.map (cX.π.app j).op.toLoc).toFunctor.obj N))
    (hexP : ∀ (j : J) (M N : F.obj (.mk (op ((pullback f f).obj j))))
      (α : (F.map ((conePullback hf hf).π.app j).op.toLoc).toFunctor.obj M ⟶
        (F.map ((conePullback hf hf).π.app j).op.toLoc).toFunctor.obj N),
      ∃ (j' : J) (g : j' ⟶ j) (β : (F.map ((pullback f f).map g).op.toLoc).toFunctor.obj M ⟶
          (F.map ((pullback f f).map g).op.toLoc).toFunctor.obj N),
        pullHom β ((conePullback hf hf).π.app j') ((conePullback hf hf).π.app j)
          ((conePullback hf hf).π.app j) ((conePullback hf hf).w g)
          ((conePullback hf hf).w g) = α)
    (heqX : ∀ (j : J) (M N : F.obj (.mk (op (X.obj j)))) (φ ψ : M ⟶ N),
      (F.map (cX.π.app j).op.toLoc).toFunctor.map φ =
        (F.map (cX.π.app j).op.toLoc).toFunctor.map ψ →
      ∃ (j' : J) (g : j' ⟶ j), (F.map (X.map g).op.toLoc).toFunctor.map φ =
        (F.map (X.map g).op.toLoc).toFunctor.map ψ)
    (heqZ : ∀ (j : J)
      (M N : F.obj (.mk (op ((pullback (pullback.snd f f) (pullback.fst f f)).obj j))))
      (φ ψ : M ⟶ N),
      (F.map ((conePullback (conePullback_π_app_snd hf hf)
          (conePullback_π_app_fst hf hf)).π.app j).op.toLoc).toFunctor.map φ =
        (F.map ((conePullback (conePullback_π_app_snd hf hf)
          (conePullback_π_app_fst hf hf)).π.app j).op.toLoc).toFunctor.map ψ →
      ∃ (j' : J) (g : j' ⟶ j),
        (F.map ((pullback (pullback.snd f f) (pullback.fst f f)).map g).op.toLoc).toFunctor.map
            φ =
          (F.map ((pullback (pullback.snd f f) (pullback.fst f f)).map g).op.toLoc).toFunctor.map
            ψ)
    (heff : ∀ j : J, ∃ (k : J) (_ : k ⟶ j), F.IsStackFor (Presieve.singleton (f.app k))) :
    F.IsStackFor (Presieve.singleton fc) := by
  rw [← Presieve.ofArrows_pUnit.{0}] at hpre ⊢
  refine isStackFor_ofArrows_of_conePullback (fun _ : PUnit.{1} ↦ f) (fun _ ↦ fc) (fun _ ↦ hf)
    hpre (fun _ ↦ hobj) (fun _ _ ↦ hexP) (fun _ ↦ heqX) (fun _ _ _ ↦ heqZ) fun j ↦ ?_
  obtain ⟨k, g, hk⟩ := heff j
  rw [← Presieve.ofArrows_pUnit.{0}, isStackFor_ofArrows_iff] at hk
  exact ⟨k, g, inferInstance⟩

end Pullback

end CategoryTheory.Pseudofunctor
