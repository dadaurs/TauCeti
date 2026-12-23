/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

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
which come from a stage, the identity and cocycle laws hold at a later stage, and the object
obtained by descent at a stage where descent data are effective pulls back to an object over the
point of `cS` inducing the given descent datum. No continuity of `F` at the point of `cS` is
used. The passage to a stage is
`CategoryTheory.Pseudofunctor.exists_toDescentData_obj_iso_of_cones`.

The first two statements below take as data the inverse systems of pairwise fibre products
`P a b` and of objects `Z a b c` through which triples of maps to the `X a` over `S` factor,
with cones `cP a b` and `cZ a b c` over them, compatible with all the maps, the point of
`cP a b` being the fibre product of the points of `cX a` and `cX b` over the point of `cS`.
The last two are the special case where `C` has pullbacks, for the
canonical systems `pullback (f a) (f b)` and
`pullback (pullback.snd (f a) (f b)) (pullback.fst (f b) (f c))` and the cones
`CategoryTheory.Limits.conePullback` over them, whose points are the fibre products of the cone
points; they are limit cones when the cones `cS` and `cX a` are
(`CategoryTheory.Limits.isLimitConePullback`).

## Main results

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
  {J : Type w} [Category.{w'} J] [IsCofiltered J] {ι : Type t} [Finite ι]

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

include hf hP hPc hp₁ hp₂ hz₁₂ hz₂₃ hZ hz₁₂c hz₂₃c hz₁ hz₂ hz₃ hobj hexP heqX heqZ heff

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
