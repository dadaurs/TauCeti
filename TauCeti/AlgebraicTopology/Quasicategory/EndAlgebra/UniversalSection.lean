/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.LeftComma.SectionUniversal
public import TauCeti.AlgebraicTopology.Quasicategory.LiftOver
public import TauCeti.AlgebraicTopology.Quasicategory.SectionCategory

/-!
# Universal morphisms of sections

Let `f : Y ⟶ X` be a transformation of strict diagrams of quasicategories on `I`. A morphism
`ε : f r ⟶ u` of sections of `X` is *universal* if for each functor `G : I' ⥤ I` and each section
`c` of `G ⋙ Y` the morphisms `c ⟶ r|_{I'}` are the same as the morphisms `f c ⟶ u|_{I'}`. If the
comma quasicategories of `f` over a compatible family of vertices of `X` have terminal objects, then
a coherent choice of terminal objects gives a universal morphism of sections.

## Main definitions and results

* `SSet.LiftCategory.bijective_baseChange_map`: lifts of the base are sections of the base change.
* `SSet.SectionCategory.IsUniversal`: universal morphisms of sections.
* `SSet.SectionCategory.isUniversal_of_bijective`: a criterion in terms of lifts of the base.
* `SSet.SectionCategory.exists_isUniversal`: they exist for families of terminal objects.

## References

* P. Scholze, *Geometry and Higher Category Theory*, Theorem 3.11.
* J. Lurie, *Higher Topos Theory*, §5.2.4.
-/

public section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite TauCeti
  Functor.weightedNerve

namespace SSet

open LiftCategory InfinityOperad

private lemma conj_eqToHom_injective {C : Type*} [Category* C] {x y x' y' : C} {φ ψ : x ⟶ y}
    {φ' ψ' : x' ⟶ y'} (hφ : Arrow.mk φ' = Arrow.mk φ) (hψ : Arrow.mk ψ' = Arrow.mk ψ)
    (h : φ' = ψ') : φ = ψ := by
  subst h
  exact Arrow.mk_injective _ _ (hφ.symm.trans hψ)

private lemma exists_arrow_eq {C : Type*} [Category* C] {x y x' y' : C} (hx : x = x') (hy : y = y')
    (φ : x' ⟶ y') : ∃ ψ : x ⟶ y, Arrow.mk ψ = Arrow.mk φ := by
  subst hx hy
  exact ⟨φ, rfl⟩

namespace LiftCategory

variable {X S X' S' : SSet.{u}} {t : X' ⟶ X} {p' : X' ⟶ S'} {p : X ⟶ S} {b : S' ⟶ S}
  (sq : IsPullback t p' p b)

/-- **Lifts of a map `b` of bases are sections of the base change along `b`.** -/
theorem bijective_baseChange_map [InnerFibration p] [InnerFibration p'] (a c : LiftCategory p b) :
    Function.Bijective
      ((baseChange sq (𝟙 S') (r := b) (r' := 𝟙 S') rfl).map : (a ⟶ c) → _) := by
  let B : LiftCategory p b ⥤ LiftCategory p' (𝟙 S') := baseChange sq (𝟙 S') rfl
  let O : LiftCategory p' (𝟙 S') ⥤ LiftCategory p b := over t sq.w (Category.id_comp b)
  have h₁ {a c : LiftCategory p b} (φ : a ⟶ c) : Arrow.mk (O.map (B.map φ)) = Arrow.mk φ := by
    obtain ⟨H, hH, rfl⟩ := exists_homClass_eq φ
    have ho (a : LiftCategory p b) : (B.obj a).val ≫ t = a.val :=
      (baseChange_obj_val_comp sq (𝟙 S') rfl a).trans (Category.id_comp _)
    simp only [B, O]
    rw [baseChange_map_homClass, over_map_homClass]
    refine arrow_homClass_eq (ho a) (ho c) _ _ ?_
    rw [Homotopy.postcomp_h, baseChangeHomotopy_h_comp, id_whiskerRight, Category.id_comp]
  have h₂ {a c : LiftCategory p' (𝟙 S')} (φ : a ⟶ c) : Arrow.mk (B.map (O.map φ)) = Arrow.mk φ := by
    obtain ⟨H, hH, rfl⟩ := exists_homClass_eq φ
    simp only [B, O]
    rw [over_map_homClass]
    refine arrow_baseChange_map_homClass_eq sq _ _ (a := O.obj a) (c := O.obj c) _ _ H hH
      (Category.id_comp _).symm (Category.id_comp _).symm ?_
    rw [Homotopy.postcomp_h, id_whiskerRight, Category.id_comp]
  refine ⟨fun φ ψ h ↦ conj_eqToHom_injective (h₁ φ) (h₁ ψ) (congrArg (fun z ↦ O.map z) h),
    fun ψ ↦ ?_⟩
  obtain ⟨φ, hφ⟩ := exists_arrow_eq (congrArg (fun f : Arrow _ ↦ f.left) (h₁ (𝟙 a))).symm
    (congrArg (fun f : Arrow _ ↦ f.left) (h₁ (𝟙 c))).symm (O.map ψ)
  exact ⟨φ, Arrow.mk_injective _ _ ((Functor.arrow_map_eq B hφ).trans (h₂ ψ))⟩

end LiftCategory

namespace SectionCategory

variable {I I' I'' : Type u} [SmallCategory I] [SmallCategory I'] [SmallCategory I'']
  {Y X : I ⥤ SSet.{u}} [∀ i, Quasicategory (Y.obj i)] [∀ i, Quasicategory (X.obj i)]

omit [∀ i, Quasicategory (X.obj i)] in
lemma map_whiskerLeft_obj_restrict (G : I' ⥤ I) (f : Y ⟶ X) (r : SectionCategory Y) :
    (map (G.whiskerLeft f)).obj ((restrict G Y).obj r) = (restrict G X).obj ((map f).obj r) :=
  (congrArg (fun φ : Arrow _ ↦ φ.left) (arrow_restrict_map G f (𝟙 r))).symm

variable {f : Y ⟶ X} {r : SectionCategory Y} {u : SectionCategory X}

/-- The restriction of a morphism `f r ⟶ u` of sections, as a morphism out of the image of the
restriction of `r`. -/
noncomputable def restrictHom (G : I' ⥤ I) (ε : (map f).obj r ⟶ u) :
    (map (G.whiskerLeft f)).obj ((restrict G Y).obj r) ⟶ (restrict G X).obj u :=
  eqToHom (map_whiskerLeft_obj_restrict G f r) ≫ (restrict G X).map ε

omit [∀ i, Quasicategory (X.obj i)] in
lemma arrow_restrictHom (G : I' ⥤ I) (ε : (map f).obj r ⟶ u) :
    Arrow.mk (restrictHom G ε) = Arrow.mk ((restrict G X).map ε) := by
  have h := arrow_eqToHom_comp (map_whiskerLeft_obj_restrict G f r) ((restrict G X).map ε) rfl
  rwa [eqToHom_refl, Category.comp_id] at h

/-- A morphism `ε : f r ⟶ u` of sections is *universal* if for each functor `G : I' ⥤ I` and each
section `c` over `I'` the morphisms `c ⟶ r|_{I'}` correspond to the morphisms `f c ⟶ u|_{I'}`. -/
@[expose]
def IsUniversal (ε : (map f).obj r ⟶ u) : Prop :=
  ∀ {I' : Type u} [SmallCategory I'] (G : I' ⥤ I) (c : SectionCategory (G ⋙ Y)),
    Function.Bijective fun φ : c ⟶ (restrict G Y).obj r ↦
      (map (G.whiskerLeft f)).map φ ≫ restrictHom G ε

/-- The restriction of a section is the base change of a lift. -/
private lemma arrow_restrict_eq (G : I' ⥤ I) {a b : SectionCategory Y} (φ : a ⟶ b) :
    Arrow.mk ((restrict G Y).map φ) = Arrow.mk ((baseChange (isPullback_baseChange Y G) (𝟙 _)
      (r := nerveMap G) (r' := 𝟙 _) rfl).map
        ((precomp (nerveMap G) (π Y) (Category.comp_id _)).map φ)) := by
  refine Eq.trans ?_ (arrow_precomp_baseChange (isPullback_baseChange Y G) (nerveMap G)
    (r := 𝟙 _) (r' := 𝟙 _) (by rw [Category.comp_id, Category.id_comp]) (nerveMap G) (𝟙 _) (𝟙 _)
      rfl (Category.comp_id _) (Category.id_comp _) φ).symm
  exact congrArg Arrow.mk (precomp_id_map _).symm

/-- A morphism `f r ⟶ u` of sections is universal if, for each functor `G : I' ⥤ I`, the maps from
a lift `c` of `G` to `r ∘ G` correspond to the maps from the image of `c` to `u ∘ G`. -/
theorem isUniversal_of_bijective (ε : (map f).obj r ⟶ u)
    (h : ∀ {I' : Type u} [SmallCategory I'] (G : I' ⥤ I) (c : LiftCategory (π Y) (nerveMap G)),
      Function.Bijective fun φ : c ⟶ (precomp (nerveMap G) (π Y) (Category.comp_id _)).obj r ↦
        (push (Functor.weightedNerve.map f) (map_π f) _).map φ ≫
          (precomp (nerveMap G) (π X) (Category.comp_id _)).map ε) :
    IsUniversal ε := by
  intro I' _ G c
  let B (Z : I ⥤ SSet.{u}) : LiftCategory (π Z) (nerveMap G) ⥤ SectionCategory (G ⋙ Z) :=
    baseChange (isPullback_baseChange Z G) (𝟙 _) rfl
  let P (Z : I ⥤ SSet.{u}) : SectionCategory Z ⥤ LiftCategory (π Z) (nerveMap G) :=
    precomp (nerveMap G) (π Z) (Category.comp_id _)
  obtain ⟨c, rfl⟩ : ∃ c' : LiftCategory (π Y) (nerveMap G), (B Y).obj c' = c := by
    refine ⟨.of (c.val ≫ baseChange Y G) (by
      rw [Category.assoc, baseChange_π, reassoc_of% c.property]), Subtype.ext
        ((isPullback_baseChange Y G).hom_ext ?_ ?_)⟩
    · exact (baseChange_obj_val_comp _ _ _ _).trans (Category.id_comp _)
    · exact ((B Y).obj _).property.trans c.property.symm
  have h₄ {a b : LiftCategory (π Y) (nerveMap G)} (φ : a ⟶ b) :
      Arrow.mk ((map (G.whiskerLeft f)).map ((B Y).map φ)) =
        Arrow.mk ((B X).map ((push (Functor.weightedNerve.map f) (map_π f) _).map φ)) :=
    (arrow_push_baseChange _ _ _ _ _ _ _ _ (map_whiskerLeft_baseChange G f) φ).symm
  have key (φ : c ⟶ (P Y).obj r) :
      Arrow.mk ((map (G.whiskerLeft f)).map ((B Y).map φ) ≫ restrictHom G ε) =
        Arrow.mk ((B X).map ((push (Functor.weightedNerve.map f) (map_π f) _).map φ ≫
          (P X).map ε)) := by
    refine Eq.trans ?_ (congrArg Arrow.mk ((B X).map_comp _ _)).symm
    exact arrow_comp_eq ((arrow_restrictHom G ε).trans (arrow_restrict_eq G ε)) (h₄ φ)
  have hY := bijective_baseChange_map (isPullback_baseChange Y G) c ((P Y).obj r)
  have hX := bijective_baseChange_map (isPullback_baseChange X G)
    ((push (Functor.weightedNerve.map f) (map_π f) _).obj c) ((P X).obj u)
  constructor
  · intro φ φ' h'
    obtain ⟨φ, rfl⟩ := hY.2 φ
    obtain ⟨φ', rfl⟩ := hY.2 φ'
    exact congrArg _ ((h G c).1 (hX.1 (conj_eqToHom_injective (key φ) (key φ') h')))
  · intro ψ
    obtain ⟨ψ', hψ'⟩ := exists_arrow_eq (congrArg (fun φ : Arrow _ ↦ φ.left) (h₄ (𝟙 c))).symm
      (Subtype.ext rfl) ψ
    obtain ⟨ψ'', rfl⟩ := hX.2 ψ'
    obtain ⟨φ, rfl⟩ := (h G c).2 ψ''
    exact ⟨(B Y).map φ, Arrow.mk_injective _ _ ((key φ).trans hψ')⟩

/-- **Universal morphisms of sections** exist for families of terminal objects. -/
theorem exists_isUniversal (f : Y ⟶ X) (x : ∀ i, (X.obj i) _⦋0⦌)
    (hx : ∀ {i j : I} (g : i ⟶ j), (X.map g).app _ (x i) = x j)
    {s : nerve I ⟶ (leftComma.diagram f x hx).weightedNerve} (hs : s ≫ π _ = 𝟙 _)
    (hs' : ∀ k, IsTerminalVertexOver (π (leftComma.diagram f x hx)) (s.app _ k)) :
    ∃ (r : SectionCategory Y) (u : SectionCategory X) (ε : (map f).obj r ⟶ u),
      r.val = s ≫ Functor.weightedNerve.map (leftComma.diagramπ f x hx) ∧
        IsCoCartesianLift (π X) u.val ∧ IsUniversal ε := by
  obtain ⟨r, u, ε, h₁, h₂, h₃⟩ := arrowComma.exists_universalLift f x hx hs hs'
  refine ⟨r, u, ε, h₁, h₂, isUniversal_of_bijective ε fun G c ↦ h₃ (nerveMap G) c⟩

end SectionCategory

end SSet

end
