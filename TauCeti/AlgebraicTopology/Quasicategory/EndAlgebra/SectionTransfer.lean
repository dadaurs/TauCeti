/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.EndAlgebra.StrictExtension
public import TauCeti.AlgebraicTopology.Quasicategory.SectionTransport

/-!
# Transfer of morphisms of sections along spans of equivalences

Let `V` be a diagram of quasicategories on `B`, let `K : I ⥤ B` be a functor and let `X` and `H` be
diagrams on `I` which receive transformations from `K ⋙ V`. Suppose that they are connected by a
span of levelwise equivalences `X ⟵ Y ⟶ H`, under a span `V ⟵ V' ⟶ V` of equivalences on `B`. We
transfer morphisms `φ` from the image of a section `e` of `V` to a coCartesian section of `H` to
morphisms from the image of `e` to a coCartesian section of `X`. If after restriction along
`j : I₀ ⥤ I` the span is equivalent to one transformation `γ : j ⋙ X ⟶ j ⋙ H` under `V`, then `γ`
carries the restriction of the new morphism to the restriction of `φ`.

## Main definitions

* `SSet.SectionCategory.act K t`: the action of a transformation `t : K ⋙ V ⟶ X` on sections of `V`.

## Main results

* `SSet.SectionCategory.exists_transfer`

## References

* J. Lurie, *Higher Topos Theory*, §3.3.3.
-/

public section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite TauCeti

namespace SSet

open Functor.weightedNerve LiftCategory QCat

variable {B I I₀ : Type u} [SmallCategory B] [SmallCategory I] [SmallCategory I₀]

/-- A section whose image under a levelwise equivalence is coCartesian is coCartesian. -/
lemma IsLevelwiseEquivalence.isCoCartesianLift_of_map {Y Y' : I ⥤ SSet.{u}} {h : Y ⟶ Y'}
    (hh : IsLevelwiseEquivalence h) {a : SectionCategory Y}
    (ha : IsCoCartesianLift (π Y') ((SectionCategory.map h).obj a).val) :
    IsCoCartesianLift (π Y) a.val := by
  have h₁ := hh.1
  have h₂ := hh.2.1
  intro m n e
  have h₃ : ((e.map a.val).map (Functor.weightedNerve.map h)).IsCoCartesian (π Y') :=
    (ha e).of_edge_eq rfl
  rw [isCoCartesian_iff] at h₃
  refine (isCoCartesian_iff _).2 ?_
  refine ((hh.2.2 ((e.map a.val).edge.base.obj 1)).isEquivalence_map_iff _).1
    (h₃.of_edge_eq ?_)
  rfl

namespace SectionCategory

variable {V V' : B ⥤ SSet.{u}} (K : I ⥤ B) {X X' : I ⥤ SSet.{u}}

/-- The action of a transformation `t : K ⋙ V ⟶ X` on the sections of `V`. -/
noncomputable abbrev act (t : K ⋙ V ⟶ X) : SectionCategory V ⥤ SectionCategory X :=
  restrict K V ⋙ map t

variable [∀ b, Quasicategory (V.obj b)] [∀ b, Quasicategory (V'.obj b)]

omit [∀ b, Quasicategory (V'.obj b)] in
lemma arrow_map_act (t : K ⋙ V ⟶ X) (h : X ⟶ X') {a b : SectionCategory V} (φ : a ⟶ b) :
    Arrow.mk ((map h).map ((act K t).map φ)) = Arrow.mk ((act K (t ≫ h)).map φ) :=
  arrow_map_map t h _

omit [∀ b, Quasicategory (V.obj b)] in
lemma arrow_act_map (m : V' ⟶ V) (t : K ⋙ V ⟶ X) {a b : SectionCategory V'} (φ : a ⟶ b) :
    Arrow.mk ((act K t).map ((map m).map φ)) =
      Arrow.mk ((act K (K.whiskerLeft m ≫ t)).map φ) :=
  (Functor.arrow_map_eq (map t) (arrow_restrict_map K m φ)).trans (arrow_map_map _ _ _)

omit [∀ b, Quasicategory (V'.obj b)] in
lemma arrow_restrict_act (j : I₀ ⥤ I) (t : K ⋙ V ⟶ X) {a b : SectionCategory V} (φ : a ⟶ b) :
    Arrow.mk ((restrict j X).map ((act K t).map φ)) =
      Arrow.mk ((act (j ⋙ K) (V := V) (j.whiskerLeft t)).map φ) :=
  (arrow_restrict_map j t _).trans
    (Functor.arrow_map_eq (map (j.whiskerLeft t)) (arrow_restrict_restrict K j φ))

variable {K}

private lemma left_eq {C : Type*} [Category* C] {x y x' y' : C} {φ : x ⟶ y} {φ' : x' ⟶ y'}
    (h : Arrow.mk φ = Arrow.mk φ') : x = x' := congrArg (fun f : Arrow C ↦ f.left) h

private lemma agreeUpToTarget_map_comp {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D)
    {x y y' z : C} {α : x ⟶ y} (h : y = y') {β : y' ⟶ z} {u v w : D} {α' : u ⟶ v} {β' : v ⟶ w}
    (hα : Arrow.mk (F.map α) = Arrow.mk α') (hβ : AgreeUpToTarget (F.map β) β') :
    AgreeUpToTarget (F.map (α ≫ eqToHom h ≫ β)) (α' ≫ β') := by
  subst h
  rw [eqToHom_refl, Category.id_comp, F.map_comp]
  exact hβ.comp_left hα

/-- **Transfer along a span of equivalences.** -/
theorem exists_transfer {Y H : I ⥤ SSet.{u}} {a₀ b₀ : V' ⟶ V} {a : Y ⟶ X} {b : Y ⟶ H}
    [∀ i, Quasicategory (X.obj i)] (hb : IsLevelwiseEquivalence b) {tX : K ⋙ V ⟶ X}
    {tY : K ⋙ V' ⟶ Y} {tH : K ⋙ V ⟶ H}
    (ha' : tY ≫ a = K.whiskerLeft a₀ ≫ tX) (hb' : tY ≫ b = K.whiskerLeft b₀ ≫ tH)
    {D₀ : B ⥤ SSet.{u}} {d₀ : D₀ ⟶ V'} (h₀ : IsLevelwiseEquivalence (d₀ ≫ b₀))
    (h₀' : d₀ ≫ a₀ = d₀ ≫ b₀) {e : SectionCategory V} {z : SectionCategory H}
    (hz : IsCoCartesianLift (π H) z.val) (φ : (act K tH).obj e ⟶ z) :
    ∃ (x : SectionCategory X) (φ' : (act K tX).obj e ⟶ x), IsCoCartesianLift (π X) x.val ∧
      ∀ {I₀ : Type u} [SmallCategory I₀] {j : I₀ ⥤ I} {D : I₀ ⥤ SSet.{u}} {d : D ⟶ j ⋙ Y}
        (_ : IsLevelwiseEquivalence d) {tD : (j ⋙ K) ⋙ D₀ ⟶ D} {γ : j ⋙ X ⟶ j ⋙ H},
        tD ≫ d = (j ⋙ K).whiskerLeft d₀ ≫ j.whiskerLeft tY →
        d ≫ j.whiskerLeft a ≫ γ = d ≫ j.whiskerLeft b → j.whiskerLeft tX ≫ γ = j.whiskerLeft tH →
          AgreeUpToTarget ((map γ).map ((restrict j X).map φ')) ((restrict j H).map φ) := by
  have _ := h₀.1
  have _ := hb.1
  have _ := hb.2.1
  have hE := h₀.isEquivalence_push_map (𝟙 (nerve B))
  have hEb := hb.isEquivalence_push_map (𝟙 (nerve I))
  let e₂ := (map (d₀ ≫ b₀)).objPreimage e
  let s : (map (d₀ ≫ b₀)).obj e₂ ≅ e := (map (d₀ ≫ b₀)).objObjPreimageIso e
  have Q₁ {c c' : SectionCategory D₀} (ζ : c ⟶ c') :
      Arrow.mk ((map b).map ((act K tY).map ((map d₀).map ζ))) =
        Arrow.mk ((act K tH).map ((map (d₀ ≫ b₀)).map ζ)) := by
    refine (arrow_map_act K tY b _).trans ?_
    rw [hb', ← arrow_act_map]
    exact Functor.arrow_map_eq _ (arrow_map_map _ _ _)
  have Q₂ {c c' : SectionCategory D₀} (ζ : c ⟶ c') :
      Arrow.mk ((map a).map ((act K tY).map ((map d₀).map ζ))) =
        Arrow.mk ((act K tX).map ((map (d₀ ≫ b₀)).map ζ)) := by
    refine (arrow_map_act K tY a _).trans ?_
    rw [ha', ← arrow_act_map, ← h₀']
    exact Functor.arrow_map_eq _ (arrow_map_map _ _ _)
  obtain ⟨y, ψ, hψ⟩ := exists_map_agreeUpToTarget (map b) ((act K tY).obj ((map d₀).obj e₂))
    (left_eq (Q₁ (𝟙 e₂))) ((act K tH).map s.hom ≫ φ)
  have hy : IsCoCartesianLift (π Y) y.val := by
    obtain ⟨-, θ, -⟩ := hψ
    exact hb.isCoCartesianLift_of_map (.of_isIso hz θ.inv)
  refine ⟨(map a).obj y, (act K tX).map s.inv ≫ eqToHom (left_eq (Q₂ (𝟙 e₂))).symm ≫
    (map a).map ψ, fun m n e ↦ ?_, ?_⟩
  · have h := (mapCoCartesianFunctor a).isCoCartesian_map _ (hy e)
    rw [mapCoCartesianFunctor_hom] at h
    exact h
  intro I₀ _ j D d hd tD γ h₁ h₂ h₃
  have _ := hd.1
  have hEd := hd.isEquivalence_push_map (𝟙 (nerve I₀))
  have Q₃ {c c' : SectionCategory V} (ζ : c ⟶ c') :
      Arrow.mk ((map γ).map ((restrict j X).map ((act K tX).map ζ))) =
        Arrow.mk ((restrict j H).map ((act K tH).map ζ)) := by
    refine (Functor.arrow_map_eq _ (arrow_restrict_act K j tX ζ)).trans ?_
    refine (arrow_map_act (j ⋙ K) (V := V) _ γ ζ).trans ?_
    rw [h₃]
    exact (arrow_restrict_act K j tH ζ).symm
  have Q₄ {c c' : SectionCategory D₀} (ζ : c ⟶ c') :
      Arrow.mk ((map d).map ((act (j ⋙ K) tD).map ζ)) =
        Arrow.mk ((restrict j Y).map ((act K tY).map ((map d₀).map ζ))) := by
    refine (arrow_map_act (j ⋙ K) tD d ζ).trans ?_
    rw [h₁]
    refine (arrow_act_map (j ⋙ K) d₀ _ ζ).symm.trans ?_
    exact (arrow_restrict_act K j tY _).symm
  obtain ⟨w, χ, hχ⟩ := exists_map_agreeUpToTarget (map d) ((act (j ⋙ K) tD).obj e₂)
    (left_eq (Q₄ (𝟙 e₂))) ((restrict j Y).map ψ)
  have Q₅ : Arrow.mk ((map γ).map ((map (j.whiskerLeft a)).map ((map d).map χ))) =
      Arrow.mk ((map (j.whiskerLeft b)).map ((map d).map χ)) := by
    refine (arrow_map_map (j.whiskerLeft a) γ _).trans ?_
    refine (arrow_map_map d (j.whiskerLeft a ≫ γ) χ).trans ?_
    rw [h₂]
    exact (arrow_map_map d (j.whiskerLeft b) χ).symm
  have h₄ : AgreeUpToTarget ((map γ).map ((restrict j X).map ((map a).map ψ)))
      ((restrict j H).map ((act K tH).map s.hom ≫ φ)) := by
    refine .trans (.of_arrow_eq (Functor.arrow_map_eq _ (arrow_restrict_map j a ψ))) ?_
    refine .trans ((hχ.symm.map (map (j.whiskerLeft a))).map (map γ)) ?_
    refine .trans (.of_arrow_eq Q₅) (.trans (hχ.map (map (j.whiskerLeft b))) ?_)
    exact .trans (.of_arrow_eq (arrow_restrict_map j b ψ).symm) (hψ.map (restrict j H))
  have h₅ := agreeUpToTarget_map_comp (restrict j X ⋙ map γ) (left_eq (Q₂ (𝟙 e₂))).symm
    (Q₃ s.inv) h₄
  have h₆ : (restrict j H).map ((act K tH).map s.inv) ≫
      (restrict j H).map ((act K tH).map s.hom ≫ φ) = (restrict j H).map φ := by
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp_assoc, s.inv_hom_id,
      CategoryTheory.Functor.map_id, Category.id_comp]
  exact h₆ ▸ h₅

end SectionCategory

end SSet

end
