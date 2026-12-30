/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.Classification.CompactObjects
public import TauCeti.AlgebraicTopology.Quasicategory.Classification.Cover
public import TauCeti.AlgebraicTopology.Quasicategory.Classification.Gluing
import TauCeti.AlgebraicTopology.Quasicategory.CategoricalFibration.Core
import TauCeti.AlgebraicTopology.Quasicategory.CommAlgebra.DiagramEquivalence
import TauCeti.AlgebraicTopology.Quasicategory.StrictDiagram.RetractionSpan
import TauCeti.CategoryTheory.Limits.Types.Pushouts

/-!
# Extension of classifying maps

Let `𝒮` be the small model of `CAlg(Pr^L_κ)` with its universal strict family. Let `i : A ⟶ B` be a
monomorphism of simplicial sets and let `H` be a strict family over `B` whose restriction to `A` is
identified with the restriction of the universal family along `g : A ⟶ 𝒮`. Then `g` extends to a map
`r : B ⟶ 𝒮`, and the restriction of the universal family along `r` is identified with `H` in a way
that extends the given identification over `A`. The identification is a span of levelwise
equivalences.

We glue the universal family and `H` along the pushout `Z` of `g` and `i`. The classifying map of
the glued family over `Z` can be chosen to be a retraction of `𝒮 ⟶ Z`, and the identification of the
glued family with the restriction of the universal family can be corrected such that it is the
identity on `𝒮`.

## Main results

* `SSet.gluedFamily.IsGluingSquare.of_isPushout`
* `SSet.PresentableFamily.exists_glue`
* `SSet.UniversalPresentableFamily.exists_map`, `SSet.UniversalPresentableFamily.equivalentFunctors`
* `SSet.UniversalPresentableFamily.exists_extension`

## References

* J. Lurie, *Higher Algebra*, §4.8.1.
-/

public section

universe w u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite Simplicial TauCeti
  SimplicialNerve SSet.InfinityOperad

namespace SSet

open QCat MultilinearOperators

/-- A pushout along a monomorphism satisfies the conditions for the glued family. -/
theorem gluedFamily.IsGluingSquare.of_isPushout {A B V Z : SSet.{u}} {g : A ⟶ V} {i : A ⟶ B}
    {ι : V ⟶ Z} {k : B ⟶ Z} [hi : Mono i] (sq : IsPushout g i ι k) : IsGluingSquare g i ι k := by
  have sq' (n : SimplexCategoryᵒᵖ) := sq.map ((evaluation _ _).obj n)
  have hi' (n : SimplexCategoryᵒᵖ) : Function.Injective (i.app n) :=
    (mono_iff_injective _).1 inferInstance
  have hp {n : SimplexCategoryᵒᵖ} {v : V.obj n} {b : B.obj n} (h : ι.app n v = k.app n b) :
      ∃ a, g.app n a = v ∧ i.app n a = b := by
    obtain ⟨a, ha, ha'⟩ := (Types.pushoutCocone_inl_eq_inr_iff_of_isColimit (sq' n).flip.isColimit
      (hi' n) b v).1 h.symm
    exact ⟨a, ha', ha⟩
  refine ⟨sq.w, fun {n} ↦ hi' n, fun {n} ↦ ?_, hp, fun {n b b'} h ↦ ?_⟩
  · exact Types.pushoutCocone_inr_injective_of_isColimit (sq' n).flip.isColimit (hi' n)
  · by_cases hb : b ∈ Set.range (i.app n)
    · exact .inr hb
    · refine .inl (Types.injOn_compl_range_of_isPushout (sq' n) hb (fun ⟨a, ha⟩ ↦ hb ?_) h)
      subst ha
      obtain ⟨a', -, ha'⟩ := hp (v := g.app _ a) (b := b)
        ((ConcreteCategory.congr_hom (NatTrans.congr_app sq.w n) a).trans h.symm)
      exact ⟨a', ha'⟩

/-- The components of points of the glued family at equal simplices. -/
private lemma gluedFamily.right_eqToHom {P : Type u} [SmallCategory P] {A B V Z : SSet.{u}}
    {g : A ⟶ V} {i : A ⟶ B} {ι : V ⟶ Z} {k : B ⟶ Z} {F : P × SimplexIndex V ⥤ SSet.{u}}
    {H : P × SimplexIndex B ⥤ SSet.{u}}
    {γ : (𝟭 P).prod (SimplexIndex.map g) ⋙ F ⟶ (𝟭 P).prod (SimplexIndex.map i) ⋙ H}
    {n m : SimplexCategoryᵒᵖ} {z z' : Z.obj n} (e : z = z') {p : P}
    (s : ((gluedFamily ι k γ).obj (p, SimplexIndex.ofSimplex z)).obj m) (b : B.obj n)
    (hb : k.app _ b = z') (h : (gluedFamily ι k γ).obj (p, SimplexIndex.ofSimplex z) =
      (gluedFamily ι k γ).obj (p, SimplexIndex.ofSimplex z')) :
    Point.right ((eqToHom h).app m s) b hb = Point.right s b (hb.trans e.symm) := by
  subst e
  rfl

namespace SimplexIndex

variable {P : Type u} [SmallCategory P] {A B V : SSet.{u}}

/-- Restriction along equal maps. -/
@[expose]
def congrMap {i : A ⟶ B} {r : B ⟶ V} {g : A ⟶ V} (h : i ≫ r = g)
    (F : P × SimplexIndex V ⥤ SSet.{u}) :
    (𝟭 P).prod (map i) ⋙ (𝟭 P).prod (map r) ⋙ F ⟶ (𝟭 P).prod (map g) ⋙ F :=
  eqToHom (by subst h; rfl)

lemma congrMap_rfl {i : A ⟶ B} {r : B ⟶ V} (F : P × SimplexIndex V ⥤ SSet.{u}) :
    congrMap (rfl : i ≫ r = _) F = 𝟙 _ := rfl

lemma congrMap_naturality {i : A ⟶ B} {r : B ⟶ V} {g : A ⟶ V} (h : i ≫ r = g)
    {F F' : P × SimplexIndex V ⥤ SSet.{u}} (θ : F ⟶ F') :
    ((𝟭 P).prod (map i)).whiskerLeft (((𝟭 P).prod (map r)).whiskerLeft θ) ≫ congrMap h F' =
      congrMap h F ≫ ((𝟭 P).prod (map g)).whiskerLeft θ := by
  subst h
  rfl

instance {i : A ⟶ B} {r : B ⟶ V} {g : A ⟶ V} (h : i ≫ r = g)
    (F : P × SimplexIndex V ⥤ SSet.{u}) : IsIso (congrMap h F) := by
  unfold congrMap
  infer_instance

end SimplexIndex

namespace PresentableFamily

variable {κ : Cardinal.{w}} {A B V Z : SSet.{w + 1}} {g : A ⟶ V} {i : A ⟶ B} [Mono i] {ι : V ⟶ Z}
  {k : B ⟶ Z} (sq : IsPushout g i ι k) (S : PresentableFamily κ V) (H : PresentableFamily κ B)
  {γ : (S.comap g).functor ⟶ (H.comap i).functor}

/-- **Gluing of strict families.** -/
theorem exists_glue (hS : S.PreservesCompactObjects) (hH : H.PreservesCompactObjects)
    (hγ : IsLevelwiseEquivalence γ) :
    ∃ (X : PresentableFamily κ Z) (l : (X.comap ι).functor ⟶ S.functor)
      (ρ : (X.comap k).functor ⟶ H.functor), X.PreservesCompactObjects ∧
        IsLevelwiseEquivalence l ∧ IsLevelwiseEquivalence ρ ∧
          ∀ x, l.app ((𝟭 _).prod (SimplexIndex.map g) |>.obj x) ≫ γ.app x =
            (SimplexIndex.congrMap (P := FinPointed.{w + 1}) sq.w X.functor).app x ≫
              ρ.app ((𝟭 _).prod (SimplexIndex.map i) |>.obj x) := by
  have hs := gluedFamily.IsGluingSquare.of_isPushout sq
  let G := gluedFamily (P := FinPointed.{w + 1}) (F := S.functor) (H := H.functor) ι k γ
  have hl₀ {V' : SSet.{w + 1}} (y : V' ⟶ V) {j : V' ⟶ Z} (hy : y ≫ ι = j) (x) :
      IsIso ((gluedFamily.leftMap ι k γ y hy).app x) :=
    have := hs.isIso_leftMap (γ := γ) y hy
    inferInstance
  have hl {V' : SSet.{w + 1}} (y : V' ⟶ V) {j : V' ⟶ Z} (hy : y ≫ ι = j) :
      IsLevelwiseEquivalence (gluedFamily.leftMap ι k γ y hy) :=
    have := hs.isIso_leftMap (γ := γ) y hy
    have := (S.comap y).quasicategory
    isLevelwiseEquivalence_of_isIso _
      (hS := fun x ↦ quasicategory_of_iso (asIso ((gluedFamily.leftMap ι k γ y hy).app x)))
      (hS' := (S.comap y).quasicategory)
  have hρ : IsLevelwiseEquivalence (gluedFamily.rightMap ι k γ (𝟙 B) (Category.id_comp k)) := by
    have h₁ : IsLevelwiseEquivalence (gluedFamily.rightMap ι k γ i rfl) :=
      gluedFamily.leftMap_comp ι k γ sq.w rfl ▸ (hl g sq.w).comp hγ
    have h₂ (x) : ∃ (_ : Quasicategory (((𝟭 _).prod (SimplexIndex.map k) ⋙ G).obj x))
        (_ : Quasicategory ((H.comap (𝟙 B)).functor.obj x)), IsCategoricalEquivalence
          (X := ⟨((𝟭 _).prod (SimplexIndex.map k) ⋙ G).obj x, inferInstance⟩)
          (Y := ⟨(H.comap (𝟙 B)).functor.obj x, inferInstance⟩) (ObjectProperty.homMk
            ((gluedFamily.rightMap ι k γ (𝟙 B) (Category.id_comp k)).app x)) := by
      obtain ⟨n, t⟩ := x
      by_cases ht : t.val ∈ Set.range (i.app _)
      · obtain ⟨a, ha⟩ := ht
        obtain ⟨t, rfl⟩ : ∃ t' : SimplexIndex A, (SimplexIndex.map i).obj t' = t :=
          ⟨SimplexIndex.ofSimplex a, congrArg SimplexIndex.ofSimplex ha⟩
        exact ⟨h₁.1 (n, t), h₁.2.1 (n, t), h₁.2.2 (n, t)⟩
      · have := hs.isIso_rightMap_app (γ := γ) (𝟙 B) (Category.id_comp k) (n, t) ht
        have h₃ := (H.comap (𝟙 B)).quasicategory (n, t)
        have h₄ : Quasicategory (((𝟭 _).prod (SimplexIndex.map k) ⋙ G).obj (n, t)) :=
          quasicategory_of_iso (asIso
            ((gluedFamily.rightMap ι k γ (𝟙 B) (Category.id_comp k)).app (n, t)))
        exact ⟨h₄, h₃, .of_rlp_monomorphisms fun _ _ _ _ ↦ HasLiftingProperty.of_right_iso
          ((gluedFamily.rightMap ι k γ (𝟙 B) (Category.id_comp k)).app (n, t)) _⟩
    exact ⟨fun x ↦ (h₂ x).choose, fun x ↦ (h₂ x).choose_spec.choose,
      fun x ↦ (h₂ x).choose_spec.choose_spec⟩
  have hX : PresentableFamily.IsLocallyPresentable G κ := fun t ↦ by
    obtain ⟨v, hv⟩ | ⟨b, hb⟩ := Types.eq_or_eq_of_isPushout
      (sq.map ((evaluation _ _).obj t.dim)) t.val
    · exact ⟨V, ι, SimplexIndex.ofSimplex v, S.comap (𝟙 V), gluedFamily.leftMap ι k γ (𝟙 V)
        (Category.id_comp ι), hl _ _, hS.comap _, congrArg SimplexIndex.ofSimplex hv⟩
    · exact ⟨B, k, SimplexIndex.ofSimplex b, H.comap (𝟙 B), gluedFamily.rightMap ι k γ (𝟙 B)
        (Category.id_comp k), hρ, hH.comap _, congrArg SimplexIndex.ofSimplex hb⟩
  refine ⟨ofCover hX, gluedFamily.leftMap ι k γ (𝟙 V) (Category.id_comp ι),
    gluedFamily.rightMap ι k γ (𝟙 B) (Category.id_comp k), preservesCompactObjects_ofCover hX,
      hl _ _, hρ, fun x ↦ ?_⟩
  refine NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun s ↦ ?_)
  have hx : k.app _ (i.app _ x.2.val) = ι.app _ (g.app _ x.2.val) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app sq.w _) _).symm
  refine (gluedFamily.Point.compatible s x.2.val rfl hx).trans ?_
  rw [SimplexIndex.congrMap, eqToHom_app]
  exact (gluedFamily.right_eqToHom hx.symm s (i.app _ x.2.val) rfl _).symm

end PresentableFamily

/-- The property to classify a strict family is invariant under equivalences. -/
theorem PresentableFamily.IsClassifiedBy.congr {κ : Cardinal.{w}} {K : SSet.{w + 1}}
    {X : PresentableFamily κ K} {Φ Φ' : uliftFunctor.{w + 2}.obj K ⟶ commAlgebras (projection
      (toFinPointed smallShape.{w, w + 1} (PresentableTensor.objects.{w, w + 1} κ)))}
    (h : X.IsClassifiedBy Φ) (h' : EquivalentFunctors Φ Φ') : X.IsClassifiedBy Φ' :=
  IsMultilinearFamily.IsAssociated.congr h (h'.comp_left _).toDiagram

namespace UniversalPresentableFamily

variable {κ : Cardinal.{w}} {hκ : κ.IsRegular} {hκ' : Cardinal.aleph0 < κ}
  (S : UniversalPresentableFamily hκ hκ') {K : SSet.{w + 1}}

/-- **Every strict family is classified by a map to the small model.** -/
theorem exists_map {X : PresentableFamily κ K} (hX : X.PreservesCompactObjects) :
    ∃ r : K ⟶ S.base, X.IsClassifiedBy ((uliftFunctor.{w + 2}.map r ≫ S.comparison) ≫
      functors.map (𝟙 _) (PresentableTensor.quasiInverse hκ hκ')) := by
  have := RexTensor.symmetricMonoidal.{w, w + 1} hκ'
  obtain ⟨Ψ, hΨ⟩ := X.exists_classifyingMap hκ hκ' hX
  obtain ⟨m, -, hm⟩ := S.isCategoricalEquivalence_comparison.exists_equivalentFunctors
  obtain ⟨r, hr⟩ := uliftFunctor.{w + 2, w + 1}.map_surjective (Ψ ≫ m)
  refine ⟨r, PresentableFamily.IsClassifiedBy.congr hΨ ?_⟩
  rw [hr, Category.assoc]
  exact ((EquivalentFunctors.comp_left hm Ψ).comp_right _).symm

/-- The map to the small model is unique up to equivalence. -/
theorem equivalentFunctors {X : PresentableFamily κ K} {r r' : K ⟶ S.base}
    (h : X.IsClassifiedBy ((uliftFunctor.{w + 2}.map r ≫ S.comparison) ≫
      functors.map (𝟙 _) (PresentableTensor.quasiInverse hκ hκ')))
    (h' : X.IsClassifiedBy ((uliftFunctor.{w + 2}.map r' ≫ S.comparison) ≫
      functors.map (𝟙 _) (PresentableTensor.quasiInverse hκ hκ'))) :
    EquivalentFunctors r r' := by
  have := RexTensor.symmetricMonoidal.{w, w + 1} hκ'
  exact (equivalentFunctors_uliftFunctor_map_iff.{w + 2, w + 1} _ _).1
    (.of_comp_right (f := uliftFunctor.{w + 2}.map r) (g := uliftFunctor.{w + 2}.map r')
      S.isCategoricalEquivalence_comparison (h.equivalentFunctors h'))

private lemma exists_extension_aux {C : Type*} [Category* C] {V P₁ P₂ R₁ R₂ S' H' X₁ X₂ : C}
    {d : V ⟶ P₁} {cP : P₁ ⟶ P₂} {a₁ : P₁ ⟶ R₁} {a₂ : P₂ ⟶ R₂} {cR : R₁ ⟶ R₂} {cS : R₂ ⟶ S'}
    {e : R₁ ⟶ S'} {γ : S' ⟶ H'} {b₁ : P₁ ⟶ X₁} {b₂ : P₂ ⟶ X₂} {cX : X₁ ⟶ X₂} {l : X₁ ⟶ S'}
    {ρ : X₂ ⟶ H'} (h₁ : d ≫ a₁ ≫ e = d ≫ b₁ ≫ l) (h₂ : l ≫ γ = cX ≫ ρ) (h₃ : a₁ ≫ cR = cP ≫ a₂)
    (h₄ : b₁ ≫ cX = cP ≫ b₂) (h₅ : cR ≫ cS = e) :
    (d ≫ cP) ≫ a₂ ≫ cS ≫ γ = (d ≫ cP) ≫ b₂ ≫ ρ := by
  subst h₅
  simp only [Category.assoc] at h₁ ⊢
  rw [← reassoc_of% h₃, ← reassoc_of% h₄, reassoc_of% h₁, h₂]

/-- **Extension of classifying maps.** If the restriction of the strict family `H` to `A` is
identified with the restriction of the universal family along `g`, then `g` extends to a map `r`
from `B`, and there is a span of levelwise equivalences between the restriction of the universal
family along `r` and `H`, whose restriction to `A` is the given identification. -/
theorem exists_extension {A B : SSet.{w + 1}} {i : A ⟶ B} [Mono i] {g : A ⟶ S.base}
    {H : PresentableFamily κ B} (hH : H.PreservesCompactObjects)
    {γ : (S.family.comap g).functor ⟶ (H.comap i).functor} (hγ : IsLevelwiseEquivalence γ) :
    ∃ (r : B ⟶ S.base) (hr : i ≫ r = g) (P : FinPointed.{w + 1} × SimplexIndex B ⥤ SSet.{w + 1})
      (a : P ⟶ (S.family.comap r).functor) (b : P ⟶ H.functor)
      (V : FinPointed.{w + 1} × SimplexIndex A ⥤ SSet.{w + 1})
      (d : V ⟶ (𝟭 _).prod (SimplexIndex.map i) ⋙ P),
      IsLevelwiseEquivalence a ∧ IsLevelwiseEquivalence b ∧ IsLevelwiseEquivalence d ∧
        d ≫ ((𝟭 _).prod (SimplexIndex.map i)).whiskerLeft a ≫
          SimplexIndex.congrMap hr S.family.functor ≫ γ =
            d ≫ ((𝟭 _).prod (SimplexIndex.map i)).whiskerLeft b := by
  let Z := pushout g i
  let ι : S.base ⟶ Z := pushout.inl g i
  let k : B ⟶ Z := pushout.inr g i
  have sq : IsPushout g i ι k := .of_hasPushout g i
  obtain ⟨X, l, ρ, hX, hl, hρ, h⟩ := S.family.exists_glue sq H S.preservesCompactObjects hH hγ
  obtain ⟨r₀, hr₀⟩ := S.exists_map hX
  have h₁ : EquivalentFunctors (ι ≫ r₀) (𝟙 _) := by
    refine S.equivalentFunctors (X := X.comap ι) ?_ ?_
    · have := hr₀.comap ι
      rwa [CategoryTheory.Functor.map_comp]
    · have := S.isClassifiedBy.of_isLevelwiseEquivalence hl
      rwa [CategoryTheory.Functor.map_id, Category.id_comp]
  obtain ⟨e, he⟩ := EquivalentFunctors.iff_exists_edge.1 h₁
  have (n : SimplexCategoryᵒᵖ) : Mono (ι.app n) :=
    (mono_iff_injective _).2 (gluedFamily.IsGluingSquare.of_isPushout sq).injective_left
  have : Mono ι := NatTrans.mono_of_mono_app ι
  obtain ⟨r, e', he', hr⟩ := exists_comp_eq_of_isEquivalence ι r₀ e he
  have h₂ : X.IsClassifiedBy ((uliftFunctor.{w + 2}.map r ≫ S.comparison) ≫
      functors.map (𝟙 _) (PresentableTensor.quasiInverse hκ hκ')) :=
    hr₀.congr ((((equivalentFunctors_uliftFunctor_map_iff.{w + 2, w + 1} _ _).2
      (EquivalentFunctors.iff_exists_edge.2 ⟨e', he'⟩)).comp_right _).comp_right _)
  have h₃ := (S.isClassifiedBy.comap r).levelwiseEquivalent h₂
  have hε : (𝟭 FinPointed.{w + 1}).prod (SimplexIndex.map ι) ⋙
      (𝟭 FinPointed.{w + 1}).prod (SimplexIndex.map r) = 𝟭 _ := by
    change (𝟭 FinPointed.{w + 1}).prod (SimplexIndex.map (ι ≫ r)) = _
    rw [hr, SimplexIndex.map_id]
    rfl
  obtain ⟨P, a, b, V, d, ha, hb, hd, hab⟩ := h₃.exists_span_of_retraction (eqToIso hε) hl
  have hr' : i ≫ k ≫ r = g := by
    rw [← sq.w_assoc, hr, Category.comp_id]
  refine ⟨k ≫ r, hr', (𝟭 _).prod (SimplexIndex.map k) ⋙ P,
    ((𝟭 _).prod (SimplexIndex.map k)).whiskerLeft a,
    ((𝟭 _).prod (SimplexIndex.map k)).whiskerLeft b ≫ ρ, (𝟭 _).prod (SimplexIndex.map g) ⋙ V,
    ((𝟭 _).prod (SimplexIndex.map g)).whiskerLeft d ≫ SimplexIndex.congrMap sq.w P,
    ha.whiskerLeft _, (hb.whiskerLeft _).comp hρ, ?_, ?_⟩
  · have hP : ∀ z, Quasicategory (P.obj z) := ha.1
    have : IsIso (SimplexIndex.congrMap sq.w P) := inferInstance
    exact (hd.whiskerLeft _).comp (isLevelwiseEquivalence_of_isIso
      (SimplexIndex.congrMap sq.w P) (hS := fun _ ↦ hP _) (hS' := fun _ ↦ hP _))
  · refine NatTrans.ext (funext fun x ↦ ?_)
    have h₄ := congrArg (fun f ↦ NatTrans.app f ((𝟭 _).prod (SimplexIndex.map g) |>.obj x)) hab
    have h₅ := h x
    have h₆ := congrArg (fun f ↦ NatTrans.app f x) (SimplexIndex.congrMap_naturality sq.w a)
    have h₇ := congrArg (fun f ↦ NatTrans.app f x) (SimplexIndex.congrMap_naturality sq.w b)
    have h₈ : (SimplexIndex.congrMap sq.w ((𝟭 _).prod (SimplexIndex.map r) ⋙
        S.family.functor)).app x ≫ (SimplexIndex.congrMap hr' S.family.functor).app x =
          S.family.functor.map ((eqToIso hε).hom.app
            ((𝟭 _).prod (SimplexIndex.map g) |>.obj x)) := by
      simp only [SimplexIndex.congrMap, eqToHom_app, eqToIso.hom, eqToHom_map]
      exact eqToHom_trans _ _
    exact exists_extension_aux h₄ h₅ h₆ h₇ h₈

end UniversalPresentableFamily

end SSet

end
