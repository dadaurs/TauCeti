/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.EndAlgebra.AlgebraSection
public import TauCeti.AlgebraicTopology.Quasicategory.EndAlgebra.Cone
public import TauCeti.AlgebraicTopology.Quasicategory.EndAlgebra.SectionUnique
public import TauCeti.AlgebraicTopology.Quasicategory.EndAlgebra.UniversalSection
public import TauCeti.AlgebraicTopology.Quasicategory.MapCategory
public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.NatTrans

/-!
# Maps to endomorphism algebras as maps of algebras

Let `f_t : C ⟶ D_t` be a family of symmetric monoidal functors on `T`, and let `R : N(T) ⟶ CAlg(C)`
be a functor with a universal morphism `ε : f R ⟶ u` of sections, for example the functor of
endomorphism algebras with the universal arrows `f_t (R t) ⟶ 1`. Let `G : S ⥤ T` be a functor and
let `Φ : N(S) ⟶ CAlg(C)`. Then homotopy classes of transformations `β : Φ ⟶ R ∘ G` are the same as
families of maps of algebras `f_{G s} (Φ s) ⟶ 1`. We show that this correspondence is compatible
with restriction along functors to `S`, and, for constant `Φ`, with natural transformations between
the functors `G`.

## Main definitions and results

* `SSet.commAlgebras.transpose`: the maps `f_{G s} (Φ s) ⟶ 1` given by a transformation.
* `SSet.commAlgebras.exists_transpose`, `SSet.commAlgebras.cls_eq_of_transpose`: the correspondence
  is bijective.
* `SSet.commAlgebras.arrow_restrict_transpose`: compatibility with restriction.
* `SSet.commAlgebras.agreeUpToTarget_map_transpose`: compatibility with natural transformations.

## References

* P. Scholze, *Geometry and Higher Category Theory*, Theorem 3.11.
-/

public section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite TauCeti
  Functor.weightedNerve

open scoped Prod

namespace SSet

open LiftCategory InfinityOperad
open SectionCategory (restrict restrictHom arrow_restrictHom IsUniversal eq_of_agreeUpToTarget
  nonempty_unique_of_isCoCartesianLift)

private lemma arrow_comp_eqToHom {C : Type*} [Category* C] {x y y' : C} (φ : x ⟶ y) (h : y = y') :
    Arrow.mk (φ ≫ eqToHom h) = Arrow.mk φ := by
  subst h
  rw [eqToHom_refl, Category.comp_id]

variable {I I' : Type u} [SmallCategory I] [SmallCategory I'] {Y X : I ⥤ SSet.{u}}
  [∀ i, Quasicategory (Y.obj i)] [∀ i, Quasicategory (X.obj i)]

omit [∀ i, Quasicategory (Y.obj i)] in
/-- Restrictions of coCartesian sections are coCartesian. -/
lemma IsCoCartesianLift.restrict {b : SectionCategory Y} (hb : IsCoCartesianLift (π Y) b.val)
    (G : I' ⥤ I) : IsCoCartesianLift (π (G ⋙ Y)) ((SectionCategory.restrict G Y).obj b).val :=
  fun _ _ e ↦ isCoCartesian_map_baseChange _ _ _ e (hb _)

/-- Natural transformations preserve coCartesian sections. -/
lemma IsCoCartesianLift.sectionMap {b : SectionCategory Y} (hb : IsCoCartesianLift (π Y) b.val)
    (h : Y ⟶ X) : IsCoCartesianLift (π X) ((SectionCategory.map h).obj b).val :=
  fun _ _ e ↦ ((mapCoCartesianFunctor h).isCoCartesian_map _ (hb e)).of_edge_eq
    (by rw [mapCoCartesianFunctor_hom]; rfl)

omit [∀ i, Quasicategory (X.obj i)] in
/-- Restriction to a section `s` of a functor `P`, after restriction along `P`. -/
private lemma arrow_restrict_map_restrict {Z : I' ⥤ SSet.{u}} (s : I ⥤ I') (P : I' ⥤ I)
    (hs : s ⋙ P = 𝟭 I) (m : P ⋙ Y ⟶ Z) (ν : Y ⟶ s ⋙ Z)
    (hν : ∀ i, m.app (s.obj i) =
      eqToHom (congrArg Y.obj (CategoryTheory.Functor.congr_obj hs i)) ≫ ν.app i)
    {a b : SectionCategory Y} (ζ : a ⟶ b) :
    Arrow.mk ((restrict s Z).map ((SectionCategory.map m).map ((restrict P Y).map ζ))) =
      Arrow.mk ((SectionCategory.map ν).map ζ) := by
  refine (SectionCategory.arrow_restrict_map s m _).trans ?_
  refine (Functor.arrow_map_eq _ (SectionCategory.arrow_restrict_restrict P s ζ)).trans ?_
  exact (SectionCategory.arrow_map_restrict_congr (F := s ⋙ P) (F' := 𝟭 I) hs (s.whiskerLeft m) ν
    hν ζ).trans (Functor.arrow_map_eq _ (SectionCategory.arrow_restrict_id ζ))

omit [SmallCategory I] [SmallCategory I'] in
/-- Restriction to an end of a cylinder of the image of the pullback of a morphism. -/
private lemma arrow_restrict_sectL {S A : Type u} [SmallCategory S] [SmallCategory A]
    {Y : FinPointed.{u} × S ⥤ SSet.{u}} [∀ i, Quasicategory (Y.obj i)]
    {Z : FinPointed.{u} × S × A ⥤ SSet.{u}} (a : A)
    (m : (𝟭 FinPointed.{u}).prod (CategoryTheory.Prod.fst S A) ⋙ Y ⟶ Z)
    (ν : Y ⟶ (𝟭 FinPointed.{u}).prod (CategoryTheory.Prod.sectL S a) ⋙ Z)
    (hν : ∀ l, ν.app l = m.app (l.1, l.2, a)) {b c : SectionCategory Y} (ζ : b ⟶ c) :
    Arrow.mk ((restrict ((𝟭 FinPointed.{u}).prod (CategoryTheory.Prod.sectL S a)) Z).map
      ((SectionCategory.map m).map
        ((restrict ((𝟭 FinPointed.{u}).prod (CategoryTheory.Prod.fst S A)) Y).map ζ))) =
      Arrow.mk ((SectionCategory.map ν).map ζ) :=
  arrow_restrict_map_restrict _ _ rfl m ν
    (fun l ↦ (hν l).symm.trans (Category.id_comp _).symm) ζ

namespace commAlgebras

variable {S S' T : Type u} [SmallCategory S] [SmallCategory S'] [SmallCategory T]
  {V : FinPointed.{u} ⥤ SSet.{u}} [∀ n, Quasicategory (V.obj n)]
  {X : FinPointed.{u} × T ⥤ SSet.{u}} [∀ l, Quasicategory (X.obj l)]
  {f : CategoryTheory.Prod.fst _ _ ⋙ V ⟶ X} {R : nerve T ⟶ commAlgebras (π V)}
  {u : SectionCategory X}

omit [∀ n, Quasicategory (V.obj n)] in
lemma toSection_nerveMap_comp (G : S ⥤ T) (Φ : nerve T ⟶ commAlgebras (π V)) :
    toSection (nerveMap G ≫ Φ) = (restrict ((𝟭 FinPointed.{u}).prod G) _).obj (toSection Φ) :=
  (congrArg (fun φ : Arrow _ ↦ φ.left)
    (arrow_restrict_sectionHom G
      (RelativeMorphism.Homotopy.refl (RelativeMorphism.botEquiv.symm Φ) : Homotopy Φ Φ))).symm

/-- The family of maps of algebras `f_{G s} (Φ s) ⟶ 1` that corresponds to a transformation
`Φ ⟶ R ∘ G`. -/
noncomputable def transpose (ε : (SectionCategory.map f).obj (toSection R) ⟶ u) (G : S ⥤ T)
    {Φ : nerve S ⟶ commAlgebras (π V)} (β : Homotopy Φ (nerveMap G ≫ R)) :
    (SectionCategory.map (((𝟭 FinPointed.{u}).prod G).whiskerLeft f)).obj (toSection Φ) ⟶
      (restrict ((𝟭 _).prod G) X).obj u :=
  (SectionCategory.map (((𝟭 FinPointed.{u}).prod G).whiskerLeft f)).map
    (sectionHom β ≫ eqToHom (toSection_nerveMap_comp G R)) ≫ restrictHom ((𝟭 _).prod G) ε

variable {ε : (SectionCategory.map f).obj (toSection R) ⟶ u}

omit [∀ l, Quasicategory (X.obj l)] in
/-- Transposes only depend on the homotopy. -/
lemma arrow_transpose_congr (G : S ⥤ T) {Φ Φ' : nerve S ⟶ commAlgebras (π V)}
    (hΦ : Φ = Φ') {β : Homotopy Φ (nerveMap G ≫ R)} {β' : Homotopy Φ' (nerveMap G ≫ R)}
    (h : MapCategory.cls β = eqToHom (by rw [hΦ]) ≫ MapCategory.cls β') :
    Arrow.mk (transpose ε G β) = Arrow.mk (transpose ε G β') := by
  subst hΦ
  rw [eqToHom_refl, Category.id_comp] at h
  exact congrArg (fun φ ↦ Arrow.mk ((SectionCategory.map
    (((𝟭 FinPointed.{u}).prod G).whiskerLeft f)).map
      (φ ≫ eqToHom (toSection_nerveMap_comp G R)) ≫ restrictHom ((𝟭 _).prod G) ε))
        (sectionHom_eq_iff.2 (MapCategory.cls_eq_iff.1 h))

/-- **Transposes are compatible with restriction.** -/
theorem arrow_restrict_transpose (G : S ⥤ T) (K : S' ⥤ S) {Φ : nerve S ⟶ commAlgebras (π V)}
    (β : Homotopy Φ (nerveMap G ≫ R)) :
    Arrow.mk ((restrict ((𝟭 FinPointed.{u}).prod K) _).map (transpose ε G β)) =
      Arrow.mk (transpose ε (K ⋙ G) (β.precomp (nerveMap K))) := by
  refine (congrArg Arrow.mk (CategoryTheory.Functor.map_comp _ _ _)).trans (arrow_comp_eq ?_ ?_)
  · refine (Functor.arrow_map_eq _ (arrow_restrictHom _ ε)).trans ?_
    exact (SectionCategory.arrow_restrict_restrict _ _ ε).trans (arrow_restrictHom _ ε).symm
  · refine (SectionCategory.arrow_restrict_map _ _ _).trans (Functor.arrow_map_eq _ ?_)
    refine (Functor.arrow_map_eq _ (arrow_comp_eqToHom _ _)).trans ?_
    exact (arrow_restrict_sectionHom K β).trans (arrow_comp_eqToHom _ _).symm

/-- **Each family of maps to units is a transpose.** -/
theorem exists_transpose (hX : ∀ t, IsSegalDiagram (CategoryTheory.Prod.sectL _ t ⋙ X))
    (hu : IsCoCartesianLift (π X) u.val) (hε : IsUniversal ε) (G : S ⥤ T)
    {Φ : nerve S ⟶ commAlgebras (π V)} {x z : SectionCategory ((𝟭 FinPointed.{u}).prod G ⋙ X)}
    (hx : (SectionCategory.map (((𝟭 FinPointed.{u}).prod G).whiskerLeft f)).obj (toSection Φ) = x)
    (hz : IsCoCartesianLift (π _) z.val) (φ : x ⟶ z) :
    ∃ β : Homotopy Φ (nerveMap G ≫ R), AgreeUpToTarget (transpose ε G β) φ := by
  subst hx
  have hX' (s : S) : IsSegalDiagram (CategoryTheory.Prod.sectL _ s ⋙
      (𝟭 FinPointed.{u}).prod G ⋙ X) :=
    isSegalDiagram_coneFamily (S := X) hX G s
  obtain ⟨θ⟩ := nonempty_unique_of_isCoCartesianLift hX' hz
    (hu.restrict ((𝟭 FinPointed.{u}).prod G))
  obtain ⟨θ'⟩ := nonempty_unique_of_isCoCartesianLift hX'
    (hu.restrict ((𝟭 FinPointed.{u}).prod G)) hz
  obtain ⟨α, hα⟩ := (hε ((𝟭 _).prod G) (toSection Φ)).2 (φ ≫ θ.default)
  obtain ⟨β, hβ⟩ := sectionHom_surjective (α ≫ eqToHom (toSection_nerveMap_comp G R).symm)
  refine ⟨β, .trans (.of_arrow_eq ?_)
    (AgreeUpToTarget.comp_iso φ ⟨θ.default, θ'.default, ?_, ?_⟩).symm⟩
  · refine congrArg Arrow.mk (Eq.trans ?_ hα)
    refine (congrArg (fun γ ↦ (SectionCategory.map _).map (γ ≫ _) ≫ _) hβ).trans ?_
    rw [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  · obtain ⟨θ''⟩ := nonempty_unique_of_isCoCartesianLift hX' hz hz
    exact (θ''.uniq _).trans (θ''.uniq _).symm
  · obtain ⟨θ''⟩ := nonempty_unique_of_isCoCartesianLift hX'
      (hu.restrict ((𝟭 FinPointed.{u}).prod G)) (hu.restrict ((𝟭 FinPointed.{u}).prod G))
    exact (θ''.uniq _).trans (θ''.uniq _).symm

/-- **A transformation is determined by its transpose.** -/
theorem cls_eq_of_transpose (hX : ∀ t, IsSegalDiagram (CategoryTheory.Prod.sectL _ t ⋙ X))
    (hu : IsCoCartesianLift (π X) u.val) (hε : IsUniversal ε) (G : S ⥤ T)
    {Φ : nerve S ⟶ commAlgebras (π V)} {β β' : Homotopy Φ (nerveMap G ≫ R)}
    (h : AgreeUpToTarget (transpose ε G β) (transpose ε G β')) :
    MapCategory.cls β = MapCategory.cls β' := by
  have hX' (s : S) : IsSegalDiagram (CategoryTheory.Prod.sectL _ s ⋙
      (𝟭 FinPointed.{u}).prod G ⋙ X) :=
    isSegalDiagram_coneFamily (S := X) hX G s
  have h' := eq_of_agreeUpToTarget hX' (hu.restrict _) h
  exact MapCategory.cls_eq_iff.2 (sectionHom_eq_iff.1
    ((cancel_mono _).1 ((hε ((𝟭 _).prod G) (toSection Φ)).1 h')))

private lemma isIso_of_bijective {C D : Type*} [Category* C] [Category* D] {P : C ⥤ D} {r r' : C}
    {v : D} {k : r ⟶ r'} {e' : P.obj r' ⟶ v}
    (h' : ∀ c, Function.Bijective fun ψ : c ⟶ r' ↦ P.map ψ ≫ e')
    (h : ∀ c, Function.Bijective fun ψ : c ⟶ r ↦ P.map ψ ≫ P.map k ≫ e') : IsIso k := by
  obtain ⟨g, hg⟩ := (h r').2 (P.map (𝟙 _) ≫ e')
  have h₁ : g ≫ k = 𝟙 _ := (h' r').1 (by simpa using hg)
  refine ⟨g, (h r).1 ?_, h₁⟩
  have h₂ : (k ≫ g) ≫ k = 𝟙 r ≫ k := by rw [Category.assoc, h₁, Category.comp_id, Category.id_comp]
  simpa only [Functor.map_comp, Category.assoc] using congrArg (fun z ↦ P.map z ≫ e') h₂

omit [∀ l, Quasicategory (X.obj l)] in
/-- **Transformations whose transpose is universal are equivalences.** If the maps `c ⟶ Φ`
correspond to the maps `f_G c ⟶ 1`, through the transpose of `β : Φ ⟶ R ∘ G`, then `β` is an
equivalence. -/
theorem isIso_cls_of_bijective_transpose (hε : IsUniversal ε) (G : S ⥤ T)
    {Φ : nerve S ⟶ commAlgebras (π V)} (β : Homotopy Φ (nerveMap G ≫ R))
    (h : ∀ c, Function.Bijective fun ψ : c ⟶ toSection Φ ↦
      (SectionCategory.map (((𝟭 FinPointed.{u}).prod G).whiskerLeft f)).map ψ ≫
        transpose ε G β) : IsIso (MapCategory.cls β) := by
  have h₁ := isIso_of_bijective (hε ((𝟭 _).prod G)) h
  have h₂ : IsIso (sectionHom β) :=
    IsIso.of_isIso_comp_right _ (eqToHom (toSection_nerveMap_comp G R))
  have h₃ : IsIso (MapCategory.cls β).hom := by
    rw [MapCategory.cls_hom]
    exact isIso_homMk_of_isIso_sectionHom β
  exact @isIso_of_reflects_iso _ _ _ _ _ _ (MapCategory.cls β) (inducedFunctor _) h₃ _

omit [∀ l, Quasicategory (X.obj l)] in
/-- The images of a constant section in a family pulled back from an end of a cylinder. -/
private lemma map_toSection_cylinder (f : CategoryTheory.Prod.fst _ _ ⋙ V ⟶ X) {A : Type u}
    [SmallCategory A] {G : S ⥤ T} (W : S × A ⥤ T) (Λ : CategoryTheory.Prod.fst S A ⋙ G ⟶ W)
    (A' : (commAlgebras (π V) : SSet) _⦋0⦌) :
    (SectionCategory.map (((𝟭 FinPointed.{u}).prod W).whiskerLeft f)).obj
      (toSection (const A')) = (SectionCategory.map
        (Functor.whiskerRight (NatTrans.prod (𝟙 (𝟭 FinPointed.{u})) Λ) X)).obj
          ((restrict ((𝟭 FinPointed.{u}).prod (CategoryTheory.Prod.fst S A)) _).obj
            ((SectionCategory.map (((𝟭 FinPointed.{u}).prod G).whiskerLeft f)).obj
              (toSection (const A')))) := by
  have e₁ := congrArg (fun φ : Arrow _ ↦ φ.left) (SectionCategory.arrow_restrict_map
    ((𝟭 FinPointed.{u}).prod (CategoryTheory.Prod.fst S A))
      (((𝟭 FinPointed.{u}).prod G).whiskerLeft f) (𝟙 (toSection (const A'))))
  have e₂ := congrArg (fun φ : Arrow _ ↦ φ.left) (SectionCategory.arrow_map_map
    (((𝟭 FinPointed.{u}).prod (CategoryTheory.Prod.fst S A)).whiskerLeft
      (((𝟭 FinPointed.{u}).prod G).whiskerLeft f))
        (Functor.whiskerRight (NatTrans.prod (𝟙 (𝟭 FinPointed.{u})) Λ) X)
          (𝟙 ((restrict ((𝟭 FinPointed.{u}).prod (CategoryTheory.Prod.fst S A)) _).obj
            (toSection (const A')))))
  have e₃ : ((𝟭 FinPointed.{u}).prod (CategoryTheory.Prod.fst S A)).whiskerLeft
      (((𝟭 FinPointed.{u}).prod G).whiskerLeft f) ≫
        Functor.whiskerRight (NatTrans.prod (𝟙 (𝟭 FinPointed.{u})) Λ) X =
          ((𝟭 FinPointed.{u}).prod W).whiskerLeft f := by
    ext l : 2
    refine (f.naturality (𝟙 l.1 ×ₘ Λ.app l.2 :
      (l.1, G.obj l.2.1) ⟶ (l.1, W.obj l.2))).symm.trans ?_
    exact (congrArg (· ≫ _) (V.map_id l.1)).trans (Category.id_comp _)
  rw [e₃] at e₂
  refine Eq.trans ?_ (e₂.symm.trans (congrArg (SectionCategory.map _).obj e₁.symm))
  exact congrArg (SectionCategory.map (((𝟭 FinPointed.{u}).prod W).whiskerLeft f)).obj
    (toSection_nerveMap_comp (CategoryTheory.Prod.fst S A) (const A'))

private lemma arrow_restrict_cylinder {A : Type u} [SmallCategory A] {G : S ⥤ T} {W : S × A ⥤ T}
    (a : A) (Λ : CategoryTheory.Prod.fst S A ⋙ G ⟶ W) (ν : G ⟶ CategoryTheory.Prod.sectL S a ⋙ W)
    (hν : ∀ s, Λ.app (s, a) = ν.app s) {b c : SectionCategory ((𝟭 FinPointed.{u}).prod G ⋙ X)}
    (ζ : b ⟶ c) :
    Arrow.mk ((restrict ((𝟭 FinPointed.{u}).prod (CategoryTheory.Prod.sectL S a)) _).map
      ((SectionCategory.map (Functor.whiskerRight (NatTrans.prod (𝟙 (𝟭 FinPointed.{u})) Λ) X)).map
        ((restrict ((𝟭 FinPointed.{u}).prod (CategoryTheory.Prod.fst S A)) _).map ζ))) =
      Arrow.mk ((SectionCategory.map
        (Functor.whiskerRight (NatTrans.prod (𝟙 (𝟭 FinPointed.{u})) ν) X)).map ζ) := by
  let m : (𝟭 FinPointed.{u}).prod (CategoryTheory.Prod.fst S A) ⋙ (𝟭 FinPointed.{u}).prod G ⋙ X ⟶
      (𝟭 FinPointed.{u}).prod W ⋙ X :=
    Functor.whiskerRight (NatTrans.prod (𝟙 (𝟭 FinPointed.{u})) Λ) X
  let ν' : (𝟭 FinPointed.{u}).prod G ⋙ X ⟶
      (𝟭 FinPointed.{u}).prod (CategoryTheory.Prod.sectL S a) ⋙ (𝟭 FinPointed.{u}).prod W ⋙ X :=
    Functor.whiskerRight (NatTrans.prod (𝟙 (𝟭 FinPointed.{u})) ν) X
  have h (l) : ν'.app l = m.app (l.1, l.2, a) :=
    congrArg (fun g ↦ X.map (𝟙 l.1 ×ₘ g)) (hν l.2).symm
  have h' := arrow_restrict_sectL (Y := (𝟭 FinPointed.{u}).prod G ⋙ X)
    (Z := (𝟭 FinPointed.{u}).prod W ⋙ X) a m ν' h ζ
  exact h'

private lemma arrow_restrict_cylinder_id {A : Type u} [SmallCategory A] {W : S × A ⥤ T} (a : A)
    (Λ : CategoryTheory.Prod.fst S A ⋙ CategoryTheory.Prod.sectL S a ⋙ W ⟶ W)
    (hΛ : ∀ s, Λ.app (s, a) = 𝟙 _)
    {b c : SectionCategory ((𝟭 FinPointed.{u}).prod (CategoryTheory.Prod.sectL S a ⋙ W) ⋙ X)}
    (ζ : b ⟶ c) :
    Arrow.mk ((restrict ((𝟭 FinPointed.{u}).prod (CategoryTheory.Prod.sectL S a)) _).map
      ((SectionCategory.map (Functor.whiskerRight (NatTrans.prod (𝟙 (𝟭 FinPointed.{u})) Λ) X)).map
        ((restrict ((𝟭 FinPointed.{u}).prod (CategoryTheory.Prod.fst S A)) _).map ζ))) =
      Arrow.mk ζ := by
  refine (arrow_restrict_cylinder a Λ (𝟙 _) hΛ ζ).trans ?_
  have h : Functor.whiskerRight (NatTrans.prod (𝟙 (𝟭 FinPointed.{u}))
      (𝟙 (CategoryTheory.Prod.sectL S a ⋙ W))) X = 𝟙 _ := by
    ext l : 2
    exact X.map_id _
  rw [h]
  exact SectionCategory.arrow_map_id ζ

/-- The compatibility of transposes with natural transformations, on a cylinder. -/
private lemma agreeUpToTarget_map_transpose_aux
    (hX : ∀ t, IsSegalDiagram (CategoryTheory.Prod.sectL _ t ⋙ X))
    (hu : IsCoCartesianLift (π X) u.val) (hε : IsUniversal ε) {A : Type u} [SmallCategory A]
    {a₀ a₁ : A} (e : a₀ ⟶ a₁)
    (μ : CategoryTheory.Prod.fst S A ⋙ CategoryTheory.Prod.sectL S a₀ ⟶ 𝟭 _)
    (hμ₀ : ∀ s, μ.app (s, a₀) = 𝟙 _) (hμ₁ : ∀ s, μ.app (s, a₁) = 𝟙 s ×ₘ e) (W : S × A ⥤ T)
    {A' : (commAlgebras (π V) : SSet) _⦋0⦌}
    (β : Homotopy (const A') (nerveMap (CategoryTheory.Prod.sectL S a₀ ⋙ W) ≫ R))
    (β' : Homotopy (const A') (nerveMap (CategoryTheory.Prod.sectL S a₁ ⋙ W) ≫ R))
    (h : MapCategory.cls β ≫ MapCategory.cls ((Functor.whiskerRight
      (SectionCategory.sectLTransformation S e) W).nerveHomotopy.postcomp R) = MapCategory.cls β') :
    AgreeUpToTarget ((SectionCategory.map (Functor.whiskerRight (NatTrans.prod
      (𝟙 (𝟭 FinPointed.{u})) (Functor.whiskerRight (SectionCategory.sectLTransformation S e) W))
        X)).map (transpose ε _ β)) (transpose ε _ β') := by
  let s (a : A) : S ⥤ S × A := CategoryTheory.Prod.sectL S a
  let pr : S × A ⥤ S := CategoryTheory.Prod.fst S A
  let Λ : pr ⋙ s a₀ ⋙ W ⟶ W := Functor.whiskerRight μ W
  let ζ := transpose ε (s a₀ ⋙ W) β
  let m := Functor.whiskerRight (NatTrans.prod (𝟙 (𝟭 FinPointed.{u})) Λ) X
  let φ := (SectionCategory.map m).map ((restrict ((𝟭 FinPointed.{u}).prod pr) _).map ζ)
  have hφ : (SectionCategory.map (((𝟭 FinPointed.{u}).prod W).whiskerLeft f)).obj
      (toSection (const A')) = (SectionCategory.map m).obj
        ((restrict ((𝟭 FinPointed.{u}).prod pr) _).obj ((SectionCategory.map
          (((𝟭 FinPointed.{u}).prod (s a₀ ⋙ W)).whiskerLeft f)).obj (toSection (const A')))) := by
    exact map_toSection_cylinder _ W Λ A'
  obtain ⟨γ, hγ⟩ := exists_transpose hX hu hε W hφ
    ((hu.restrict ((𝟭 FinPointed.{u}).prod (s a₀ ⋙ W))).restrict
      ((𝟭 FinPointed.{u}).prod pr) |>.sectionMap m) φ
  have h₀ : AgreeUpToTarget (transpose ε (s a₀ ⋙ W) (γ.precomp (nerveMap (s a₀)))) ζ := by
    refine .trans (.of_arrow_eq (arrow_restrict_transpose W (s a₀) γ).symm) (.trans (hγ.map _) ?_)
    exact .of_arrow_eq (arrow_restrict_cylinder_id a₀ Λ (fun s ↦ by
      rw [Functor.whiskerRight_app, hμ₀]
      exact W.map_id _) ζ)
  have h₁ : AgreeUpToTarget (transpose ε (s a₁ ⋙ W) (γ.precomp (nerveMap (s a₁))))
      ((SectionCategory.map (Functor.whiskerRight (NatTrans.prod (𝟙 (𝟭 FinPointed.{u}))
        (Functor.whiskerRight (SectionCategory.sectLTransformation S e) W)) X)).map ζ) := by
    refine .trans (.of_arrow_eq (arrow_restrict_transpose W (s a₁) γ).symm) (.trans (hγ.map _) ?_)
    exact .of_arrow_eq (arrow_restrict_cylinder a₁ Λ
      (Functor.whiskerRight (SectionCategory.sectLTransformation S e) W)
        (fun s ↦ congrArg W.map (hμ₁ s)) ζ)
  refine h₁.symm.trans (.of_arrow_eq (arrow_transpose_congr _ rfl ?_))
  refine Eq.trans ?_ (Category.id_comp _).symm
  have h₂ := MapCategory.cls_precomp_comp_cls_postcomp γ
    (SectionCategory.sectLTransformation S e).nerveHomotopy
  have h₃ := cls_eq_of_transpose hX hu hε _ h₀
  have h₄ : MapCategory.cls ((SectionCategory.sectLTransformation S e).nerveHomotopy.postcomp
      (const A')) = 𝟙 _ :=
    (MapCategory.cls_eq_eqToHom rfl _ (by rw [Homotopy.postcomp_h]; rfl)).trans (eqToHom_refl _ _)
  have h₅ : MapCategory.cls ((SectionCategory.sectLTransformation S e).nerveHomotopy.postcomp
      (nerveMap W ≫ R)) = MapCategory.cls ((Functor.whiskerRight
        (SectionCategory.sectLTransformation S e) W).nerveHomotopy.postcomp R) :=
    MapCategory.cls_congr (by
      rw [Homotopy.postcomp_h, Homotopy.postcomp_h, NatTrans.nerveHomotopy_whiskerRight_h]
      rfl)
  refine ((Category.id_comp _).symm.trans (congrArg (· ≫ _) h₄.symm)).trans
    (h₂.symm.trans (.trans ?_ h))
  exact congrArg₂ (· ≫ ·) h₃ h₅

attribute [local instance] uliftCategory

/-- **Transposes are compatible with natural transformations.** Let `β : A ⟶ R ∘ G₁` be a
transformation with constant source, and let `ν : G₁ ⟶ G₂`. The image under `X(ν)` of the family of
maps `f_{G₁ s} A ⟶ 1` that corresponds to `β` is the family that corresponds to `R(ν) ∘ β`. -/
theorem agreeUpToTarget_map_transpose
    (hX : ∀ t, IsSegalDiagram (CategoryTheory.Prod.sectL _ t ⋙ X))
    (hu : IsCoCartesianLift (π X) u.val) (hε : IsUniversal ε) {G₁ G₂ : S ⥤ T} (ν : G₁ ⟶ G₂)
    {A : (commAlgebras (π V) : SSet) _⦋0⦌} (β : Homotopy (const A) (nerveMap G₁ ≫ R))
    (β' : Homotopy (const A) (nerveMap G₂ ≫ R))
    (h : MapCategory.cls β ≫ MapCategory.cls (ν.nerveHomotopy.postcomp R) = MapCategory.cls β') :
    AgreeUpToTarget ((SectionCategory.map (Functor.whiskerRight (NatTrans.prod
      (𝟙 (𝟭 FinPointed.{u})) ν) X)).map (transpose ε G₁ β)) (transpose ε G₂ β') := by
  let J : ULiftHom.{u} (ULift.{u} (Fin 2)) ⥤ Fin 2 := ULiftHom.down ⋙ ULift.downFunctor
  let a₀ : ULiftHom.{u} (ULift.{u} (Fin 2)) := ULiftHom.up.obj (.up 0)
  let a₁ : ULiftHom.{u} (ULift.{u} (Fin 2)) := ULiftHom.up.obj (.up 1)
  let i (a) : a₀ ⟶ a := ULiftHom.up.map (homOfLE (show (ULift.up 0 : ULift.{u} (Fin 2)) ≤
    ULiftHom.down.obj a from Fin.zero_le (J.obj a)))
  let μ : CategoryTheory.Prod.fst S (ULiftHom.{u} (ULift.{u} (Fin 2))) ⋙
      CategoryTheory.Prod.sectL S a₀ ⟶ 𝟭 _ :=
    { app x := 𝟙 x.1 ×ₘ i x.2
      naturality x y g := Prod.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
        (by subsingleton) }
  obtain ⟨W, h₁, h₂, h₃⟩ : ∃ (W : S × ULiftHom.{u} (ULift.{u} (Fin 2)) ⥤ T)
      (h₁ : CategoryTheory.Prod.sectL S a₀ ⋙ W = G₁)
      (h₂ : CategoryTheory.Prod.sectL S a₁ ⋙ W = G₂), ν = eqToHom h₁.symm ≫
        Functor.whiskerRight (SectionCategory.sectLTransformation S (i a₁)) W ≫ eqToHom h₂ := by
    refine ⟨cylinder (J ⋙ ComposableArrows.mk₁ ν), sectL_cylinder _ a₀, sectL_cylinder _ a₁, ?_⟩
    ext s
    simp only [NatTrans.comp_app, eqToHom_app]
    refine .trans ?_ (Category.id_comp _).symm
    have h : (eqToHom (sectL_cylinder (J ⋙ ComposableArrows.mk₁ ν) a₁)).app s = 𝟙 _ :=
      (eqToHom_app _ _).trans (eqToHom_refl _ rfl)
    refine .trans ?_ ((congrArg (_ ≫ ·) h).trans (Category.comp_id _)).symm
    exact (Category.comp_id _).symm.trans (congrArg (ν.app s ≫ ·) (G₂.map_id s).symm)
  subst h₁ h₂
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id] at h₃
  subst h₃
  exact agreeUpToTarget_map_transpose_aux hX hu hε (i a₁) μ (fun _ ↦ rfl) (fun _ ↦ rfl) W β β' h

end commAlgebras

end SSet

end
