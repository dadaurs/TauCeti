/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.DiagonalEquivalence
public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Multigrid.Category
public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Multigrid.Split

/-!
# The bisimplicial sets of cartesian multigrids

Let `E₁`, `E₂` and `E k` be classes of morphisms of a category `C`, with `E₁` and `E₂` contained in
a class `E₀`. For every `m` consider the category of cartesian multigrids of size `m` for the
classes `E k`. Its nerve and its cartesian nerve depend functorially on `m`, and form two
bisimplicial sets. Their diagonals are the cartesian multinerves for the classes `E₀, E k` and
`E₁, E₂, E k`: a simplex of the diagonal is a cartesian multigrid with one direction, respectively
two directions, split off.

## Main declarations

* `TauCeti.multigridNerve`, `TauCeti.multigridCartesianNerve`: the two bisimplicial sets.
* `TauCeti.diagMultigridNerveTo`, `TauCeti.diagMultigridCartesianNerveTo`: the isomorphisms from
  their diagonals to the cartesian multinerves.
-/

public section

open CategoryTheory Limits MorphismProperty Simplicial Opposite

universe u v

namespace TauCeti

variable {C : Type u} [Category.{v} C] {κ : Type} {L : Set κ} {n m : ℕ}
  {E₀ E₁ E₂ : MorphismProperty C} [E₀.IsMultiplicative] {E : κ → MorphismProperty C}

namespace CartesianMultigridCat

/-- The inclusion of the category of cartesian multigrids into the category of functors. -/
abbrev toFunctorCat (E₀ : MorphismProperty C) [E₀.IsMultiplicative] (E : κ → MorphismProperty C)
    (L : Set κ) (n : ℕ) : CartesianMultigridCat E₀ E L n ⥤ MultiIndex L n ⥤ C :=
  wideSubcategoryInclusion _ ⋙ ObjectProperty.ι _

/-- Reindexing cartesian multigrids along a monotone map. -/
@[expose]
def reindex (E₀ : MorphismProperty C) [E₀.IsMultiplicative] (E : κ → MorphismProperty C)
    (L : Set κ) (θ : Fin (m + 1) →o Fin (n + 1)) :
    CartesianMultigridCat E₀ E L n ⥤ CartesianMultigridCat E₀ E L m where
  obj F := ⟨⟨(MultiIndex.map L θ).monotone.functor ⋙ F.obj.obj, F.obj.property.map_comp θ⟩⟩
  map α := ⟨ObjectProperty.homMk
    (Functor.whiskerLeft (MultiIndex.map L θ).monotone.functor α.hom.hom),
    fun _ _ f ↦ α.property.1 ((MultiIndex.map L θ).monotone.functor.map f), fun x ↦ α.property.2 _⟩

section Pullback

variable [HasPullbacks C] [E₀.HasOfPostcompProperty E₀] [E₁.IsStableUnderBaseChange]
  [∀ k, (E k).IsStableUnderBaseChangeAgainst E₁]

/-- Pullback squares of cartesian multigrids along a morphism with components in `E₁` are computed
pointwise. -/
lemma isPullback_iff_app (h₁₀ : E₁ ≤ E₀) {A X Y Z : CartesianMultigridCat E₀ E L n} {fst : A ⟶ X}
    {snd : A ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z} (hf : components E₀ E L n E₁ f) :
    IsPullback fst snd f g ↔ ∀ x, IsPullback (fst.hom.hom.app x) (snd.hom.hom.app x)
      (f.hom.hom.app x) (g.hom.hom.app x) := by
  have hP : ∀ ⦃F G : MultiIndex L n ⥤ C⦄ (p : F ⟶ G), E₁.equifibered _ p →
    IsCartesianMultigrid E G → IsCartesianMultigrid E F := fun _ _ p hp h ↦ .of_equifibered p hp h
  have : ((E₁.equifibered (MultiIndex L n)).inverseImage (ObjectProperty.ι
      fun F : MultiIndex L n ⥤ C ↦ IsCartesianMultigrid E F)).HasPullbacks :=
    ObjectProperty.hasPullbacks_inverseImage hP
  have : ((E₁.equifibered (MultiIndex L n)).inverseImage (ObjectProperty.ι
      fun F : MultiIndex L n ⥤ C ↦ IsCartesianMultigrid E F)).IsStableUnderBaseChange :=
    ObjectProperty.isStableUnderBaseChange_inverseImage hP _ le_rfl
  have : ((E₀.equifibered (MultiIndex L n)).inverseImage (ObjectProperty.ι
      fun F : MultiIndex L n ⥤ C ↦ IsCartesianMultigrid E F)).HasOfPostcompProperty
      ((E₀.equifibered (MultiIndex L n)).inverseImage (ObjectProperty.ι
        fun F : MultiIndex L n ⥤ C ↦ IsCartesianMultigrid E F)) :=
    ⟨fun f g hg h ↦ (E₀.equifibered _).of_postcomp f.hom g.hom hg h⟩
  refine ⟨fun h ↦ ?_, fun h ↦ WideSubcategory.isPullback_of_isPullback_hom
    (ObjectProperty.isPullback_of_isPullback_hom (.of_forall_isPullback_app h))⟩
  have h' := WideSubcategory.isPullback_hom
    (W := (E₀.equifibered (MultiIndex L n)).inverseImage (ObjectProperty.ι
      fun F : MultiIndex L n ⥤ C ↦ IsCartesianMultigrid E F))
    (E := (E₁.equifibered (MultiIndex L n)).inverseImage (ObjectProperty.ι _))
    (fun _ _ _ h ↦ equifibered_mono h₁₀ _ h) h.flip hf
  exact fun x ↦ (ObjectProperty.isPullback_hom_of_mem hP h' hf).flip.app x

lemma isCartesianGrid_reindex (h₁₀ : E₁ ≤ E₀) (θ : Fin (m + 1) →o Fin (n + 1)) {k l : ℕ}
    {A : Fin (k + 1) × Fin (l + 1) ⥤ CartesianMultigridCat E₀ E L n}
    (hA : IsCartesianGrid (components E₀ E L n E₁) (components E₀ E L n E₂) A) :
    IsCartesianGrid (components E₀ E L m E₁) (components E₀ E L m E₂) (A ⋙ reindex E₀ E L θ) := by
  have h₁ {i i' : Fin (k + 1)} (hi : i ≤ i') (j : Fin (l + 1)) :
      components E₀ E L m E₁ ((A ⋙ reindex E₀ E L θ).map
        ((homOfLE hi, 𝟙 j) : ((i, j) : _ × _) ⟶ (i', j))) :=
    ⟨fun _ _ f ↦ (hA.fst_mem hi j).1 ((MultiIndex.map L θ).monotone.functor.map f),
      fun _ ↦ (hA.fst_mem hi j).2 _⟩
  refine ⟨fun i i' hi j ↦ h₁ hi j, fun i j j' hj ↦
    ⟨fun _ _ f ↦ (hA.snd_mem i hj).1 ((MultiIndex.map L θ).monotone.functor.map f),
      fun _ ↦ (hA.snd_mem i hj).2 _⟩, fun i i' j j' hi hj ↦ ?_⟩
  exact (isPullback_iff_app h₁₀ (h₁ hi j')).mpr fun x ↦
    (isPullback_iff_app h₁₀ (hA.fst_mem hi j')).mp (hA.isPullback hi hj) _

end Pullback

section Total

variable {K : Type} [Category.{0} K]

/-- A diagram of cartesian multigrids as a functor of two variables. -/
abbrev total (A : K ⥤ CartesianMultigridCat E₀ E L n) : K × MultiIndex L n ⥤ C :=
  Functor.uncurry.obj (A ⋙ toFunctorCat E₀ E L n)

lemma total_injective : Function.Injective
    (total : (K ⥤ CartesianMultigridCat E₀ E L n) → (K × MultiIndex L n ⥤ C)) := by
  intro A B h
  have h' := Functor.uncurry_obj_injective h
  refine CategoryTheory.Functor.ext (fun a ↦ ?_) fun a b f ↦ ?_
  · have := Functor.congr_obj h' a
    exact congrArg WideSubcategory.mk (ObjectProperty.FullSubcategory.ext this)
  · refine (toFunctorCat E₀ E L n).map_injective ?_
    rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
    exact Functor.congr_hom h' f

/-- A functor of two variables comes from a diagram of cartesian multigrids if its slices are
cartesian multigrids and the transformations between them have components in `E₀` and pullback
squares as naturality squares. -/
lemma exists_total_eq (G : K × MultiIndex L n ⥤ C)
    (h : ∀ a, IsCartesianMultigrid E ((Functor.curry.obj G).obj a))
    (h' : ∀ ⦃a b : K⦄ (f : a ⟶ b), E₀.equifibered _ ((Functor.curry.obj G).map f)) :
    ∃ A : K ⥤ CartesianMultigridCat E₀ E L n, total A = G := by
  refine ⟨
    { obj a := ⟨⟨(Functor.curry.obj G).obj a, h a⟩⟩
      map f := ⟨ObjectProperty.homMk ((Functor.curry.obj G).map f), h' f⟩
      map_id a := (toFunctorCat E₀ E L n).map_injective ((Functor.curry.obj G).map_id a)
      map_comp f g :=
        (toFunctorCat E₀ E L n).map_injective ((Functor.curry.obj G).map_comp f g) }, ?_⟩
  exact Functor.uncurry_obj_curry_obj G

lemma isCartesianMultigrid_split_comp_total [Finite κ]
    (A : Fin (n + 1) ⥤ CartesianMultigridCat E₀ E L n) :
    IsCartesianMultigrid (fun i ↦ i.elim E₀ E) (MultiIndex.split L n ⋙ total A) := by
  rw [isCartesianMultigrid_split_comp_iff, Functor.curry_obj_uncurry_obj]
  exact ⟨fun a ↦ (A.obj a).obj.property, fun _ _ f ↦ (A.map f).property⟩

lemma isCartesianMultigrid_split₂_comp_total_iff [Finite κ] [HasPullbacks C]
    [E₀.HasOfPostcompProperty E₀] [E₁.IsStableUnderBaseChange]
    [∀ k, (E k).IsStableUnderBaseChangeAgainst E₁] (h₁₀ : E₁ ≤ E₀)
    (A : Fin (n + 1) × Fin (n + 1) ⥤ CartesianMultigridCat E₀ E L n) :
    IsCartesianMultigrid (fun i ↦ i.elim E₁ fun j ↦ j.elim E₂ E)
        (MultiIndex.split₂ L n ⋙ total A) ↔
      IsCartesianGrid (components E₀ E L n E₁) (components E₀ E L n E₂) A := by
  rw [isCartesianMultigrid_split₂_comp_iff, Functor.curry_obj_uncurry_obj]
  refine ⟨fun ⟨_, h₁, h₂, h₁₂⟩ ↦ ⟨fun i i' hi j ↦ h₁ (homOfLE hi) j, fun i j j' hj ↦
      h₂ i (homOfLE hj), fun i i' j j' hi hj ↦ ?_⟩,
    fun h ↦ ⟨fun a ↦ (A.obj a).obj.property, fun a a' f b ↦ h.fst_mem f.le b,
      fun a b b' g ↦ h.snd_mem a g.le, fun a a' b b' f g ↦ ?_⟩⟩
  · exact (isPullback_iff_app h₁₀ (h₁ (homOfLE hi) j')).mpr (h₁₂ (homOfLE hi) (homOfLE hj))
  · exact (isPullback_iff_app h₁₀ (h.fst_mem f.le b')).mp (h.isPullback f.le g.le)

end Total

end CartesianMultigridCat

open CartesianMultigridCat

section Bisimplicial

variable (L E₀ E) in
/-- The nerves of the categories of cartesian multigrids of all sizes. -/
@[expose]
def multigridNerve : SimplicialObject SSet.{max u v} where
  obj k := nerve (CartesianMultigridCat E₀ E L k.unop.len)
  map θ := nerveMap (reindex E₀ E L θ.unop.toOrderHom)
  map_id _ := rfl
  map_comp _ _ := rfl

variable [HasPullbacks C] [E₀.HasOfPostcompProperty E₀] [E₁.IsStableUnderBaseChange]
  [∀ k, (E k).IsStableUnderBaseChangeAgainst E₁]

variable (L E₂ E) in
/-- The cartesian nerves of the categories of cartesian multigrids of all sizes. -/
@[expose]
def multigridCartesianNerve (h₁₀ : E₁ ≤ E₀) : SimplicialObject SSet.{max u v} where
  obj k := cartesianNerve (CartesianMultigridCat E₀ E L k.unop.len)
    (components E₀ E L k.unop.len E₁) (components E₀ E L k.unop.len E₂)
  map θ :=
    { app _ := TypeCat.ofHom fun A ↦
        ⟨A.val ⋙ reindex E₀ E L θ.unop.toOrderHom, isCartesianGrid_reindex h₁₀ _ A.property⟩
      naturality _ _ _ := rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

variable (L E₂ E) in
/-- Restriction to the diagonal of the two directions of the cartesian nerves. -/
@[expose]
def multigridCartesianNerveToNerve (h₁₀ : E₁ ≤ E₀) :
    multigridCartesianNerve L E₂ E h₁₀ ⟶ multigridNerve L E₀ E where
  app _ := cartesianNerveToNerve _ _ _
  naturality j k θ := by
    ext n A
    exact (cartesianNerveToNerve_app_apply _).trans (congrArg
      (fun B : Fin _ ⥤ _ ↦ B ⋙ reindex E₀ E L θ.unop.toOrderHom)
      (cartesianNerveToNerve_app_apply (C := CartesianMultigridCat E₀ E L j.unop.len) A).symm)

variable [Finite κ]

omit [HasPullbacks C] [E₀.HasOfPostcompProperty E₀] in
variable (L E₀ E) in
/-- The diagonal of the nerves of the categories of cartesian multigrids maps to the cartesian
multinerve, by regarding a chain of multigrids as a multigrid with one more direction. -/
def diagMultigridNerveTo : (SimplicialObject.diag _).obj (multigridNerve L E₀ E) ⟶
    cartesianMultinerve C (fun i : Option κ ↦ i.elim E₀ E) (some '' L) where
  app _ := TypeCat.ofHom fun A ↦
    ⟨MultiIndex.split L _ ⋙ total A, isCartesianMultigrid_split_comp_total A⟩
  naturality _ _ _ := rfl

variable (L E₂ E) in
/-- The diagonal of the cartesian nerves of the categories of cartesian multigrids maps to the
cartesian multinerve, by regarding a grid of multigrids as a multigrid with two more directions. -/
def diagMultigridCartesianNerveTo (h₁₀ : E₁ ≤ E₀) :
    (SimplicialObject.diag _).obj (multigridCartesianNerve L E₂ E h₁₀) ⟶
      cartesianMultinerve C (fun i : Option (Option κ) ↦ i.elim E₁ fun j ↦ j.elim E₂ E)
        (some '' (some '' L)) where
  app _ := TypeCat.ofHom fun A ↦
    ⟨MultiIndex.split₂ L _ ⋙ total A.val,
      (isCartesianMultigrid_split₂_comp_total_iff h₁₀ _).mpr A.property⟩
  naturality _ _ _ := rfl

omit [HasPullbacks C] [E₀.HasOfPostcompProperty E₀] in
/-- A cartesian multigrid is a chain of cartesian multigrids in the remaining directions. -/
instance : IsIso (diagMultigridNerveTo L E₀ E) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro k
  rw [isIso_iff_bijective]
  refine ⟨fun A B h ↦ total_injective ?_, fun F ↦ ?_⟩
  · have h' : MultiIndex.split L _ ⋙ total A = MultiIndex.split L _ ⋙ total B :=
      congrArg Subtype.val h
    rw [← Functor.id_comp (total A), ← Functor.id_comp (total B), ← MultiIndex.cons_comp_split]
    exact congrArg (MultiIndex.cons L _ ⋙ ·) h'
  · have hF : MultiIndex.split L _ ⋙ MultiIndex.cons L _ ⋙ F.val = F.val :=
      congrArg (· ⋙ F.val) MultiIndex.split_comp_cons
    obtain ⟨h, h'⟩ := (isCartesianMultigrid_split_comp_iff (E₀ := E₀) (E := E)
      (MultiIndex.cons L _ ⋙ F.val)).mp (hF ▸ F.property)
    obtain ⟨A, hA⟩ := exists_total_eq (E₀ := E₀) _ h h'
    refine ⟨A, Subtype.ext ?_⟩
    change MultiIndex.split L _ ⋙ total A = F.val
    rw [hA, hF]

/-- A cartesian multigrid is a cartesian grid of cartesian multigrids in the remaining directions.
-/
lemma isIso_diagMultigridCartesianNerveTo (h₁₀ : E₁ ≤ E₀) (h₂₀ : E₂ ≤ E₀) :
    IsIso (diagMultigridCartesianNerveTo L E₂ E h₁₀) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro k
  rw [isIso_iff_bijective]
  refine ⟨fun A B h ↦ Subtype.ext (total_injective ?_), fun F ↦ ?_⟩
  · have h' : MultiIndex.split₂ L _ ⋙ total A.val = MultiIndex.split₂ L _ ⋙ total B.val :=
      congrArg Subtype.val h
    rw [← Functor.id_comp (total A.val), ← Functor.id_comp (total B.val),
      ← MultiIndex.cons₂_comp_split₂]
    exact congrArg (MultiIndex.cons₂ L _ ⋙ ·) h'
  · have hF : MultiIndex.split₂ L _ ⋙ MultiIndex.cons₂ L _ ⋙ F.val = F.val :=
      congrArg (· ⋙ F.val) MultiIndex.split₂_comp_cons₂
    obtain ⟨h, h₁, h₂, -⟩ := (isCartesianMultigrid_split₂_comp_iff (E₁ := E₁) (E₂ := E₂) (E := E)
      (MultiIndex.cons₂ L _ ⋙ F.val)).mp (hF ▸ F.property)
    obtain ⟨A, hA⟩ := exists_total_eq (E₀ := E₀) _ h fun a b f ↦ by
      have hf : f = ((f.1, 𝟙 _) : a ⟶ (b.1, a.2)) ≫ ((𝟙 _, f.2) : (b.1, a.2) ⟶ b) :=
        Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)
      rw [hf, Functor.map_comp]
      exact (E₀.equifibered _).comp_mem _ _ (equifibered_mono h₁₀ _ (h₁ f.1 a.2))
        (equifibered_mono h₂₀ _ (h₂ b.1 f.2))
    have hA' : MultiIndex.split₂ L _ ⋙ total A = F.val := by rw [hA, hF]
    exact ⟨⟨A, (isCartesianMultigrid_split₂_comp_total_iff h₁₀ A).mp (hA' ▸ F.property)⟩,
      Subtype.ext hA'⟩

/-- Under the identification of the diagonals with cartesian multinerves, restriction to the
diagonal of the first two directions is the diagonal of the levelwise restriction maps. -/
lemma diagMultigridCartesianNerveTo_comp_diagonal (h₁₀ : E₁ ≤ E₀) (h₂₀ : E₂ ≤ E₀) :
    diagMultigridCartesianNerveTo L E₂ E h₁₀ ≫ cartesianMultinerveDiagonal E L h₁₀ h₂₀ =
      (SimplicialObject.diag _).map (multigridCartesianNerveToNerve L E₂ E h₁₀) ≫
        diagMultigridNerveTo L E₀ E := by
  ext n A
  refine Subtype.ext ((cartesianMultinerveDiagonal_app_apply_coe E h₁₀ h₂₀ _).trans ?_)
  exact congrArg (fun B : Fin _ ⥤ CartesianMultigridCat E₀ E L n.unop.len ↦
      MultiIndex.split L _ ⋙ total B)
    (cartesianNerveToNerve_app_apply (C := CartesianMultigridCat E₀ E L n.unop.len) A).symm

end Bisimplicial

end TauCeti
