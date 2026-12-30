/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.SimplicialNerve.Subcategory

/-!
# Simplices of a subcategory of a simplicial nerve

Let `P` be a class of objects and `W` a multiplicative class of morphisms of a simplicial category
`C`, invariant under homotopy. A simplex of the simplicial nerve of `C` belongs to the simplicial
nerve of the restricted simplicial category if its edges do.

## Main results

* `CategoryTheory.SimplicialNerve.exists_comp_simplicialNerveMap_inclusion_eq`: a map to the
  simplicial nerve of `C` factors through the subcategory if its edges do.
-/

public section

open CategoryTheory MonoidalCategory SimplicialCategory Simplicial SSet Opposite

universe v u

namespace CategoryTheory.SimplicialNerve

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]
  (P : ObjectProperty C) (W : MorphismProperty C) [W.IsMultiplicative]

/-- The simplicial functors that factor through the restricted simplicial category. -/
private def IsRestricted {J : Type*} [EnrichedCategory SSet.{v} J]
    (G : EnrichedFunctor SSet.{v} J C) : Prop :=
  (∀ i, P (G.obj i)) ∧ ∀ (i j : J) (x : (i ⟶[SSet] j) _⦋0⦌),
    W ((homEquiv' (G.obj i) (G.obj j)).symm ((G.map i j).app _ x))

variable {P W}

private lemma isRestricted_comp {J : Type*} [EnrichedCategory SSet.{v} J]
    (H : EnrichedFunctor SSet.{v} J (Restricted P W)) :
    IsRestricted P W (H.comp SSet (inclusion P W)) :=
  ⟨fun i ↦ (H.obj i).property, fun i j x ↦
    (mem_fullEnhancedSubcategory_obj_zero_iff _ _).1 ((H.map i j).app _ x).property⟩

private lemma IsRestricted.exists_comp_eq {J : Type*} [EnrichedCategory SSet.{v} J]
    {G : EnrichedFunctor SSet.{v} J C} (hG : IsRestricted P W G) :
    ∃ H : EnrichedFunctor SSet.{v} J (Restricted P W), H.comp SSet (inclusion P W) = G := by
  let o (i : J) : Restricted P W := ⟨⟨G.obj i⟩, hG.1 i⟩
  have h (i j : J) : Subcomplex.range (G.map i j) ≤
      WideSubcategory.mappingSubcomplex (o i).obj (o j).obj :=
    (range_le_fullEnhancedSubcategory_iff _ _).2 fun x ↦ hG.2 i j x
  let m (i j : J) : (i ⟶[SSet] j) ⟶ (o i ⟶[SSet] o j) := Subcomplex.lift (G.map i j) (h i j)
  refine ⟨{ obj := o, map := m, map_id := ?_, map_comp := ?_ }, ?_⟩
  · intro i
    refine (cancel_mono ((inclusion P W).map (o i) (o i))).1 ?_
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Subcomplex.lift_ι _ _)).trans ?_)
    exact (G.map_id i).trans ((inclusion P W).map_id (o i)).symm
  · intro i j k
    refine (cancel_mono ((inclusion P W).map (o i) (o k))).1 ?_
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Subcomplex.lift_ι _ _)).trans ?_)
    refine (G.map_comp i j k).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    refine Eq.trans ?_ (congrArg (_ ≫ ·) ((inclusion P W).map_comp (o i) (o j) (o k)).symm)
    refine Eq.trans ?_ (tensorHom_comp_tensorHom_assoc _ _ _ _ _).symm
    exact congrArg₂ (fun a b ↦ (a ⊗ₘ b) ≫ eComp SSet _ _ _) (Subcomplex.lift_ι _ _).symm
      (Subcomplex.lift_ι _ _).symm
  · refine EnrichedFunctor.ext _ (fun _ ↦ rfl) fun i j ↦ ?_
    exact (Category.assoc _ _ _).trans
      ((Subcomplex.lift_ι_assoc _ (h i j) _).trans (Category.comp_id _))

/-- **Simplices of a subcategory.** A map to the simplicial nerve of `C` factors through the
simplicial nerve of the restricted simplicial category if its edges do. -/
theorem exists_comp_simplicialNerveMap_inclusion_eq
    (hW : ∀ ⦃X Y : C⦄ ⦃f g : X ⟶ Y⦄, Edge (homEquiv' X Y f) (homEquiv' X Y g) → W f → W g)
    {K : SSet.{max u v}} (b : K ⟶ SimplicialNerve C)
    (hb : ∀ y : Δ[1] ⟶ K, ∃ y', y' ≫ simplicialNerveMap (inclusion P W) = y ≫ b) :
    ∃ b', b' ≫ simplicialNerveMap (inclusion P W) = b := by
  suffices h : Subcomplex.range b ≤ Subcomplex.range (simplicialNerveMap (inclusion P W)) from
    ⟨Subcomplex.lift b h ≫ inv (Subcomplex.toRange (simplicialNerveMap (inclusion P W))), by
      rw [Category.assoc, (IsIso.inv_comp_eq _).2 (Subcomplex.toRange_ι _).symm,
        Subcomplex.lift_ι]⟩
  rintro ⟨n⟩ _ ⟨x, rfl⟩
  induction n using SimplexCategory.rec with | _ n
  let G : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin (n + 1)))) C := b.app _ x
  suffices hG : IsRestricted P W G by
    obtain ⟨H, hH⟩ := hG.exists_comp_eq
    exact ⟨H, (simplicialNerveMap_app _ _ _).trans hH⟩
  -- The edges of the simplex belong to the subcategory.
  have key (i j : Fin (n + 1)) (h : i ≤ j) :
      IsRestricted P W ((SimplicialNerve C).map (SimplexCategory.mkOfLe i j h).op G) := by
    obtain ⟨y, hy⟩ := hb (stdSimplex.map (SimplexCategory.mkOfLe i j h) ≫ SSet.yonedaEquiv.symm x)
    have he : (simplicialNerveMap (inclusion P W)).app _ (SSet.yonedaEquiv y) =
        (SimplicialNerve C).map (SimplexCategory.mkOfLe i j h).op G := by
      rw [← SSet.yonedaEquiv_comp, hy, Category.assoc, ← SSet.yonedaEquiv_naturality,
        SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact he ▸ (simplicialNerveMap_app (inclusion P W) _ _).symm ▸
      isRestricted_comp (P := P) (W := W) (SSet.yonedaEquiv y)
  refine ⟨fun i ↦ (key i.as.down i.as.down le_rfl).1 ⟨⟨0⟩⟩, fun i j x ↦ ?_⟩
  obtain ⟨p, rfl⟩ := nerveEquiv.symm.surjective x
  have hij : i.as.down ≤ j.as.down := ULift.up_le.1 (SimplicialThickening.Path.le p)
  have h := (key _ _ hij).2 ⟨⟨0⟩⟩ ⟨⟨1⟩⟩
    (nerveEquiv.symm (SimplicialThickening.Path.Icc (ULift.up_le.2 (Fin.zero_le 1))))
  let p₀ : i ⟶ j := (SimplicialThickening.functorMap
    (SimplexCategory.mkOfLe _ _ hij).toOrderHom.uliftMap ⟨⟨0⟩⟩ ⟨⟨1⟩⟩).obj
      (SimplicialThickening.Path.Icc (ULift.up_le.2 (Fin.zero_le 1)))
  let l : p₀ ⟶ p := InducedCategory.homMk (homOfLE (by
    rintro _ ⟨⟨k⟩, -, rfl⟩
    fin_cases k
    · exact p.left
    · exact p.right))
  let E := (nerve.edgeMk l).map (G.map i j)
  exact hW (E.ofEq (Equiv.apply_symm_apply _ _).symm (Equiv.apply_symm_apply _ _).symm) h

variable (W) in
/-- The simplicial functor from a wide simplicial subcategory to the restricted simplicial category
without a condition on objects. -/
private noncomputable def toRestricted :
    EnrichedFunctor SSet.{v} (WideSubcategory W) (Restricted (⊤ : ObjectProperty C) W) where
  obj X := ⟨X, trivial⟩
  map X Y := 𝟙 (X ⟶[SSet] Y)
  map_id X := Category.comp_id _
  map_comp X Y Z := by
    rw [id_tensorHom_id]
    exact (Category.comp_id _).trans (Category.id_comp _).symm

variable (W) in
private noncomputable def ofRestricted :
    EnrichedFunctor SSet.{v} (Restricted (⊤ : ObjectProperty C) W) (WideSubcategory W) where
  obj X := X.obj
  map X Y := 𝟙 (X.obj ⟶[SSet] Y.obj)
  map_id X := Category.comp_id _
  map_comp X Y Z := by
    refine (Category.comp_id _).trans ((Category.id_comp _).symm.trans ?_)
    exact congrArg (· ≫ eComp SSet X.obj Y.obj Z.obj) (id_tensorHom_id _ _).symm

/-- **Simplices of a wide subcategory.** A map to the simplicial nerve of `C` factors through the
simplicial nerve of a wide simplicial subcategory if its edges are given by morphisms of this
subcategory. -/
theorem exists_comp_simplicialNerveMap_simplicialInclusion_eq
    (hW : ∀ ⦃X Y : C⦄ ⦃f g : X ⟶ Y⦄, Edge (homEquiv' X Y f) (homEquiv' X Y g) → W f → W g)
    {K : SSet.{max u v}} (b : K ⟶ SimplicialNerve C)
    (hb : ∀ e : K _⦋1⦌, ∃ (X Y : C) (f : X ⟶ Y), W f ∧ (edgeMk f).edge = b.app _ e) :
    ∃ b', b' ≫ simplicialNerveMap (WideSubcategory.simplicialInclusion W) = b := by
  have h₁ : simplicialNerveMap (ofRestricted W) ≫
      simplicialNerveMap (WideSubcategory.simplicialInclusion W) =
        simplicialNerveMap (inclusion ⊤ W) := by
    rw [← simplicialNerveMap_comp]
    refine congrArg simplicialNerveMap (EnrichedFunctor.ext _ (fun _ ↦ rfl) fun X Y ↦ ?_)
    exact (Category.comp_id _).trans (Category.id_comp _)
  have h₂ : simplicialNerveMap (toRestricted W) ≫ simplicialNerveMap (inclusion ⊤ W) =
      simplicialNerveMap (WideSubcategory.simplicialInclusion W) := by
    rw [← simplicialNerveMap_comp]
    refine congrArg simplicialNerveMap (EnrichedFunctor.ext _ (fun _ ↦ rfl) fun X Y ↦ ?_)
    exact (Category.comp_id _).trans (Category.id_comp _)
  obtain ⟨b', hb'⟩ := exists_comp_simplicialNerveMap_inclusion_eq (P := ⊤) hW b fun y ↦ by
    obtain ⟨X, Y, f, hf, h⟩ := hb (SSet.yonedaEquiv y)
    let f' : (⟨X⟩ : WideSubcategory W) ⟶ ⟨Y⟩ := ⟨f, hf⟩
    refine ⟨SSet.yonedaEquiv.symm (edgeMk f').edge ≫ simplicialNerveMap (toRestricted W), ?_⟩
    rw [Category.assoc, h₂]
    refine SSet.yonedaEquiv.injective ?_
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, ← h]
    refine (congrArg Edge.edge (edgeMk_map_simplicialNerveMap
      (WideSubcategory.simplicialInclusion W) f')).trans ((Edge.ofEq_edge _ _ _).trans ?_)
    exact congrArg (fun k ↦ (edgeMk k).edge)
      ((Equiv.symm_apply_eq _).2 (WideSubcategory.eHomEquiv_ι f'))
  exact ⟨b' ≫ simplicialNerveMap (ofRestricted W), by rw [Category.assoc, h₁, hb']⟩

end CategoryTheory.SimplicialNerve
