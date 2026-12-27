/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialCategory.Collage
public import TauCeti.AlgebraicTopology.SimplicialNerve.FiberModel
public import TauCeti.AlgebraicTopology.SimplicialNerve.SimplicialThickening
import TauCeti.AlgebraicTopology.SimplicialNerve.ElementsTerminal
import TauCeti.Order.Hom.ULift

/-!
# Simplices of the simplicial nerve of a collage

Let `M` be a simplicial copresheaf on a simplicial category `C`, and let `H` be a simplicial functor
from `C[Δ^{n+1}]` to the collage of `M` which sends `0` to the cone point and `i + 1` to an object
`X i` of `C`. The mapping simplicial sets give maps from the posets of paths from `0` to `i + 1` to
`M (X i)`. If the restriction of `H` to the other vertices comes from an ordinary functor
`σ : {0, …, n} ⥤ C`, then these maps are compatible with the composition of paths, and they
determine `H`. If moreover `σ` is constant at `X`, every compatible family of maps to `M X` comes
from a simplicial functor `H`.

## Main definitions

* `CategoryTheory.SimplicialCopresheaf.toFunctor`: the ordinary functor underlying a simplicial
  copresheaf.
* `CategoryTheory.SimplicialCopresheaf.coneValue`: the maps given by `H`.

## References

* J. Lurie, *Higher Topos Theory*, §2.2.1 and §2.2.2.
-/

public section

open CategoryTheory EnrichedCategory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

universe v u

namespace CategoryTheory.SimplicialCopresheaf

open SSet

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] (M : SimplicialCopresheaf C)

/-- The ordinary functor underlying a simplicial copresheaf. -/
@[expose, simps obj]
def toFunctor : C ⥤ SSet.{v} where
  obj := M.obj
  map {X Y} f := (ρ_ _).inv ≫ M.obj X ◁ eHomEquiv SSet f ≫ M.act X Y
  map_id X := by rw [eHomEquiv_id, M.act_id]
  map_comp {X Y Z} f g := by
    ext n x
    let z : (M.obj X ⊗ (X ⟶[SSet] Y) ⊗ (Y ⟶[SSet] Z) : SSet.{v}).obj n :=
      (x, ((eHomEquiv SSet f).app n PUnit.unit, (eHomEquiv SSet g).app n PUnit.unit))
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app (M.act_comp X Y Z) n) z
    refine Eq.trans ?_ h.symm
    have h' := ConcreteCategory.congr_hom (NatTrans.congr_app (eHomEquiv_comp SSet f g) n)
      PUnit.unit
    exact congrArg (fun z ↦ (M.act X Z).app n (x, z)) h'

lemma toFunctor_map_app_apply {X Y : C} (f : X ⟶ Y) (n : SimplexCategoryᵒᵖ) (x : (M.obj X).obj n) :
    (M.toFunctor.map f).app n x = (M.act X Y).app n (x, (eHomEquiv SSet f).app n PUnit.unit) :=
  rfl

variable {M} {n : ℕ}

/-- The path from `0` to `i + 1` given by a set with greatest element `i`. -/
@[expose]
def conePath {i : ULift.{v} (Fin (n + 1))} {a b : ULift.{v} (Fin (n + 2))} (ha : a.down = 0)
    (hb : b.down = i.down.succ) : TopSet i ⥤ SimplicialThickening.Path a b where
  obj S :=
    { I := insert a ((fun l : ULift.{v} (Fin (n + 1)) ↦ ULift.up l.down.succ) '' S.val)
      left := Set.mem_insert _ _
      right := Or.inr ⟨i, S.property.1, ULift.ext hb.symm⟩
      left_le := by
        rintro k (rfl | ⟨l, -, rfl⟩)
        · exact le_rfl
        · exact (ha.trans_le (Fin.zero_le _) : a.down ≤ l.down.succ)
      le_right := by
        rintro k (rfl | ⟨l, hl, rfl⟩)
        · exact (ha.trans_le (Fin.zero_le _) : k.down ≤ b.down)
        · exact (hb ▸ Fin.succ_le_succ_iff.2 (S.property.2 l hl) : l.down.succ ≤ b.down) }
  map f := ⟨⟨⟨Set.insert_subset_insert (Set.image_mono (leOfHom f))⟩⟩⟩

/-- The map to `M Y` given by the mapping simplicial sets of a simplicial functor `H` from
`C[Δ^{n+1}]` to the collage of `M`, if `H` sends `a = 0` to the cone point and `b = i + 1` to
`Y`. -/
@[expose]
def coneValue (H : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin (n + 2))))
    (Collage M)) {i : ULift.{v} (Fin (n + 1))} {a b : ULift.{v} (Fin (n + 2))} (ha : a.down = 0)
    (hb : b.down = i.down.succ) {Y : C} (h₀ : H.obj ⟨a⟩ = Collage.conePt M)
    (h₁ : H.obj ⟨b⟩ = Collage.incl M Y) : nerve (TopSet i) ⟶ M.obj Y :=
  nerveMap (conePath ha hb) ≫ H.map ⟨a⟩ ⟨b⟩ ≫ eqToHom (by rw [h₀, h₁]; rfl)

/-- Restriction of simplicial functors along a monotone map that fixes `0`. -/
lemma coneValue_comp {m : ℕ} (H : EnrichedFunctor SSet.{v}
    (SimplicialThickening (ULift.{v} (Fin (n + 2)))) (Collage M))
    (f : ULift.{v} (Fin (m + 2)) →o ULift.{v} (Fin (n + 2)))
    (g : ULift.{v} (Fin (m + 1)) →o ULift.{v} (Fin (n + 1)))
    (hf₀ : (f ⟨0⟩).down = 0) (hf : ∀ i, (f ⟨i.down.succ⟩).down = (g i).down.succ)
    {i : ULift.{v} (Fin (m + 1))} {a b : ULift.{v} (Fin (m + 2))} (ha : a.down = 0)
    (hb : b.down = i.down.succ) {Y : C} (h₀ : H.obj ⟨f a⟩ = Collage.conePt M)
    (h₁ : H.obj ⟨f b⟩ = Collage.incl M Y) :
    coneValue ((SimplicialThickening.functor f).comp SSet H) ha hb h₀ h₁ =
      nerveMapOrderHom (TopSet.map g i) ≫
        coneValue H (i := g i) (a := f a) (b := f b)
          (by obtain ⟨a⟩ := a; subst ha; exact hf₀) (by obtain ⟨b⟩ := b; subst hb; exact hf i)
          h₀ h₁ := by
  have key : nerveMap (conePath ha hb) ≫ (SimplicialThickening.functor f).map ⟨a⟩ ⟨b⟩ =
      nerveMapOrderHom (TopSet.map g i) ≫ nerveMap (conePath (i := g i) (a := f a) (b := f b)
        (by obtain ⟨a⟩ := a; subst ha; exact hf₀)
        (by obtain ⟨b⟩ := b; subst hb; exact hf i)) := by
    ext k x
    refine nerve.ext_of_isThin (C := SimplicialThickening.Path (f a) (f b))
      (funext fun t ↦ SimplicialThickening.Path.ext ?_)
    refine Set.image_insert_eq.trans (congrArg (insert (f a)) ?_)
    refine (Set.image_image _ _ _).trans (.trans ?_ (Set.image_image _ _ _).symm)
    exact congrArg (Set.image · _) (funext fun l ↦ ULift.ext (hf l))
  exact congrArg (· ≫ H.map ⟨f a⟩ ⟨f b⟩ ≫ eqToHom (by rw [h₀, h₁]; rfl)) key

/-- The objects of a simplicial functor to the collage that sends `0` to the cone point. -/
private def coneObj (X : ULift.{v} (Fin (n + 1)) → C)
    (x : SimplicialThickening (ULift.{v} (Fin (n + 2)))) : Collage M :=
  Fin.cases (Collage.conePt M) (fun i ↦ Collage.incl M (X ⟨i⟩)) x.as.down

/-- The inclusion of the vertices other than `0`. -/
abbrev succHom (n : ℕ) : ULift.{v} (Fin (n + 1)) →o ULift.{v} (Fin (n + 2)) :=
  (SimplexCategory.δ (0 : Fin (n + 2))).toOrderHom.uliftMap

private lemma obj_eq_coneObj (H : EnrichedFunctor SSet.{v}
    (SimplicialThickening (ULift.{v} (Fin (n + 2)))) (Collage M))
    (X : ULift.{v} (Fin (n + 1)) → C) (h₀ : H.obj ⟨⟨0⟩⟩ = Collage.conePt M)
    (h : ∀ i, H.obj ⟨⟨i.down.succ⟩⟩ = Collage.incl M (X i)) : H.obj = coneObj X := by
  funext ⟨⟨i⟩⟩
  induction i using Fin.cases with
  | zero => exact h₀
  | succ i => exact h ⟨i⟩

/-- The part from `i` to `j` of a set containing `i` with greatest element `j`. -/
private def tailPath (i j : ULift.{v} (Fin (n + 1))) (h : i ≤ j) :
    {S : TopSet j // i ∈ S.val} ⥤ SimplicialThickening.Path i j where
  obj S :=
    { I := S.val.val ∩ Set.Ici i
      left := ⟨S.property, le_refl i⟩
      right := ⟨S.val.property.1, h⟩
      left_le _ hk := hk.2
      le_right _ hk := S.val.property.2 _ hk.1 }
  map f := ⟨⟨⟨Set.inter_subset_inter_left _ (leOfHom f)⟩⟩⟩

private lemma lift_comp_eComp (i j : ULift.{v} (Fin (n + 1))) (h : i ≤ j) :
    lift (nerveMapOrderHom (TopSet.trunc i j) ≫ nerveMap (conePath (a := ⟨0⟩) rfl rfl))
      (nerveMap (tailPath i j h) ≫ (SimplicialThickening.functor (succHom n)).map ⟨i⟩ ⟨j⟩) ≫
      eComp SSet (⟨⟨0⟩⟩ : SimplicialThickening (ULift.{v} (Fin (n + 2)))) ⟨⟨i.down.succ⟩⟩
        ⟨⟨j.down.succ⟩⟩ =
    nerveMapOrderHom (TopSet.incl i j) ≫ nerveMap (conePath rfl rfl) := by
  ext k x
  refine nerve.ext_of_isThin (C := SimplicialThickening.Path (⟨0⟩ : ULift.{v} (Fin (n + 2)))
    ⟨j.down.succ⟩) (funext fun t ↦ SimplicialThickening.Path.ext ?_)
  let y : ComposableArrows {S : TopSet j // i ∈ S.val} k.unop.len := x
  -- The path from `0` to `j + 1` is the composite at `i + 1` of its two parts.
  change insert _ (_ '' ((y.obj t).val.val ∩ Set.Iic i)) ∪
    (succHom n) '' ((y.obj t).val.val ∩ Set.Ici i) = insert _ (_ '' (y.obj t).val.val)
  rw [Set.insert_union]
  refine congrArg (insert _) ?_
  have : ⇑(succHom n) = fun l ↦ ULift.up l.down.succ := rfl
  rw [this, ← Set.image_union, ← Set.inter_union_distrib_left]
  refine congrArg (Set.image _) (Set.inter_eq_left.2 fun l _ ↦ le_total l i)

/-- The maps given by `H` are compatible with the composition of paths. -/
theorem incl_comp_coneValue (H : EnrichedFunctor SSet.{v}
    (SimplicialThickening (ULift.{v} (Fin (n + 2)))) (Collage M)) (σ : ULift.{v} (Fin (n + 1)) ⥤ C)
    (h₀ : H.obj ⟨⟨0⟩⟩ = Collage.conePt M)
    (h : ∀ i, H.obj ⟨⟨i.down.succ⟩⟩ = Collage.incl M (σ.obj i))
    (hδ : (SimplicialThickening.functor (succHom n)).comp SSet H =
      (SimplicialThickening.ofFunctor σ).comp SSet M.collageι)
    {i j : ULift.{v} (Fin (n + 1))} (hij : i ≤ j) :
    nerveMapOrderHom (TopSet.incl i j) ≫ coneValue H rfl rfl h₀ (h j) =
      nerveMapOrderHom (TopSet.trunc i j) ≫ coneValue H rfl rfl h₀ (h i) ≫
        M.toFunctor.map (σ.map (homOfLE hij)) := by
  have ho := obj_eq_coneObj H σ.obj h₀ h
  obtain ⟨o, m, h₁, h₂⟩ := H
  obtain rfl : o = coneObj σ.obj := ho
  have key : (SimplicialThickening.functor (succHom n)).map ⟨i⟩ ⟨j⟩ ≫
      m ⟨⟨i.down.succ⟩⟩ ⟨⟨j.down.succ⟩⟩ = SimplicialThickening.ofFunctorMap σ ⟨i⟩ ⟨j⟩ :=
    (congrFun (congrFun (eq_of_heq (EnrichedFunctor.mk.inj hδ).2) ⟨i⟩) ⟨j⟩).trans
      (Category.comp_id _)
  let a : nerve {S : TopSet j // i ∈ S.val} ⟶ nerve (SimplicialThickening.Path
    (⟨0⟩ : ULift.{v} (Fin (n + 2))) ⟨i.down.succ⟩) :=
      nerveMapOrderHom (TopSet.trunc i j) ≫ nerveMap (conePath (a := ⟨0⟩) rfl rfl)
  ext k x
  have h₃ := ConcreteCategory.congr_hom (NatTrans.congr_app (lift_comp_eComp i j hij) k) x
  have h₄ := ConcreteCategory.congr_hom (NatTrans.congr_app
    (h₂ ⟨⟨0⟩⟩ ⟨⟨i.down.succ⟩⟩ ⟨⟨j.down.succ⟩⟩) k)
      ((lift a (nerveMap (tailPath i j hij) ≫
        (SimplicialThickening.functor (succHom n)).map ⟨i⟩ ⟨j⟩)).app k x)
  refine (congrArg ((m ⟨⟨0⟩⟩ ⟨⟨j.down.succ⟩⟩).app k) h₃.symm).trans (h₄.trans ?_)
  have h₅ := ConcreteCategory.congr_hom (NatTrans.congr_app key k)
    ((nerveMap (tailPath i j hij)).app k x)
  exact congrArg (fun z ↦ (M.act (σ.obj i) (σ.obj j)).app k ((m ⟨⟨0⟩⟩ ⟨⟨i.down.succ⟩⟩).app k
    (a.app k x), z)) h₅

/-- The set with greatest element `i` given by a path from `0` to `i + 1`. -/
private def pathCone {i : ULift.{v} (Fin (n + 1))} {a b : ULift.{v} (Fin (n + 2))}
    (hb : b.down = i.down.succ) : SimplicialThickening.Path a b ⥤ TopSet i where
  obj P := ⟨{l | ULift.up l.down.succ ∈ P.I}, by
      have : b = ULift.up i.down.succ := ULift.ext hb
      exact this ▸ P.right, fun l hl ↦
        Fin.succ_le_succ_iff.1 (hb ▸ (P.le_right _ hl : l.down.succ ≤ b.down))⟩
  map f := homOfLE fun _ hl ↦ f.hom.down.down hl

private lemma pathCone_conePath {i : ULift.{v} (Fin (n + 1))} {a b : ULift.{v} (Fin (n + 2))}
    (ha : a.down = 0) (hb : b.down = i.down.succ) :
    nerveMap (pathCone (a := a) hb) ≫ nerveMap (conePath ha hb) = 𝟙 _ := by
  ext k x : 4
  refine nerve.ext_of_isThin (C := SimplicialThickening.Path a b)
    (funext fun t ↦ SimplicialThickening.Path.ext ?_)
  let y : ComposableArrows (SimplicialThickening.Path a b) k.unop.len := x
  change insert a (_ '' {l : ULift.{v} (Fin (n + 1)) | ULift.up l.down.succ ∈ (y.obj t).I}) =
    (y.obj t).I
  ext ⟨l⟩
  constructor
  · rintro (h | ⟨l, hl, h⟩)
    · exact h ▸ (y.obj t).left
    · exact h ▸ hl
  · intro hl
    induction l using Fin.cases with
    | zero => exact Or.inl (ULift.ext ha.symm)
    | succ l => exact Or.inr ⟨⟨l⟩, hl, rfl⟩

private lemma conePath_pathCone {i : ULift.{v} (Fin (n + 1))} {a b : ULift.{v} (Fin (n + 2))}
    (ha : a.down = 0) (hb : b.down = i.down.succ) :
    nerveMap (conePath ha hb) ≫ nerveMap (pathCone (a := a) hb) = 𝟙 _ := by
  ext k x : 4
  refine nerve.ext_of_isThin (C := TopSet i) (funext fun t ↦ Subtype.ext ?_)
  let y : ComposableArrows (TopSet i) k.unop.len := x
  change {l | ULift.up l.down.succ ∈ insert a (_ '' (y.obj t).val)} = (y.obj t).val
  ext l
  constructor
  · rintro (h | ⟨l', hl, h⟩)
    · exact absurd ((congrArg ULift.down h).trans ha) (Fin.succ_ne_zero _)
    · obtain rfl : l' = l := ULift.ext (Fin.succ_injective _ (congrArg ULift.down h))
      exact hl
  · exact fun hl ↦ Or.inr ⟨l, hl, rfl⟩

/-- A simplicial functor to the collage which sends only `0` to the cone point is determined by its
restriction to the other vertices and by its values on the paths that start at `0`. -/
theorem eq_of_coneValue_eq {H H' : EnrichedFunctor SSet.{v}
    (SimplicialThickening (ULift.{v} (Fin (n + 2)))) (Collage M)} {X : ULift.{v} (Fin (n + 1)) → C}
    (h₀ : H.obj ⟨⟨0⟩⟩ = Collage.conePt M) (h₀' : H'.obj ⟨⟨0⟩⟩ = Collage.conePt M)
    (h : ∀ i, H.obj ⟨⟨i.down.succ⟩⟩ = Collage.incl M (X i))
    (h' : ∀ i, H'.obj ⟨⟨i.down.succ⟩⟩ = Collage.incl M (X i))
    (hδ : (SimplicialThickening.functor (succHom n)).comp SSet H =
      (SimplicialThickening.functor (succHom n)).comp SSet H')
    (hv : ∀ i, coneValue H rfl rfl h₀ (h i) = coneValue H' rfl rfl h₀' (h' i)) : H = H' := by
  have ho := obj_eq_coneObj H X h₀ h
  have ho' := obj_eq_coneObj H' X h₀' h'
  obtain ⟨o, m, h₁, h₂⟩ := H
  obtain ⟨o', m', h₁', h₂'⟩ := H'
  obtain rfl : o = coneObj X := ho
  obtain rfl : o' = coneObj X := ho'
  have key := eq_of_heq (EnrichedFunctor.mk.inj hδ).2
  obtain rfl : m = m' := by
    funext ⟨⟨i⟩⟩ ⟨⟨j⟩⟩
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => exact toUnit_unique _ _
      | succ j =>
        have := congrArg (nerveMap (pathCone (a := ⟨0⟩) rfl) ≫ ·) (hv ⟨j⟩)
        exact (congrArg (· ≫ m ⟨⟨0⟩⟩ ⟨⟨j.succ⟩⟩) (pathCone_conePath rfl rfl)).symm.trans
          (this.trans (congrArg (· ≫ m' ⟨⟨0⟩⟩ ⟨⟨j.succ⟩⟩) (pathCone_conePath rfl rfl)))
    | succ i =>
      induction j using Fin.cases with
      | zero =>
        ext q s
        have : (⟨i.succ⟩ : ULift.{v} (Fin (n + 2))) ≤ ⟨0⟩ := SimplicialThickening.Path.le
          ((s : ComposableArrows (SimplicialThickening.Path _ _) _).obj 0)
        exact absurd (show i.succ ≤ 0 from this) (Fin.succ_pos i).not_ge
      | succ j =>
        ext q s
        obtain ⟨s, rfl⟩ := SimplicialThickening.surjective_functor_map_app (succHom n)
          (ULift.map_injective.2 (Fin.succAbove_right_injective (p := (0 : Fin (n + 2)))))
          ⟨⟨i⟩⟩ ⟨⟨j⟩⟩
          (fun k hk ↦
            OrderHom.mem_range_uliftMap_iff.2 (Fin.exists_succAbove_eq
              (y := (0 : Fin (n + 2))) (x := k.down) fun h₀ ↦ by
                have : i.succ ≤ k.down := hk.1
                rw [h₀] at this
                exact absurd this (Fin.succ_pos i).not_ge)) q s
        exact congrArg (fun φ ↦ φ.app q s) (congrFun (congrFun key ⟨⟨i⟩⟩) ⟨⟨j⟩⟩)
  rfl

section family

variable {X : C} (a : CoherentFamily (M.obj X) (op ⦋n⦌))

private lemma false_of_simplex {i : Fin (n + 1)} {q : SimplexCategoryᵒᵖ}
    (s : ((⟨⟨i.succ⟩⟩ : SimplicialThickening (ULift.{v} (Fin (n + 2)))) ⟶[SSet] ⟨⟨0⟩⟩).obj q) :
    False := by
  have : (⟨i.succ⟩ : ULift.{v} (Fin (n + 2))) ≤ ⟨0⟩ := SimplicialThickening.Path.le
    ((s : ComposableArrows (SimplicialThickening.Path _ _) _).obj 0)
  exact absurd (show i.succ ≤ 0 from this) (Fin.succ_pos i).not_ge

/-- The map from an empty mapping simplicial set of the simplicial thickening. -/
private def fromEmpty (i : Fin (n + 1)) (Y : SSet.{v}) :
    ((⟨⟨i.succ⟩⟩ : SimplicialThickening (ULift.{v} (Fin (n + 2)))) ⟶[SSet] ⟨⟨0⟩⟩) ⟶ Y where
  app q := ↾fun s ↦ (false_of_simplex s).elim
  naturality q q' f := by
    ext s
    exact (false_of_simplex s).elim

/-- The maps of mapping simplicial sets of the simplicial functor given by a coherent family. -/
private noncomputable def familyMap : ∀ i j : Fin (n + 2),
    ((⟨⟨i⟩⟩ : SimplicialThickening (ULift.{v} (Fin (n + 2)))) ⟶[SSet] ⟨⟨j⟩⟩) ⟶
      ((coneObj (fun _ ↦ X) ⟨⟨i⟩⟩ : Collage M) ⟶[SSet] coneObj (fun _ ↦ X) ⟨⟨j⟩⟩) :=
  Fin.cases (Fin.cases (toUnit _) fun j ↦ nerveMap (pathCone rfl) ≫ a.app ⟨j⟩) fun i ↦
    Fin.cases (fromEmpty i _) fun _ ↦ (toUnit _ ≫ eHomEquiv SSet (𝟙 X) : _ ⟶ (X ⟶[SSet] X))

/-- The union of a path from `0` to `j + 1` and a path from `j + 1` to `k + 1`, as a set containing
`j` with greatest element `k`. -/
private def unionCone (j k : ULift.{v} (Fin (n + 1))) (hjk : j ≤ k) :
    SimplicialThickening.Path (⟨0⟩ : ULift.{v} (Fin (n + 2))) ⟨j.down.succ⟩ ×
      SimplicialThickening.Path (⟨j.down.succ⟩ : ULift.{v} (Fin (n + 2))) ⟨k.down.succ⟩ ⥤
      {S : TopSet k // j ∈ S.val} where
  obj P := ⟨⟨{l | ULift.up l.down.succ ∈ P.1.I ∪ P.2.I}, Or.inr P.2.right, fun l hl ↦
    hl.elim (fun hl ↦ (Fin.succ_le_succ_iff.1 (P.1.le_right _ hl : l.down.succ ≤ _)).trans hjk)
      fun hl ↦ Fin.succ_le_succ_iff.1 (P.2.le_right _ hl : l.down.succ ≤ _)⟩, Or.inl P.1.right⟩
  map f := homOfLE fun _ hl ↦ hl.imp (fun h ↦ f.1.hom.down.down h) fun h ↦ f.2.hom.down.down h

private lemma familyMap_comp_succ (j k : Fin (n + 1)) (q : SimplexCategoryᵒᵖ)
    (p : ((⟨⟨0⟩⟩ : SimplicialThickening (ULift.{v} (Fin (n + 2)))) ⟶[SSet] ⟨⟨j.succ⟩⟩).obj q)
    (r : ((⟨⟨j.succ⟩⟩ : SimplicialThickening (ULift.{v} (Fin (n + 2)))) ⟶[SSet] ⟨⟨k.succ⟩⟩).obj q) :
    (a.app ⟨k⟩).app q ((nerveMap (pathCone rfl)).app q ((eComp SSet
      (⟨⟨0⟩⟩ : SimplicialThickening (ULift.{v} (Fin (n + 2))))
      (⟨⟨j.succ⟩⟩ : SimplicialThickening (ULift.{v} (Fin (n + 2))))
      (⟨⟨k.succ⟩⟩ : SimplicialThickening (ULift.{v} (Fin (n + 2))))).app q
        ((p, r) : ((_ ⊗ _ : SSet.{v}).obj q)))) =
      (a.app ⟨j⟩).app q ((nerveMap (pathCone rfl)).app q p) := by
  let p' : ComposableArrows (SimplicialThickening.Path (⟨0⟩ : ULift.{v} (Fin (n + 2)))
    ⟨j.succ⟩) q.unop.len := p
  let r' : ComposableArrows (SimplicialThickening.Path (⟨j.succ⟩ : ULift.{v} (Fin (n + 2)))
    ⟨k.succ⟩) q.unop.len := r
  have hjk : j ≤ k := Fin.succ_le_succ_iff.1 (SimplicialThickening.Path.le (r'.obj 0) :)
  let y : (nerve {S : TopSet (⟨k⟩ : ULift.{v} (Fin (n + 1))) // ⟨j⟩ ∈ S.val}).obj q :=
    p'.prod' r' ⋙ unionCone ⟨j⟩ ⟨k⟩ hjk
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (a.comp ⟨j⟩ ⟨k⟩ hjk) q) y
  have h₁ : (nerveMapOrderHom (TopSet.trunc (⟨j⟩ : ULift.{v} (Fin (n + 1))) ⟨k⟩)).app q y =
      (nerveMap (pathCone rfl)).app q p := by
    refine nerve.ext_of_isThin (C := TopSet _) (funext fun t ↦ Subtype.ext ?_)
    change {l : ULift.{v} (Fin (n + 1)) | ULift.up l.down.succ ∈ (p'.obj t).I ∪ (r'.obj t).I} ∩
      Set.Iic ⟨j⟩ = {l | ULift.up l.down.succ ∈ (p'.obj t).I}
    ext l
    constructor
    · rintro ⟨hl | hl, hlj⟩
      · exact hl
      · have h₂ : j ≤ l.down := Fin.succ_le_succ_iff.1 ((r'.obj t).left_le _ hl)
        obtain rfl : l = ⟨j⟩ := le_antisymm hlj h₂
        exact (p'.obj t).right
    · exact fun hl ↦ ⟨Or.inl hl, Fin.succ_le_succ_iff.1 ((p'.obj t).le_right _ hl)⟩
  exact h.trans (congrArg ((a.app ⟨j⟩).app q) h₁)

/-- **Every coherent family of maps comes from a simplicial functor.** -/
theorem exists_coneValue_eq : ∃ (H : EnrichedFunctor SSet.{v}
    (SimplicialThickening (ULift.{v} (Fin (n + 2)))) (Collage M))
    (h₀ : H.obj ⟨⟨0⟩⟩ = Collage.conePt M)
    (h : ∀ i : ULift.{v} (Fin (n + 1)), H.obj ⟨⟨i.down.succ⟩⟩ = Collage.incl M X),
    (SimplicialThickening.functor (succHom n)).comp SSet H =
      (SimplicialThickening.ofFunctor ((Functor.const _).obj X)).comp SSet M.collageι ∧
      ∀ i, coneValue H rfl rfl h₀ (h i) = a.app i := by
  let H : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin (n + 2)))) (Collage M) :=
    { obj := coneObj fun _ ↦ X
      map i j := familyMap a i.as.down j.as.down
      map_id := by
        rintro ⟨⟨i⟩⟩
        induction i using Fin.cases with
        | zero => exact toUnit_unique _ _
        | succ i =>
          refine (congrArg (· ≫ eHomEquiv SSet (𝟙 X)) (toUnit_unique
            (eId SSet (⟨⟨i.succ⟩⟩ : SimplicialThickening (ULift.{v} (Fin (n + 2)))) ≫ toUnit _)
            (𝟙 _))).trans ((Category.id_comp _).trans (eHomEquiv_id SSet X))
      map_comp := by
        rintro ⟨⟨i⟩⟩ ⟨⟨j⟩⟩ ⟨⟨k⟩⟩
        induction i using Fin.cases with
        | zero =>
          induction j using Fin.cases with
          | zero =>
            induction k using Fin.cases with
            | zero => exact toUnit_unique _ _
            | succ k =>
              ext q ⟨p, r⟩
              let p' : ComposableArrows (SimplicialThickening.Path (⟨0⟩ : ULift.{v} (Fin (n + 2)))
                ⟨0⟩) q.unop.len := p
              refine congrArg ((a.app ⟨k⟩).app q) (nerve.ext_of_isThin (C := TopSet _)
                (funext fun t ↦ Subtype.ext (Set.ext fun l ↦ or_iff_right fun hl ↦ ?_)))
              exact absurd (show l.down.succ ≤ 0 from (p'.obj t).le_right _ hl)
                (Fin.succ_pos _).not_ge
          | succ j =>
            induction k using Fin.cases with
            | zero => exact toUnit_unique _ _
            | succ k =>
              ext q ⟨p, r⟩
              refine (familyMap_comp_succ a j k q p r).trans ?_
              exact (ConcreteCategory.congr_hom (NatTrans.congr_app (M.toFunctor.map_id X) q)
                ((a.app ⟨j⟩).app q ((nerveMap (pathCone rfl)).app q p))).symm
        | succ i =>
          induction j using Fin.cases with
          | zero =>
            ext q ⟨p, r⟩
            exact (false_of_simplex p).elim
          | succ j =>
            induction k using Fin.cases with
            | zero =>
              ext q ⟨p, r⟩
              exact (false_of_simplex r).elim
            | succ k =>
              refine .trans ?_ (toUnit_eHomEquiv_tensorHom_comp_eComp (𝟙 X) (𝟙 X)).symm
              rw [Category.id_comp]
              rfl }
  refine ⟨H, rfl, fun _ ↦ rfl, ?_, fun i ↦ ?_⟩
  · refine EnrichedFunctor.ext SSet (fun _ ↦ rfl) fun i j ↦ ?_
    refine (Category.comp_id _).trans (.trans ?_ (Category.comp_id _).symm)
    by_cases hij : i.as ≤ j.as
    · rfl
    · ext q s
      exact absurd (SimplicialThickening.Path.le
        ((s : ComposableArrows (SimplicialThickening.Path _ _) _).obj 0)) hij
  · exact (congrArg (· ≫ a.app i) (conePath_pathCone rfl rfl)).trans (Category.id_comp _)

end family

end CategoryTheory.SimplicialCopresheaf
