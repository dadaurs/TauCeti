/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks
public import TauCeti.CategoryTheory.Sites.Descent.IsPrestack

/-!
# Restricting descent data along a functor

Let `q : D ⥤ C` be a functor and `F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat` a pseudofunctor. The
restriction of `F` along `q` is the pseudofunctor `q.op.toPseudofunctor.comp F` on `D`: its fibre
over `X : D` is the fibre of `F` over `q.obj X`, and its pullback along a morphism `g` of `D` is
the pullback of `F` along `q.map g`.

For a family `f i : X i ⟶ S` of morphisms of `D`, a descent datum for `F` relative to the image
family `q.map (f i)` restricts to a descent datum for `q.op.toPseudofunctor.comp F` relative to
`f`: one keeps the compatibility morphisms over the objects `q.obj Y`
(`Pseudofunctor.DescentData.compInverse`). This needs no assumption, and it is compatible with
the functors from the fibre over `q.obj S`
(`Pseudofunctor.DescentData.toDescentDataCompCompInverseIso`).

When `D` has pullbacks and `q` preserves them, the restriction is an equivalence
(`Pseudofunctor.DescentData.compEquivalence`). Its quasi-inverse
`Pseudofunctor.DescentData.compFunctor` extends a descent datum `E` for the restriction to all
objects of `C`: maps `g₁ : Z ⟶ q.obj (X i₁)` and `g₂ : Z ⟶ q.obj (X i₂)` which agree in
`q.obj S` factor through `q.obj (pullback (f i₁) (f i₂))`, and the compatibility morphism over
`Z` is the pullback along this factorization of the compatibility morphism of `E` over
`pullback (f i₁) (f i₂)` (`Pseudofunctor.DescentData.compHom`). It is computed by any
factorization of `g₁` and `g₂` through the image of an object of `D` over the family
(`Pseudofunctor.DescentData.compHom_eq_pullHom`).

Consequently `q.op.toPseudofunctor.comp F` satisfies descent of morphisms, respectively effective
descent, relative to a presieve `R` of `D` if and only if `F` does relative to the image presieve
`R.map q` (`Pseudofunctor.isPrestackFor_toPseudofunctor_comp_iff`,
`Pseudofunctor.isStackFor_toPseudofunctor_comp_iff`), with the versions for families of morphisms
`Pseudofunctor.isPrestackFor_toPseudofunctor_comp_ofArrows_iff` and
`Pseudofunctor.isStackFor_toPseudofunctor_comp_ofArrows_iff`.

## Implementation notes

The cocycle condition of the extended descent datum over `Z : C` involves three maps
`Z ⟶ q.obj (X i)`. It is deduced from the cocycle condition of `E` over an object of `D`, the
triple overlap `pullback (pullback.snd (f i₁) (f i₂)) (pullback.fst (f i₂) (f i₃))`, through
whose image the three maps factor. This is why `q` is assumed to preserve all pullbacks of `D`
and not only the pullbacks `pullback (f i) (f j)` of the family: with the latter alone there need
not be any object of `D` over which the three compatibility morphisms can be compared.

The case `q = Over.forget U` is `Pseudofunctor.DescentData.overEquivalence`, where every object
of `C` over the family lifts to `D` and no pullback is needed.

The descent data, `IsPrestackFor` and `IsStackFor` used here are Mathlib's, by Joël Riou and
Christian Merten.
-/

public section

universe t v₁ u₁ v' v u' u

namespace CategoryTheory.Pseudofunctor

open Opposite Bicategory LocallyDiscreteOpToCat Limits

variable {C : Type u} [Category.{v} C] {D : Type u₁} [Category.{v₁} D] (q : D ⥤ C)
  (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'})

namespace DescentData

variable {ι : Type t} {S : D} {X : ι → D} (f : ∀ i, X i ⟶ S)

/-- The functor from descent data for `F` relative to the image family `q.map (f i)` to descent
data for the restriction `q.op.toPseudofunctor.comp F` relative to `f`. It keeps the objects; over
`r : Y ⟶ S` in `D`, the morphisms of the image are those of the given descent datum over
`q.map r`. -/
@[expose, simps]
def compInverse :
    F.DescentData (fun i ↦ q.map (f i)) ⥤ (q.op.toPseudofunctor.comp F).DescentData f where
  obj E :=
    { obj := E.obj
      hom Y r i₁ i₂ f₁ f₂ hf₁ hf₂ :=
        E.hom (q.map r) (q.map f₁) (q.map f₂) (by rw [← hf₁, q.map_comp])
          (by rw [← hf₂, q.map_comp])
      pullHom_hom Y' Y g r r' hr i₁ i₂ f₁ f₂ hf₁ hf₂ gf₁ gf₂ hgf₁ hgf₂ :=
        (pullHom_toPseudofunctor_comp (F := F) q _ _ _ _ _ _).trans (E.pullHom_hom _ _ _
          (by rw [← hr, q.map_comp]) _ _ (by rw [← hf₁, q.map_comp]) (by rw [← hf₂, q.map_comp])
          _ _ (by rw [← hgf₁, q.map_comp]) (by rw [← hgf₂, q.map_comp]))
      hom_self Y r i g hg := E.hom_self _ _ (by rw [← hg, q.map_comp])
      hom_comp Y r i₁ i₂ i₃ f₁ f₂ f₃ hf₁ hf₂ hf₃ := E.hom_comp _ _ _ _
        (by rw [← hf₁, q.map_comp]) (by rw [← hf₂, q.map_comp]) (by rw [← hf₃, q.map_comp]) }
  map φ :=
    { hom := φ.hom
      comm _ r _ _ f₁ f₂ hf₁ hf₂ := φ.comm (q.map r) (q.map f₁) (q.map f₂)
        (by rw [← hf₁, q.map_comp]) (by rw [← hf₂, q.map_comp]) }

/-- Pulling back an object of `F` over `q.obj S` along the image family `q.map (f i)`, then
restricting the descent datum to `D`, is pulling it back along `f` for the restriction
`q.op.toPseudofunctor.comp F`. The isomorphism has identity components. -/
@[expose]
def toDescentDataCompCompInverseIso :
    F.toDescentData (fun i ↦ q.map (f i)) ⋙ compInverse q F f ≅
      (q.op.toPseudofunctor.comp F).toDescentData f :=
  NatIso.ofComponents (fun M ↦ isoMk (fun _ ↦ Iso.refl _) (fun _ r i₁ i₂ f₁ f₂ hf₁ hf₂ ↦ by
      -- The objects of the two descent data agree only after unfolding `compInverse q F f` and
      -- `Pseudofunctor.comp`, so the goal is not type-correct at reducible transparency and
      -- `erw` is needed to see the identities `F.map (𝟙 _)`.
      erw [Iso.refl_hom, Functor.map_id, Functor.map_id, Category.id_comp, Category.comp_id]
      -- Both sides are the composites of the comparisons of `F`, respectively of its
      -- restriction, which agree by `comp_mapComp'_eq_mapComp'`.
      have h₁ := comp_mapComp'_eq_mapComp' q.op.toPseudofunctor F (f i₁).op.toLoc f₁.op.toLoc
        r.op.toLoc (by rw [← hf₁]; rfl)
      have h₂ := comp_mapComp'_eq_mapComp' q.op.toPseudofunctor F (f i₂).op.toLoc f₂.op.toLoc
        r.op.toLoc (by rw [← hf₂]; rfl)
      exact congr($(h₁).inv.toNatTrans.app M ≫ $(h₂).hom.toNatTrans.app M)))
    (fun _ ↦ by
      ext
      exact (Category.comp_id _).trans (Category.id_comp _).symm)

/-- The isomorphism `toDescentDataCompCompInverseIso` has identity components. -/
@[simp]
lemma toDescentDataCompCompInverseIso_hom_app_hom (M : F.obj (.mk (op (q.obj S)))) (i : ι) :
    ((toDescentDataCompCompInverseIso q F f).hom.app M).hom i =
      𝟙 ((F.map (q.map (f i)).op.toLoc).toFunctor.obj M) :=
  rfl

/-- The inverse of the isomorphism `toDescentDataCompCompInverseIso` has identity components. -/
@[simp]
lemma toDescentDataCompCompInverseIso_inv_app_hom (M : F.obj (.mk (op (q.obj S)))) (i : ι) :
    ((toDescentDataCompCompInverseIso q F f).inv.app M).hom i =
      𝟙 ((F.map (q.map (f i)).op.toLoc).toFunctor.obj M) :=
  rfl

section

variable [HasPullbacks D] [PreservesLimitsOfShape WalkingCospan q]

variable {q F f}

/-- The compatibility morphism over an object `Z` of `C` of the extension to `C` of a descent
datum `E` for the restriction `q.op.toPseudofunctor.comp F`: the maps `g₁ : Z ⟶ q.obj (X i₁)` and
`g₂ : Z ⟶ q.obj (X i₂)`, which agree in `q.obj S`, factor through the image under `q` of
`pullback (f i₁) (f i₂)`, and this is the pullback along the factorization of the compatibility
morphism of `E` over `pullback (f i₁) (f i₂)`. -/
noncomputable def compHom (E : (q.op.toPseudofunctor.comp F).DescentData f) ⦃Z : C⦄ ⦃i₁ i₂ : ι⦄
    (g₁ : Z ⟶ q.obj (X i₁)) (g₂ : Z ⟶ q.obj (X i₂))
    (h : g₁ ≫ q.map (f i₁) = g₂ ≫ q.map (f i₂)) :
    (F.map g₁.op.toLoc).toFunctor.obj (E.obj i₁) ⟶ (F.map g₂.op.toLoc).toFunctor.obj (E.obj i₂) :=
  pullHom (F := F) (M₁ := E.obj i₁) (M₂ := E.obj i₂) (f₁ := q.map (pullback.fst (f i₁) (f i₂)))
    (f₂ := q.map (pullback.snd (f i₁) (f i₂)))
    (E.hom (pullback.fst (f i₁) (f i₂) ≫ f i₁) (pullback.fst (f i₁) (f i₂))
      (pullback.snd (f i₁) (f i₂)) rfl pullback.condition.symm)
    (((IsPullback.of_hasPullback (f i₁) (f i₂)).map q).lift g₁ g₂ h) g₁ g₂
    (IsPullback.lift_fst _ _ _ _) (IsPullback.lift_snd _ _ _ _)

/-- The compatibility morphism `compHom E g₁ g₂` is computed by any factorization of `g₁` and
`g₂` through the image under `q` of an object `W` of `D` over the family: it is the pullback
along `u : Z ⟶ q.obj W` of the compatibility morphism of `E` over `W`. -/
lemma compHom_eq_pullHom (E : (q.op.toPseudofunctor.comp F).DescentData f) ⦃W : D⦄ (w : W ⟶ S)
    ⦃i₁ i₂ : ι⦄ (a₁ : W ⟶ X i₁) (a₂ : W ⟶ X i₂) (ha₁ : a₁ ≫ f i₁ = w) (ha₂ : a₂ ≫ f i₂ = w)
    ⦃Z : C⦄ (u : Z ⟶ q.obj W) (g₁ : Z ⟶ q.obj (X i₁)) (g₂ : Z ⟶ q.obj (X i₂))
    (hg₁ : u ≫ q.map a₁ = g₁) (hg₂ : u ≫ q.map a₂ = g₂) :
    compHom E g₁ g₂ (by rw [← hg₁, ← hg₂, Category.assoc, Category.assoc, ← q.map_comp,
      ← q.map_comp, ha₁, ha₂]) =
      pullHom (F := F) (M₁ := E.obj i₁) (M₂ := E.obj i₂) (f₁ := q.map a₁) (f₂ := q.map a₂)
        (E.hom w a₁ a₂ ha₁ ha₂) u g₁ g₂ hg₁ hg₂ := by
  -- The compatibility morphism over `W` is pulled back from `pullback (f i₁) (f i₂)`.
  have h := E.pullHom_hom (pullback.lift a₁ a₂ (ha₁.trans ha₂.symm))
    (pullback.fst (f i₁) (f i₂) ≫ f i₁) w (by simp [ha₁]) (pullback.fst (f i₁) (f i₂))
    (pullback.snd (f i₁) (f i₂)) rfl pullback.condition.symm a₁ a₂ (by simp) (by simp)
  rw [← h, pullHom_toPseudofunctor_comp (F := F)]
  refine Eq.trans ?_ (pullHom_pullHom (F := F) _ _ _ _ _ _ _ (by simp [← q.map_comp])
    (by simp [← q.map_comp]) hg₁ hg₂).symm
  -- The two maps `Z ⟶ q.obj (pullback (f i₁) (f i₂))` agree, as `q` preserves this pullback.
  have hu : u ≫ q.map (pullback.lift a₁ a₂ (ha₁.trans ha₂.symm)) =
      ((IsPullback.of_hasPullback (f i₁) (f i₂)).map q).lift g₁ g₂
        (by rw [← hg₁, ← hg₂, Category.assoc, Category.assoc, ← q.map_comp, ← q.map_comp,
          ha₁, ha₂]) := by
    apply ((IsPullback.of_hasPullback (f i₁) (f i₂)).map q).hom_ext <;>
      simp [← q.map_comp, hg₁, hg₂]
  unfold compHom
  congr 1
  exact hu.symm

/-- The compatibility morphisms `compHom E` are compatible with pullback along morphisms of
`C`. -/
lemma pullHom_compHom (E : (q.op.toPseudofunctor.comp F).DescentData f) ⦃Z : C⦄ ⦃i₁ i₂ : ι⦄
    (g₁ : Z ⟶ q.obj (X i₁)) (g₂ : Z ⟶ q.obj (X i₂))
    (h : g₁ ≫ q.map (f i₁) = g₂ ≫ q.map (f i₂)) ⦃Z' : C⦄ (g : Z' ⟶ Z)
    (gg₁ : Z' ⟶ q.obj (X i₁)) (gg₂ : Z' ⟶ q.obj (X i₂)) (hgg₁ : g ≫ g₁ = gg₁)
    (hgg₂ : g ≫ g₂ = gg₂) :
    pullHom (compHom E g₁ g₂ h) g gg₁ gg₂ hgg₁ hgg₂ =
      compHom E gg₁ gg₂ (by rw [← hgg₁, ← hgg₂, Category.assoc, Category.assoc, h]) := by
  rw [compHom_eq_pullHom E (pullback.fst (f i₁) (f i₂) ≫ f i₁) (pullback.fst (f i₁) (f i₂))
    (pullback.snd (f i₁) (f i₂)) rfl pullback.condition.symm
    (g ≫ ((IsPullback.of_hasPullback (f i₁) (f i₂)).map q).lift g₁ g₂ h) gg₁ gg₂
    (by simp [hgg₁]) (by simp [hgg₂])]
  exact pullHom_pullHom (F := F) _ _ _ _ _ _ _ _ _ _ _

/-- The compatibility morphism `compHom E g g` is the identity. -/
@[simp]
lemma compHom_self (E : (q.op.toPseudofunctor.comp F).DescentData f) ⦃Z : C⦄ ⦃i : ι⦄
    (g : Z ⟶ q.obj (X i)) : compHom E g g rfl = 𝟙 _ := by
  rw [compHom_eq_pullHom E (f i) (𝟙 _) (𝟙 _) (Category.id_comp _) (Category.id_comp _) g g g
    (by simp) (by simp), E.hom_self _ _ (Category.id_comp _)]
  exact pullHom_id_self (F := F) _ _ _ _

/-- Three maps `gₖ : Z ⟶ q.obj (X iₖ)` which agree in `q.obj S` factor through the image under
`q` of an object of `D` over the three members `X iₖ` of the family, namely the triple overlap
`pullback (pullback.snd (f i₁) (f i₂)) (pullback.fst (f i₂) (f i₃))`. -/
private lemma exists_lift₃ ⦃Z : C⦄ ⦃i₁ i₂ i₃ : ι⦄ (g₁ : Z ⟶ q.obj (X i₁))
    (g₂ : Z ⟶ q.obj (X i₂)) (g₃ : Z ⟶ q.obj (X i₃))
    (h₁₂ : g₁ ≫ q.map (f i₁) = g₂ ≫ q.map (f i₂))
    (h₂₃ : g₂ ≫ q.map (f i₂) = g₃ ≫ q.map (f i₃)) :
    ∃ (W : D) (w : W ⟶ S) (a₁ : W ⟶ X i₁) (a₂ : W ⟶ X i₂) (a₃ : W ⟶ X i₃) (u : Z ⟶ q.obj W),
      a₁ ≫ f i₁ = w ∧ a₂ ≫ f i₂ = w ∧ a₃ ≫ f i₃ = w ∧
        u ≫ q.map a₁ = g₁ ∧ u ≫ q.map a₂ = g₂ ∧ u ≫ q.map a₃ = g₃ := by
  let u₁₂ := ((IsPullback.of_hasPullback (f i₁) (f i₂)).map q).lift g₁ g₂ h₁₂
  let u₂₃ := ((IsPullback.of_hasPullback (f i₂) (f i₃)).map q).lift g₂ g₃ h₂₃
  have hW := (IsPullback.of_hasPullback (pullback.snd (f i₁) (f i₂))
    (pullback.fst (f i₂) (f i₃))).map q
  refine ⟨_, pullback.fst _ _ ≫ pullback.fst _ _ ≫ f i₁, pullback.fst _ _ ≫ pullback.fst _ _,
    pullback.fst _ _ ≫ pullback.snd _ _, pullback.snd _ _ ≫ pullback.snd _ _,
    hW.lift u₁₂ u₂₃ (by simp [u₁₂, u₂₃]), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp
  · rw [Category.assoc, pullback.condition (f := f i₁)]
  · rw [Category.assoc, ← pullback.condition (f := f i₂) (g := f i₃), ← pullback.condition_assoc,
      pullback.condition (f := f i₁)]
  · simp [u₁₂]
  · simp [u₁₂]
  · simp [u₂₃]

/-- The compatibility morphisms `compHom E` satisfy the cocycle condition. -/
@[reassoc (attr := simp)]
lemma compHom_comp (E : (q.op.toPseudofunctor.comp F).DescentData f) ⦃Z : C⦄ ⦃i₁ i₂ i₃ : ι⦄
    (g₁ : Z ⟶ q.obj (X i₁)) (g₂ : Z ⟶ q.obj (X i₂)) (g₃ : Z ⟶ q.obj (X i₃))
    (h₁₂ : g₁ ≫ q.map (f i₁) = g₂ ≫ q.map (f i₂))
    (h₂₃ : g₂ ≫ q.map (f i₂) = g₃ ≫ q.map (f i₃)) :
    compHom E g₁ g₂ h₁₂ ≫ compHom E g₂ g₃ h₂₃ = compHom E g₁ g₃ (h₁₂.trans h₂₃) := by
  obtain ⟨W, w, a₁, a₂, a₃, u, ha₁, ha₂, ha₃, hg₁, hg₂, hg₃⟩ := exists_lift₃ g₁ g₂ g₃ h₁₂ h₂₃
  rw [compHom_eq_pullHom E w a₁ a₂ ha₁ ha₂ u g₁ g₂ hg₁ hg₂,
    compHom_eq_pullHom E w a₂ a₃ ha₂ ha₃ u g₂ g₃ hg₂ hg₃,
    compHom_eq_pullHom E w a₁ a₃ ha₁ ha₃ u g₁ g₃ hg₁ hg₃, ← E.hom_comp w a₁ a₂ a₃ ha₁ ha₂ ha₃]
  exact (pullHom_comp (F := F) _ _ _ _ _ _ _ _ _).symm

/-- A morphism of descent data for the restriction `q.op.toPseudofunctor.comp F` commutes with
the compatibility morphisms `compHom` over the objects of `C`. -/
lemma compHom_comm {E₁ E₂ : (q.op.toPseudofunctor.comp F).DescentData f} (φ : E₁ ⟶ E₂)
    ⦃Z : C⦄ ⦃i₁ i₂ : ι⦄ (g₁ : Z ⟶ q.obj (X i₁)) (g₂ : Z ⟶ q.obj (X i₂))
    (h : g₁ ≫ q.map (f i₁) = g₂ ≫ q.map (f i₂)) :
    (F.map g₁.op.toLoc).toFunctor.map (φ.hom i₁) ≫ compHom E₂ g₁ g₂ h =
      compHom E₁ g₁ g₂ h ≫ (F.map g₂.op.toLoc).toFunctor.map (φ.hom i₂) := by
  have hφ := φ.comm (pullback.fst (f i₁) (f i₂) ≫ f i₁) (pullback.fst (f i₁) (f i₂))
    (pullback.snd (f i₁) (f i₂)) rfl pullback.condition.symm
  let u := ((IsPullback.of_hasPullback (f i₁) (f i₂)).map q).lift g₁ g₂ h
  have hu₁ : u ≫ q.map (pullback.fst (f i₁) (f i₂)) = g₁ := IsPullback.lift_fst _ _ _ _
  have hu₂ : u ≫ q.map (pullback.snd (f i₁) (f i₂)) = g₂ := IsPullback.lift_snd _ _ _ _
  -- Pull the commutative square of `φ` over `pullback (f i₁) (f i₂)` back along `u`.
  have e₁ := pullHom_comp (F := F) (M₁ := E₁.obj i₁) (M₂ := E₂.obj i₁) (M₃ := E₂.obj i₂)
    (f₁ := q.map (pullback.fst (f i₁) (f i₂))) (f₂ := q.map (pullback.fst (f i₁) (f i₂)))
    (f₃ := q.map (pullback.snd (f i₁) (f i₂)))
    ((F.map (q.map (pullback.fst (f i₁) (f i₂))).op.toLoc).toFunctor.map (φ.hom i₁))
    (E₂.hom (pullback.fst (f i₁) (f i₂) ≫ f i₁) (pullback.fst (f i₁) (f i₂))
      (pullback.snd (f i₁) (f i₂)) rfl pullback.condition.symm) u g₁ g₁ g₂ hu₁ hu₁ hu₂
  have e₂ := pullHom_comp (F := F) (M₁ := E₁.obj i₁) (M₂ := E₁.obj i₂) (M₃ := E₂.obj i₂)
    (f₁ := q.map (pullback.fst (f i₁) (f i₂))) (f₂ := q.map (pullback.snd (f i₁) (f i₂)))
    (f₃ := q.map (pullback.snd (f i₁) (f i₂)))
    (E₁.hom (pullback.fst (f i₁) (f i₂) ≫ f i₁) (pullback.fst (f i₁) (f i₂))
      (pullback.snd (f i₁) (f i₂)) rfl pullback.condition.symm)
    ((F.map (q.map (pullback.snd (f i₁) (f i₂))).op.toLoc).toFunctor.map (φ.hom i₂))
    u g₁ g₂ g₂ hu₁ hu₂ hu₂
  have m₁ := pullHom_map (F := F) (M := E₁.obj i₁) (N := E₂.obj i₁) (φ.hom i₁)
    (q.map (pullback.fst (f i₁) (f i₂))) u g₁ hu₁
  have m₂ := pullHom_map (F := F) (M := E₁.obj i₂) (N := E₂.obj i₂) (φ.hom i₂)
    (q.map (pullback.snd (f i₁) (f i₂))) u g₂ hu₂
  exact (congrArg (· ≫ _) m₁.symm).trans (e₁.symm.trans ((congr(pullHom (F := F)
    (M₁ := E₁.obj i₁) (M₂ := E₂.obj i₂) (f₁ := q.map (pullback.fst (f i₁) (f i₂)))
    (f₂ := q.map (pullback.snd (f i₁) (f i₂))) $hφ u g₁ g₂ hu₁ hu₂)).trans
    (e₂.trans (congrArg (_ ≫ ·) m₂))))

variable (q F f)

/-- The functor from descent data for the restriction `q.op.toPseudofunctor.comp F` relative to
`f` to descent data for `F` relative to the image family `q.map (f i)`, when `D` has pullbacks
and `q` preserves them. It keeps the objects, and its compatibility morphisms over the objects
of `C` are the morphisms `compHom`. -/
@[expose, simps]
noncomputable def compFunctor :
    (q.op.toPseudofunctor.comp F).DescentData f ⥤ F.DescentData (fun i ↦ q.map (f i)) where
  obj E :=
    { obj := E.obj
      hom Z r i₁ i₂ g₁ g₂ hg₁ hg₂ := compHom E g₁ g₂ (hg₁.trans hg₂.symm)
      pullHom_hom Z' Z g r r' hr i₁ i₂ g₁ g₂ hg₁ hg₂ gg₁ gg₂ hgg₁ hgg₂ :=
        pullHom_compHom E g₁ g₂ _ g gg₁ gg₂ hgg₁ hgg₂
      hom_self Z r i g hg := compHom_self E g
      hom_comp Z r i₁ i₂ i₃ g₁ g₂ g₃ hg₁ hg₂ hg₃ := compHom_comp E g₁ g₂ g₃ _ _ }
  map φ :=
    { hom := φ.hom
      comm Z r i₁ i₂ g₁ g₂ hg₁ hg₂ := compHom_comm φ g₁ g₂ _ }

/-- Let `q : D ⥤ C` be a functor which preserves pullbacks, on a category `D` with pullbacks.
Descent data for the restriction `q.op.toPseudofunctor.comp F` relative to a family `f` of
morphisms of `D` are equivalent to descent data for `F` relative to the image family
`q.map (f i)` of morphisms of `C`. Both functors keep the objects and the morphisms of descent
data, and the unit and counit have identity components. -/
@[expose, simps! functor inverse]
noncomputable def compEquivalence :
    (q.op.toPseudofunctor.comp F).DescentData f ≌ F.DescentData (fun i ↦ q.map (f i)) where
  functor := compFunctor q F f
  inverse := compInverse q F f
  -- In the two compatibility conditions below, the objects of a descent datum and of its image
  -- under the composite functor agree only after unfolding these functors, so the goal is not
  -- type-correct at reducible transparency and `erw` is needed to see the identities
  -- `F.map (𝟙 _)`.
  unitIso := NatIso.ofComponents (fun E ↦ isoMk (fun _ ↦ Iso.refl _)
    (fun _ r _ _ f₁ f₂ hf₁ hf₂ ↦ by
      erw [Iso.refl_hom, Functor.map_id, Functor.map_id, Category.id_comp, Category.comp_id]
      exact (compHom_eq_pullHom E r f₁ f₂ hf₁ hf₂ (𝟙 _) _ _ (Category.id_comp _)
        (Category.id_comp _)).trans (pullHom_id (F := F) _))) (fun _ ↦ by
        ext
        exact (Category.comp_id _).trans (Category.id_comp _).symm)
  counitIso := NatIso.ofComponents (fun E ↦ isoMk (fun _ ↦ Iso.refl _)
    (fun _ r i₁ i₂ g₁ g₂ hg₁ hg₂ ↦ by
      erw [Iso.refl_hom, Functor.map_id, Functor.map_id, Category.id_comp, Category.comp_id]
      exact (E.pullHom_hom _ _ r (by simp [← hg₁]) _ _ (by rw [q.map_comp])
        (by rw [← q.map_comp, ← pullback.condition, q.map_comp]) g₁ g₂
        (IsPullback.lift_fst _ _ _ _) (IsPullback.lift_snd _ _ _ _)).symm)) (fun _ ↦ by
        ext
        exact (Category.comp_id _).trans (Category.id_comp _).symm)
  functor_unitIso_comp _ := by
    ext
    exact Category.id_comp _

/-- The unit of `compEquivalence` has identity components. -/
@[simp]
lemma compEquivalence_unitIso_hom_app_hom (E : (q.op.toPseudofunctor.comp F).DescentData f)
    (i : ι) : ((compEquivalence q F f).unitIso.hom.app E).hom i = 𝟙 (E.obj i) :=
  rfl

/-- The inverse of the unit of `compEquivalence` has identity components. -/
@[simp]
lemma compEquivalence_unitIso_inv_app_hom (E : (q.op.toPseudofunctor.comp F).DescentData f)
    (i : ι) : ((compEquivalence q F f).unitIso.inv.app E).hom i = 𝟙 (E.obj i) :=
  rfl

/-- The counit of `compEquivalence` has identity components. -/
@[simp]
lemma compEquivalence_counitIso_hom_app_hom (E : F.DescentData (fun i ↦ q.map (f i))) (i : ι) :
    ((compEquivalence q F f).counitIso.hom.app E).hom i = 𝟙 (E.obj i) :=
  rfl

/-- The inverse of the counit of `compEquivalence` has identity components. -/
@[simp]
lemma compEquivalence_counitIso_inv_app_hom (E : F.DescentData (fun i ↦ q.map (f i))) (i : ι) :
    ((compEquivalence q F f).counitIso.inv.app E).hom i = 𝟙 (E.obj i) :=
  rfl

instance : (compFunctor q F f).IsEquivalence :=
  (compEquivalence q F f).isEquivalence_functor

instance : (compInverse q F f).IsEquivalence :=
  (compEquivalence q F f).isEquivalence_inverse

/-- Pulling back an object of the restriction `q.op.toPseudofunctor.comp F` over `S` along the
family `f`, then extending the descent datum to `C`, is pulling it back along the image family
`q.map (f i)` for `F`. The isomorphism has identity components. -/
@[expose]
noncomputable def toDescentDataCompCompFunctorIso :
    (q.op.toPseudofunctor.comp F).toDescentData f ⋙ compFunctor q F f ≅
      F.toDescentData (fun i ↦ q.map (f i)) :=
  Functor.isoWhiskerRight (toDescentDataCompCompInverseIso q F f).symm (compFunctor q F f) ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (compEquivalence q F f).counitIso ≪≫ Functor.rightUnitor _

/-- The isomorphism `toDescentDataCompCompFunctorIso` has identity components. -/
@[simp]
lemma toDescentDataCompCompFunctorIso_hom_app_hom
    (M : (q.op.toPseudofunctor.comp F).obj (.mk (op S))) (i : ι) :
    ((toDescentDataCompCompFunctorIso q F f).hom.app M).hom i =
      𝟙 ((F.map (q.map (f i)).op.toLoc).toFunctor.obj M) :=
  -- The component is a composite of four identities.
  (Category.id_comp _).trans ((Category.id_comp _).trans (Category.id_comp _))

/-- The inverse of the isomorphism `toDescentDataCompCompFunctorIso` has identity components. -/
@[simp]
lemma toDescentDataCompCompFunctorIso_inv_app_hom
    (M : (q.op.toPseudofunctor.comp F).obj (.mk (op S))) (i : ι) :
    ((toDescentDataCompCompFunctorIso q F f).inv.app M).hom i =
      𝟙 ((F.map (q.map (f i)).op.toLoc).toFunctor.obj M) :=
  -- The component is a composite of four identities.
  (Category.comp_id _).trans ((Category.comp_id _).trans (Category.comp_id _))

end

end DescentData

section

variable {ι : Type t} {S : D} {X : ι → D} (f : ∀ i, X i ⟶ S)
  [HasPullbacks D] [PreservesLimitsOfShape WalkingCospan q]

/-- Let `q : D ⥤ C` preserve pullbacks. The restriction `q.op.toPseudofunctor.comp F` satisfies
descent of morphisms relative to a family `f` of morphisms of `D` if and only if `F` does relative
to the image family `q.map (f i)`. -/
lemma isPrestackFor_toPseudofunctor_comp_ofArrows_iff :
    (q.op.toPseudofunctor.comp F).IsPrestackFor (Presieve.ofArrows X f) ↔
      F.IsPrestackFor (Presieve.ofArrows _ (fun i ↦ q.map (f i))) := by
  rw [isPrestackFor_ofArrows_iff, isPrestackFor_ofArrows_iff]
  let e := DescentData.compEquivalence q F f
  exact ⟨fun ⟨h⟩ ↦ ⟨(h.comp e.fullyFaithfulFunctor).ofIso
      (DescentData.toDescentDataCompCompFunctorIso q F f)⟩,
    fun ⟨h⟩ ↦ ⟨(h.comp e.fullyFaithfulInverse).ofIso
      (DescentData.toDescentDataCompCompInverseIso q F f)⟩⟩

/-- Let `q : D ⥤ C` preserve pullbacks. The restriction `q.op.toPseudofunctor.comp F` has
effective descent relative to a family `f` of morphisms of `D` if and only if `F` does relative
to the image family `q.map (f i)`. -/
lemma isStackFor_toPseudofunctor_comp_ofArrows_iff :
    (q.op.toPseudofunctor.comp F).IsStackFor (Presieve.ofArrows X f) ↔
      F.IsStackFor (Presieve.ofArrows _ (fun i ↦ q.map (f i))) := by
  rw [isStackFor_ofArrows_iff, isStackFor_ofArrows_iff]
  refine ⟨fun _ ↦ (Functor.isEquivalence_iff_of_iso
    (DescentData.toDescentDataCompCompFunctorIso q F f)).1 inferInstance, fun h ↦ ?_⟩
  have := (Functor.isEquivalence_iff_of_iso
    (DescentData.toDescentDataCompCompFunctorIso q F f)).2 h
  exact Functor.isEquivalence_of_comp_right _ (DescentData.compFunctor q F f)

/-- Let `q : D ⥤ C` preserve pullbacks. The restriction `q.op.toPseudofunctor.comp F` satisfies
descent of morphisms relative to a presieve `R` of `D` if and only if `F` does relative to the
image presieve `R.map q`. -/
lemma isPrestackFor_toPseudofunctor_comp_iff (R : Presieve S) :
    (q.op.toPseudofunctor.comp F).IsPrestackFor R ↔ F.IsPrestackFor (R.map q) := by
  obtain ⟨ι, Y, f, rfl⟩ := R.exists_eq_ofArrows
  rw [Presieve.map_ofArrows]
  exact isPrestackFor_toPseudofunctor_comp_ofArrows_iff q F f

/-- Let `q : D ⥤ C` preserve pullbacks. The restriction `q.op.toPseudofunctor.comp F` has
effective descent relative to a presieve `R` of `D` if and only if `F` does relative to the image
presieve `R.map q`. -/
lemma isStackFor_toPseudofunctor_comp_iff (R : Presieve S) :
    (q.op.toPseudofunctor.comp F).IsStackFor R ↔ F.IsStackFor (R.map q) := by
  obtain ⟨ι, Y, f, rfl⟩ := R.exists_eq_ofArrows
  rw [Presieve.map_ofArrows]
  exact isStackFor_toPseudofunctor_comp_ofArrows_iff q F f

end

end CategoryTheory.Pseudofunctor
