/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.ModuleFamily.ExtensionProperty
public import TauCeti.AlgebraicTopology.Quasicategory.ModuleFamily.FreeRigidity
public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.FiberwiseEquivalence
import TauCeti.AlgebraicTopology.Quasicategory.CategoricalEquivalence.Op
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.FiberwiseHomotopy
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.FiberwiseInverse
import TauCeti.AlgebraicTopology.Quasicategory.Limit.SplitCoequalizer
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.FiberwiseTotal
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.RectificationHomotopy
import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.FiberwiseRealizations
import TauCeti.AlgebraicTopology.Quasicategory.LiftEquivalence

/-!
# The rigidity property of categories of modules

Let `F : C ⟶ D` be a symmetric monoidal functor, let `a` be a commutative algebra of `C` and let
`φ : F a ⟶ b` be a map of commutative algebras of `D`. The pair `(F, φ)` is *rigid* if a symmetric
monoidal functor `G₂ : D ⟶ D'` which preserves realizations is an equivalence as soon as it agrees
with an equivalence `G₁ : D ⟶ D'` on `F` and on `φ`. The category of modules `Mod_A(C)` is rigid,
with `φ : A ⊗ A ⟶ A` the multiplication (`SSet.modulesOver.isRigid_freeFunctor`), and rigidity is
invariant under equivalences (`SSet.CoCartesianFunctor.IsRigid.comp`).

## Main declarations

* `SSet.CoCartesianFunctor.IsRigid`: rigid pairs.
* `SSet.modulesOver.isRigid_freeFunctor`: the rigidity of `Mod_A(C)`.
* `SSet.CoCartesianFunctor.IsRigid.comp`, `SSet.CoCartesianFunctor.HasExtensionProperty.comp`:
  invariance under equivalences.

## References

* P. Scholze, *Geometry and Higher Category Theory*, Lecture III, Theorem 3.11.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite TauCeti
  SSet.InfinityOperad

namespace SSet

open HomotopyCategory LiftCategory moduleFamily modulesOver

variable {X : SSet.{u}} {q : X ⟶ nerve FinPointed.{u}}

/-- *Rigidity* of a map of commutative algebras `φ : F a ⟶ b`: a symmetric monoidal functor which
preserves realizations and agrees with an equivalence on `F` and `φ` is an equivalence. -/
@[expose]
def CoCartesianFunctor.IsRigid {Y : SSet.{u}} {y : Y ⟶ nerve FinPointed.{u}} [InnerFibration y]
    (F : CoCartesianFunctor q y) {a : LiftCategory q (𝟙 (nerve FinPointed.{u}))}
    {b : LiftCategory y (𝟙 (nerve FinPointed.{u}))}
    (φ : (push F.hom F.hom_comp (𝟙 _)).obj a ⟶ b) : Prop :=
  ∀ ⦃X' : SSet.{u}⦄ ⦃q' : X' ⟶ nerve FinPointed.{u}⦄ [CoCartesianFibration q']
    (G₁ G₂ : CoCartesianFunctor y q'), G₁.IsFiberwiseEquivalence →
      G₂.PreservesFiberwiseRealizations → ∀ (l : of (p := q') (r := q) (F.hom ≫ G₁.hom)
        (by rw [Category.assoc, G₁.hom_comp, F.hom_comp]) ⟶
          of (F.hom ≫ G₂.hom) (by rw [Category.assoc, G₂.hom_comp, F.hom_comp])), IsIso l →
        ∀ θ : (push G₂.hom G₂.hom_comp (𝟙 _)).obj b ⟶ (push G₁.hom G₁.hom_comp (𝟙 _)).obj b,
          ((precomp a.val q' a.property).map l ≫ (push G₂.hom G₂.hom_comp (𝟙 _)).map φ) ≫ θ =
            (push G₁.hom G₁.hom_comp (𝟙 _)).map φ → G₂.IsFiberwiseEquivalence

/-- The cancellation in the proof of `isRigid_of_forall_endomorphism`. -/
private lemma comp_inv_comp_eq {C : Type*} [Category* C] {x₁ x₂ x₃ x₄ x₅ x₆ : C} {l : x₁ ⟶ x₂}
    {k : x₃ ⟶ x₂} [IsIso k] {φ₀ : x₃ ⟶ x₄} {k' : x₄ ⟶ x₅} {φ₂ : x₂ ⟶ x₅} {θ : x₅ ⟶ x₆}
    {φ₁ : x₁ ⟶ x₆} (hk : φ₀ ≫ k' = k ≫ φ₂) (h : (l ≫ φ₂) ≫ θ = φ₁) :
    ((l ≫ inv k) ≫ φ₀) ≫ k' ≫ θ = φ₁ := by
  simp only [Category.assoc] at h ⊢
  rw [reassoc_of% hk, IsIso.inv_hom_id_assoc, h]


/-- Rigidity only has to be checked for endofunctors. -/
theorem CoCartesianFunctor.isRigid_of_forall_endomorphism [CoCartesianFibration q] {Y : SSet.{u}}
    {y : Y ⟶ nerve FinPointed.{u}} [CoCartesianFibration y] (F : CoCartesianFunctor q y)
    {a : LiftCategory q (𝟙 (nerve FinPointed.{u}))} {b : LiftCategory y (𝟙 (nerve FinPointed.{u}))}
    (φ : (push F.hom F.hom_comp (𝟙 _)).obj a ⟶ b)
    (h : ∀ G : CoCartesianFunctor y y, G.PreservesFiberwiseRealizations →
      ∀ (l : of (p := y) (r := q) F.hom F.hom_comp ⟶
        of (F.hom ≫ G.hom) (by rw [Category.assoc, G.hom_comp, F.hom_comp])), IsIso l →
      ∀ θ : (push G.hom G.hom_comp (𝟙 _)).obj b ⟶ b,
        ((precomp a.val y a.property).map l ≫ (push G.hom G.hom_comp (𝟙 _)).map φ) ≫ θ = φ →
          G.IsFiberwiseEquivalence) :
    F.IsRigid φ := by
  intro X' q' _ G₁ G₂ h₁ h₂ l hl θ hθ
  have := quasicategory_of_innerFibration y
  have := quasicategory_of_innerFibration q'
  obtain ⟨G, ⟨e⟩⟩ := h₁.exists_comp_iso G₂
  let κ := e.hom
  have hκ : IsIso κ := e.isIso_hom
  obtain ⟨H, hH, hH'⟩ := exists_homClass_eq κ
  have hi : IsIso (homClass H hH) := hH' ▸ hκ
  have hHc := isEquivalence_component_of_isIso (hH := hH) hi
  have := h₁.isEquivalence_push q
  have := h₁.isEquivalence_push (𝟙 (nerve FinPointed.{u}))
  let P := push G₁.hom G₁.hom_comp (𝟙 (nerve FinPointed.{u}))
  let κF : of (p := q') (r := q) (F.hom ≫ G.hom ≫ G₁.hom)
    (by rw [Category.assoc, Category.assoc, G₁.hom_comp, G.hom_comp, F.hom_comp]) ⟶
      of (F.hom ≫ G₂.hom) (by rw [Category.assoc, G₂.hom_comp, F.hom_comp]) :=
    (precomp F.hom q' F.hom_comp).map κ
  have hκF : IsIso κF := (precomp F.hom q' F.hom_comp).map_isIso κ
  let κa := (precomp a.val q' a.property).map κF
  have hκa : IsIso κa := (precomp a.val q' a.property).map_isIso κF
  let κb := (precomp b.val q' b.property).map κ
  obtain ⟨l₀, hl₀⟩ := (push G₁.hom G₁.hom_comp q).map_surjective
    (X := of (p := y) (r := q) F.hom F.hom_comp)
    (Y := of (F.hom ≫ G.hom) (by rw [Category.assoc, G.hom_comp, F.hom_comp]))
      (l ≫ @inv _ _ _ _ κF hκF)
  obtain ⟨θ₀, hθ₀⟩ := P.map_surjective (X := (push G.hom G.hom_comp (𝟙 _)).obj b) (Y := b)
    (κb ≫ θ)
  have hl₀' : IsIso l₀ := by
    have : IsIso ((push G₁.hom G₁.hom_comp q).map l₀) := hl₀ ▸ @IsIso.comp_isIso _ _ _ _ _ _ _ hl
      (@IsIso.inv_isIso _ _ _ _ κF hκF)
    exact isIso_of_reflects_iso l₀ (push G₁.hom G₁.hom_comp q)
  have hG : G.IsFiberwiseEquivalence := by
    refine h G ?_ l₀ hl₀' θ₀ (P.map_injective ?_)
    · refine preservesFiberwiseRealizations_iff.2 fun s ψ hs hψ ↦ ?_
      refine (h₁.isCategoricalEquivalence.isColimitCocone_comp_iff (ψ ≫ G.hom)).1 ?_
      exact ((EquivalentFunctors.of_homotopy H hHc).comp_left ψ).isColimitCocone_iff.2
        (preservesFiberwiseRealizations_iff.1 h₂ s ψ hs hψ)
    · have e₁ : P.map ((precomp a.val y a.property).map l₀) =
          (precomp a.val q' a.property).map l ≫ @inv _ _ _ _ κa hκa :=
        (push_map_precomp_map G₁.hom G₁.hom_comp a.val a.property l₀).trans
          ((congrArg _ hl₀).trans ((CategoryTheory.Functor.map_comp _ _ _).trans
            (congrArg (_ ≫ ·) (@CategoryTheory.Functor.map_inv _ _ _ _ _ _ _ κF hκF))))
      have e₂ := push_map_push_map G.hom G.hom_comp G₁.hom G₁.hom_comp φ
      have e₃ := push_map_comp_precomp_map κ φ
      have e₄ := precomp_map_precomp_map F.hom F.hom_comp a.val a.property κ
      refine (P.map_comp _ _).trans ((congrArg₂ (· ≫ ·) ((P.map_comp _ _).trans
        (congrArg₂ (· ≫ ·) e₁ e₂)) hθ₀).trans ?_)
      exact @comp_inv_comp_eq _ _ _ _ _ _ _ _ _ _ hκa _ _ _ _ _
        (e₃.trans (congrArg (· ≫ _) e₄.symm)) hθ
  have h₃ : CoCartesianFunctor.IsFiberwiseEquivalence (p := y) (p' := q')
      ⟨G.hom ≫ G₁.hom, by rw [Category.assoc, G₁.hom_comp, G.hom_comp],
        fun f hf ↦ (G₁.isCoCartesian_map _ (G.isCoCartesian_map f hf)).of_edge_eq rfl⟩ := by
    refine (congrArg _ (CoCartesianFunctor.ext ?_)).mp (hG.comp h₁)
    exact CoCartesianFunctor.comp_hom G G₁
  exact h₃.of_homotopy H hH hHc

private lemma map_comp_comp {C D : Type*} [Category* C] [Category* D] (Φ : C ⥤ D) {x y z w : C}
    (f : x ⟶ y) (g : y ⟶ z) (h : z ⟶ w) : Φ.map (f ≫ g ≫ h) = Φ.map f ≫ Φ.map g ≫ Φ.map h := by
  simp

/-- The conjugation in the proof of `IsRigid.comp`. -/
private lemma conj_comp_eq {C : Type*} [Category* C] {x₁ x₁' x₂ x₂' y₂ y₂' y₁ y₁' : C}
    {c₁ : x₁ ⟶ x₁'} {l : x₁' ⟶ x₂'} {c₂ : x₂' ⟶ x₂} {φ₂ : x₂ ⟶ y₂} {β₂ : y₂ ⟶ y₂'}
    {θ : y₂' ⟶ y₁'} {β₁ : y₁' ⟶ y₁} {φ₂' : x₂' ⟶ y₂'} {φ₁' : x₁' ⟶ y₁'} {φ₁ : x₁ ⟶ y₁}
    (h₂ : c₂ ≫ φ₂ ≫ β₂ = φ₂') (h : (l ≫ φ₂') ≫ θ = φ₁') (h₁ : c₁ ≫ φ₁' ≫ β₁ = φ₁) :
    ((c₁ ≫ l ≫ c₂) ≫ φ₂) ≫ β₂ ≫ θ ≫ β₁ = φ₁ := by
  subst h₁ h h₂
  simp only [Category.assoc]

/-- **Invariance of rigidity.** Let `E : D ⟶ D'` be an equivalence of symmetric monoidal
quasicategories which identifies `φ : F a ⟶ b` with `φ' : F' a ⟶ b'`. If `φ` is rigid, then so is
`φ'`. -/
theorem CoCartesianFunctor.IsRigid.comp [CoCartesianFibration q] {Y Y' : SSet.{u}}
    {y : Y ⟶ nerve FinPointed.{u}} {y' : Y' ⟶ nerve FinPointed.{u}} [CoCartesianFibration y]
    [CoCartesianFibration y'] {F : CoCartesianFunctor q y} {F' : CoCartesianFunctor q y'}
    {a : LiftCategory q (𝟙 (nerve FinPointed.{u}))} {b : LiftCategory y (𝟙 (nerve FinPointed.{u}))}
    {b' : LiftCategory y' (𝟙 (nerve FinPointed.{u}))}
    {φ : (push F.hom F.hom_comp (𝟙 _)).obj a ⟶ b} (h : F.IsRigid φ)
    {φ' : (push F'.hom F'.hom_comp (𝟙 _)).obj a ⟶ b'} {E : CoCartesianFunctor y y'}
    (hE : E.IsFiberwiseEquivalence)
    (χ : of (p := y') (r := q) (F.hom ≫ E.hom) (by rw [Category.assoc, E.hom_comp, F.hom_comp]) ≅
      of F'.hom F'.hom_comp) (β : (push E.hom E.hom_comp (𝟙 _)).obj b ≅ b')
    (hφ : (push E.hom E.hom_comp (𝟙 _)).map φ ≫ β.hom =
      (precomp a.val y' a.property).map χ.hom ≫ φ') :
    F'.IsRigid φ' := by
  intro X' q' _ G₁ G₂ h₁ h₂ l hl θ hθ
  have := quasicategory_of_innerFibration y
  have := quasicategory_of_innerFibration y'
  have := quasicategory_of_innerFibration q'
  let T (G : CoCartesianFunctor y' q') : CoCartesianFunctor y q' :=
    { hom := E.hom ≫ G.hom
      hom_comp := by rw [Category.assoc, G.hom_comp, E.hom_comp]
      isCoCartesian_map _ hf := (G.isCoCartesian_map _ (E.isCoCartesian_map _ hf)).of_edge_eq rfl }
  have hT (G : CoCartesianFunctor y' q') : T G = E.comp G :=
    CoCartesianFunctor.ext (CoCartesianFunctor.comp_hom E G).symm
  have hT₁ : (T G₁).IsFiberwiseEquivalence := hT G₁ ▸ hE.comp h₁
  have hT₂ : (T G₂).PreservesFiberwiseRealizations := preservesFiberwiseRealizations_iff.2
    fun s c hs hc ↦ preservesFiberwiseRealizations_iff.1 h₂ s (c ≫ E.hom)
      (by rw [Category.assoc, E.hom_comp, hs])
        ((hE.isCategoricalEquivalence.isColimitCocone_comp_iff c).2 hc)
  let c (G : CoCartesianFunctor y' q') := (push G.hom G.hom_comp q).mapIso χ
  let B (G : CoCartesianFunctor y' q') :=
    (push G.hom G.hom_comp (𝟙 (nerve FinPointed.{u}))).mapIso β
  let l' : of (p := q') (r := q) (F.hom ≫ (T G₁).hom)
      (by rw [Category.assoc, (T G₁).hom_comp, F.hom_comp]) ⟶
        of (F.hom ≫ (T G₂).hom) (by rw [Category.assoc, (T G₂).hom_comp, F.hom_comp]) :=
    (c G₁).hom ≫ l ≫ (c G₂).inv
  have hl' : IsIso l' := @IsIso.comp_isIso _ _ _ _ _ _ _ (c G₁).isIso_hom
    (@IsIso.comp_isIso _ _ _ _ _ _ _ hl (c G₂).isIso_inv)
  have hT₂' := h (T G₁) (T G₂) hT₁ hT₂ l' hl' ((B G₂).hom ≫ θ ≫ (B G₁).inv) ?_
  · intro s
    refine QCat.IsCategoricalEquivalence.of_comp_left (hE s) ?_
    have h := (hT G₂ ▸ hT₂' : (E.comp G₂).IsFiberwiseEquivalence) s
    rw [CoCartesianFunctor.comp_fiberMap] at h
    exact h
  have e (G : CoCartesianFunctor y' q') := push_map_push_map E.hom E.hom_comp G.hom G.hom_comp φ
  have e' (G : CoCartesianFunctor y' q') {l₁ l₂ : LiftCategory y' q} (γ : l₁ ⟶ l₂) :=
    push_map_precomp_map G.hom G.hom_comp a.val a.property γ
  have h₃ : (precomp a.val y' a.property).map χ.inv ≫ (push E.hom E.hom_comp (𝟙 _)).map φ ≫
      β.hom = φ' := by
    refine (congrArg (_ ≫ ·) hφ).trans ((Category.assoc _ _ _).symm.trans ?_)
    refine (congrArg (· ≫ φ') (((precomp a.val y' a.property).map_comp _ _).symm.trans
      ((congrArg _ χ.inv_hom_id).trans (CategoryTheory.Functor.map_id _ _)))).trans ?_
    exact Category.id_comp φ'
  have h₄ : (precomp a.val y' a.property).map χ.hom ≫ φ' ≫ β.inv =
      (push E.hom E.hom_comp (𝟙 _)).map φ := by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ β.inv) hφ.symm).trans ?_)
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) β.hom_inv_id).trans (Category.comp_id _))
  have h₅ : (precomp a.val q' a.property).map l' = (precomp a.val q' a.property).map (c G₁).hom ≫
      (precomp a.val q' a.property).map l ≫ (precomp a.val q' a.property).map (c G₂).inv :=
    map_comp_comp _ _ _ _
  refine (congrArg (· ≫ _) (congrArg (· ≫ _) h₅)).trans (conj_comp_eq ?_ hθ ?_)
  · refine (congrArg₂ (· ≫ ·) (e' G₂ χ.inv).symm (congrArg (· ≫ _) (e G₂).symm)).trans ?_
    refine .trans ?_ (congrArg (push G₂.hom G₂.hom_comp (𝟙 _)).map h₃)
    exact (map_comp_comp _ _ _ _).symm
  · refine (congrArg (· ≫ _) (e' G₁ χ.hom).symm).trans (.trans ?_ (e G₁))
    refine .trans ?_ (congrArg (push G₁.hom G₁.hom_comp (𝟙 _)).map h₄)
    exact (map_comp_comp _ _ _ _).symm

/-- The conjugation in the proof of `HasExtensionProperty.comp`. -/
private lemma conj_inv_comp_eq {C D : Type*} [Category* C] [Category* D] (Φ : C ⥤ D)
    {x₀ x₁ y₁ y₂ : C} {z₀ z₁ : D} {χ : x₀ ⟶ x₁} {χ' : x₁ ⟶ x₀} {φ : x₀ ⟶ y₁} {φ' : x₁ ⟶ y₂}
    {β : y₁ ⟶ y₂} {β' : y₂ ⟶ y₁} {γ : Φ.obj y₁ ⟶ z₁} {γ' : Φ.obj x₀ ⟶ z₀} {ψ : z₀ ⟶ z₁}
    (hχ : χ' ≫ χ = 𝟙 _) (hβ : β ≫ β' = 𝟙 _) (h : φ ≫ β = χ ≫ φ')
    (hγ : Φ.map φ ≫ γ = γ' ≫ ψ) : Φ.map φ' ≫ Φ.map β' ≫ γ = (Φ.map χ' ≫ γ') ≫ ψ := by
  have h' : φ' ≫ β' = χ' ≫ φ := by
    rw [← Category.id_comp φ', ← hχ, Category.assoc χ' χ, ← h, Category.assoc, Category.assoc, hβ,
      Category.comp_id]
  rw [Category.assoc, ← hγ, ← Φ.map_comp_assoc, h', Φ.map_comp_assoc]

/-- **Invariance of the extension property under equivalences.** Let `E : D ⟶ D'` be an equivalence
of symmetric monoidal quasicategories which identifies `φ : F a ⟶ b` with `φ' : F' a ⟶ b'`. If `φ`
has the extension property, then so does `φ'`. -/
theorem CoCartesianFunctor.HasExtensionProperty.comp [CoCartesianFibration q] {Y Y' : SSet.{u}}
    {y : Y ⟶ nerve FinPointed.{u}} {y' : Y' ⟶ nerve FinPointed.{u}} [CoCartesianFibration y]
    [CoCartesianFibration y'] {F : CoCartesianFunctor q y} {F' : CoCartesianFunctor q y'}
    {a : LiftCategory q (𝟙 (nerve FinPointed.{u}))} {b : LiftCategory y (𝟙 (nerve FinPointed.{u}))}
    {b' : LiftCategory y' (𝟙 (nerve FinPointed.{u}))}
    {φ : (push F.hom F.hom_comp (𝟙 _)).obj a ⟶ b} (h : F.HasExtensionProperty φ)
    {φ' : (push F'.hom F'.hom_comp (𝟙 _)).obj a ⟶ b'} {E : CoCartesianFunctor y y'}
    (hE : E.IsFiberwiseEquivalence)
    (χ : of (p := y') (r := q) (F.hom ≫ E.hom) (by rw [Category.assoc, E.hom_comp, F.hom_comp]) ≅
      of F'.hom F'.hom_comp) (β : (push E.hom E.hom_comp (𝟙 _)).obj b ≅ b')
    (hφ : (push E.hom E.hom_comp (𝟙 _)).map φ ≫ β.hom =
      (precomp a.val y' a.property).map χ.hom ≫ φ') :
    F'.HasExtensionProperty φ' := by
  have := quasicategory_of_innerFibration y
  have := quasicategory_of_innerFibration y'
  obtain ⟨G, hG, -, ⟨γ⟩⟩ := hE.exists_inverse_iso
  let P := push G.hom G.hom_comp (𝟙 (nerve FinPointed.{u}))
  let χ' := (push G.hom G.hom_comp q).mapIso χ.symm
  let γ' := (precomp F.hom y F.hom_comp).mapIso γ
  refine h.of_comp G (preservesFiberwiseRealizations_iff.2 fun s c _ hc ↦
    (hG.isCategoricalEquivalence.isColimitCocone_comp_iff c).2 hc) (χ'.trans γ')
      (P.map β.inv ≫ (precomp b.val y b.property).map γ.hom) ?_
  have h₁ : (precomp a.val y a.property).map (χ'.trans γ').hom =
      P.map ((precomp a.val y' a.property).map χ.inv) ≫
        (precomp (a.val ≫ F.hom) y (by rw [Category.assoc, F.hom_comp, a.property])).map γ.hom :=
    ((precomp a.val y a.property).map_comp _ _).trans (congrArg₂ (· ≫ ·)
      (push_map_precomp_map G.hom G.hom_comp a.val a.property χ.inv).symm
        (precomp_map_precomp_map F.hom F.hom_comp a.val a.property γ.hom))
  refine Eq.trans ?_ (congrArg (· ≫ φ) h₁).symm
  refine conj_inv_comp_eq P ?_ β.hom_inv_id hφ ?_
  · exact ((precomp a.val y' a.property).map_comp _ _).symm.trans
      ((congrArg _ χ.inv_hom_id).trans (CategoryTheory.Functor.map_id _ _))
  · refine (congrArg (· ≫ _) (push_map_push_map E.hom E.hom_comp G.hom G.hom_comp φ)).trans ?_
    exact (push_map_comp_precomp_map γ.hom φ).trans (congrArg (_ ≫ ·) (push_id_map φ))

variable [SymmetricMonoidal q]

namespace modulesOver

variable (A : (commAlgebras q : SSet) _⦋0⦌) (hq : HasFiberwiseRealizations q)
  (c : UnitalCleavage q) {s : X ⟶ bare A} (hs : s ≫ bareEval A = 𝟙 X)

/-- **The rigidity of the category of modules.** -/
theorem isRigid_freeFunctor [InnerFibration (π A)]
    {ε : of (p := π A) (r := π A) (forgetTensor A ≫ (freeFunctor A hq c hs).hom)
      (by rw [Category.assoc, CoCartesianFunctor.hom_comp, forgetTensor_comp]) ⟶
        of (𝟙 _) (Category.id_comp _)}
    (hε : (precomp (forgetTensor A) q (forgetTensor_comp A)).map (freeUnitHom A hq c hs) ≫
      (push (forgetTensor A) (forgetTensor_comp A) (π A)).map ε =
        𝟙 (of (forgetTensor A) (forgetTensor_comp A))) :
    (freeFunctor A hq c hs).IsRigid (a := of (self A ≫ forgetTensor A)
      (by rw [Category.assoc, forgetTensor_comp, self_π])) (b := of (self A) (self_π A))
        ((precomp (self A) (π A) (self_π A)).map ε) := by
  have : CoCartesianFibration q := SymmetricMonoidal.toCoCartesianFibration
  have : CoCartesianFibration (π A) := coCartesianFibration_π A hq
  refine CoCartesianFunctor.isRigid_of_forall_endomorphism _ _ fun G hG l hl θ hθ ↦ ?_
  obtain ⟨L, hL, rfl⟩ := exists_homClass_eq l
  refine isFiberwiseEquivalence_of_freeExtension A hq c hs hG hL
    (isEquivalence_component_of_isIso (hH := hL) hl) hε θ (Eq.trans ?_ hθ)
  refine congrArg (· ≫ θ) (((precomp (self A) (π A) (self_π A)).map_comp _ _).trans
    (congrArg₂ (· ≫ ·) ?_ ?_))
  · exact precomp_map_precomp_map (forgetTensor A) (forgetTensor_comp A) (self A) (self_π A) _
  · exact (push_map_precomp_map G.hom G.hom_comp (self A) (self_π A) ε).symm

end modulesOver

end SSet

end
