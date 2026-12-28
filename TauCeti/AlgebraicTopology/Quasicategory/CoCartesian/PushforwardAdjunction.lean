/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CategoricalEquivalence
public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.PushforwardFamily
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.HomotopyFactorization
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.PullbackFamily
import TauCeti.AlgebraicTopology.SimplicialSet.Homotopy.Component
import TauCeti.CategoryTheory.Bicategory.Adjunction.OfBijective

/-!
# Pushforward is left adjoint to pullback

Let `q : Y ⟶ B` be an inner fibration and let `e` be an edge of `B`. Suppose that a functor `L`
between the fibres over the endpoints of `e` is given by coCartesian pushforward along `e`, and that
a functor `R` in the other direction is given by Cartesian pullback along `e`. Then `L` is left
adjoint to `R`.

## Main results

* `SSet.IsPushforward.nonempty_adjunction`

## References

* J. Lurie, *Higher Topos Theory*, §5.2.2.
-/

public section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial

open scoped Bicategory

namespace SSet

section interval

variable {W X Z E : QCat.{u}} {π : E.obj ⟶ Δ[1]}

/-- Composition with a natural transformation with coCartesian components is bijective. -/
private lemma bijective_homotopyClass₂_comp {f g k : W ⟶ E}
    (hf : f.hom ≫ π = const (stdSimplex.obj₀Equiv.symm 0))
    (hg : g.hom ≫ π = const (stdSimplex.obj₀Equiv.symm 1))
    (hk : k.hom ≫ π = const (stdSimplex.obj₀Equiv.symm 1)) (H : Homotopy f.hom g.hom)
    (hc : ∀ z, (H.component z).IsCoCartesian π) :
    Function.Bijective fun τ : g ⟶ k ↦ Homotopy.homotopyClass₂ H ≫ τ := by
  constructor
  · intro τ τ' h
    obtain ⟨J, rfl⟩ := Homotopy.homotopyClass₂_surjective τ
    obtain ⟨J', rfl⟩ := Homotopy.homotopyClass₂_surjective τ'
    obtain ⟨N, hN⟩ := Homotopy.homotopyClass₂_surjective
      (Homotopy.homotopyClass₂ H ≫ Homotopy.homotopyClass₂ J)
    exact (Homotopy.homotopyClass₂_eq_iff _ _).2 (Homotopy.homMk_eq_of_comp_eq hf hg hk H hc
      (((Homotopy.homotopyClass₂_comp_eq_iff _ _ _).1 hN.symm).trans
        ((Homotopy.homotopyClass₂_comp_eq_iff _ _ _).1 (h.symm.trans hN.symm)).symm))
  · intro ν
    obtain ⟨N, rfl⟩ := Homotopy.homotopyClass₂_surjective ν
    obtain ⟨J, hJ⟩ := Homotopy.exists_homMk_comp_eq hf hg hk H hc N
    exact ⟨Homotopy.homotopyClass₂ J, (Homotopy.homotopyClass₂_comp_eq_iff _ _ _).2 hJ⟩

/-- Composition with a natural transformation with Cartesian components is bijective. -/
private lemma bijective_comp_homotopyClass₂ {f g l : W ⟶ E}
    (hf : f.hom ≫ π = const (stdSimplex.obj₀Equiv.symm 0))
    (hg : g.hom ≫ π = const (stdSimplex.obj₀Equiv.symm 1))
    (hl : l.hom ≫ π = const (stdSimplex.obj₀Equiv.symm 0)) (H : Homotopy f.hom g.hom)
    (hc : ∀ z, (H.component z).IsCartesian π) :
    Function.Bijective fun τ : l ⟶ f ↦ τ ≫ Homotopy.homotopyClass₂ H := by
  constructor
  · intro τ τ' h
    obtain ⟨J, rfl⟩ := Homotopy.homotopyClass₂_surjective τ
    obtain ⟨J', rfl⟩ := Homotopy.homotopyClass₂_surjective τ'
    obtain ⟨N, hN⟩ := Homotopy.homotopyClass₂_surjective
      (Homotopy.homotopyClass₂ J ≫ Homotopy.homotopyClass₂ H)
    exact (Homotopy.homotopyClass₂_eq_iff _ _).2
      (Homotopy.homMk_eq_of_comp_eq_of_isCartesian hf hg hl H hc
        (((Homotopy.homotopyClass₂_comp_eq_iff _ _ _).1 hN.symm).trans
          ((Homotopy.homotopyClass₂_comp_eq_iff _ _ _).1 (h.symm.trans hN.symm)).symm))
  · intro ν
    obtain ⟨N, rfl⟩ := Homotopy.homotopyClass₂_surjective ν
    obtain ⟨J, hJ⟩ := Homotopy.exists_homMk_comp_eq_of_isCartesian hf hg hl H hc N
    exact ⟨Homotopy.homotopyClass₂ J, (Homotopy.homotopyClass₂_comp_eq_iff _ _ _).2 hJ⟩

/-- The inclusion of a fibre is fully faithful on natural transformations. -/
private lemma bijective_whiskerRight {i : X ⟶ E} [Mono i.hom] {v : Fin 2}
    (hi : i.hom ≫ π = const (stdSimplex.obj₀Equiv.symm v))
    (hl : ∀ {W : SSet.{u}} (T : W ⟶ E.obj), T ≫ π = const (stdSimplex.obj₀Equiv.symm v) →
      ∃ T' : W ⟶ X.obj, T' ≫ i.hom = T) (f g : W ⟶ X) :
    Function.Bijective fun τ : f ⟶ g ↦ τ ▷ i := by
  constructor
  · intro τ τ' h
    obtain ⟨J, rfl⟩ := Homotopy.homotopyClass₂_surjective τ
    obtain ⟨J', rfl⟩ := Homotopy.homotopyClass₂_surjective τ'
    dsimp only at h
    rw [← Homotopy.homotopyClass₂_postcomp, ← Homotopy.homotopyClass₂_postcomp] at h
    exact (Homotopy.homotopyClass₂_eq_iff _ _).2
      (Homotopy.homMk_eq_of_postcomp hi hl ((Homotopy.homotopyClass₂_eq_iff _ _).1 h))
  · intro ν
    obtain ⟨N, rfl⟩ := Homotopy.homotopyClass₂_surjective ν
    obtain ⟨J, hJ⟩ := Homotopy.exists_postcomp_eq hi hl N
    exact ⟨Homotopy.homotopyClass₂ J, (Homotopy.homotopyClass₂_postcomp J i).symm.trans
      (congrArg _ hJ)⟩

/-- The adjunction associated to a map to the interval. -/
private theorem nonempty_adjunction_of_interval {i : X ⟶ E} {j : Z ⟶ E} [Mono i.hom] [Mono j.hom]
    (hi : i.hom ≫ π = const (stdSimplex.obj₀Equiv.symm 0))
    (hli : ∀ {W : SSet.{u}} (T : W ⟶ E.obj), T ≫ π = const (stdSimplex.obj₀Equiv.symm 0) →
      ∃ T' : W ⟶ X.obj, T' ≫ i.hom = T)
    (hj : j.hom ≫ π = const (stdSimplex.obj₀Equiv.symm 1))
    (hlj : ∀ {W : SSet.{u}} (T : W ⟶ E.obj), T ≫ π = const (stdSimplex.obj₀Equiv.symm 1) →
      ∃ T' : W ⟶ Z.obj, T' ≫ j.hom = T)
    {L : X ⟶ Z} {R : Z ⟶ X} (H : Homotopy i.hom (L ≫ j).hom) (K : Homotopy (R ≫ i).hom j.hom)
    (hH : ∀ z, (H.component z).IsCoCartesian π) (hK : ∀ z, (K.component z).IsCartesian π) :
    Nonempty (Bicategory.Adjunction L R) := by
  have hi' {W : QCat.{u}} (f : W ⟶ X) :
      (f ≫ i).hom ≫ π = const (stdSimplex.obj₀Equiv.symm 0) :=
    (Category.assoc _ _ _).trans ((congrArg (f.hom ≫ ·) hi).trans (comp_const _ _))
  have hj' {W : QCat.{u}} (f : W ⟶ Z) :
      (f ≫ j).hom ≫ π = const (stdSimplex.obj₀Equiv.symm 1) :=
    (Category.assoc _ _ _).trans ((congrArg (f.hom ≫ ·) hj).trans (comp_const _ _))
  refine TauCeti.nonempty_adjunction_of_bijective (Homotopy.homotopyClass₂ H)
    (Homotopy.homotopyClass₂ K) (fun {W} f g ↦ ?_) (fun {W} f g ↦ ?_)
  · have h := (bijective_homotopyClass₂_comp (hi' f) (hj' (f ≫ L)) (hj' g) (H.precomp f.hom)
      fun z ↦ (congrArg (·.IsCoCartesian π) (Homotopy.component_precomp H f.hom z)).mpr (hH _)).comp
        (bijective_whiskerRight hj hlj (f ≫ L) g)
    refine (congrArg Function.Bijective (funext fun τ ↦ ?_)).mpr h
    exact congrArg₂ (· ≫ ·) (Homotopy.homotopyClass₂_precomp H f).symm
      ((congrArg (· ≫ τ ▷ j) (QCat.associator_inv_eq_id f L j)).trans (Category.id_comp _))
  · have h := (bijective_comp_homotopyClass₂ (hi' (g ≫ R)) (hj' g) (hi' f) (K.precomp g.hom)
      fun z ↦ (congrArg (·.IsCartesian π) (Homotopy.component_precomp K g.hom z)).mpr (hK _)).comp
        (bijective_whiskerRight hi hli f (g ≫ R))
    refine (congrArg Function.Bijective (funext fun τ ↦ ?_)).mpr h
    exact congrArg (τ ▷ i ≫ ·) (((congrArg (· ≫ _) (QCat.associator_hom_eq_id g R i)).trans
      (Category.id_comp _)).trans (Homotopy.homotopyClass₂_precomp K g).symm)

end interval

variable {Y B : SSet.{u}} {q : Y ⟶ B} {e : B _⦋1⦌}

/-- The inclusion of a fibre in the pullback along an edge. -/
private noncomputable def fiberInclusion (q : Y ⟶ B) (e : B _⦋1⦌) (v : Fin 2) (y : B _⦋0⦌)
    (hy : (yonedaEquiv.symm e).app _ (stdSimplex.obj₀Equiv.symm v) = y) :
    (fiber q y : SSet) ⟶ pullback q (yonedaEquiv.symm e) :=
  pullback.lift (fiber q y).ι (const (stdSimplex.obj₀Equiv.symm v)) (by
    rw [const_comp, hy, fiber.ι_comp])

private lemma fiberInclusion_fst (v : Fin 2) (y : B _⦋0⦌)
    (hy : (yonedaEquiv.symm e).app _ (stdSimplex.obj₀Equiv.symm v) = y) :
    fiberInclusion q e v y hy ≫ pullback.fst _ _ = (fiber q y).ι :=
  pullback.lift_fst _ _ _

private lemma fiberInclusion_snd (v : Fin 2) (y : B _⦋0⦌)
    (hy : (yonedaEquiv.symm e).app _ (stdSimplex.obj₀Equiv.symm v) = y) :
    fiberInclusion q e v y hy ≫ pullback.snd _ _ = const (stdSimplex.obj₀Equiv.symm v) :=
  pullback.lift_snd _ _ _

private lemma mono_fiberInclusion (v : Fin 2) (y : B _⦋0⦌)
    (hy : (yonedaEquiv.symm e).app _ (stdSimplex.obj₀Equiv.symm v) = y) :
    Mono (fiberInclusion q e v y hy) := by
  have : Mono (fiberInclusion q e v y hy ≫ pullback.fst _ _) := by
    rw [fiberInclusion_fst]
    infer_instance
  exact mono_of_mono _ (pullback.fst _ _)

private lemma exists_comp_fiberInclusion (v : Fin 2) (y : B _⦋0⦌)
    (hy : (yonedaEquiv.symm e).app _ (stdSimplex.obj₀Equiv.symm v) = y) {W : SSet.{u}}
    (T : W ⟶ pullback q (yonedaEquiv.symm e))
    (hT : T ≫ pullback.snd _ _ = const (stdSimplex.obj₀Equiv.symm v)) :
    ∃ T', T' ≫ fiberInclusion q e v y hy = T := by
  refine ⟨fiber.lift (T ≫ pullback.fst _ _) q y ?_, ?_⟩
  · rw [Category.assoc, pullback.condition, reassoc_of% hT, const_comp, hy]
  · apply pullback.hom_ext
    · rw [Category.assoc, fiberInclusion_fst, fiber.lift_ι]
    · rw [Category.assoc, fiberInclusion_snd, comp_const, hT]

/-- The adjunction for the fibres over the endpoints of a `1`-simplex. -/
private theorem nonempty_adjunction_aux [InnerFibration q]
    {L : (⟨fiber q (B.δ 1 e), inferInstance⟩ : QCat.{u}) ⟶ ⟨fiber q (B.δ 0 e), inferInstance⟩}
    {R : (⟨fiber q (B.δ 0 e), inferInstance⟩ : QCat.{u}) ⟶ ⟨fiber q (B.δ 1 e), inferInstance⟩}
    (hL : IsPushforward q e (fiber q _).ι (L.hom ≫ (fiber q _).ι))
    (hR : IsPullbackFamily q e (R.hom ≫ (fiber q _).ι) (fiber q _).ι) :
    Nonempty (Bicategory.Adjunction L R) := by
  let φ : Δ[1] ⟶ B := yonedaEquiv.symm e
  have sq := IsPullback.of_hasPullback q φ
  have : InnerFibration (pullback.snd q φ) := .of_isPullback sq
  have : Quasicategory (pullback q φ : SSet) := quasicategory_of_innerFibration (pullback.snd q φ)
  have h₀ : φ.app _ (stdSimplex.obj₀Equiv.symm 0) = B.δ 1 e :=
    (Edge.mk' e).yonedaEquiv_symm_edge_app_zero
  have h₁ : φ.app _ (stdSimplex.obj₀Equiv.symm 1) = B.δ 0 e :=
    (Edge.mk' e).yonedaEquiv_symm_edge_app_one
  let E : QCat.{u} := ⟨pullback q φ, inferInstance⟩
  let i : (⟨fiber q (B.δ 1 e), inferInstance⟩ : QCat.{u}) ⟶ E :=
    ObjectProperty.homMk (fiberInclusion q e 0 _ h₀)
  let j : (⟨fiber q (B.δ 0 e), inferInstance⟩ : QCat.{u}) ⟶ E :=
    ObjectProperty.homMk (fiberInclusion q e 1 _ h₁)
  have : Mono i.hom := mono_fiberInclusion 0 _ h₀
  have : Mono j.hom := mono_fiberInclusion 1 _ h₁
  have hφ : φ.app _ (yonedaEquiv (𝟙 _)) = e := by
    rw [← yonedaEquiv_comp, Category.id_comp, Equiv.apply_symm_apply]
  have hi : i.hom ≫ pullback.snd q φ = const (stdSimplex.obj₀Equiv.symm 0) :=
    fiberInclusion_snd 0 _ h₀
  have hj : j.hom ≫ pullback.snd q φ = const (stdSimplex.obj₀Equiv.symm 1) :=
    fiberInclusion_snd 1 _ h₁
  have hi' : i.hom ≫ pullback.fst q φ = (fiber q _).ι := fiberInclusion_fst 0 _ h₀
  have hj' : j.hom ≫ pullback.fst q φ = (fiber q _).ι := fiberInclusion_fst 1 _ h₁
  have hc₀ : (stdSimplex.obj₀Equiv.symm 0 : (Δ[1] : SSet.{u}) _⦋0⦌) =
      (Δ[1] : SSet.{u}).δ 1 (yonedaEquiv (𝟙 _)) := by decide
  have hc₁ : (stdSimplex.obj₀Equiv.symm 1 : (Δ[1] : SSet.{u}) _⦋0⦌) =
      (Δ[1] : SSet.{u}).δ 0 (yonedaEquiv (𝟙 _)) := by decide
  -- The two relations hold in the base change to the interval.
  obtain ⟨H, -, hH⟩ : IsPushforward (pullback.snd q φ) (yonedaEquiv (𝟙 _)) i.hom (L ≫ j).hom :=
    .of_isPullback sq (hi.trans (congrArg const hc₀))
      ((Category.assoc _ _ _).trans ((congrArg (L.hom ≫ ·) hj).trans
        ((comp_const _ _).trans (congrArg const hc₁)))) (by
        rw [hφ, hi', show (L ≫ j).hom ≫ pullback.fst q φ = L.hom ≫ (fiber q _).ι from
          (Category.assoc _ _ _).trans (congrArg (L.hom ≫ ·) hj')]
        exact hL)
  obtain ⟨K, -, hK⟩ : IsPullbackFamily (pullback.snd q φ) (yonedaEquiv (𝟙 _)) (R ≫ i).hom j.hom :=
    .of_isPullback sq ((Category.assoc _ _ _).trans ((congrArg (R.hom ≫ ·) hi).trans
        ((comp_const _ _).trans (congrArg const hc₀)))) (hj.trans (congrArg const hc₁)) (by
        rw [hφ, hj', show (R ≫ i).hom ≫ pullback.fst q φ = R.hom ≫ (fiber q _).ι from
          (Category.assoc _ _ _).trans (congrArg (R.hom ≫ ·) hi')]
        exact hR)
  exact nonempty_adjunction_of_interval (E := E) (π := pullback.snd q φ) hi
    (exists_comp_fiberInclusion 0 _ h₀) hj (exists_comp_fiberInclusion 1 _ h₁) H K hH hK

/-- **Pushforward is left adjoint to pullback.** If the functor `L` between the fibres over the
endpoints of an edge `e` is given by coCartesian pushforward along `e` and the functor `R` is given
by Cartesian pullback along `e`, then `L` is left adjoint to `R`. -/
theorem IsPushforward.nonempty_adjunction [InnerFibration q] {x z : B _⦋0⦌} {e : B.Edge x z}
    {L : (⟨fiber q x, inferInstance⟩ : QCat.{u}) ⟶ ⟨fiber q z, inferInstance⟩}
    {R : (⟨fiber q z, inferInstance⟩ : QCat.{u}) ⟶ ⟨fiber q x, inferInstance⟩}
    (hL : IsPushforward q e.edge (fiber q x).ι (L.hom ≫ (fiber q z).ι))
    (hR : IsPullbackFamily q e.edge (R.hom ≫ (fiber q x).ι) (fiber q z).ι) :
    Nonempty (Bicategory.Adjunction L R) := by
  obtain ⟨e, rfl, rfl⟩ := e
  exact nonempty_adjunction_aux hL hR

end SSet
