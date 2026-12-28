/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.RelativeTransport
public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.SegalCondition
public import TauCeti.AlgebraicTopology.Quasicategory.MappingSpace.OverMap
import TauCeti.AlgebraicTopology.Quasicategory.MappingSpace.Product

/-!
# Relative transport and the Segal condition

Let `q : Y ⟶ B` be a coCartesian fibration, `K` its base change along a map `τ : Δ[n] ⟶ B`, and
`R k` a finite family of relative transports along homotopies `θ k` which start at `τ`. If `q`
satisfies the Segal condition along the edges `{j} × Δ[1]` of the `θ k`, for a vertex `j` of `Δ[n]`,
then the functors `(R k).functor` are over `j` jointly fully faithful
(`SSet.RelativeTransport.isWeakHomotopyEquivalence_piLift_mappingSpace_map`) and jointly essentially
surjective (`SSet.RelativeTransport.exists_isEquivalence_functor`).
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Opposite Simplicial

universe v u

namespace SSet.RelativeTransport

open CoCartesianTransport

variable {Y B K : SSet.{u}} {n : ℕ} {q : Y ⟶ B} {t : K ⟶ Y} {r : K ⟶ Δ[n]} {ι : Type v}
  {θ : ι → (Δ[n] ⊗ Δ[1] ⟶ B)} {τ : Δ[n] ⟶ B}

/-- A map whose source is a fibre composes with a relative transport to the transport of this fibre,
followed by the inclusion of the target fibre. -/
@[reassoc]
lemma fiberι_comp_functor {θ : Δ[n] ⊗ Δ[1] ⟶ B} (R : RelativeTransport q t r θ)
    (sq : IsPullback t r q τ) (hθ : ι₀ ≫ θ = τ) (j : (Δ[n] : SSet.{u}) _⦋0⦌) :
    fiberι sq j ≫ R.functor = (R.transportAt sq hθ j).functor ≫
      fiberι (IsPullback.of_hasPullback q (ι₁ ≫ θ)) j :=
  pullback.hom_ext
    (by rw [Category.assoc, Category.assoc, fiberι_comp_left, transportAt_functor_ι])
    (by rw [Category.assoc, Category.assoc, fiberι_comp_right, functor_snd, fiberι_comp_right,
      comp_const])

variable [CoCartesianFibration q] [Finite ι] (R : ∀ k, RelativeTransport q t r (θ k))
  (sq : IsPullback t r q τ) (hθ : ∀ k, ι₀ ≫ θ k = τ) {j : (Δ[n] : SSet.{u}) _⦋0⦌}

include sq in
/-- **Relative transports are jointly fully faithful on a fibre** if the Segal condition holds along
the corresponding edges of the base. -/
theorem isWeakHomotopyEquivalence_piLift_mappingSpace_map
    (hs : IsSegalAlong q fun k ↦ homotopyEdge (hθ k) j) {a b : K _⦋0⦌} (ha : r.app _ a = j)
    (hb : r.app _ b = j) :
    IsWeakHomotopyEquivalence (Pi.lift fun k ↦ mappingSpace.map a b (R k).functor) := by
  obtain ⟨a, rfl⟩ := exists_fiberι_app_eq sq j a ha
  obtain ⟨b, rfl⟩ := exists_fiberι_app_eq sq j b hb
  have hκ : IsIso (mappingSpace.map a b (fiberι sq j)) :=
    mappingSpace.isIso_map_of_forall_exists_comp_eq _ (fiberι_comp_right sq j)
      (exists_comp_fiberι_eq sq j) a b
  let T k := (R k).transportAt sq (hθ k) j
  have hT := hs.isCategoricalEquivalence_piFunctor T
  have h₀ : IsWeakHomotopyEquivalence (mappingSpace.map a b (piFunctor T)) := by
    have : IsWeakHomotopyEquivalence (rightMappingSpace.map a b (piFunctor T)) :=
      hT.isWeakHomotopyEquivalence_rightMappingSpace_map a b
    have h : IsWeakHomotopyEquivalence (rightMappingSpace.toMappingSpace a b ≫
        mappingSpace.map a b (piFunctor T)) := by
      rw [rightMappingSpace.toMappingSpace_comp_map]
      infer_instance
    exact .of_precomp (rightMappingSpace.toMappingSpace a b) _
  rw [← isWeakHomotopyEquivalence_piLift_precomp_iff (mappingSpace.map a b (fiberι sq j))]
  simp_rw [← mappingSpace.map_comp]
  -- The functors `(R k).functor` restrict to the transports of the fibre.
  have h₁ : IsWeakHomotopyEquivalence (Pi.lift fun k ↦ mappingSpace.map a b (T k).functor) := by
    have h : (fun k ↦ (T k).functor) = fun k ↦ piFunctor T ≫ Pi.π _ k :=
      funext fun k ↦ (piFunctor_π T k).symm
    suffices ∀ (F : ∀ k, (fiber q (τ.app _ j) : SSet.{u}) ⟶
        (fiber q ((ι₁ ≫ θ k).app _ j) : SSet.{u})), F = (fun k ↦ piFunctor T ≫ Pi.π _ k) →
        IsWeakHomotopyEquivalence (Pi.lift fun k ↦ mappingSpace.map a b (F k)) from this _ h
    rintro _ rfl
    simp_rw [mappingSpace.map_comp]
    rw [isWeakHomotopyEquivalence_piLift_precomp_iff]
    infer_instance
  suffices ∀ (F : ∀ k, (fiber q (τ.app _ j) : SSet.{u}) ⟶ pullback q (ι₁ ≫ θ k)),
      F = (fun k ↦ (T k).functor ≫ fiberι (IsPullback.of_hasPullback q (ι₁ ≫ θ k)) j) →
      IsWeakHomotopyEquivalence (Pi.lift fun k ↦ mappingSpace.map a b (F k)) from
    this _ (funext fun k ↦ (R k).fiberι_comp_functor sq (hθ k) j)
  rintro _ rfl
  simp_rw [mappingSpace.map_comp]
  have (k : ι) : IsIso (mappingSpace.map ((T k).functor.app _ a) ((T k).functor.app _ b)
      (fiberι (IsPullback.of_hasPullback q (ι₁ ≫ θ k)) j)) :=
    mappingSpace.isIso_map_of_forall_exists_comp_eq _ (fiberι_comp_right _ j)
      (exists_comp_fiberι_eq _ j) _ _
  exact (isWeakHomotopyEquivalence_piLift_comp_iff inferInstance _).2 h₁

include sq in
/-- **Relative transports are jointly essentially surjective on a fibre** if the Segal condition
holds along the corresponding edges of the base. -/
theorem exists_isEquivalence_functor (hs : IsSegalAlong q fun k ↦ homotopyEdge (hθ k) j)
    (w : ∀ k, (pullback q (ι₁ ≫ θ k) : SSet.{u}) _⦋0⦌)
    (hw : ∀ k, (pullback.snd q (ι₁ ≫ θ k)).app _ (w k) = j) :
    ∃ a : K _⦋0⦌, r.app _ a = j ∧
      ∀ k, ∃ e : Edge ((R k).functor.app _ a) (w k), e.IsEquivalence := by
  let T k := (R k).transportAt sq (hθ k) j
  choose w' hw' using fun k ↦
    exists_fiberι_app_eq (IsPullback.of_hasPullback q (ι₁ ≫ θ k)) j (w k) (hw k)
  let W : Δ[0] ⟶ ∏ᶜ fun k ↦ (fiber q ((ι₁ ≫ θ k).app _ j) : SSet.{u}) :=
    Pi.lift fun k ↦ yonedaEquiv.symm (w' k)
  have hW (k : ι) : (Pi.π (fun k ↦ (fiber q ((ι₁ ≫ θ k).app _ j) : SSet.{u})) k).app _
      (yonedaEquiv W) = w' k := by
    rw [← yonedaEquiv_comp, show W ≫ Pi.π _ k = yonedaEquiv.symm (w' k) by simp [W],
      Equiv.apply_symm_apply]
  obtain ⟨a, e, he⟩ :=
    (hs.isCategoricalEquivalence_piFunctor T).exists_isEquivalence (yonedaEquiv W)
  refine ⟨(fiberι sq j).app _ a, ?_, fun k ↦ ?_⟩
  · rw [← NatTrans.comp_app_apply, fiberι_comp_right, const_app]
    simp [SimplexCategory.const_eq_id]
  · refine ⟨((e.map (Pi.π _ k)).map (fiberι (IsPullback.of_hasPullback q (ι₁ ≫ θ k)) j)).ofEq
      ?_ ?_, ?_⟩
    · exact (congrArg (fun f ↦ ((fiberι (IsPullback.of_hasPullback q (ι₁ ≫ θ k)) j)).app _
        (f.app _ a)) (piFunctor_π T k)).trans (congrArg (fun f ↦ f.app _ a)
          ((R k).fiberι_comp_functor sq (hθ k) j).symm)
    · exact (congrArg _ (hW k)).trans (hw' k)
    · simpa using (he.map (Pi.π _ k)).map (fiberι (IsPullback.of_hasPullback q (ι₁ ≫ θ k)) j)

end SSet.RelativeTransport
