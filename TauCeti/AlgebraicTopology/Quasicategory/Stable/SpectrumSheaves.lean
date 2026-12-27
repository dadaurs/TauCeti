/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Limit.ConePreservation
public import TauCeti.AlgebraicTopology.Quasicategory.Stable.SpectrumObjects
import TauCeti.AlgebraicTopology.Quasicategory.FullSubcategory.Postcomposition
import TauCeti.AlgebraicTopology.Quasicategory.FullSubcategory.Limit
import TauCeti.AlgebraicTopology.Quasicategory.Stable.ConePreservation

/-!
# Spectrum objects of sheaves are sheaves of spectrum objects

Let `C` be a quasicategory with a zero object and pullbacks, and let `W` be a class of cones in a
simplicial set `K` over diagrams whose shapes have limits in `C`. A spectrum object of the
quasicategory `Fun^W(K, C)` of maps sending the cones in `W` to limit cones is the same as a map
`K ⟶ Sp(C)` sending the cones in `W` to limit cones:

`Sp(Fun^W(K, C)) ≅ Fun^W(K, Sp(C))`.

With the model of `Sp(C)` by diagrams of loop squares this is an isomorphism of simplicial sets,
`SSet.spectrumObjects.exists_iso_conePreserving`. Both sides are full subcategories of
the quasicategory of diagrams on the product of `K` and the staircase, and since limits in functor
quasicategories are computed objectwise they have the same objects.

For the cones given by the hypercovers of a site this says that hypersheaves of spectra are the
spectrum objects of hypersheaves of pointed spaces.

## References

* J. Lurie, *Higher Algebra*, Remark 1.4.2.9 and Section 1.4.2.
* J. Lurie, *Spectral Algebraic Geometry*, Section 1.3.2.
-/

public section

universe u

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite

namespace SSet

variable {C J K S Z : SSet.{u}} [Quasicategory C] {W : ConeClass K}

/-- A map to `Fun(S, C)` preserves the cones in `W` if and only if its composites with the
evaluations do. -/
lemma preservesCones_iff_forall_evalAt
    (hW : ∀ ⦃J : SSet.{u}⦄ (q : J ⟶ K), (W q).Nonempty → ∀ p : J ⟶ C, ∃ c, slice.IsLimit p c)
    (f : K ⟶ (ihom S).obj C) :
    PreservesCones W f ↔ ∀ s : S _⦋0⦌, PreservesCones W (f ≫ evalAt s C) := by
  have key (s : S _⦋0⦌) ⦃J : SSet.{u}⦄ (q : J ⟶ K) (e : (slice q) _⦋0⦌) :
      slice.IsLimit ((q ≫ f) ≫ evalAt s C) ((slice.map (𝟙 J) (evalAt s C)
        (Category.id_comp _)).app _ ((slice.map (𝟙 J) f (Category.id_comp _)).app _ e)) ↔
      slice.IsLimit (q ≫ f ≫ evalAt s C)
        ((slice.map (𝟙 J) (f ≫ evalAt s C) (Category.id_comp _)).app _ e) := by
    refine slice.isLimit_iff_of_val_eq ?_
    rw [slice.objEquiv_map_app_coe, slice.objEquiv_map_app_coe, slice.objEquiv_map_app_coe]
    simp
  simp only [preservesCones_iff]
  refine ⟨fun h s J q e he ↦ (key s q e).1 ?_, fun h J q e he ↦ ?_⟩
  · exact (slice.isLimit_iff_forall_evalAt (fun _ ↦ hW q ⟨e, he⟩ _) _).1 (h q e he) s
  · exact slice.isLimit_of_forall_evalAt _ fun s ↦ (key s q e).2 (h s q e he)

namespace spectrumObjects

/-- The inclusion of `Sp(C)` into the diagrams on the staircase preserves and reflects the limit
cones over diagrams whose shape has limits in `C`. -/
lemma isLimit_map_ι_iff (h₀ : C.HasZeroVertex) (hC : ∀ q : J ⟶ C, ∃ c, slice.IsLimit q c)
    {q : J ⟶ (spectrumObjects C : SSet)} (e : (slice q) _⦋0⦌) :
    slice.IsLimit (q ≫ (spectrumObjects C).ι)
      ((slice.map (𝟙 J) (spectrumObjects C).ι (Category.id_comp _)).app _ e) ↔
        slice.IsLimit q e := by
  obtain ⟨c, hc⟩ := slice.exists_forall_isLimit_evalAt (p := q ≫ (spectrumObjects C).ι)
    fun s ↦ hC _
  exact slice.isLimit_map_fullEnhancedSubcategory_ι_iff
    (fun F ↦ ∀ n, IsLoopSq (staircase.square n ≫ ihomObj₀Equiv _ C F)) q c
    (slice.isLimit_of_forall_evalAt c hc) (fun n ↦
      .of_forall_isLimit h₀ c hc _ fun k ↦ (mem_iff _).1 (q.app _ k).property n) e

/-- A map to `Sp(C)` preserves the cones in `W` if and only if its composites with the evaluations
at the vertices of the staircase do. -/
lemma preservesCones_iff_forall_evalAt (h₀ : C.HasZeroVertex)
    (hW : ∀ ⦃J : SSet.{u}⦄ (q : J ⟶ K), (W q).Nonempty → ∀ p : J ⟶ C, ∃ c, slice.IsLimit p c)
    (f : K ⟶ (spectrumObjects C : SSet)) :
    PreservesCones W f ↔ ∀ s, PreservesCones W (f ≫ (spectrumObjects C).ι ≫ evalAt s C) := by
  have h := SSet.preservesCones_iff_forall_evalAt hW (f ≫ (spectrumObjects C).ι)
  simp only [Category.assoc] at h
  rw [← h, preservesCones_iff, preservesCones_iff]
  refine forall₂_congr fun J q ↦ forall₂_congr fun e he ↦ ?_
  rw [← isLimit_map_ι_iff h₀ (hW q ⟨e, he⟩)]
  refine slice.isLimit_iff_of_val_eq ?_
  rw [slice.objEquiv_map_app_coe, slice.objEquiv_map_app_coe, slice.objEquiv_map_app_coe]
  simp

/-- A diagram of maps that preserve the cones in `W` consists of loop squares if and only if its
values at the vertices of `K` do. -/
lemma isLoopSq_conePreserving_iff (h₀ : C.HasZeroVertex)
    (hC : ∀ q : (Λ[2, 2] : SSet.{u}) ⟶ C, ∃ c, slice.IsLimit q c)
    (σ : Δ[1] ⊗ Δ[1] ⟶ (conePreserving W C : SSet)) :
    IsLoopSq σ ↔ ∀ k, IsLoopSq (σ ≫ (conePreserving W C).ι ≫ evalAt k C) := by
  refine ⟨fun h k ↦ ?_, fun h ↦ .of_comp_fullEnhancedSubcategory_ι (.of_forall_evalAt fun k ↦ ?_)⟩
  · exact (conePreserving.isLoopSq_comp_ι h₀ hC h).comp_evalAt h₀ hC k
  · exact h k

/-- The families of diagrams on the staircase underlying the spectrum objects of `Fun^W(K, C)`. -/
private noncomputable abbrev leftι (W : ConeClass K) (C : SSet.{u}) :
    (spectrumObjects (conePreserving W C : SSet) : SSet) ⟶
    (ihom K).obj ((ihom staircase.{u}).obj C) :=
  (spectrumObjects _).ι ≫ (ihom _).map (conePreserving W C).ι ≫
    (ihomCompIhomIso K staircase.{u}).hom.app C

/-- The families of diagrams on the staircase underlying the objects of `Fun^W(K, Sp(C))`. -/
private noncomputable abbrev rightι (W : ConeClass K) (C : SSet.{u}) :
    (conePreserving W (spectrumObjects C : SSet) : SSet) ⟶
    (ihom K).obj ((ihom staircase.{u}).obj C) :=
  (conePreserving W _).ι ≫ (ihom _).map (spectrumObjects C).ι

omit [Quasicategory C] in
private lemma ihomObj₀Equiv_hom_app {S : SSet.{u}} (w : ((ihom S).obj ((ihom K).obj C)) _⦋0⦌) :
    ihomObj₀Equiv _ _ (((ihomCompIhomIso K S).hom.app C).app _ w) =
      ihomSwapEquiv _ _ _ (ihomObj₀Equiv _ _ w) := by
  obtain ⟨g, rfl⟩ := (ihomObj₀Equiv _ _).symm.surjective w
  rw [ihomCompIhomIso_hom_app_ihomObj₀Equiv_symm, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

omit [Quasicategory C] in
private lemma ihomObj₀Equiv_inv_app {S : SSet.{u}} (w : ((ihom K).obj ((ihom S).obj C)) _⦋0⦌) :
    ihomObj₀Equiv _ _ (((ihomCompIhomIso K S).inv.app C).app _ w) =
      ihomSwapEquiv _ _ _ (ihomObj₀Equiv _ _ w) := by
  rw [← ihomSwapEquiv_symm, Equiv.eq_symm_apply, ← ihomObj₀Equiv_hom_app,
    ← ConcreteCategory.comp_apply, ← NatTrans.comp_app, Iso.inv_hom_id_app]
  rfl

private lemma exists_hom (h₀ : C.HasZeroVertex)
    (hC : ∀ q : (Λ[2, 2] : SSet.{u}) ⟶ C, ∃ c, slice.IsLimit q c)
    (hW : ∀ ⦃J : SSet.{u}⦄ (q : J ⟶ K), (W q).Nonempty → ∀ p : J ⟶ C, ∃ c, slice.IsLimit p c) :
    ∃ m, m ≫ rightι W C = leftι W C := by
  -- The diagram underlying a spectrum object of `Fun^W(K, C)`, with the variables exchanged.
  have hl (z) : ihomObj₀Equiv _ _ ((leftι W C).app _ z) = ihomSwapEquiv _ _ _
      (ihomObj₀Equiv _ _ ((spectrumObjects _).ι.app _ z) ≫ (conePreserving W C).ι) := by
    rw [← ihomObj₀Equiv_ihom_map_app, ← ihomObj₀Equiv_hom_app]
    rfl
  obtain ⟨m, hm⟩ : ∃ m : _ ⟶ (ihom K).obj (spectrumObjects C : SSet),
      m ≫ (ihom K).map (spectrumObjects C).ι = leftι W C :=
    exists_lift_ihom_fullEnhancedSubcategory _ fun z k n ↦ by
      rw [hl, ihomObj₀Equiv_ihomSwapEquiv_app, Category.assoc]
      exact (isLoopSq_conePreserving_iff h₀ hC _).1 ((mem_iff _).1 z.property n) k
  refine ⟨conePreserving.lift m fun z ↦ (preservesCones_iff_forall_evalAt h₀ hW _).2 fun s ↦ ?_,
    (conePreserving.lift_ι_assoc _ _ _).trans hm⟩
  rw [← Category.assoc, ← ihomObj₀Equiv_ihom_map_app, ← ConcreteCategory.comp_apply,
    ← NatTrans.comp_app, hm, hl, ihomSwapEquiv_evalAt]
  exact (conePreserving.mem_iff _).1
    ((ihomObj₀Equiv _ _ ((spectrumObjects _).ι.app _ z)).app _ s).property

private lemma exists_inv (h₀ : C.HasZeroVertex)
    (hC : ∀ q : (Λ[2, 2] : SSet.{u}) ⟶ C, ∃ c, slice.IsLimit q c)
    (hW : ∀ ⦃J : SSet.{u}⦄ (q : J ⟶ K), (W q).Nonempty → ∀ p : J ⟶ C, ∃ c, slice.IsLimit p c) :
    ∃ m, m ≫ leftι W C = rightι W C := by
  -- The diagram underlying an object of `Fun^W(K, Sp(C))`, with the variables exchanged.
  let l := rightι W C ≫ (ihomCompIhomIso K staircase.{u}).inv.app C
  have hl (z) : ihomObj₀Equiv _ _ (l.app _ z) = ihomSwapEquiv _ _ _
      (ihomObj₀Equiv _ _ ((conePreserving W _).ι.app _ z) ≫ (spectrumObjects C).ι) := by
    rw [← ihomObj₀Equiv_ihom_map_app, ← ihomObj₀Equiv_inv_app]
    rfl
  obtain ⟨m, hm⟩ : ∃ m : _ ⟶ (ihom staircase.{u}).obj (conePreserving W C : SSet),
      m ≫ (ihom staircase.{u}).map (conePreserving W C).ι = l :=
    exists_lift_ihom_fullEnhancedSubcategory _ fun z s ↦ by
      rw [hl, ihomObj₀Equiv_ihomSwapEquiv_app, Category.assoc]
      exact (preservesCones_iff_forall_evalAt h₀ hW _).1
        ((conePreserving.mem_iff _).1 z.property) s
  refine ⟨lift m fun z n ↦ (isLoopSq_conePreserving_iff h₀ hC _).2 fun k ↦ ?_, ?_⟩
  · have h : ihomObj₀Equiv _ _ (m.app _ z) ≫ (conePreserving W C).ι ≫ evalAt k C =
        ihomObj₀Equiv _ C ((ihomObj₀Equiv _ _ ((conePreserving W _).ι.app _ z) ≫
          (spectrumObjects C).ι).app _ k) := by
      rw [← Category.assoc, ← ihomObj₀Equiv_ihom_map_app, ← ConcreteCategory.comp_apply,
        ← NatTrans.comp_app, hm, hl, ihomSwapEquiv_evalAt]
    rw [Category.assoc, h]
    exact (mem_iff _).1 ((ihomObj₀Equiv _ _ ((conePreserving W _).ι.app _ z)).app _ k).property n
  · refine (lift_ι_assoc _ _ _).trans ?_
    rw [reassoc_of% hm]
    dsimp only [l]
    rw [Category.assoc, Iso.inv_hom_id_app]
    exact Category.comp_id _

/-- **Spectrum objects of sheaves are sheaves of spectrum objects**: if `C` has a zero object,
pullbacks and limits of the shapes of the cones in `W`, then `Sp(Fun^W(K, C))` is isomorphic to
`Fun^W(K, Sp(C))`. -/
theorem exists_iso_conePreserving (h₀ : C.HasZeroVertex)
    (hC : ∀ q : (Λ[2, 2] : SSet.{u}) ⟶ C, ∃ c, slice.IsLimit q c)
    (hW : ∀ ⦃J : SSet.{u}⦄ (q : J ⟶ K), (W q).Nonempty → ∀ p : J ⟶ C, ∃ c, slice.IsLimit p c) :
    ∃ e : (spectrumObjects (conePreserving W C : SSet) : SSet) ≅
        (conePreserving W (spectrumObjects C : SSet) : SSet),
      e.hom ≫ (conePreserving W _).ι ≫ (ihom K).map (spectrumObjects C).ι =
        (spectrumObjects _).ι ≫ (ihom staircase.{u}).map (conePreserving W C).ι ≫
          (ihomCompIhomIso K staircase.{u}).hom.app C := by
  obtain ⟨m, hm⟩ := exists_hom h₀ hC hW
  obtain ⟨n, hn⟩ := exists_inv h₀ hC hW
  have : Mono (leftι W C) := inferInstance
  have : Mono (rightι W C) := inferInstance
  refine ⟨⟨m, n, ?_, ?_⟩, hm⟩
  · rw [← cancel_mono (leftι W C), Category.assoc, hn, hm, Category.id_comp]
  · rw [← cancel_mono (rightι W C), Category.assoc, hm, hn, Category.id_comp]

end spectrumObjects

end SSet
