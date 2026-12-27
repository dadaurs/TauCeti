/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Limit.LeftFibration
public import TauCeti.AlgebraicTopology.SimplicialCategory.CopresheafLimit
public import TauCeti.AlgebraicTopology.SimplicialNerve.Quasicategory
import TauCeti.AlgebraicTopology.Quasicategory.InitialVertex
import TauCeti.AlgebraicTopology.SimplicialNerve.Elements
import TauCeti.AlgebraicTopology.SimplicialNerve.ElementsSimplex
import TauCeti.AlgebraicTopology.SimplicialNerve.ElementsTerminal
import TauCeti.AlgebraicTopology.SimplicialNerve.Initial

/-!
# Coproducts and pushouts in the simplicial nerve

Let `C` be a simplicial category whose mapping simplicial sets are Kan complexes. We give criteria
for the existence of coproducts and pushouts in the quasicategory `N(C)`, in terms of the mapping
simplicial sets of `C`:

* objects `X i` have a coproduct if some object `S`, with morphisms `X i ⟶ S`, has the property that
  `Hom(S, Y) ⟶ ∏ i, Hom(X i, Y)` is a trivial fibration for all `Y`;
* a span `B ⟵ A ⟶ D` has a pushout if the restriction maps `Hom(B, Y) ⟶ Hom(A, Y)` and
  `Hom(D, Y) ⟶ Hom(A, Y)` are Kan fibrations and some object `S` has the property that
  `Hom(S, Y) ⟶ Hom(B, Y) ×_{Hom(A, Y)} Hom(D, Y)` is a trivial fibration for all `Y`.

These are the homotopy colimits of `C`. The proofs compare the left fibrations over `N(C)`
associated with the simplicial copresheaves `Hom(X, -)`, whose fibre products are strict.

## Main results

* `CategoryTheory.SimplicialNerve.exists_isColimit_sigma`: coproducts.
* `CategoryTheory.SimplicialNerve.exists_isColimit_horn₂₀`: pushouts.

## References

* J. Lurie, *Higher Topos Theory*, Theorem 4.2.4.1.
-/

public section

open CategoryTheory Limits EnrichedCategory MonoidalCategory CartesianMonoidalCategory Simplicial
  Opposite MorphismProperty SSet

universe w v u

namespace CategoryTheory.SimplicialNerve

open SimplicialCopresheaf

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]
  [∀ X Y : C, SSet.KanComplex (X ⟶[SSet] Y)]

section Coproduct

variable {I : Type (max u v)} [HasLimitsOfShape (WidePullbackShape I) SSet.{v}]

private theorem exists_isColimit_sigma_of_nonempty [Nonempty I] {X : I → C} {S : C}
    (ι : ∀ i, X i ⟶ S) (h : ∀ Y, (monomorphisms SSet.{v}).rlp
      (WidePullback.lift (toUnit _) (fun i ↦ eHomWhiskerRight SSet (ι i) Y)
        (fun _ ↦ toUnit_unique _ _) :
        (S ⟶[SSet] Y) ⟶ widePullback (𝟙_ SSet) (fun i ↦ (X i ⟶[SSet] Y)) fun _ ↦ toUnit _))
    {p : (∐ fun _ : I ↦ (Δ[0] : SSet.{max u v})) ⟶ SimplicialNerve C}
    (hp : ∀ i, Sigma.ι _ i ≫ p = SSet.yonedaEquiv.symm ((vertexEquiv C).symm (X i))) :
    ∃ c, coslice.IsColimit p c := by
  have (i : I) : LeftFibration (corepresentable (X i)).elementsπ :=
    leftFibration_elementsπ _ fun Y ↦ inferInstanceAs (SSet.KanComplex (X i ⟶[SSet] Y))
  refine coslice.exists_isColimit_sigma_of_leftFibration
    (fun i ↦ (corepresentable (X i)).elementsπ)
    (fun i ↦ isInitialVertex_elementsVertex_idHom (X i)) ?_
    fun i ↦ (hp i).trans (by rw [elementsπ_app_elementsVertex])
  let ψ (i : I) : Hom (corepresentable (X i)) (point C) := (corepresentable (X i)).toPoint
  have hψ := isWidePullback_widePullback ψ
  let θ : Hom (corepresentable S) (SimplicialCopresheaf.widePullback ψ) :=
    widePullback.lift (corepresentable S).toPoint (fun i ↦ corepresentableMap (ι i))
      fun _ _ ↦ toUnit_unique _ _
  have hθ : (monomorphisms SSet.{max u v}).rlp θ.elementsMap := θ.rlp_elementsMap h
  have : Mono (point C).elementsπ := mono_elementsπ fun _ _ _ _ ↦ toUnit_unique _ _
  -- The elements of the product are the fibre product of the elements over `N(C)`.
  let W := widePullback (SimplicialNerve C) (fun i ↦ (corepresentable (X i)).elements)
    fun i ↦ (corepresentable (X i)).elementsπ
  let r : (SimplicialCopresheaf.widePullback ψ).elements ⟶ W :=
    WidePullback.lift (SimplicialCopresheaf.widePullback ψ).elementsπ
      (fun i ↦ (widePullback.proj ψ i).elementsMap) fun i ↦ Hom.elementsMap_π _
  have hr : IsIso r := by
    let i₀ := Classical.arbitrary I
    obtain ⟨s, ⟨hs, hs'⟩, -⟩ := hψ.existsUnique_elements (T := W)
      (WidePullback.π _ i₀ ≫ (ψ i₀).elementsMap) (fun i ↦ WidePullback.π _ i) fun i ↦ by
        rw [← cancel_mono (point C).elementsπ, Category.assoc, Category.assoc, Hom.elementsMap_π,
          Hom.elementsMap_π, WidePullback.π_arrow, WidePullback.π_arrow]
    refine ⟨s, ?_, ?_⟩
    · refine (hψ.existsUnique_elements (widePullback.base ψ).elementsMap
        (fun i ↦ (widePullback.proj ψ i).elementsMap) fun i ↦ hψ.elementsMap_comp i).unique
          ⟨fun i ↦ ?_, ?_⟩ ⟨fun i ↦ Category.id_comp _, Category.id_comp _⟩
      · rw [Category.assoc, hs, WidePullback.lift_π]
      · rw [Category.assoc, hs', WidePullback.lift_π_assoc, hψ.elementsMap_comp]
    · refine WidePullback.hom_ext _ _ _ (fun i ↦ ?_) ?_
      · rw [Category.assoc, WidePullback.lift_π, hs, Category.id_comp]
      · rw [Category.assoc, WidePullback.lift_base, Category.id_comp,
          ← Hom.elementsMap_π (widePullback.proj ψ i₀), reassoc_of% hs i₀, WidePullback.π_arrow]
  exact (exists_isInitialVertex_iff_of_rlp (rlp_of_isIso _ r)).1
    ((exists_isInitialVertex_iff_of_rlp hθ).1 ⟨_, isInitialVertex_elementsVertex_idHom S⟩)

/-- **Coproducts in the simplicial nerve.** For an empty family, this says that an object `S` is
initial if the mapping simplicial sets `Hom(S, Y)` are contractible Kan complexes. -/
theorem exists_isColimit_sigma {X : I → C} {S : C} (ι : ∀ i, X i ⟶ S)
    (h : ∀ Y, (monomorphisms SSet.{v}).rlp
      (WidePullback.lift (toUnit _) (fun i ↦ eHomWhiskerRight SSet (ι i) Y)
        (fun _ ↦ toUnit_unique _ _) :
        (S ⟶[SSet] Y) ⟶ widePullback (𝟙_ SSet) (fun i ↦ (X i ⟶[SSet] Y)) fun _ ↦ toUnit _))
    {p : (∐ fun _ : I ↦ (Δ[0] : SSet.{max u v})) ⟶ SimplicialNerve C}
    (hp : ∀ i, Sigma.ι _ i ≫ p = SSet.yonedaEquiv.symm ((vertexEquiv C).symm (X i))) :
    ∃ c, coslice.IsColimit p c := by
  obtain hI | hI := isEmpty_or_nonempty I
  · have hK : ¬ (∐ fun _ : I ↦ (Δ[0] : SSet.{max u v})).Nonempty := by
      rintro ⟨x⟩
      obtain ⟨⟨i⟩, -⟩ := Types.jointly_surjective_of_isColimit
        (isColimitOfPreserves ((CategoryTheory.evaluation _ _).obj (op ⦋0⦌))
          (coproductIsCoproduct fun _ : I ↦ (Δ[0] : SSet.{max u v}))) x
      exact hI.elim i
    refine (coslice.exists_isColimit_iff_exists_isInitialVertex p hK).2
      ⟨_, isInitialVertex_of_rlp (S := S) fun Y ↦ ?_⟩
    have : IsIso (WidePullback.base fun i : I ↦ toUnit (X i ⟶[SSet] Y)) :=
      ⟨WidePullback.lift (𝟙 _) (fun i ↦ hI.elim i) fun i ↦ hI.elim i,
        WidePullback.hom_ext _ _ _ (fun i ↦ hI.elim i) (by simp), by simp⟩
    have h' := (monomorphisms SSet.{v}).rlp.comp_mem _ _ (h Y)
      (rlp_of_isIso _ (WidePullback.base fun i : I ↦ toUnit (X i ⟶[SSet] Y)))
    rwa [WidePullback.lift_base] at h'
  · exact exists_isColimit_sigma_of_nonempty ι h hp

end Coproduct

section Pushout

/-- A map to a fibre product indexed by `Bool` is a trivial fibration if the corresponding map to a
binary fibre product is. -/
private lemma rlp_of_rlp_pullbackLift {A B : SSet.{v}} {E : Bool → SSet.{v}} (ψ : ∀ c, E c ⟶ A)
    {k : B ⟶ E true} {l : B ⟶ E false} (w : k ≫ ψ true = l ≫ ψ false)
    (h : (monomorphisms SSet.{v}).rlp (pullback.lift k l w)) {θ : B ⟶ widePullback A E ψ}
    (hk : θ ≫ WidePullback.π ψ true = k) (hl : θ ≫ WidePullback.π ψ false = l) :
    (monomorphisms SSet.{v}).rlp θ := by
  intro K L i hi
  have := h i hi
  refine ⟨fun {a b} sq ↦ ?_⟩
  have hb (c : Bool) : (b ≫ WidePullback.π ψ c) ≫ ψ c = b ≫ WidePullback.base ψ := by
    rw [Category.assoc, WidePullback.π_arrow]
  have sq' : CommSq a i (pullback.lift k l w) (pullback.lift (b ≫ WidePullback.π ψ true)
      (b ≫ WidePullback.π ψ false) ((hb true).trans (hb false).symm)) := by
    refine ⟨pullback.hom_ext ?_ ?_⟩
    · rw [Category.assoc, Category.assoc, pullback.lift_fst, pullback.lift_fst, ← hk, sq.w_assoc]
    · rw [Category.assoc, Category.assoc, pullback.lift_snd, pullback.lift_snd, ← hl, sq.w_assoc]
  have h₁ : (sq'.lift ≫ θ) ≫ WidePullback.π ψ true = b ≫ WidePullback.π ψ true := by
    rw [Category.assoc, hk]
    simpa only [Category.assoc, pullback.lift_fst] using
      congrArg (· ≫ pullback.fst _ _) sq'.fac_right
  have h₂ : (sq'.lift ≫ θ) ≫ WidePullback.π ψ false = b ≫ WidePullback.π ψ false := by
    rw [Category.assoc, hl]
    simpa only [Category.assoc, pullback.lift_snd] using
      congrArg (· ≫ pullback.snd _ _) sq'.fac_right
  refine ⟨⟨⟨sq'.lift, sq'.fac_left, WidePullback.hom_ext _ _ _ (fun c ↦ ?_) ?_⟩⟩⟩
  · cases c
    · exact h₂
    · exact h₁
  · simpa using congrArg (· ≫ ψ true) h₁

open HomotopicalAlgebra SSet.modelCategoryQuillen

/-- **Pushouts in the simplicial nerve.** -/
theorem exists_isColimit_horn₂₀ {A B D S : C} (f : A ⟶ B) (g : A ⟶ D) (k : B ⟶ S) (l : D ⟶ S)
    (w : f ≫ k = g ≫ l) (hf : ∀ Y, Fibration (eHomWhiskerRight SSet f Y))
    (hg : ∀ Y, Fibration (eHomWhiskerRight SSet g Y))
    (h : ∀ Y, (monomorphisms SSet.{v}).rlp
      (pullback.lift (eHomWhiskerRight SSet k Y) (eHomWhiskerRight SSet l Y) (by
        rw [← eHomWhiskerRight_comp, ← eHomWhiskerRight_comp, w]) :
        (S ⟶[SSet] Y) ⟶ pullback (eHomWhiskerRight SSet f Y) (eHomWhiskerRight SSet g Y)))
    {p : (Λ[2, 0] : SSet.{max u v}) ⟶ SimplicialNerve C}
    (hp₁ : horn₂₀.ι₀₁ ≫ p = SSet.yonedaEquiv.symm (edgeMk f).edge)
    (hp₂ : horn₂₀.ι₀₂ ≫ p = SSet.yonedaEquiv.symm (edgeMk g).edge) :
    ∃ c, coslice.IsColimit p c := by
  have : LeftFibration (corepresentable A).elementsπ :=
    leftFibration_elementsπ _ fun Y ↦ inferInstanceAs (SSet.KanComplex (A ⟶[SSet] Y))
  have := (corepresentableMap f).leftFibration_elementsMap hf
  have := (corepresentableMap g).leftFibration_elementsMap hg
  obtain ⟨e₁, he₁⟩ := exists_edge_elementsMap_corepresentableMap f
  obtain ⟨e₂, he₂⟩ := exists_edge_elementsMap_corepresentableMap g
  -- The strict fibre product of the copresheaves `Hom(B, -)` and `Hom(D, -)`.
  let N (b : Bool) : SimplicialCopresheaf C := cond b (corepresentable B) (corepresentable D)
  let ψ (b : Bool) : Hom (N b) (corepresentable A) :=
    match b with
    | true => corepresentableMap f
    | false => corepresentableMap g
  have hψ := isWidePullback_widePullback ψ
  have sq : IsPullback (widePullback.proj ψ true).elementsMap
      (widePullback.proj ψ false).elementsMap (corepresentableMap f).elementsMap
      (corepresentableMap g).elementsMap :=
    hψ.isPullback_elements
  refine coslice.exists_isColimit_horn₂₀_of_leftFibration (corepresentable A).elementsπ
    (corepresentableMap f).elementsMap (corepresentableMap g).elementsMap
    (isInitialVertex_elementsVertex_idHom A) (isInitialVertex_elementsVertex_idHom B)
    (isInitialVertex_elementsVertex_idHom D) sq ?_ e₁ e₂ (by rw [he₁, hp₁]) (by rw [he₂, hp₂])
  let θ : Hom (corepresentable S) (SimplicialCopresheaf.widePullback ψ) :=
    widePullback.lift (corepresentableMap (f ≫ k)) (fun b ↦ match b with
      | true => corepresentableMap k
      | false => corepresentableMap l) fun b Y ↦ by
        cases b
        · exact (eHomWhiskerRight_comp SSet g l Y).symm.trans (by rw [w]; rfl)
        · exact (eHomWhiskerRight_comp SSet f k Y).symm
  have hθ : (monomorphisms SSet.{max u v}).rlp θ.elementsMap := θ.rlp_elementsMap fun Y ↦
    rlp_of_rlp_pullbackLift (fun c ↦ (ψ c).app Y) _ (h Y)
      (WidePullback.lift_π _ _ _ _ true) (WidePullback.lift_π _ _ _ _ false)
  exact (exists_isInitialVertex_iff_of_rlp hθ).1 ⟨_, isInitialVertex_elementsVertex_idHom S⟩

end Pushout

end CategoryTheory.SimplicialNerve
