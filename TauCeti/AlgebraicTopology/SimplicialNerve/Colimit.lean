/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Limit.LeftFibration
import TauCeti.AlgebraicTopology.Quasicategory.Limit.LeftFibrationSpan
public import TauCeti.AlgebraicTopology.SimplicialCategory.CopresheafLimit
public import TauCeti.AlgebraicTopology.SimplicialNerve.ElementsTransport
public import TauCeti.AlgebraicTopology.SimplicialNerve.Quasicategory
public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.WithTerminal
import TauCeti.AlgebraicTopology.Quasicategory.InitialVertex
import TauCeti.AlgebraicTopology.SimplicialNerve.Elements
import TauCeti.AlgebraicTopology.SimplicialNerve.ElementsSection
import TauCeti.AlgebraicTopology.SimplicialNerve.ElementsSimplex
import TauCeti.AlgebraicTopology.SimplicialNerve.ElementsTerminal
import TauCeti.AlgebraicTopology.SimplicialNerve.Initial
import TauCeti.AlgebraicTopology.SimplicialNerve.WeakComma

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
* `CategoryTheory.SimplicialNerve.isColimitCocone_sigma` and
  `CategoryTheory.SimplicialNerve.isColimitCocone_horn₂₀`: the strict cocones are colimit cocones.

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

omit [∀ X Y : C, SSet.KanComplex (X ⟶[SSet] Y)] in
private lemma yonedaEquiv_symm_elementsVertex_comp {M N : SimplicialCopresheaf C} (φ : Hom M N)
    {X : C} (x : 𝟙_ SSet.{v} ⟶ M.obj X) :
    SSet.yonedaEquiv.symm (elementsVertex (coneHom x)) ≫ φ.elementsMap =
      SSet.yonedaEquiv.symm (elementsVertex (coneHom (x ≫ φ.app X))) := by
  rw [SSet.yonedaEquiv_symm_comp, elementsMap_app_elementsVertex, Hom.mapHomCone_coneHom]

omit [∀ X Y : C, SSet.KanComplex (X ⟶[SSet] Y)] in
/-- The image of the identity of `S` under a composite of morphisms of copresheaves that is given by
a morphism `f : X ⟶ S`. -/
private lemma yonedaEquiv_symm_elementsVertex_idHom_comp {S X : C} {P : SimplicialCopresheaf C}
    (θ : Hom (corepresentable S) P) (φ : Hom P (corepresentable X)) (f : X ⟶ S)
    (h : θ.app S ≫ φ.app S = eHomWhiskerRight SSet f S) :
    SSet.yonedaEquiv.symm (elementsVertex (Collage.idHom S)) ≫ θ.elementsMap ≫ φ.elementsMap =
      SSet.yonedaEquiv.symm (elementsVertex
        (coneHom (M := corepresentable X) (eHomEquiv SSet f))) := by
  rw [Collage.idHom_eq]
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ φ.elementsMap)
    (yonedaEquiv_symm_elementsVertex_comp θ _)).trans
      ((yonedaEquiv_symm_elementsVertex_comp φ _).trans ?_))
  refine congrArg (fun x ↦ SSet.yonedaEquiv.symm (elementsVertex
    (coneHom (M := corepresentable X) x))) ?_
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h).trans ?_)
  exact (eHomEquiv_comp_eHomWhiskerRight _ _).trans (by rw [Category.comp_id])

omit [∀ X Y : C, SSet.KanComplex (X ⟶[SSet] Y)] in
/-- The composite of two morphisms of simplicial copresheaves. -/
private def _root_.CategoryTheory.SimplicialCopresheaf.Hom.comp {M N P : SimplicialCopresheaf C}
    (φ : Hom M N) (ψ : Hom N P) : Hom M P where
  app X := φ.app X ≫ ψ.app X
  naturality X Y := by
    rw [reassoc_of% φ.naturality X Y, ψ.naturality, MonoidalCategory.comp_whiskerRight_assoc]

section Coproduct

private lemma not_nonempty_sigma {I : Type w} [IsEmpty I] :
    ¬ (∐ fun _ : I ↦ (Δ[0] : SSet.{w})).Nonempty := by
  rintro ⟨x⟩
  obtain ⟨⟨i⟩, -⟩ := Types.jointly_surjective_of_isColimit
    (isColimitOfPreserves ((CategoryTheory.evaluation _ _).obj (op ⦋0⦌))
      (coproductIsCoproduct fun _ : I ↦ (Δ[0] : SSet.{w}))) x
  exact isEmptyElim i

variable {I : Type (max u v)} [HasLimitsOfShape (WidePullbackShape I) SSet.{v}]

/-- The elements of `Hom(S, -)` map to the fibre product over `N(C)` of the elements of copresheaves
`P i`, and the identity of `S` is sent to an initial vertex, if `Hom(S, -)` maps to the product of
the `P i` by pointwise trivial fibrations. -/
private theorem exists_isInitialVertex_widePullback_elements [Nonempty I]
    {P : I → SimplicialCopresheaf C} {S : C} (φ : ∀ i, Hom (corepresentable S) (P i))
    (h : ∀ Y, (monomorphisms SSet.{v}).rlp
      (WidePullback.lift (toUnit _) (fun i ↦ (φ i).app Y) (fun _ ↦ toUnit_unique _ _) :
        (S ⟶[SSet] Y) ⟶ widePullback (𝟙_ SSet) (fun i ↦ (P i).obj Y) fun _ ↦ toUnit _)) :
    ∃ t : Δ[0] ⟶ widePullback (SimplicialNerve C) (fun i ↦ (P i).elements)
        fun i ↦ (P i).elementsπ,
      IsInitialVertex (SSet.yonedaEquiv t) ∧
      (∀ i, t ≫ WidePullback.π _ i =
        SSet.yonedaEquiv.symm (elementsVertex (Collage.idHom S)) ≫ (φ i).elementsMap) ∧
      t ≫ WidePullback.base _ = SSet.yonedaEquiv.symm ((vertexEquiv C).symm S) := by
  let ψ (i : I) : Hom (P i) (point C) := (P i).toPoint
  have hψ := isWidePullback_widePullback ψ
  let θ : Hom (corepresentable S) (SimplicialCopresheaf.widePullback ψ) :=
    widePullback.lift (corepresentable S).toPoint φ fun _ _ ↦ toUnit_unique _ _
  have hθ : (monomorphisms SSet.{max u v}).rlp θ.elementsMap := θ.rlp_elementsMap h
  have : Mono (point C).elementsπ := mono_elementsπ fun _ _ _ _ ↦ toUnit_unique _ _
  -- The elements of the product are the fibre product of the elements over `N(C)`.
  let W := widePullback (SimplicialNerve C) (fun i ↦ (P i).elements)
    fun i ↦ (P i).elementsπ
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
  let t : Δ[0] ⟶ (corepresentable S).elements :=
    SSet.yonedaEquiv.symm (elementsVertex (Collage.idHom S))
  refine ⟨t ≫ θ.elementsMap ≫ r, ?_, fun i ↦ ?_, ?_⟩
  · rw [← Category.assoc, SSet.yonedaEquiv_comp, isInitialVertex_app_iff_of_rlp_monomorphisms
      (rlp_of_isIso _ r), SSet.yonedaEquiv_comp, isInitialVertex_app_iff_of_rlp_monomorphisms hθ,
      Equiv.apply_symm_apply]
    exact isInitialVertex_elementsVertex_idHom S
  · rw [Category.assoc, Category.assoc, WidePullback.lift_π]
    exact congrArg (_ ≫ ·) (Hom.elementsMap_comp_of_app fun Y ↦ WidePullback.lift_π _ _ _ _ i)
  · rw [Category.assoc, Category.assoc, WidePullback.lift_base, Hom.elementsMap_π,
      SSet.yonedaEquiv_symm_comp, elementsπ_app_elementsVertex]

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
  obtain ⟨t, ht, -⟩ := exists_isInitialVertex_widePullback_elements
    (fun i ↦ corepresentableMap (ι i)) h
  exact coslice.exists_isColimit_sigma_of_leftFibration
    (fun i ↦ (corepresentable (X i)).elementsπ)
    (fun i ↦ isInitialVertex_elementsVertex_idHom (X i)) ⟨_, ht⟩
    fun i ↦ (hp i).trans (by rw [elementsπ_app_elementsVertex])

omit [∀ X Y : C, SSet.KanComplex (X ⟶[SSet] Y)] in
private lemma isInitialVertex_of_isEmpty [IsEmpty I] {S : C} {E : I → C → SSet.{v}}
    (φ : ∀ i Y, (S ⟶[SSet] Y) ⟶ E i Y) (h : ∀ Y, (monomorphisms SSet.{v}).rlp
      (WidePullback.lift (toUnit _) (fun i ↦ φ i Y) (fun _ ↦ toUnit_unique _ _) :
        (S ⟶[SSet] Y) ⟶ widePullback (𝟙_ SSet) (fun i ↦ E i Y) fun _ ↦ toUnit _)) :
    (SimplicialNerve C).IsInitialVertex ((vertexEquiv C).symm S) := by
  refine isInitialVertex_of_rlp (S := S) fun Y ↦ ?_
  have : IsIso (WidePullback.base fun i : I ↦ toUnit (E i Y)) :=
    ⟨WidePullback.lift (𝟙 _) (fun i ↦ isEmptyElim i) fun i ↦ isEmptyElim i,
      WidePullback.hom_ext _ _ _ (fun i ↦ isEmptyElim i) (by simp), by simp⟩
  have h' := (monomorphisms SSet.{v}).rlp.comp_mem _ _ (h Y)
    (rlp_of_isIso _ (WidePullback.base fun i : I ↦ toUnit (E i Y)))
  rwa [WidePullback.lift_base] at h'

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
  · exact (coslice.exists_isColimit_iff_exists_isInitialVertex p not_nonempty_sigma).2
      ⟨_, isInitialVertex_of_isEmpty (fun i Y ↦ eHomWhiskerRight SSet (ι i) Y) h⟩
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

omit [∀ X Y : C, SSet.KanComplex (X ⟶[SSet] Y)] in
/-- A commutative square gives commutative squares of simplicial mapping spaces. -/
lemma eHomWhiskerRight_comp_eq {A B D S : C} {f : A ⟶ B} {g : A ⟶ D} {k : B ⟶ S} {l : D ⟶ S}
    (w : f ≫ k = g ≫ l) (Y : C) :
    eHomWhiskerRight SSet k Y ≫ eHomWhiskerRight SSet f Y =
      eHomWhiskerRight SSet l Y ≫ eHomWhiskerRight SSet g Y := by
  rw [← eHomWhiskerRight_comp, ← eHomWhiskerRight_comp, w]

section

variable {A B D S : C} (f : A ⟶ B) (g : A ⟶ D) (k : B ⟶ S) (l : D ⟶ S) (w : f ≫ k = g ≫ l)
  (h : ∀ Y, (monomorphisms SSet.{v}).rlp
    (pullback.lift (eHomWhiskerRight SSet k Y) (eHomWhiskerRight SSet l Y)
        (eHomWhiskerRight_comp_eq w Y) :
      (S ⟶[SSet] Y) ⟶ pullback (eHomWhiskerRight SSet f Y) (eHomWhiskerRight SSet g Y)))

include h in
/-- The elements of `Hom(S, -)` map to the fibre product of the elements of `Hom(B, -)` and
`Hom(D, -)`, and the identity of `S` is sent to an initial vertex. -/
private theorem exists_isPullback_elements : ∃ (T : SSet.{max u v})
    (t₁ : T ⟶ (corepresentable B).elements) (t₂ : T ⟶ (corepresentable D).elements) (t : Δ[0] ⟶ T),
      IsPullback t₁ t₂ (corepresentableMap f).elementsMap (corepresentableMap g).elementsMap ∧
      IsInitialVertex (SSet.yonedaEquiv t) ∧
      t ≫ t₁ = SSet.yonedaEquiv.symm (elementsVertex
        (coneHom (M := corepresentable B) (eHomEquiv SSet k))) ∧
      t ≫ t₂ = SSet.yonedaEquiv.symm (elementsVertex
        (coneHom (M := corepresentable D) (eHomEquiv SSet l))) := by
  -- The strict fibre product of the copresheaves `Hom(B, -)` and `Hom(D, -)`.
  let N (b : Bool) : SimplicialCopresheaf C := cond b (corepresentable B) (corepresentable D)
  let ψ (b : Bool) : Hom (N b) (corepresentable A) :=
    match b with
    | true => corepresentableMap f
    | false => corepresentableMap g
  have hψ := isWidePullback_widePullback ψ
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
  let t : Δ[0] ⟶ (corepresentable S).elements :=
    SSet.yonedaEquiv.symm (elementsVertex (Collage.idHom S))
  refine ⟨_, (widePullback.proj ψ true).elementsMap, (widePullback.proj ψ false).elementsMap,
    t ≫ θ.elementsMap, hψ.isPullback_elements, ?_, ?_, ?_⟩
  · rw [SSet.yonedaEquiv_comp, isInitialVertex_app_iff_of_rlp_monomorphisms hθ,
      Equiv.apply_symm_apply]
    exact isInitialVertex_elementsVertex_idHom S
  · exact (Category.assoc _ _ _).trans (yonedaEquiv_symm_elementsVertex_idHom_comp θ
      (widePullback.proj ψ true) k (WidePullback.lift_π _ _ _ _ true))
  · exact (Category.assoc _ _ _).trans (yonedaEquiv_symm_elementsVertex_idHom_comp θ
      (widePullback.proj ψ false) l (WidePullback.lift_π _ _ _ _ false))

end

/-- **Pushouts in the simplicial nerve.** -/
theorem exists_isColimit_horn₂₀ {A B D S : C} (f : A ⟶ B) (g : A ⟶ D) (k : B ⟶ S) (l : D ⟶ S)
    (w : f ≫ k = g ≫ l) (hf : ∀ Y, Fibration (eHomWhiskerRight SSet f Y))
    (hg : ∀ Y, Fibration (eHomWhiskerRight SSet g Y))
    (h : ∀ Y, (monomorphisms SSet.{v}).rlp
      (pullback.lift (eHomWhiskerRight SSet k Y) (eHomWhiskerRight SSet l Y)
        (eHomWhiskerRight_comp_eq w Y) :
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
  obtain ⟨T, t₁, t₂, t, sq, ht, -⟩ := exists_isPullback_elements f g k l w h
  exact coslice.exists_isColimit_horn₂₀_of_leftFibration (corepresentable A).elementsπ
    (corepresentableMap f).elementsMap (corepresentableMap g).elementsMap
    (isInitialVertex_elementsVertex_idHom A) (isInitialVertex_elementsVertex_idHom B)
    (isInitialVertex_elementsVertex_idHom D) sq ⟨_, ht⟩ e₁ e₂ (by rw [he₁, hp₁])
      (by rw [he₂, hp₂])

end Pushout

section Strict

/-! ### Strict cocones -/

open HomotopicalAlgebra SSet.modelCategoryQuillen

variable {W : Type (max u v)} [SmallCategory W] {Λ : SSet.{max u v}}

section

omit [∀ X Y : C, SSet.KanComplex (X ⟶[SSet] Y)]

/-- The cocone in the simplicial nerve given by a strict cocone, that is, by a functor on a category
with an added terminal object. -/
@[expose]
noncomputable def strictCocone (ρ : Λ ⟶ nerve W) (T : WithTerminal W ⥤ C) :
    join Λ Δ[0] ⟶ SimplicialNerve C :=
  join.map ρ (𝟙 _) ≫ nerve.joinWithTerminal W ≫ nerveToSimplicialNerve T

private lemma rlp_pullbackLift_of_eq {R M P Q : SSet.{v}} {f : P ⟶ M} {g : Q ⟶ M} {k k' : R ⟶ P}
    {l l' : R ⟶ Q} {w : k ≫ f = l ≫ g} (w' : k' ≫ f = l' ≫ g) (hk : k = k') (hl : l = l')
    (h : (monomorphisms SSet.{v}).rlp (pullback.lift k l w)) :
    (monomorphisms SSet.{v}).rlp (pullback.lift k' l' w') := by
  subst hk hl
  exact h

private lemma rlp_widePullbackLift_of_eq {I : Type*}
    [HasLimitsOfShape (WidePullbackShape I) SSet.{v}]
    {R M : SSet.{v}} {P : I → SSet.{v}} {f : ∀ i, P i ⟶ M} {r : R ⟶ M} {k k' : ∀ i, R ⟶ P i}
    {w : ∀ i, k i ≫ f i = r} (w' : ∀ i, k' i ≫ f i = r) (hk : ∀ i, k i = k' i)
    (h : (monomorphisms SSet.{v}).rlp (WidePullback.lift r k w)) :
    (monomorphisms SSet.{v}).rlp (WidePullback.lift r k' w') := by
  obtain rfl := funext hk
  exact h

/-- An initial object of `W` remains initial when a terminal object is added. -/
private def isInitialIncl {W : Type*} [Category* W] {a : W} (ha : IsInitial a) :
    IsInitial (WithTerminal.incl.obj a) :=
  IsInitial.ofUniqueHom (fun x ↦ match x with
    | .of x => WithTerminal.incl.map (ha.to x)
    | .star => WithTerminal.homFrom a) fun x f ↦ match x with
      | .of _ => WithTerminal.incl.congr_map (ha.hom_ext (WithTerminal.down f) _)
      | .star => Subsingleton.elim _ _

/-- The category with one object. -/
private abbrev Pt : Type w := Discrete PUnit.{w + 1}

private def isInitialPt : IsInitial (Discrete.mk PUnit.unit : Pt.{w}) :=
  IsInitial.ofUniqueHom (fun _ ↦ eqToHom (Subsingleton.elim _ _)) fun _ _ ↦ Subsingleton.elim _ _

/-- The functor that sends the edge given by the category with one object and an added terminal
object to the edge from `b` to the terminal object. -/
private abbrev edgeFunctor {W : Type w} [SmallCategory W] (b : W) :
    WithTerminal Pt.{w} ⥤ WithTerminal W :=
  WithTerminal.map ((Functor.const _).obj b)

variable (T : WithTerminal W ⥤ C) (b : W)

/-- The morphisms from `T b` to `T b` and to the cone point of `T`. -/
private noncomputable def edgeFamily :
    CompatibleVertices (edgeFunctor b ⋙ T) (corepresentable (T.obj (.of b))) :=
  .ofIsInitial (isInitialIncl isInitialPt) (edgeFunctor b ⋙ T)

/-- The edge of the nerve of `Pt` with an added terminal object. -/
private noncomputable def edgePt : join Δ[0] Δ[0] ⟶ nerve (WithTerminal Pt.{w}) :=
  join.map (const (nerveEquiv.symm ⟨PUnit.unit⟩)) (𝟙 _) ≫ nerve.joinWithTerminal Pt

private lemma inl_edgePt : join.inl _ _ ≫ edgePt.{w} =
    const (nerveEquiv.symm (.of ⟨PUnit.unit⟩)) := by
  rw [edgePt, join.inl_map_assoc, nerve.inl_joinWithTerminal]
  exact const_comp _ _

private lemma inr_edgePt : join.inr _ _ ≫ edgePt.{w} = const (nerveEquiv.symm .star) := by
  rw [edgePt, join.inr_map_assoc, Category.id_comp, nerve.inr_joinWithTerminal]

private lemma edgePt_comp {W : Type w} [SmallCategory W] (b : W) :
    edgePt ≫ nerveMap (edgeFunctor b) =
      join.map (const (nerveEquiv.symm b)) (𝟙 _) ≫ nerve.joinWithTerminal W := by
  rw [edgePt, Category.assoc, ← nerve.join_map_nerveMap_joinWithTerminal, ← join.map_comp_assoc,
    Category.id_comp]
  exact congrArg (fun k ↦ join.map k (𝟙 _) ≫ nerve.joinWithTerminal W) (const_comp _ _)

/-- The edge from the identity of `T b` to the morphism from `T b` to the cone point of the strict
cocone `T`, in the elements of `Hom(T b, -)`. -/
private noncomputable def edgeElements :
    join Δ[0] Δ[0] ⟶ (corepresentable (T.obj (.of b))).elements :=
  edgePt ≫ (edgeFamily T b).toElements

private lemma const_comp_toElements {L : Type (max u v)} [SmallCategory L] {T : L ⥤ C}
    {M : SimplicialCopresheaf C} (m : CompatibleVertices T M) (l : L) :
    const (nerveEquiv.symm l) ≫ m.toElements =
      SSet.yonedaEquiv.symm (elementsVertex (coneHom (m.app l))) := by
  rw [← m.toElements_app_vertex, SSet.yonedaEquiv_symm_zero]
  exact const_comp _ _

private lemma inl_edgeElements : join.inl _ _ ≫ edgeElements T b =
    SSet.yonedaEquiv.symm (elementsVertex (Collage.idHom (T.obj (.of b)))) := by
  rw [edgeElements, ← Category.assoc, inl_edgePt, const_comp_toElements, Collage.idHom_eq]
  refine congrArg (fun x : T.obj (.of b) ⟶ T.obj (.of b) ↦ SSet.yonedaEquiv.symm (elementsVertex
    (coneHom (M := corepresentable (T.obj (.of b))) (eHomEquiv SSet x)))) ?_
  exact ((edgeFunctor b ⋙ T).congr_map ((isInitialIncl isInitialPt).hom_ext _ (𝟙 _))).trans
    ((edgeFunctor b ⋙ T).map_id _)

private lemma inr_edgeElements : join.inr _ _ ≫ edgeElements T b =
    SSet.yonedaEquiv.symm (elementsVertex (coneHom (M := corepresentable (T.obj (.of b)))
      (eHomEquiv SSet (T.map (WithTerminal.homFrom b))))) := by
  rw [edgeElements, ← Category.assoc, inr_edgePt, const_comp_toElements]
  exact congrArg (fun x : T.obj (.of b) ⟶ T.obj .star ↦ SSet.yonedaEquiv.symm (elementsVertex
    (coneHom (M := corepresentable (T.obj (.of b))) (eHomEquiv SSet x))))
      (T.congr_map ((inferInstance : Subsingleton (WithTerminal.of b ⟶ .star)).elim _ _))

private lemma idHom_comp_elementsMap_corepresentableMap :
    SSet.yonedaEquiv.symm (elementsVertex (Collage.idHom (T.obj .star))) ≫
      (corepresentableMap (T.map (WithTerminal.homFrom b))).elementsMap =
        join.inr _ _ ≫ edgeElements T b := by
  rw [inr_edgeElements, Collage.idHom_eq]
  refine (yonedaEquiv_symm_elementsVertex_comp _ _).trans ?_
  refine congrArg (fun x ↦ SSet.yonedaEquiv.symm (elementsVertex
    (coneHom (M := corepresentable (T.obj (.of b))) x))) ?_
  exact (eHomEquiv_comp_eHomWhiskerRight _ _).trans (by rw [Category.comp_id])

private lemma edgeElements_π : edgeElements T b ≫ (corepresentable (T.obj (.of b))).elementsπ =
    strictCocone (const (nerveEquiv.symm b)) T := by
  rw [edgeElements, strictCocone, Category.assoc, CompatibleVertices.toElements_π,
    ← nerveMap_comp_nerveToSimplicialNerve, ← Category.assoc, edgePt_comp, Category.assoc]

private lemma edgeElements_map {a : W} (ha : IsInitial a) : edgeElements T b ≫
    (corepresentableMap (T.map (WithTerminal.incl.map (ha.to b)))).elementsMap =
    join.map (const (nerveEquiv.symm b)) (𝟙 _) ≫ nerve.joinWithTerminal W ≫
      (CompatibleVertices.ofIsInitial (isInitialIncl ha) T).toElements := by
  have h : (edgeFamily T b).postcomp (corepresentableMap (T.map (WithTerminal.incl.map (ha.to b))))
      = (CompatibleVertices.ofIsInitial (isInitialIncl ha) T).restrict (edgeFunctor b) := by
    ext1
    funext x
    refine (eHomEquiv_comp_eHomWhiskerRight _ _).trans (congrArg (eHomEquiv SSet) ?_)
    exact (T.map_comp _ _).symm.trans (T.congr_map ((isInitialIncl ha).hom_ext _ _))
  rw [edgeElements, Category.assoc, CompatibleVertices.toElements_comp_elementsMap, h,
    ← CompatibleVertices.nerveMap_comp_toElements, ← Category.assoc, edgePt_comp, Category.assoc]

private lemma join_map_comp_strict {W : Type w} [SmallCategory W] {K L : SSet.{w}} (i : K ⟶ L)
    (ρ : L ⟶ nerve W) (l : W) (h : i ≫ ρ = const (nerveEquiv.symm l)) {X : SSet.{w}}
    (m : nerve (WithTerminal W) ⟶ X) :
    join.map i (𝟙 Δ[0]) ≫ join.map ρ (𝟙 _) ≫ nerve.joinWithTerminal W ≫ m =
      join.map (const (nerveEquiv.symm l)) (𝟙 _) ≫ nerve.joinWithTerminal W ≫ m := by
  rw [← join.map_comp_assoc, h, Category.id_comp]

private lemma δ_zero_comp {W : Type w} [SmallCategory W] {Λ : SSet.{w}} {a b : W} {f : a ⟶ b}
    {i : Δ[1] ⟶ Λ} {ρ : Λ ⟶ nerve W}
    (h : i ≫ ρ = SSet.yonedaEquiv.symm (ComposableArrows.mk₁ f)) :
    (stdSimplex.δ 0 ≫ i) ≫ ρ = const (nerveEquiv.symm b) := by
  rw [Category.assoc, h]
  exact (stdSimplex.δ_comp_yonedaEquiv_symm _ _).trans
    ((congrArg SSet.yonedaEquiv.symm (nerve.edgeMk f).tgt_eq).trans (SSet.yonedaEquiv_symm_zero _))

private lemma δ_one_comp {W : Type w} [SmallCategory W] {Λ : SSet.{w}} {a b : W} {f : a ⟶ b}
    {i : Δ[1] ⟶ Λ} {ρ : Λ ⟶ nerve W}
    (h : i ≫ ρ = SSet.yonedaEquiv.symm (ComposableArrows.mk₁ f)) :
    (stdSimplex.δ 1 ≫ i) ≫ ρ = const (nerveEquiv.symm a) := by
  rw [Category.assoc, h]
  exact (stdSimplex.δ_comp_yonedaEquiv_symm _ _).trans
    ((congrArg SSet.yonedaEquiv.symm (nerve.edgeMk f).src_eq).trans (SSet.yonedaEquiv_symm_zero _))

end

variable (T : WithTerminal W ⥤ C)

omit [SimplicialCategory C] [∀ X Y : C, SSet.KanComplex (X ⟶[SSet] Y)] in
/-- The square given by two objects, an initial object and the added terminal object. -/
lemma strict_square {a : W} (ha : IsInitial a) (b d : W) :
    T.map (WithTerminal.incl.map (ha.to b)) ≫ T.map (WithTerminal.homFrom b) =
      T.map (WithTerminal.incl.map (ha.to d)) ≫ T.map (WithTerminal.homFrom d) := by
  rw [← T.map_comp, ← T.map_comp]
  rfl

/-- **Strict pushout cocones and copresheaves.** Let `T` be a functor on a category `W` with an
added terminal object. Suppose that `W` has an initial object `a` and let `ρ` be the span formed by
the morphisms from `a` to `b` and `d`. Suppose that `T a`, `T b` and `T d` corepresent copresheaves
`M`, `P` and `Q` up to pointwise trivial fibrations `u`, `v` and `z`, and that the restrictions
between the corepresented copresheaves are induced by maps `f : P ⟶ M` and `g : Q ⟶ M`, the first
of which is a pointwise Kan fibration. If `Hom(T ∞, -)` maps to `P ×_M Q` by pointwise trivial
fibrations, then the cocone given by `T` is a colimit cocone in the simplicial nerve. -/
theorem isColimitCocone_horn₂₀_of_copresheaves {a b d : W} (ha : IsInitial a)
    {ρ : (Λ[2, 0] : SSet.{max u v}) ⟶ nerve W}
    (hρ₁ : horn₂₀.ι₀₁ ≫ ρ = SSet.yonedaEquiv.symm (ComposableArrows.mk₁ (ha.to b)))
    (hρ₂ : horn₂₀.ι₀₂ ≫ ρ = SSet.yonedaEquiv.symm (ComposableArrows.mk₁ (ha.to d)))
    {M P Q : SimplicialCopresheaf C} (hM : ∀ Y, SSet.KanComplex (M.obj Y))
    (hQ : ∀ Y, SSet.KanComplex (Q.obj Y)) (f : Hom P M) (g : Hom Q M)
    (hf : ∀ Y, Fibration (f.app Y))
    (u : Hom (corepresentable (T.obj (.of a))) M)
    (hu : ∀ Y, (monomorphisms SSet.{v}).rlp (u.app Y))
    (y : Hom (corepresentable (T.obj (.of b))) P)
    (hy : ∀ Y, (monomorphisms SSet.{v}).rlp (y.app Y))
    (z : Hom (corepresentable (T.obj (.of d))) Q)
    (hz : ∀ Y, (monomorphisms SSet.{v}).rlp (z.app Y))
    (hyf : ∀ Y, y.app Y ≫ f.app Y =
      eHomWhiskerRight SSet (T.map (WithTerminal.incl.map (ha.to b))) Y ≫ u.app Y)
    (hzg : ∀ Y, z.app Y ≫ g.app Y =
      eHomWhiskerRight SSet (T.map (WithTerminal.incl.map (ha.to d))) Y ≫ u.app Y)
    (w : ∀ Y, (eHomWhiskerRight SSet (T.map (WithTerminal.homFrom b)) Y ≫ y.app Y) ≫ f.app Y =
      (eHomWhiskerRight SSet (T.map (WithTerminal.homFrom d)) Y ≫ z.app Y) ≫ g.app Y)
    (h : ∀ Y, (monomorphisms SSet.{v}).rlp (pullback.lift _ _ (w Y))) :
    IsColimitCocone (strictCocone ρ T) := by
  let A := T.obj (.of a)
  let S := T.obj .star
  have : LeftFibration M.elementsπ := leftFibration_elementsπ _ hM
  have : LeftFibration Q.elementsπ := leftFibration_elementsπ _ hQ
  have := f.leftFibration_elementsMap hf
  have : LeftFibration (g.elementsMap ≫ M.elementsπ) := by
    rw [Hom.elementsMap_π]
    infer_instance
  -- The strict fibre product of the copresheaves `P` and `Q`.
  let N (c : Bool) : SimplicialCopresheaf C := cond c P Q
  let ψ (c : Bool) : Hom (N c) M :=
    match c with
    | true => f
    | false => g
  have hψ := isWidePullback_widePullback ψ
  let k (e : W) : Hom (corepresentable S) (corepresentable (T.obj (.of e))) :=
    corepresentableMap (T.map (WithTerminal.homFrom e))
  let θ : Hom (corepresentable S) (SimplicialCopresheaf.widePullback ψ) :=
    widePullback.lift (((k b).comp y).comp f) (fun c ↦ match c with
      | true => (k b).comp y
      | false => (k d).comp z) fun c Y ↦ by
        cases c
        · exact (w Y).symm
        · rfl
  have hθ : (monomorphisms SSet.{max u v}).rlp θ.elementsMap := θ.rlp_elementsMap fun Y ↦
    rlp_of_rlp_pullbackLift (fun c ↦ (ψ c).app Y) _ (h Y)
      (WidePullback.lift_π _ _ _ _ true) (WidePullback.lift_π _ _ _ _ false)
  let i (X : C) : Δ[0] ⟶ (corepresentable X).elements :=
    SSet.yonedaEquiv.symm (elementsVertex (Collage.idHom X))
  have hi (X : C) : (corepresentable X).elements.IsInitialVertex (SSet.yonedaEquiv (i X)) := by
    rw [Equiv.apply_symm_apply]
    exact isInitialVertex_elementsVertex_idHom X
  have hi' {X : C} {R : SimplicialCopresheaf C} (φ : Hom (corepresentable X) R)
      (hφ : ∀ Y, (monomorphisms SSet.{v}).rlp (φ.app Y)) :
      R.elements.IsInitialVertex (SSet.yonedaEquiv (i X ≫ φ.elementsMap)) := by
    rw [SSet.yonedaEquiv_comp,
      isInitialVertex_app_iff_of_rlp_monomorphisms (φ.rlp_elementsMap hφ)]
    exact hi X
  have hk (e : W) : i S ≫ (k e).elementsMap = join.inr _ _ ≫ edgeElements T e :=
    idHom_comp_elementsMap_corepresentableMap T e
  let σ₀ : join (Λ[2, 0] : SSet.{max u v}) Δ[0] ⟶ (corepresentable A).elements :=
    join.map ρ (𝟙 _) ≫ nerve.joinWithTerminal W ≫
      (CompatibleVertices.ofIsInitial (isInitialIncl ha) T).toElements
  have hσ : (σ₀ ≫ u.elementsMap) ≫ M.elementsπ = strictCocone ρ T := by
    rw [Category.assoc, Hom.elementsMap_π]
    dsimp only [σ₀, strictCocone]
    rw [Category.assoc, Category.assoc]
    exact congrArg (fun k ↦ _ ≫ _ ≫ k) (CompatibleVertices.toElements_π _)
  have hσ₀ : stdSimplex.δ 1 ≫ horn₂₀.ι₀₁ ≫ join.inl _ _ ≫ σ₀ = i A := by
    dsimp only [σ₀]
    rw [join.inl_map_assoc, nerve.inl_joinWithTerminal_assoc, ← Category.assoc, ← Category.assoc,
      δ_one_comp hρ₁, ← Category.assoc]
    refine (const_comp_toElements _ (WithTerminal.of a)).trans ?_
    dsimp only [i]
    rw [Collage.idHom_eq]
    exact congrArg (fun x : A ⟶ A ↦ SSet.yonedaEquiv.symm (elementsVertex
      (coneHom (M := corepresentable A) (eHomEquiv SSet x))))
        ((T.congr_map ((isInitialIncl ha).hom_ext _ (𝟙 _))).trans (T.map_id _))
  have hβ {e : W} {R : SimplicialCopresheaf C} (r : Hom (corepresentable (T.obj (.of e))) R)
      (l : Hom R M) {j : Δ[1] ⟶ Λ[2, 0]}
      (hj : j ≫ ρ = SSet.yonedaEquiv.symm (ComposableArrows.mk₁ (ha.to e)))
      (hrl : ∀ Y, r.app Y ≫ l.app Y =
        eHomWhiskerRight SSet (T.map (WithTerminal.incl.map (ha.to e))) Y ≫ u.app Y) :
      (edgeElements T e ≫ r.elementsMap) ≫ l.elementsMap =
        join.map (stdSimplex.δ 0 ≫ j) (𝟙 _) ≫ σ₀ ≫ u.elementsMap := by
    rw [Category.assoc, Hom.elementsMap_comp_of_app (ω := r.comp l) fun _ ↦ rfl,
      ← Hom.elementsMap_comp_of_app
        (φ := corepresentableMap (T.map (WithTerminal.incl.map (ha.to e)))) (ψ := u) (ω := r.comp l)
        fun Y ↦ (hrl Y).symm, ← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ u.elementsMap) ?_
    exact (edgeElements_map T e ha).trans (join_map_comp_strict _ ρ e (δ_zero_comp hj) _).symm
  rw [← hσ]
  refine coslice.isColimitCocone_horn₂₀_of_leftFibration_comp M.elementsπ f.elementsMap
    g.elementsMap hψ.isPullback_elements (β := edgeElements T b ≫ y.elementsMap)
    (γ := edgeElements T d ≫ z.elementsMap) (t := i S ≫ θ.elementsMap) ?_ ?_ (hβ y f hρ₁ hyf) ?_
    (hβ z g hρ₂ hzg) ?_ ?_ ?_
  · refine (congrArg (fun k ↦ M.elements.IsInitialVertex (SSet.yonedaEquiv k)) ?_).mpr (hi' u hu)
    rw [← hσ₀]
    simp only [Category.assoc]
  · rw [← Category.assoc, inl_edgeElements]
    exact hi' y hy
  · rw [← Category.assoc, inl_edgeElements]
    exact hi' z hz
  · rw [SSet.yonedaEquiv_comp, isInitialVertex_app_iff_of_rlp_monomorphisms hθ]
    exact hi S
  · rw [← Category.assoc, ← hk, Category.assoc, Category.assoc,
      Hom.elementsMap_comp_of_app (ω := (k b).comp y) fun _ ↦ rfl]
    exact congrArg (i S ≫ ·) (Hom.elementsMap_comp_of_app fun Y ↦ WidePullback.lift_π _ _ _ _ true)
  · rw [← Category.assoc, ← hk, Category.assoc, Category.assoc,
      Hom.elementsMap_comp_of_app (ω := (k d).comp z) fun _ ↦ rfl]
    exact congrArg (i S ≫ ·) (Hom.elementsMap_comp_of_app fun Y ↦ WidePullback.lift_π _ _ _ _ false)

/-- **Strict pushout cocones.** Let `T` be a functor on a category `W` with an added terminal
object. Suppose that `W` has an initial object `a` and let `ρ` be the span formed by the morphisms
from `a` to `b` and `d`. If `T a ⟶ T b` is a cofibration, in the sense that it induces Kan
fibrations of mapping simplicial sets, and the strict square formed by `T a`, `T b`, `T d` and the
cone point is a
homotopy pushout, then the cocone given by `T` is a colimit cocone in the simplicial nerve. -/
theorem isColimitCocone_horn₂₀ {a b d : W} (ha : IsInitial a)
    {ρ : (Λ[2, 0] : SSet.{max u v}) ⟶ nerve W}
    (hρ₁ : horn₂₀.ι₀₁ ≫ ρ = SSet.yonedaEquiv.symm (ComposableArrows.mk₁ (ha.to b)))
    (hρ₂ : horn₂₀.ι₀₂ ≫ ρ = SSet.yonedaEquiv.symm (ComposableArrows.mk₁ (ha.to d)))
    (hf : ∀ Y, Fibration (eHomWhiskerRight SSet (T.map (WithTerminal.incl.map (ha.to b))) Y))
    (h : ∀ Y, (monomorphisms SSet.{v}).rlp
      (pullback.lift (eHomWhiskerRight SSet (T.map (WithTerminal.homFrom b)) Y)
        (eHomWhiskerRight SSet (T.map (WithTerminal.homFrom d)) Y)
        (eHomWhiskerRight_comp_eq (strict_square T ha b d) Y) :
        (T.obj .star ⟶[SSet] Y) ⟶ pullback
          (eHomWhiskerRight SSet (T.map (WithTerminal.incl.map (ha.to b))) Y)
          (eHomWhiskerRight SSet (T.map (WithTerminal.incl.map (ha.to d))) Y))) :
    IsColimitCocone (strictCocone ρ T) :=
  isColimitCocone_horn₂₀_of_copresheaves T ha hρ₁ hρ₂
    (fun Y ↦ inferInstanceAs (SSet.KanComplex (T.obj (.of a) ⟶[SSet] Y)))
    (fun Y ↦ inferInstanceAs (SSet.KanComplex (T.obj (.of d) ⟶[SSet] Y)))
    (corepresentableMap (T.map (WithTerminal.incl.map (ha.to b))))
    (corepresentableMap (T.map (WithTerminal.incl.map (ha.to d)))) hf
    { app _ := 𝟙 _ } (fun _ ↦ rlp_of_isIso _ _) { app _ := 𝟙 _ } (fun _ ↦ rlp_of_isIso _ _)
    { app _ := 𝟙 _ } (fun _ ↦ rlp_of_isIso _ _)
    (fun _ ↦ (Category.id_comp _).trans (Category.comp_id _).symm)
    (fun _ ↦ (Category.id_comp _).trans (Category.comp_id _).symm)
    (fun Y ↦ (congrArg₂ (· ≫ ·) (Category.comp_id _) rfl).trans
      ((eHomWhiskerRight_comp_eq (strict_square T ha b d) Y).trans
        (congrArg₂ (· ≫ ·) (Category.comp_id _).symm rfl)))
    fun Y ↦ rlp_pullbackLift_of_eq _ (Category.comp_id _).symm (Category.comp_id _).symm (h Y)

/-- **Strict coproduct cocones and copresheaves.** Let `T` be a functor on a category `W` with an
added terminal object, and let `b i` be a family of objects of `W`. Suppose that `T (b i)`
corepresents a copresheaf `P i` up to a pointwise trivial fibration `y i`. If `Hom(T ∞, -)` maps to
the product of the `P i` by pointwise trivial fibrations, then the cocone given by `T` is a colimit
cocone in the simplicial nerve. -/
theorem isColimitCocone_sigma_of_copresheaves {I : Type (max u v)}
    [HasLimitsOfShape (WidePullbackShape I) SSet.{v}]
    {b : I → W} {ρ : (∐ fun _ : I ↦ (Δ[0] : SSet.{max u v})) ⟶ nerve W}
    (hρ : ∀ i, Sigma.ι _ i ≫ ρ = const (nerveEquiv.symm (b i)))
    {P : I → SimplicialCopresheaf C} (hP : ∀ i Y, SSet.KanComplex ((P i).obj Y))
    (y : ∀ i, Hom (corepresentable (T.obj (.of (b i)))) (P i))
    (hy : ∀ i Y, (monomorphisms SSet.{v}).rlp ((y i).app Y))
    (h : ∀ Y, (monomorphisms SSet.{v}).rlp
      (WidePullback.lift (toUnit _)
        (fun i ↦ eHomWhiskerRight SSet (T.map (WithTerminal.homFrom (b i))) Y ≫ (y i).app Y)
        (fun _ ↦ toUnit_unique _ _) :
        (T.obj .star ⟶[SSet] Y) ⟶
          widePullback (𝟙_ SSet) (fun i ↦ (P i).obj Y) fun _ ↦ toUnit _)) :
    IsColimitCocone (strictCocone ρ T) := by
  have hr : join.inr _ _ ≫ strictCocone ρ T =
      SSet.yonedaEquiv.symm ((vertexEquiv C).symm (T.obj .star)) := by
    rw [strictCocone, join.inr_map_assoc, Category.id_comp, nerve.inr_joinWithTerminal_assoc,
      ← nerveToSimplicialNerve_app_vertex, SSet.yonedaEquiv_symm_zero]
    exact const_comp _ _
  obtain hI | hI := isEmpty_or_nonempty I
  · refine (coslice.isColimit_iff_isInitialVertex_π _ not_nonempty_sigma _).2 ?_
    rw [coslice.π_app, Equiv.apply_symm_apply]
    refine (congrArg _ ((congrArg SSet.yonedaEquiv hr).trans
      (Equiv.apply_symm_apply _ _))).mpr (isInitialVertex_of_isEmpty
      (fun i Y ↦ eHomWhiskerRight SSet (T.map (WithTerminal.homFrom (b i))) Y ≫ (y i).app Y) h)
  · have (i : I) : LeftFibration (P i).elementsπ := leftFibration_elementsπ _ (hP i)
    let k (i : I) : Hom (corepresentable (T.obj .star)) (corepresentable (T.obj (.of (b i)))) :=
      corepresentableMap (T.map (WithTerminal.homFrom (b i)))
    obtain ⟨t, ht, ht₁, ht₂⟩ :=
      exists_isInitialVertex_widePullback_elements (fun i ↦ (k i).comp (y i)) h
    refine coslice.isColimitCocone_sigma_of_leftFibration (fun i ↦ (P i).elementsπ)
      (β := fun i ↦ edgeElements T (b i) ≫ (y i).elementsMap) (fun i ↦ ?_) ht (fun i ↦ ?_)
      (fun i ↦ ?_) (hr.trans ht₂.symm)
    · rw [← Category.assoc, inl_edgeElements, SSet.yonedaEquiv_comp,
        isInitialVertex_app_iff_of_rlp_monomorphisms ((y i).rlp_elementsMap (hy i)),
        Equiv.apply_symm_apply]
      exact isInitialVertex_elementsVertex_idHom _
    · rw [ht₁, ← Category.assoc, ← idHom_comp_elementsMap_corepresentableMap, Category.assoc]
      exact congrArg (_ ≫ ·) (Hom.elementsMap_comp_of_app fun _ ↦ rfl).symm
    · rw [Category.assoc, Hom.elementsMap_π, edgeElements_π]
      exact join_map_comp_strict _ ρ (b i) (hρ i) _

/-- **Strict coproduct cocones.** Let `T` be a functor on a category `W` with an added terminal
object, and let `b i` be a family of objects of `W`. If the morphisms from the `T (b i)` to the cone
point induce trivial fibrations `Hom(T ∞, Y) ⟶ ∏ i, Hom(T (b i), Y)`, then the cocone given by `T`
is a colimit cocone in the simplicial nerve. -/
theorem isColimitCocone_sigma {I : Type (max u v)} [HasLimitsOfShape (WidePullbackShape I) SSet.{v}]
    {b : I → W} {ρ : (∐ fun _ : I ↦ (Δ[0] : SSet.{max u v})) ⟶ nerve W}
    (hρ : ∀ i, Sigma.ι _ i ≫ ρ = const (nerveEquiv.symm (b i)))
    (h : ∀ Y, (monomorphisms SSet.{v}).rlp
      (WidePullback.lift (toUnit _)
        (fun i ↦ eHomWhiskerRight SSet (T.map (WithTerminal.homFrom (b i))) Y)
        (fun _ ↦ toUnit_unique _ _) :
        (T.obj .star ⟶[SSet] Y) ⟶
          widePullback (𝟙_ SSet) (fun i ↦ (T.obj (.of (b i)) ⟶[SSet] Y)) fun _ ↦ toUnit _)) :
    IsColimitCocone (strictCocone ρ T) :=
  isColimitCocone_sigma_of_copresheaves T hρ (P := fun i ↦ corepresentable (T.obj (.of (b i))))
    (fun i Y ↦ inferInstanceAs (SSet.KanComplex (T.obj (.of (b i)) ⟶[SSet] Y)))
    (fun i ↦ { app _ := 𝟙 _ }) (fun _ _ ↦ rlp_of_isIso _ _) fun Y ↦
      rlp_widePullbackLift_of_eq (fun _ ↦ toUnit_unique _ _) (fun _ ↦ (Category.comp_id _).symm)
        (h Y)

end Strict

end CategoryTheory.SimplicialNerve
