/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Limit.ConePreservation
public import TauCeti.AlgebraicTopology.Quasicategory.Limit.LimitCone
public import TauCeti.AlgebraicTopology.Quasicategory.Limit.SquareCone
public import TauCeti.AlgebraicTopology.Quasicategory.PointedObjects
public import TauCeti.AlgebraicTopology.Quasicategory.Stable.OmegaInfinity
import TauCeti.AlgebraicTopology.Quasicategory.FullSubcategory.Limit
import TauCeti.AlgebraicTopology.Quasicategory.FullSubcategory.Postcomposition
import TauCeti.AlgebraicTopology.Quasicategory.Limit.Objectwise
import TauCeti.AlgebraicTopology.Quasicategory.Stable.TrivialFibration
import TauCeti.CategoryTheory.Monoidal.Closed.InternalCurrying

/-!
# Spectrum objects of the pointed objects as functors which preserve cones

Let `C` be a quasicategory with a terminal object and pullbacks. A spectrum object of the
quasicategory `C_*` of pointed objects of `C` is a functor from the product of `Δ[1]` and the
staircase to `C`, and the conditions on it say that certain cones go to limit cones: the points
`(0, s)`, and the points `(1, s)` for the off-diagonal corners `s` of the squares, go to terminal
objects, and the squares at `1` go to pullback squares. If `C` is stable, then the evaluation of
these functors at `1` and the first corner of the staircase is a trivial fibration.

## Main definitions

* `SSet.spectrumCones`: the class of cones in `Δ[1] ⊗ staircase`.

## Main results

* `SSet.pointedObjects.rlp_underlying`: for `C` pointed, `C_* ⟶ C` is a trivial fibration.
* `SSet.preservesCones_spectrumCones_iff`: the functors which preserve these cones.
* `SSet.spectrumObjects.exists_iso_spectrumCones`: spectrum objects of `C_*` as functors.
* `SSet.spectrumCones.rlp_evalAt`: evaluation is a trivial fibration if `C` is stable.

## References

* J. Lurie, *Higher Algebra*, Definition 1.4.2.8 and Proposition 1.4.2.21.
-/

public section

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed MorphismProperty
  Opposite Simplicial

namespace SSet

variable {C J K : SSet.{u}}

namespace pointedObjects

variable [C.Quasicategory]

variable (C) in
/-- The functor taking a pointed object `x ⟶ y` to `y`. -/
noncomputable abbrev underlying : (pointedObjects C : SSet) ⟶ C :=
  (pointedObjects C).ι ≫ evalAt (stdSimplex.obj₀Equiv.symm 1) C

/-- **Pointed objects of a pointed quasicategory.** If `C` has a zero vertex, then the functor from
pointed objects to `C` is a trivial fibration. -/
theorem rlp_underlying (h₀ : C.HasZeroVertex) :
    (monomorphisms SSet.{u}).rlp (underlying C) := by
  intro A Z i (_ : Mono i)
  refine ⟨fun {t y} sq ↦ ?_⟩
  have hz (x : C _⦋0⦌) : C.IsZeroVertex x ↔ C.IsTerminalVertex x :=
    ⟨fun h ↦ h.isTerminalVertex, fun h ↦ h.isZeroVertex h₀⟩
  have hv (F : ((ihom Δ[1]).obj C) _⦋0⦌) : F ∈ (pointedObjects C).obj _ ↔
      C.IsZeroVertex ((evalAt (stdSimplex.const 1 0 _) C).app _ F) := by
    rw [hz, mem_iff, ← evalAt_app_ihomObj₀Equiv_symm, Equiv.symm_apply_apply]
    rfl
  obtain ⟨l, hl₁, hl₂, hl₃⟩ := exists_edge_extension_of_isZeroVertex i h₀
    (t ≫ (pointedObjects C).ι) y ((Category.assoc _ _ _).trans sq.w)
    fun a ↦ (hv _).1 (t.app _ a).property
  obtain ⟨m, hm⟩ : ∃ m : Z ⟶ (pointedObjects C : SSet), m ≫ (pointedObjects C).ι = l :=
    ⟨Subcomplex.lift l ((range_le_fullEnhancedSubcategory_iff _ _).2 fun z ↦
      (mem_iff _).1 ((hv _).2 (hl₃ z))), Subcomplex.lift_ι _ _⟩
  refine ⟨⟨⟨m, ?_, ?_⟩⟩⟩
  · rw [← cancel_mono (pointedObjects C).ι, Category.assoc, hm, hl₁]
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hm).trans hl₂)

/-- Limit cones of pointed objects are detected on the underlying objects. -/
lemma isLimitCone_comp_underlying_iff (hC : ∀ p : J ⟶ C, ∃ c, slice.IsLimit p c)
    (G : join Δ[0] J ⟶ (pointedObjects C : SSet)) :
    IsLimitCone (G ≫ underlying C) ↔ IsLimitCone G := by
  let q := join.inr _ _ ≫ G
  let e : (slice q) _⦋0⦌ := slice.objEquiv.symm ⟨G, rfl⟩
  have he : (slice.objEquiv e).val = G := congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  obtain ⟨c, hc⟩ := slice.exists_forall_isLimit_evalAt (p := q ≫ (pointedObjects C).ι) fun s ↦ hC _
  have h : slice.IsLimit (q ≫ (pointedObjects C).ι) ((slice.map (𝟙 _) (pointedObjects C).ι
      (Category.id_comp _)).app _ e) ↔ slice.IsLimit q e :=
    slice.isLimit_map_fullEnhancedSubcategory_ι_iff
    (fun F : ((ihom Δ[1]).obj C) _⦋0⦌ ↦
      C.IsTerminalVertex ((ihomObj₀Equiv _ C F).app _ (stdSimplex.obj₀Equiv.symm 0))) q c
    (slice.isLimit_of_forall_evalAt c hc)
    (slice.isTerminalVertex_of_forall_isLimit c hc _ fun k ↦ (mem_iff _).1 (q.app _ k).property) e
  have key (s : (Δ[1] : SSet.{u}) _⦋0⦌) : slice.IsLimit ((q ≫ (pointedObjects C).ι) ≫ evalAt s C)
      ((slice.map (𝟙 _) (evalAt s C) (Category.id_comp _)).app _
        ((slice.map (𝟙 _) (pointedObjects C).ι (Category.id_comp _)).app _ e)) ↔
      IsLimitCone (G ≫ (pointedObjects C).ι ≫ evalAt s C) := by
    rw [← isLimitCone_iff, slice.objEquiv_map_app_coe, slice.objEquiv_map_app_coe, he, join.map_id,
      Category.id_comp, Category.id_comp, Category.assoc]
  have he' := isLimitCone_iff e
  rw [he] at he'
  rw [he', ← h, slice.isLimit_iff_forall_evalAt (fun s ↦ hC _)]
  simp only [key]
  refine ⟨fun h s ↦ ?_, fun h ↦ h _⟩
  obtain ⟨s, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective s
  fin_cases s
  · refine (key _).1 ?_
    have hz := slice.isLimit_map_of_forall_isTerminalVertex (q := q)
      (f := (pointedObjects C).ι ≫ evalAt (stdSimplex.obj₀Equiv.symm 0) C) (fun x ↦ by
        have := (mem_iff _).1 x.property
        rwa [← evalAt_app_ihomObj₀Equiv_symm, Equiv.symm_apply_apply] at this)
      (Category.id_comp _) e
    refine (key _).2 ?_
    rw [← isLimitCone_iff, slice.objEquiv_map_app_coe, he, join.map_id, Category.id_comp] at hz
    exact hz
  · exact h

/-- Pointed objects of a stable quasicategory form a stable quasicategory. -/
theorem isStable [C.IsStable] : (pointedObjects C : SSet).IsStable :=
  (isStable_iff_of_rlp (rlp_underlying IsStable.hasZeroVertex)).2 inferInstance

end pointedObjects

section generate

variable {ι ι' : Type w} {J : ι → SSet.{u}} {J' : ι' → SSet.{u}}

/-- The class of cones generated by a family of cones: the cones isomorphic to a member of the
family. -/
@[expose]
def ConeClass.generate (G : ∀ i, join Δ[0] (J i) ⟶ K) : ConeClass K := fun T _ ↦
  {e | ∃ (i : ι) (t : T ≅ J i), (slice.objEquiv e).val = join.map (𝟙 _) t.hom ≫ G i}

lemma preservesCones_generate_iff (G : ∀ i, join Δ[0] (J i) ⟶ K) (f : K ⟶ C) :
    PreservesCones (.generate G) f ↔ ∀ i, IsLimitCone (G i ≫ f) := by
  rw [preservesCones_iff_isLimitCone]
  refine ⟨fun h i ↦ ?_, fun h T q e ⟨i, t, he⟩ ↦ ?_⟩
  · have := h _ (slice.objEquiv.symm ⟨G i, rfl⟩) ⟨i, .refl _, by
      rw [Equiv.apply_symm_apply, Iso.refl_hom, join.map_id, Category.id_comp]⟩
    rwa [Equiv.apply_symm_apply] at this
  · rw [he, Category.assoc]
    exact (isLimitCone_map_comp_iff t _).2 (h i)

lemma preservesCones_sup_iff (W W' : ConeClass K) (f : K ⟶ C) :
    PreservesCones (W ⊔ W') f ↔ PreservesCones W f ∧ PreservesCones W' f := by
  simp only [preservesCones_iff]
  exact ⟨fun h ↦ ⟨fun _ q e he ↦ h q e (.inl he), fun _ q e he ↦ h q e (.inr he)⟩,
    fun h _ q e he ↦ he.elim (h.1 q e) (h.2 q e)⟩

end generate

/-- The points of `Δ[1] ⊗ staircase` which spectrum objects take to terminal objects: the points
`(0, s)`, and the points `(1, s)` for `s` an off-diagonal corner of a square. -/
@[expose]
noncomputable def spectrumPoints :
    staircase.{u} _⦋0⦌ ⊕ ℕ ⊕ ℕ → (Δ[1] ⊗ staircase.{u} : SSet.{u}) _⦋0⦌ :=
  Sum.elim (fun s ↦ (stdSimplex.obj₀Equiv.symm 0, s)) (Sum.elim
    (fun n ↦ (stdSimplex.obj₀Equiv.symm 1, (staircase.square n).app _ (square.pt 0 1)))
    fun n ↦ (stdSimplex.obj₀Equiv.symm 1, (staircase.square n).app _ (square.pt 1 0)))

/-- The class of cones in `Δ[1] ⊗ staircase` whose preservation characterizes the spectrum objects
of pointed objects. -/
@[expose]
noncomputable def spectrumCones : ConeClass (Δ[1] ⊗ staircase.{u}) :=
  .generate (J := fun _ ↦ emptyShape.{u}) (fun i ↦ pointCone (spectrumPoints i)) ⊔
    .generate (J := fun _ : ℕ ↦ (Λ[2, 2] : SSet.{u})) fun n ↦ square.coneIso.hom ≫
      staircase.square n ≫ lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _)

/-- The shapes of the cones in `spectrumCones` are the empty simplicial set and `Λ[2, 2]`. -/
lemma nonempty_iso_of_mem_spectrumCones ⦃T : SSet.{u}⦄ (q : T ⟶ Δ[1] ⊗ staircase.{u})
    (e : (slice q) _⦋0⦌) (he : e ∈ spectrumCones q) :
    Nonempty (T ≅ emptyShape) ∨ Nonempty (T ≅ Λ[2, 2]) := by
  obtain ⟨_, t, -⟩ | ⟨_, t, -⟩ := he
  exacts [.inl ⟨t⟩, .inr ⟨t⟩]

/-- The functors which preserve the cones in `spectrumCones`. -/
theorem preservesCones_spectrumCones_iff (f : Δ[1] ⊗ staircase.{u} ⟶ C) :
    PreservesCones spectrumCones f ↔
      (∀ s, C.IsTerminalVertex (f.app _ (stdSimplex.obj₀Equiv.symm 0, s))) ∧ ∀ n,
        C.IsTerminalVertex ((lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ f).app _
          ((staircase.square n).app _ (square.pt 0 1))) ∧
        C.IsTerminalVertex ((lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ f).app _
          ((staircase.square n).app _ (square.pt 1 0))) ∧
        IsPullbackSquare (staircase.square n ≫
          lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ f) := by
  rw [spectrumCones, preservesCones_sup_iff, preservesCones_generate_iff,
    preservesCones_generate_iff]
  simp only [isLimitCone_pointCone_comp_iff, Category.assoc, isLimitCone_coneIso_hom_comp_iff]
  exact ⟨fun ⟨h, h'⟩ ↦ ⟨fun s ↦ h (.inl s), fun n ↦ ⟨h (.inr (.inl n)), h (.inr (.inr n)), h' n⟩⟩,
    fun ⟨h, h'⟩ ↦ ⟨by
      rintro (s | n | n)
      exacts [h s, (h' n).1, (h' n).2.1], fun n ↦ (h' n).2.2⟩⟩

section

/-- The empty diagram has a limit if there is a terminal vertex. -/
lemma IsTerminalVertex.exists_isLimit_emptyShape {o : C _⦋0⦌} (h₀ : C.IsTerminalVertex o)
    (p : emptyShape.{u} ⟶ C) : ∃ c, slice.IsLimit p c := by
  have h := (isLimitCone_pointCone_comp_iff o (𝟙 C)).2 h₀
  have hp : join.inr _ _ ≫ pointCone o ≫ 𝟙 C = p := by
    ext n x
    exact x.elim
  subst hp
  exact ⟨_, h⟩

variable [C.Quasicategory] {o : C _⦋0⦌} (h₀ : C.IsTerminalVertex o)
  (hC : ∀ p : (Λ[2, 2] : SSet.{u}) ⟶ C, ∃ c, slice.IsLimit p c)
include h₀

/-- A pointed object is a zero object exactly when its underlying object is terminal. -/
lemma pointedObjects.isZeroVertex_iff (x : (pointedObjects C : SSet) _⦋0⦌) :
    (pointedObjects C : SSet).IsZeroVertex x ↔
      C.IsTerminalVertex ((underlying C).app _ x) := by
  have hz : (pointedObjects C : SSet).HasZeroVertex := hasZeroVertex h₀
  rw [← isLimitCone_pointCone_comp_iff,
    isLimitCone_comp_underlying_iff h₀.exists_isLimit_emptyShape]
  have := isLimitCone_pointCone_comp_iff x (𝟙 _)
  rw [Category.comp_id] at this
  rw [this]
  exact ⟨fun h ↦ h.isTerminalVertex, fun h ↦ h.isZeroVertex hz⟩

include hC

/-- Loop squares of pointed objects are detected on the underlying objects. -/
lemma pointedObjects.isLoopSq_iff (σ : Δ[1] ⊗ Δ[1] ⟶ (pointedObjects C : SSet)) :
    IsLoopSq σ ↔ C.IsTerminalVertex ((underlying C).app _ (σ.app _ (square.pt 0 1))) ∧
      C.IsTerminalVertex ((underlying C).app _ (σ.app _ (square.pt 1 0))) ∧
        IsPullbackSquare (σ ≫ underlying C) := by
  rw [← isZeroVertex_iff h₀, ← isZeroVertex_iff h₀, ← isLimitCone_coneIso_hom_comp_iff,
    ← Category.assoc, isLimitCone_comp_underlying_iff hC, isLimitCone_coneIso_hom_comp_iff,
    ← square.vertex_eq_app, ← square.vertex_eq_app]
  exact ⟨fun h ↦ ⟨h.isZeroVertex, h.isZeroVertex', h.isPullbackSquare⟩,
    fun h ↦ ⟨⟨h.1, h.2.2⟩, h.2.1⟩⟩

/-- A functor from the staircase to pointed objects is a spectrum object exactly when the
corresponding functor of two variables preserves the cones in `spectrumCones`. -/
lemma preservesCones_uncurry_iff (G : staircase.{u} ⟶ (pointedObjects C : SSet)) :
    PreservesCones spectrumCones (uncurry (G ≫ (pointedObjects C).ι)) ↔
      ∀ n, IsLoopSq (staircase.square n ≫ G) := by
  have h (x : (Δ[1] : SSet.{u}) _⦋0⦌) : lift (const x) (𝟙 _) ≫
      uncurry (G ≫ (pointedObjects C).ι) = G ≫ (pointedObjects C).ι ≫ evalAt x C := by
    rw [← Category.assoc G, ← curry_evalAt, curry_uncurry]
  rw [preservesCones_spectrumCones_iff, h]
  simp only [pointedObjects.isLoopSq_iff h₀ hC, Category.assoc]
  refine (and_iff_right fun s ↦ ?_).trans Iff.rfl
  have hs := (pointedObjects.mem_iff _).1 (G.app _ s).property
  rw [← evalAt_app_ihomObj₀Equiv_symm, Equiv.symm_apply_apply] at hs
  exact (congrArg C.IsTerminalVertex (ConcreteCategory.congr_hom
    (NatTrans.congr_app (h (stdSimplex.obj₀Equiv.symm 0)) _) s)).mpr hs

omit [C.Quasicategory] h₀ hC in
private lemma exists_iso_of_mono {A B E F : SSet.{u}} (θ : E ≅ F) {i : A ⟶ E} {j : B ⟶ F}
    (_ : Mono i) (_ : Mono j) {a : B ⟶ A} {b : A ⟶ B} (ha : a ≫ i = j ≫ θ.inv)
    (hb : b ≫ j = i ≫ θ.hom) : ∃ e : B ≅ A, e.hom ≫ i ≫ θ.hom = j := by
  refine ⟨⟨a, b, ?_, ?_⟩, ?_⟩
  · rw [← cancel_mono j, Category.assoc, hb, reassoc_of% ha, Iso.inv_hom_id, Category.comp_id,
      Category.id_comp]
  · rw [← cancel_mono i, Category.assoc, ha, reassoc_of% hb, Iso.hom_inv_id, Category.comp_id,
      Category.id_comp]
  · rw [reassoc_of% ha, Iso.inv_hom_id, Category.comp_id]

omit [C.Quasicategory] h₀ hC in
private lemma ihomObj₀Equiv_eq_uncurry (F : ((ihom (Δ[1] ⊗ staircase.{u})).obj C) _⦋0⦌) :
    ihomObj₀Equiv _ C F =
      uncurry (ihomObj₀Equiv _ _ ((ihomCurryIso Δ[1] staircase.{u} C).hom.app _ F)) := by
  rw [← curry_eq_iff]
  exact (ihomObj₀Equiv_ihomCurry_app Δ[1] F).symm

variable (C) in
/-- The spectrum objects of pointed objects in all functors from the staircase to arrows. -/
private noncomputable abbrev pointedι : (spectrumObjects (pointedObjects C : SSet) : SSet) ⟶
    (ihom staircase.{u}).obj ((ihom Δ[1]).obj C) :=
  (spectrumObjects _).ι ≫ (ihom _).map (pointedObjects C).ι

private lemma exists_hom_spectrumCones :
    ∃ a : (spectrumObjects (pointedObjects C : SSet) : SSet) ⟶ conePreserving spectrumCones C,
      a ≫ (conePreserving spectrumCones C).ι =
        pointedι C ≫ (ihomCurryIso Δ[1] staircase.{u} C).inv := by
  refine ⟨conePreserving.lift _ fun z ↦ ?_, conePreserving.lift_ι _ _⟩
  have h₁ : (ihomCurryIso Δ[1] staircase.{u} C).hom.app _
      ((pointedι C ≫ (ihomCurryIso Δ[1] staircase.{u} C).inv).app _ z) =
        (pointedι C).app _ z := by
    rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, Category.assoc, Iso.inv_hom_id,
      Category.comp_id]
  have h₂ : ihomObj₀Equiv _ _ ((pointedι C).app _ z) =
      ihomObj₀Equiv _ _ z.val ≫ (pointedObjects C).ι := ihomObj₀Equiv_ihom_map_app _ _ _
  rw [ihomObj₀Equiv_eq_uncurry, h₁, h₂]
  exact (preservesCones_uncurry_iff h₀ hC _).2 ((spectrumObjects.mem_iff _).1 z.property)

private lemma exists_inv_spectrumCones :
    ∃ b : (conePreserving spectrumCones C : SSet) ⟶ spectrumObjects (pointedObjects C : SSet),
      b ≫ pointedι C =
        (conePreserving spectrumCones C).ι ≫ (ihomCurryIso Δ[1] staircase.{u} C).hom := by
  obtain ⟨l, hl⟩ : ∃ l, l = (conePreserving spectrumCones C).ι ≫
    (ihomCurryIso Δ[1] staircase.{u} C).hom := ⟨_, rfl⟩
  have h (z : (conePreserving spectrumCones C : SSet) _⦋0⦌) : PreservesCones spectrumCones
      (uncurry (ihomObj₀Equiv _ _ (l.app _ z))) := by
    have hz := (conePreserving.mem_iff _).1 z.property
    rw [ihomObj₀Equiv_eq_uncurry] at hz
    rw [hl]
    exact hz
  rw [← hl]
  obtain ⟨m, hm⟩ : ∃ m : (conePreserving spectrumCones C : SSet) ⟶
      (ihom staircase.{u}).obj (pointedObjects C : SSet),
        m ≫ (ihom _).map (pointedObjects C).ι = l :=
    exists_lift_ihom_fullEnhancedSubcategory _ fun z s ↦ by
      have hz := ((preservesCones_spectrumCones_iff _).1 (h z)).1 s
      rwa [ihomObj₀Equiv_app_vertex]
  refine ⟨spectrumObjects.lift m fun z ↦ (preservesCones_uncurry_iff h₀ hC _).1 ?_,
    (spectrumObjects.lift_ι_assoc _ _ _).trans hm⟩
  have h₁ : ihomObj₀Equiv _ _ (l.app _ z) =
      ihomObj₀Equiv _ _ (m.app _ z) ≫ (pointedObjects C).ι := by
    rw [← ihomObj₀Equiv_ihom_map_app, ← hm]
    rfl
  rw [← h₁]
  exact h z

/-- **Spectrum objects of pointed objects as functors which preserve cones.** For `C` with a
terminal object and pullbacks, the spectrum objects of `C_*` are the functors from
`Δ[1] ⊗ staircase` to `C` which preserve the cones in `spectrumCones`. -/
theorem spectrumObjects.exists_iso_spectrumCones :
    ∃ e : (spectrumObjects (pointedObjects C : SSet) : SSet) ≅ conePreserving spectrumCones C,
      e.hom ≫ (conePreserving spectrumCones C).ι ≫ (ihomCurryIso Δ[1] staircase.{u} C).hom =
        (spectrumObjects _).ι ≫ (ihom _).map (pointedObjects C).ι := by
  have : (ihom staircase.{u}).PreservesMonomorphisms :=
    Functor.preservesMonomorphisms_of_adjunction (ihom.adjunction _)
  obtain ⟨a, ha⟩ := exists_hom_spectrumCones h₀ hC
  obtain ⟨b, hb⟩ := exists_inv_spectrumCones h₀ hC
  exact exists_iso_of_mono (ihomCurryIso Δ[1] staircase.{u} C) inferInstance
    (inferInstanceAs (Mono (pointedι C))) ha hb

end

/-- Evaluation at a vertex of a product, by evaluating a functor of two variables twice. -/
lemma ihomCurryIso_hom_comp_evalAt {A B : SSet.{u}} (a : A _⦋0⦌) (b : B _⦋0⦌) :
    (ihomCurryIso A B C).hom ≫ evalAt b _ ≫ evalAt a C =
      evalAt ((a, b) : (A ⊗ B : SSet.{u}) _⦋0⦌) C := by
  have h {K T Z : SSet.{u}} (x : K _⦋0⦌) (f : T ⟶ (ihom K).obj Z) :
      f ≫ evalAt x Z = lift (const x) (𝟙 _) ≫ uncurry f := by
    rw [← curry_evalAt, curry_uncurry]
  have h' := uncurry_uncurry_comp_ihomCurryIso_hom (A := A) (B := B) (Z := C) (𝟙 _)
  rw [Category.id_comp] at h'
  rw [← Category.assoc, h a, h b, uncurry_natural_left, h', ← Category.id_comp (evalAt _ C), h]
  rfl

/-- **Evaluation of spectra with values in a stable quasicategory.** If `C` is stable, then the
functors from `Δ[1] ⊗ staircase` to `C` which preserve the cones in `spectrumCones` are determined
by their value at `1` and the first corner of the staircase. -/
theorem spectrumCones.rlp_evalAt (C : SSet.{u}) [C.Quasicategory] [C.IsStable] :
    (monomorphisms SSet.{u}).rlp ((conePreserving spectrumCones C).ι ≫
      evalAt ((stdSimplex.obj₀Equiv.symm 1, (staircase.square 0).app _ (square.pt 0 0)) :
        (Δ[1] ⊗ staircase.{u} : SSet.{u}) _⦋0⦌) C) := by
  have hz : C.HasZeroVertex := IsStable.hasZeroVertex
  obtain ⟨o, ho⟩ := hasZeroVertex_iff.1 hz
  obtain ⟨e, he⟩ := spectrumObjects.exists_iso_spectrumCones ho.isTerminalVertex
    fun p ↦ IsStable.exists_isLimit p
  have := pointedObjects.isStable (C := C)
  have h := (monomorphisms SSet.{u}).rlp.comp_mem _ _
    (spectrumObjects.rlp_omegaInfinity (pointedObjects C : SSet))
    (pointedObjects.rlp_underlying hz)
  refine (MorphismProperty.cancel_left_of_respectsIso _ e.hom _).1 ?_
  convert h using 1
  rw [← ihomCurryIso_hom_comp_evalAt, reassoc_of% he, spectrumObjects.omegaInfinity_def,
    Category.assoc, ← Category.assoc ((ihom _).map _), ← Category.assoc (evalAt _ _)]
  rw [ihom_map_evalAt]

end SSet
