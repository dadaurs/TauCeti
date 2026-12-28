/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Category.LightProfinite.Sequence

/-!
# The even and the odd terms of a convergent sequence

The convergent sequence `ℕ ∪ {∞}` is the union of the images of the two injective maps `n ↦ 2n` and
`n ↦ 2n + 1`, which fix `∞`, and these images meet in the point `∞`. So the convergent sequence is
the union of two copies of itself with the points `∞` identified. We record this for the product of
the convergent sequence with a light profinite set `T`.

## Main definitions

* `TauCeti.natDouble`, `TauCeti.natDoubleSucc`: the maps `n ↦ 2n` and `n ↦ 2n + 1`.
* `TauCeti.sequenceLimit T`: the limit point, as a family over `T`.

## Main result

* `TauCeti.isPullback_natDouble_natDoubleSucc`: the intersection of the two images.
-/

public section

universe u

open CategoryTheory OnePoint Filter MonoidalCategory CartesianMonoidalCategory LightProfinite

namespace TauCeti

/-- The endomorphism of the convergent sequence given by an injective map `ℕ → ℕ`. -/
private noncomputable def natMap (f : ℕ → ℕ) (hf : Function.Injective f) :
    liftedSequence.{u} ⟶ liftedSequence.{u} :=
  ConcreteCategory.ofHom ⟨fun x ↦ liftedSequenceEquiv.symm (OnePoint.map f (liftedSequenceEquiv x)),
    liftedSequenceEquiv.symm.continuous.comp ((OnePoint.continuous_map
      continuous_of_discreteTopology (by
        rw [coclosedCompact_eq_cocompact, cocompact_eq_cofinite]
        exact hf.tendsto_cofinite)).comp liftedSequenceEquiv.continuous)⟩

private lemma natMap_apply_sequencePoint (f : ℕ → ℕ) (hf : Function.Injective f) (n : ℕ) :
    natMap f hf (sequencePoint.{u} n) = sequencePoint (f n) := by
  refine (congrArg (fun x ↦ liftedSequenceEquiv.symm (OnePoint.map f x))
    (liftedSequenceEquiv_apply_point n)).trans ?_
  exact liftedSequenceEquiv_symm_apply_coe _

private lemma natMap_apply_infty (f : ℕ → ℕ) (hf : Function.Injective f) :
    natMap f hf sequenceInfty.{u} = sequenceInfty :=
  (congrArg (fun x ↦ liftedSequenceEquiv.symm (OnePoint.map f x))
    liftedSequenceEquiv_apply_infty).trans liftedSequenceEquiv_symm_apply_infty

/-- The map `n ↦ 2n` of the convergent sequence, fixing infinity. -/
noncomputable def natDouble : liftedSequence.{u} ⟶ liftedSequence.{u} :=
  natMap (2 * ·) fun _ _ h ↦ by simpa using h

/-- The map `n ↦ 2n + 1` of the convergent sequence, fixing infinity. -/
noncomputable def natDoubleSucc : liftedSequence.{u} ⟶ liftedSequence.{u} :=
  natMap (2 * · + 1) fun _ _ h ↦ by simpa using h

@[simp↓]
lemma natDouble_apply_sequencePoint (n : ℕ) :
    natDouble (sequencePoint.{u} n) = sequencePoint (2 * n) :=
  natMap_apply_sequencePoint _ _ _

@[simp↓]
lemma natDouble_apply_infty : natDouble sequenceInfty.{u} = sequenceInfty :=
  natMap_apply_infty _ _

@[simp↓]
lemma natDoubleSucc_apply_sequencePoint (n : ℕ) :
    natDoubleSucc (sequencePoint.{u} n) = sequencePoint (2 * n + 1) :=
  natMap_apply_sequencePoint _ _ _

@[simp↓]
lemma natDoubleSucc_apply_infty : natDoubleSucc sequenceInfty.{u} = sequenceInfty :=
  natMap_apply_infty _ _

/-- Two endomorphisms of the convergent sequence which fix the limit point agree if they agree at
the finite points. -/
private lemma hom_ext_of_point {f g : liftedSequence.{u} ⟶ liftedSequence.{u}}
    (h : ∀ n, f (sequencePoint n) = g (sequencePoint n)) (h' : f sequenceInfty = g sequenceInfty) :
    f = g :=
  ConcreteCategory.hom_ext _ _ fun x ↦
    liftedSequence_cases (P := fun x ↦ f x = g x) h h' x

@[reassoc (attr := simp)]
lemma natDouble_comp_natHalf : natDouble.{u} ≫ natHalf = 𝟙 _ :=
  hom_ext_of_point (fun n ↦ by
    rw [ConcreteCategory.comp_apply, natDouble_apply_sequencePoint, natHalf_apply_sequencePoint]
    exact congrArg _ (by omega)) (by simp)

@[reassoc (attr := simp)]
lemma natDoubleSucc_comp_natHalf : natDoubleSucc.{u} ≫ natHalf = 𝟙 _ :=
  hom_ext_of_point (fun n ↦ by
    rw [ConcreteCategory.comp_apply, natDoubleSucc_apply_sequencePoint,
      natHalf_apply_sequencePoint]
    exact congrArg _ (by omega)) (by simp)

@[reassoc (attr := simp)]
lemma natDouble_comp_natShift_comp_natHalf : natDouble.{u} ≫ natShift ≫ natHalf = 𝟙 _ :=
  hom_ext_of_point (fun n ↦ by
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, natDouble_apply_sequencePoint,
      natShift_apply_sequencePoint, natHalf_apply_sequencePoint]
    exact congrArg _ (by omega)) (by simp)

@[reassoc (attr := simp)]
lemma natDoubleSucc_comp_natShift_comp_natHalf :
    natDoubleSucc.{u} ≫ natShift ≫ natHalf = natShift :=
  hom_ext_of_point (fun n ↦ by
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
      natDoubleSucc_apply_sequencePoint, natShift_apply_sequencePoint, natHalf_apply_sequencePoint,
      natShift_apply_sequencePoint]
    exact congrArg _ (by omega)) (by simp)

instance : IsSplitMono natDouble.{u} := .mk' ⟨natHalf, natDouble_comp_natHalf⟩

instance : IsSplitMono natDoubleSucc.{u} := .mk' ⟨natHalf, natDoubleSucc_comp_natHalf⟩

/-- Every point of the convergent sequence lies in the image of `n ↦ 2n` or of `n ↦ 2n + 1`. -/
lemma mem_range_natDouble_or (x : liftedSequence.{u}) :
    x ∈ Set.range natDouble.{u} ∨ x ∈ Set.range natDoubleSucc.{u} := by
  induction x using liftedSequence_cases with
  | hinfty => exact .inl ⟨_, natDouble_apply_infty⟩
  | hpoint n =>
    obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
    · exact .inl ⟨_, natDouble_apply_sequencePoint k⟩
    · exact .inr ⟨_, natDoubleSucc_apply_sequencePoint k⟩

/-- The images of `n ↦ 2n` and `n ↦ 2n + 1` meet in the limit point. -/
lemma eq_infty_of_natDouble_eq {x y : liftedSequence.{u}} (h : natDouble x = natDoubleSucc y) :
    x = sequenceInfty ∧ y = sequenceInfty := by
  induction x using liftedSequence_cases <;> induction y using liftedSequence_cases
  · rw [natDouble_apply_sequencePoint, natDoubleSucc_apply_sequencePoint, sequencePoint_inj] at h
    omega
  · rw [natDouble_apply_sequencePoint, natDoubleSucc_apply_infty] at h
    exact (sequencePoint_ne_sequenceInfty _ h).elim
  · rw [natDouble_apply_infty, natDoubleSucc_apply_sequencePoint] at h
    exact (sequencePoint_ne_sequenceInfty _ h.symm).elim
  · exact ⟨rfl, rfl⟩

variable (T : LightProfinite.{u})

/-- The limit point of the convergent sequence, as a family over `T`. -/
noncomputable def sequenceLimit : T ⟶ liftedSequence ⊗ T :=
  lift (CompHausLike.const T sequenceInfty) (𝟙 T)

@[reassoc (attr := simp)]
lemma sequenceLimit_snd : sequenceLimit T ≫ snd _ T = 𝟙 T := lift_snd _ _

/-- The first component of the family of limit points is constant. -/
lemma sequenceLimit_fst_eq_comp {T' : LightProfinite.{u}} (f : T ⟶ T') :
    sequenceLimit T ≫ fst _ T = f ≫ sequenceLimit T' ≫ fst _ T' := (rfl)

@[simp]
lemma sequenceLimit_apply (t : T) : sequenceLimit T t = prodMk sequenceInfty t := (rfl)

/-- An endomorphism of the convergent sequence which fixes the limit point fixes the family of limit
points over `T`. -/
lemma sequenceLimit_whiskerRight {f : liftedSequence.{u} ⟶ liftedSequence.{u}}
    (hf : f sequenceInfty = sequenceInfty) : sequenceLimit T ≫ f ▷ T = sequenceLimit T :=
  ConcreteCategory.hom_ext _ _ fun t ↦ congrArg (prodMk · t) hf

/-- **The convergent sequence as a union of two convergent sequences.** The images of the two maps
`(n, t) ↦ (2n, t)` and `(n, t) ↦ (2n + 1, t)` meet in the limit points. -/
theorem isPullback_natDouble_natDoubleSucc : IsPullback (sequenceLimit T) (sequenceLimit T)
    (natDouble.{u} ▷ T) (natDoubleSucc.{u} ▷ T) := by
  have key (s : Limits.PullbackCone (natDouble.{u} ▷ T) (natDoubleSucc.{u} ▷ T)) (w : s.pt) :
      s.fst w = prodMk sequenceInfty (snd liftedSequence T (s.fst w)) ∧
        s.snd w = prodMk sequenceInfty (snd liftedSequence T (s.fst w)) := by
    have h : (natDouble.{u} ▷ T) (s.fst w) = (natDoubleSucc.{u} ▷ T) (s.snd w) :=
      ConcreteCategory.congr_hom s.condition w
    generalize s.fst w = x at h ⊢
    generalize s.snd w = y at h ⊢
    induction x using prodMk_induction with | h x t
    induction y using prodMk_induction with | h y t'
    rw [whiskerRight_prodMk, whiskerRight_prodMk] at h
    have h₁ := congrArg (fst liftedSequence T) h
    have h₂ := congrArg (snd liftedSequence T) h
    simp only [fst_prodMk, snd_prodMk] at h₁ h₂
    obtain ⟨rfl, rfl⟩ := eq_infty_of_natDouble_eq h₁
    simp [h₂]
  refine .of_isLimit' ⟨by rw [sequenceLimit_whiskerRight T natDouble_apply_infty,
    sequenceLimit_whiskerRight T natDoubleSucc_apply_infty]⟩ (Limits.PullbackCone.IsLimit.mk _
      (fun s ↦ s.fst ≫ snd _ _) (fun s ↦ ?_) (fun s ↦ ?_) fun s m hm _ ↦ ?_)
  · exact ConcreteCategory.hom_ext _ _ fun w ↦ (key s w).1.symm
  · exact ConcreteCategory.hom_ext _ _ fun w ↦ (key s w).2.symm
  · rw [← hm, Category.assoc, sequenceLimit_snd, Category.comp_id]

end TauCeti
