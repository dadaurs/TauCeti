/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialCategory.CopresheafLimit
public import TauCeti.AlgebraicTopology.SimplicialNerve.Elements
import TauCeti.AlgebraicTopology.SimplicialNerve.ElementsTerminal
import TauCeti.AlgebraicTopology.SimplicialNerve.WeakComma

/-!
# Elements of the limit of a tower of simplicial copresheaves

Let `⋯ ⟶ M₂ ⟶ M₁ ⟶ M₀` be a tower of simplicial copresheaves on a simplicial category `C`. The
elements of its objectwise limit form the limit of the tower of simplicial sets of elements. We
prove this in the form in which it is used: if `K` is a cone over the tower whose values map to the
limits of the values of the tower by trivial fibrations, then the elements of `K` map to the limit
of the elements by a trivial fibration.

The limit of the tower is constructed as the equalizer of two endomorphisms of a product, which is a
fibre product, so that the results on the elements of fibre products apply.

## Main results

* `CategoryTheory.SimplicialCopresheaf.exists_rlp_elements_tower`: the comparison of the elements of
  a cone over a tower with the limit of the elements.

## References

* J. Lurie, *Higher Topos Theory*, §A.3.3.
-/

public section

open CategoryTheory EnrichedCategory MonoidalCategory CartesianMonoidalCategory Simplicial Limits
  MorphismProperty

universe v u

namespace CategoryTheory.SimplicialCopresheaf

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

private noncomputable abbrev Hom.comp' {M N P : SimplicialCopresheaf C} (φ : Hom M N)
    (ψ : Hom N P) : Hom M P where
  app X := φ.app X ≫ ψ.app X
  naturality X Y := by
    rw [reassoc_of% φ.naturality X Y, ψ.naturality, MonoidalCategory.comp_whiskerRight_assoc]

/-- The product of a family of simplicial copresheaves. -/
private noncomputable abbrev prod {I : Type} [Countable I] (N : I → SimplicialCopresheaf C) :
    SimplicialCopresheaf C :=
  widePullback fun i ↦ (N i).toPoint

section Prod

variable {I : Type} [Countable I] {N : I → SimplicialCopresheaf C}

private noncomputable abbrev prodπ (i : I) : Hom (prod N) (N i) :=
  widePullback.proj (fun i ↦ (N i).toPoint) i

private noncomputable abbrev prodLift {K : SimplicialCopresheaf C} (φ : ∀ i, Hom K (N i)) :
    Hom K (prod N) :=
  widePullback.lift K.toPoint φ fun _ _ ↦ toUnit_unique _ _

private lemma prodLift_π {K : SimplicialCopresheaf C} (φ : ∀ i, Hom K (N i)) (i : I) (X : C) :
    (prodLift φ).app X ≫ (prodπ i).app X = (φ i).app X :=
  WidePullback.lift_π _ _ _ _ _

private lemma prod_hom_ext {X : C} {A : SSet.{v}} {f g : A ⟶ (prod N).obj X}
    (h : ∀ i, f ≫ (prodπ i).app X = g ≫ (prodπ i).app X) : f = g :=
  WidePullback.hom_ext _ _ _ h (toUnit_unique _ _)

variable [Nonempty I]

private lemma mono_elementsπ_point : Mono (point C).elementsπ :=
  mono_elementsπ fun _ _ _ _ ↦ toUnit_unique _ _

private lemma existsUnique_prod_elements {B : SSet.{max u v}} (f : ∀ i, B ⟶ (N i).elements)
    (p : B ⟶ SimplicialNerve C) (hf : ∀ i, f i ≫ (N i).elementsπ = p) :
    ∃! l : B ⟶ (prod N).elements, ∀ i, l ≫ (prodπ i).elementsMap = f i := by
  have := mono_elementsπ_point (C := C)
  let i₀ := Classical.arbitrary I
  have h := isWidePullback_widePullback fun i ↦ (N i).toPoint
  obtain ⟨l, ⟨hl, -⟩, hl'⟩ := h.existsUnique_elements (T := B)
    (f i₀ ≫ ((N i₀).toPoint).elementsMap) f fun i ↦ by
      rw [← cancel_mono (point C).elementsπ, Category.assoc, Category.assoc, Hom.elementsMap_π,
        Hom.elementsMap_π, hf, hf]
  refine ⟨l, hl, fun l' h' ↦ hl' l' ⟨h', ?_⟩⟩
  rw [← h.elementsMap_comp i₀, ← Category.assoc, h']

private lemma prod_elements_hom_ext {B : SSet.{max u v}} {f g : B ⟶ (prod N).elements}
    (h : ∀ i, f ≫ (prodπ i).elementsMap = g ≫ (prodπ i).elementsMap) : f = g :=
  (existsUnique_prod_elements (fun i ↦ g ≫ (prodπ i).elementsMap) (g ≫ (prod N).elementsπ)
    fun i ↦ by rw [Category.assoc, Hom.elementsMap_π]).unique h fun _ ↦ rfl

end Prod

/-- **Elements of the limit of a tower of copresheaves.** Let `M` be a tower of simplicial
copresheaves with maps `f n : M (n + 1) ⟶ M n`, and let `k n : K ⟶ M n` be a cone over it. Suppose
that, for every object `Y` of `C`, the map from `K Y` to the limit of the `M n Y` is a trivial
fibration. Then the map from the elements of `K` to the limit `L` of the elements of the `M n` is a
trivial fibration. -/
theorem exists_rlp_elements_tower {M : ℕ → SimplicialCopresheaf C}
    (f : ∀ n, Hom (M (n + 1)) (M n)) {K : SimplicialCopresheaf C} (k : ∀ n, Hom K (M n))
    (hk : ∀ n Y, (k (n + 1)).app Y ≫ (f n).app Y = (k n).app Y)
    (h : ∀ (Y : C) ⦃A B : SSet.{v}⦄ (i : A ⟶ B) [Mono i] (a : A ⟶ K.obj Y)
      (b : ∀ n, B ⟶ (M n).obj Y), (∀ n, b (n + 1) ≫ (f n).app Y = b n) →
      (∀ n, a ≫ (k n).app Y = i ≫ b n) →
      ∃ l : B ⟶ K.obj Y, i ≫ l = a ∧ ∀ n, l ≫ (k n).app Y = b n) :
    ∃ (L : SSet.{max u v}) (s : ∀ n, L ⟶ (M n).elements) (θ : K.elements ⟶ L),
      (monomorphisms SSet.{max u v}).rlp θ ∧ (∀ n, θ ≫ s n = (k n).elementsMap) ∧
      (∀ n, s (n + 1) ≫ (f n).elementsMap = s n) ∧
      (∀ ⦃B : SSet.{max u v}⦄ ⦃g g' : B ⟶ L⦄, (∀ n, g ≫ s n = g' ≫ s n) → g = g') ∧
      ∀ ⦃B : SSet.{max u v}⦄ (φ : ∀ n, B ⟶ (M n).elements),
        (∀ n, φ (n + 1) ≫ (f n).elementsMap = φ n) → ∃ g : B ⟶ L, ∀ n, g ≫ s n = φ n := by
  -- The limit is the fibre product of the diagonal and of the graph of the shift.
  let P := prod M
  let σ : Hom P P := prodLift fun n ↦ (prodπ (N := M) (n + 1)).comp' (f n)
  let D : SimplicialCopresheaf C := prod fun _ : Bool ↦ P
  let ι : Hom P P := prodLift fun n ↦ prodπ (N := M) n
  let ψ (c : Bool) : Hom P D := prodLift fun e ↦ cond c ι (cond e ι σ)
  have hι (Y : C) : ι.app Y = 𝟙 _ := prod_hom_ext fun n ↦ by
    rw [prodLift_π, Category.id_comp]
  have hψ := isWidePullback_widePullback ψ
  let κ : Hom K P := prodLift k
  have hκ (c : Bool) (Y : C) : κ.app Y ≫ (ψ c).app Y = κ.app Y ≫ (ψ true).app Y := by
    refine prod_hom_ext fun e ↦ ?_
    rw [Category.assoc, Category.assoc, prodLift_π, prodLift_π]
    cases c <;> cases e <;> try rfl
    change κ.app Y ≫ σ.app Y = κ.app Y ≫ ι.app Y
    refine prod_hom_ext fun n ↦ ?_
    rw [Category.assoc, prodLift_π, hι, Category.comp_id, prodLift_π]
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ (f n).app Y) (prodLift_π k (n + 1) Y)).trans (hk n Y))
  let θ : Hom K (SimplicialCopresheaf.widePullback ψ) :=
    widePullback.lift (κ.comp' (ψ true)) (fun _ ↦ κ) hκ
  let r : Hom (SimplicialCopresheaf.widePullback ψ) P := widePullback.proj ψ true
  let s (n : ℕ) : Hom (SimplicialCopresheaf.widePullback ψ) (M n) := r.comp' (prodπ (N := M) n)
  have hσ (n : ℕ) (Y : C) : σ.app Y ≫ (prodπ (N := M) n).app Y =
      (prodπ (N := M) (n + 1)).app Y ≫ (f n).app Y := prodLift_π _ n Y
  have hw (c : Bool) (Y : C) : (widePullback.proj ψ c).app Y ≫ (ψ c).app Y =
      (widePullback.base ψ).app Y := hψ.w c Y
  -- The two projections to the product agree, and are invariant under the shift.
  have hr (Y : C) : (widePullback.proj ψ false).app Y = r.app Y := by
    have h₁ := congrArg (· ≫ (prodπ (N := fun _ : Bool ↦ P) true).app Y)
      ((hw false Y).trans (hw true Y).symm)
    simp only [Category.assoc, ψ, prodLift_π, Bool.cond_true, Bool.cond_false, hι,
      Category.comp_id] at h₁
    exact h₁
  have hrσ (Y : C) : r.app Y ≫ σ.app Y = r.app Y := by
    have h₁ := congrArg (· ≫ (prodπ (N := fun _ : Bool ↦ P) false).app Y)
      ((hw false Y).trans (hw true Y).symm)
    simp only [Category.assoc, ψ, prodLift_π, Bool.cond_true, Bool.cond_false, hι,
      Category.comp_id] at h₁
    rw [← hr]
    exact h₁.trans (hr Y).symm
  have hs (n : ℕ) (Y : C) : (s (n + 1)).app Y ≫ (f n).app Y = (s n).app Y := by
    change (r.app Y ≫ (prodπ (N := M) (n + 1)).app Y) ≫ (f n).app Y = r.app Y ≫ _
    rw [Category.assoc, ← hσ, ← Category.assoc, hrσ]
  have hext {Y : C} {A : SSet.{v}} {g g' : A ⟶ (SimplicialCopresheaf.widePullback ψ).obj Y}
      (h : ∀ n, g ≫ (s n).app Y = g' ≫ (s n).app Y) : g = g' := by
    have h₁ : g ≫ r.app Y = g' ≫ r.app Y := prod_hom_ext fun n ↦ h n
    refine WidePullback.hom_ext _ _ _ (fun c ↦ ?_) ?_
    · cases c
      · exact (congrArg (g ≫ ·) (hr Y)).trans (h₁.trans (congrArg (g' ≫ ·) (hr Y)).symm)
      · exact h₁
    · exact (congrArg (g ≫ ·) (hw true Y)).symm.trans ((congrArg (· ≫ (ψ true).app Y) h₁).trans
        (congrArg (g' ≫ ·) (hw true Y)))
  have hθs (n : ℕ) (Y : C) : θ.app Y ≫ (s n).app Y = (k n).app Y := by
    have : θ.app Y ≫ r.app Y = κ.app Y := WidePullback.lift_π _ _ _ _ _
    exact (congrArg (· ≫ (prodπ (N := M) n).app Y) this).trans (prodLift_π k n Y)
  have hθ : (monomorphisms SSet.{max u v}).rlp θ.elementsMap := by
    refine θ.rlp_elementsMap fun Y A B i hi ↦ ⟨fun {a b} sq ↦ ?_⟩
    have : Mono i := hi
    obtain ⟨l, hl, hl'⟩ := h Y i a (fun n ↦ b ≫ (s n).app Y)
      (fun n ↦ (congrArg (b ≫ ·) (hs n Y))) fun n ↦ by
        rw [← hθs, ← Category.assoc, sq.w, Category.assoc]
    exact ⟨⟨l, hl, hext fun n ↦ (congrArg (l ≫ ·) (hθs n Y)).trans (hl' n)⟩⟩
  refine ⟨_, fun n ↦ (s n).elementsMap, θ.elementsMap, hθ,
    fun n ↦ Hom.elementsMap_comp_of_app (hθs n), fun n ↦ Hom.elementsMap_comp_of_app (hs n),
    fun B g g' hg ↦ ?_, fun B φ hφ ↦ ?_⟩
  · have h₁ : g ≫ r.elementsMap = g' ≫ r.elementsMap := prod_elements_hom_ext fun n ↦ by
      rw [Category.assoc, Category.assoc,
        Hom.elementsMap_comp_of_app (ω := s n) fun _ ↦ rfl]
      exact hg n
    have h₂ : (widePullback.proj ψ false).elementsMap = r.elementsMap :=
      congrArg Hom.elementsMap (Hom.ext (funext hr))
    refine (hψ.existsUnique_elements (g' ≫ (widePullback.base ψ).elementsMap)
      (fun c ↦ g' ≫ (widePullback.proj ψ c).elementsMap) fun c ↦ ?_).unique ⟨fun c ↦ ?_, ?_⟩
        ⟨fun _ ↦ rfl, rfl⟩
    · rw [Category.assoc, hψ.elementsMap_comp]
    · cases c
      · rw [h₂, h₁]
      · exact h₁
    · rw [← hψ.elementsMap_comp true, ← Category.assoc, ← Category.assoc]
      exact congrArg (· ≫ (ψ true).elementsMap) h₁
  · obtain ⟨p, hp⟩ : ∃ p, ∀ n, φ n ≫ (M n).elementsπ = p := by
      refine ⟨φ 0 ≫ (M 0).elementsπ, fun n ↦ ?_⟩
      induction n with
      | zero => rfl
      | succ n ih => rw [← ih, ← hφ n, Category.assoc, Hom.elementsMap_π]
    obtain ⟨x, hx, -⟩ := existsUnique_prod_elements φ p hp
    have hxσ : x ≫ σ.elementsMap = x := prod_elements_hom_ext fun n ↦ by
      rw [Category.assoc, Hom.elementsMap_comp_of_app (ω := (prodπ (N := M) (n + 1)).comp' (f n))
        (hσ n), ← Hom.elementsMap_comp_of_app (φ := prodπ (N := M) (n + 1)) (ψ := f n)
          fun _ ↦ rfl, ← Category.assoc, hx, hx, hφ]
    have hxι : x ≫ ι.elementsMap = x := prod_elements_hom_ext fun n ↦ by
      rw [Category.assoc, Hom.elementsMap_comp_of_app (ω := prodπ (N := M) n)
        (prodLift_π _ n)]
    obtain ⟨g, ⟨hg, -⟩, -⟩ := hψ.existsUnique_elements (x ≫ (ψ true).elementsMap) (fun _ ↦ x)
      fun c ↦ prod_elements_hom_ext fun e ↦ by
        rw [Category.assoc, Category.assoc, Hom.elementsMap_comp_of_app (prodLift_π _ e),
          Hom.elementsMap_comp_of_app (prodLift_π _ e)]
        cases c <;> cases e
        · exact hxσ.trans hxι.symm
        all_goals rfl
    refine ⟨g, fun n ↦ ?_⟩
    refine (congrArg (g ≫ ·) (Hom.elementsMap_comp_of_app (φ := r) (ψ := prodπ (N := M) n)
      (ω := s n) fun _ ↦ rfl)).symm.trans ?_
    rw [← Category.assoc, hg, hx]

end CategoryTheory.SimplicialCopresheaf
