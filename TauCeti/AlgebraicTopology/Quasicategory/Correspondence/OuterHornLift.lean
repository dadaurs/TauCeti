/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.OuterHornFill
public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.OuterHorn
public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.Quasicategory
public import TauCeti.AlgebraicTopology.Quasicategory.CategoricalFibration
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Equivalence

/-!
# Filling outer horns of correspondences

Let `q : D ⟶ S` be a categorical fibration and `(D, F)` a geometric setup. We show that a horn
`Λ[N + 2, 0]` of correspondences whose edge from `0` to `1` is a span `x ⟵ w ⟶ y` with
`q`-Cartesian first leg and invertible second leg can be filled over any given extension of its
image in `S` (`SSet.corr.exists_lift_horn_zero`).

The horn is a diagram on the chains of intervals in `{0, …, N + 2}` which omit an endpoint other
than `0`. We extend it to the edge from `[0, N + 2]` to `[1, N + 2]`, which belongs to the horn if
`N > 0` and is obtained by lifting an equivalence of `S` if `N = 0`. It is an equivalence, hence
`q`-coCartesian, so the diagram lifts to all intervals by `SSet.corr.exists_lift_outerHorn`.

## References

* C. Heyer, L. Mann, *6-Functor Formalisms and Smooth Representations*, Proposition 2.3.3.
-/

public section

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory

namespace SSet

namespace Subcomplex

variable {A B X Y : SSet.{u}}

/-- Maps on two simplicial sets embedded in `X` which agree on the intersection of the images glue
to a map on the union of the images. -/
lemma exists_desc_of_range_sup_eq (i : A ⟶ X) (j : B ⟶ X) [Mono i] [Mono j] {W : X.Subcomplex}
    (hW : range i ⊔ range j = W) (f : A ⟶ Y) (g : B ⟶ Y)
    (h : ∀ (n : SimplexCategoryᵒᵖ) (a : A.obj n) (b : B.obj n),
      i.app n a = j.app n b → f.app n a = g.app n b) :
    ∃ d : (W : SSet) ⟶ Y, lift i (le_sup_left.trans hW.le) ≫ d = f ∧
      lift j (le_sup_right.trans hW.le) ≫ d = g := by
  let e₁ : (range i : SSet) ≅ A := isoOfRangeEq (range i).ι i (Subfunctor.range_ι _)
  let e₂ : (range j : SSet) ≅ B := isoOfRangeEq (range j).ι j (Subfunctor.range_ι _)
  have h₁ : e₁.hom ≫ i = (range i).ι := isoOfRangeEq_hom_comp _ _ _
  have h₂ : e₂.hom ≫ j = (range j).ι := isoOfRangeEq_hom_comp _ _ _
  have sq : BicartSq (range i ⊓ range j) (range i) (range j) W := ⟨hW, rfl⟩
  have hw : homOfLE sq.le₁₂ ≫ e₁.hom ≫ f = homOfLE sq.le₁₃ ≫ e₂.hom ≫ g := by
    refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun s ↦ h n _ _ ?_)
    have h₁' := ConcreteCategory.congr_hom (congr_app h₁ n) ((homOfLE sq.le₁₂).app n s)
    have h₂' := ConcreteCategory.congr_hom (congr_app h₂ n) ((homOfLE sq.le₁₃).app n s)
    exact h₁'.trans h₂'.symm
  refine ⟨sq.isPushout.desc _ _ hw, ?_, ?_⟩
  · have : lift i (le_sup_left.trans hW.le) = e₁.inv ≫ homOfLE sq.le₂₄ := by
      rw [← cancel_mono W.ι, lift_ι, Category.assoc, homOfLE_ι, isoOfRangeEq_inv_comp]
    rw [this, Category.assoc, sq.isPushout.inl_desc, Iso.inv_hom_id_assoc]
  · have : lift j (le_sup_right.trans hW.le) = e₂.inv ≫ homOfLE sq.le₃₄ := by
      rw [← cancel_mono W.ι, lift_ι, Category.assoc, homOfLE_ι, isoOfRangeEq_inv_comp]
    rw [this, Category.assoc, sq.isPushout.inr_desc, Iso.inv_hom_id_assoc]

end Subcomplex

namespace corr

variable {D S : SSet.{u}} {F : Set (D _⦋1⦌)} {N : ℕ}

/-- The edge from `[0, N + 2]` to `[1, N + 2]`. -/
abbrev firstStep (N : ℕ) : Δ[1] ⟶ nerve (Index.{u} ⦋N + 2⦌) :=
  properIntervals.step (α := Fin (N + 3)) (Fin.zero_le 1) (Fin.le_last 1)

lemma hornSupport_sup_eq (N : ℕ) :
    properIntervals.hornSupport.{u} (0 : Fin (N + 3)) ⊔ Subcomplex.range (firstStep N) =
      outerHorn N := by
  apply le_antisymm
  · refine sup_le ?_ ?_
    · rintro ⟨⟨n⟩⟩ s ⟨r, hr, hs⟩ hm
      have hr' : r.val ≠ 0 := fun e ↦ hr (Fin.ext e)
      obtain ⟨_, ⟨i, rfl⟩, hi | hi⟩ := hm.1 r.val (by omega) (by omega)
      · exact (hs i).1 (Fin.ext hi)
      · exact (hs i).2 (Fin.ext hi)
    · rintro ⟨⟨n⟩⟩ _ ⟨t, rfl⟩ hm
      obtain ⟨_, ⟨i, rfl⟩, hi | hi⟩ := hm.2
      · have : (Index.lo (((firstStep.{u} N).app (op ⦋n⦌) t).obj i)) ≤ 1 := by
          change ((if _ then (0 : Fin (N + 3)) else 1 : Fin (N + 3)) : ℕ) ≤ 1
          split <;> simp
        exact absurd hi (not_lt.2 this)
      · exact absurd hi (lt_irrefl (N + 2))
  · rintro ⟨⟨n⟩⟩ s hs
    by_cases h : ∃ r : Fin (N + 3), r ≠ 0 ∧ ∀ i, properIntervals.supported {r}ᶜ (s.obj i)
    · exact .inl h
    right
    have h₁ : ∀ k, 1 ≤ k → k ≤ N + 2 → ∃ I ∈ Set.range s.obj, Index.lo I = k ∨ Index.hi I = k := by
      intro k hk hk'
      by_contra hc
      push Not at hc
      refine h ⟨⟨k, by omega⟩, fun e ↦ ?_, fun i ↦ ⟨fun e ↦ ?_, fun e ↦ ?_⟩⟩
      · have := congrArg Fin.val e
        simp at this
        omega
      · exact (hc _ ⟨i, rfl⟩).1 (congrArg Fin.val e)
      · exact (hc _ ⟨i, rfl⟩).2 (congrArg Fin.val e)
    have h₂ : ∀ i, Index.lo (s.obj i) ≤ 1 ∧ Index.hi (s.obj i) = N + 2 := by
      intro i
      have : ¬ (1 < Index.lo (s.obj i) ∨ Index.hi (s.obj i) < N + 2) :=
        fun h ↦ hs ⟨h₁, _, ⟨i, rfl⟩, h⟩
      have h' : Index.hi (s.obj i) ≤ N + 2 := Index.hi_le _
      omega
    let t : Fin (n + 1) →o Fin 2 :=
      ⟨fun i ↦ ⟨Index.lo (s.obj i), Nat.lt_succ_of_le (h₂ i).1⟩, fun i j h ↦
        (Index.le_iff.1 (s.monotone h)).1⟩
    refine ⟨stdSimplex.objEquiv.symm (SimplexCategory.mkHom t), ?_⟩
    apply nerve.ext_of_isThin
    funext i
    refine Index.ext ?_ (h₂ i).2.symm
    change ((if t i = 0 then (0 : Fin (N + 3)) else 1 : Fin (N + 3)) : ℕ) = Index.lo (s.obj i)
    have := (h₂ i).1
    split_ifs with h
    · exact (congrArg Fin.val h).symm
    · have : Index.lo (s.obj i) ≠ 0 := fun e ↦ h (Fin.ext e)
      simp
      omega

/-- The edge from `0` to `1` in the outer horn. -/
abbrev hornEdge (N : ℕ) : (Λ[N + 2, 0] : SSet.{u}) _⦋1⦌ :=
  horn.edge (N + 2) 0 0 1 (Fin.zero_le _) (by simp)

/-- The value of a horn of correspondences on the edge from `[0, 1]` to `[1, 1]`. -/
lemma comp_toTwistedArrow_eq_right (σ₀ : (Λ[N + 2, 0] : SSet.{u}) ⟶ corr D F)
    (s : Δ[1] ⟶ twistedArrow.obj (Λ[N + 2, 0] : SSet.{u}))
    (hs : s ≫ hornInclusion 0 =
      properIntervals.step (α := Fin (N + 3)) (Fin.zero_le 1) (le_refl 1)) :
    yonedaEquiv (s ≫ toTwistedArrow σ₀) = sndLeg (σ₀.app _ (hornEdge N)) := by
  rw [sndLeg, ← diagram_toTwistedArrow, comp_eq_diagram _ (hornEdge N) right s]
  rw [hs]
  refine nerve.hom_ext_of_preorder fun v ↦ ?_
  obtain ⟨v, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
  fin_cases v <;> rfl

/-- The value of a horn of correspondences on the edge from `[0, 1]` to `[0, 0]`. -/
lemma comp_toTwistedArrow_eq_left (σ₀ : (Λ[N + 2, 0] : SSet.{u}) ⟶ corr D F)
    (s : Δ[1] ⟶ twistedArrow.obj (Λ[N + 2, 0] : SSet.{u}))
    (hs : s ≫ hornInclusion 0 = yonedaEquiv.symm (nerve.edgeLE (firstPart_le_bottom (N := N)))) :
    yonedaEquiv (s ≫ toTwistedArrow σ₀) = fstLeg (σ₀.app _ (hornEdge N)) := by
  rw [fstLeg, ← diagram_toTwistedArrow, comp_eq_diagram _ (hornEdge N) left s]
  rw [hs]
  refine nerve.hom_ext_of_preorder fun v ↦ ?_
  obtain ⟨v, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
  fin_cases v <;> rfl

lemma edgeLE_eq_firstStep :
    nerve.edgeLE (total_le_upperPart.{u} (N := N)) = yonedaEquiv (firstStep N) :=
  ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _)

private lemma δ_one_yonedaEquiv {X : SSet.{u}} (g : Δ[1] ⟶ X) :
    X.δ 1 (yonedaEquiv g) = g.app _ (stdSimplex.obj₀Equiv.symm 0) := by
  rw [← stdSimplex.yonedaEquiv_δ_comp, yonedaEquiv_comp]
  congr 1
  exact stdSimplex.ext _ _ fun i ↦ by fin_cases i; rfl

private lemma app_const_app {K X Y : SSet.{u}} (z : X _⦋0⦌) (g : X ⟶ Y) {n : SimplexCategoryᵒᵖ}
    (y : K.obj n) : g.app n ((const z).app n y) = (const (g.app _ z)).app n y :=
  ConcreteCategory.congr_hom (congr_app (const_comp (X := K) z g) n) y

instance : Mono (firstStep.{u} N) := by
  rw [NatTrans.mono_iff_mono_app]
  rintro ⟨⟨n⟩⟩
  rw [mono_iff_injective]
  intro y y' h
  refine stdSimplex.ext _ _ fun i ↦ ?_
  change y.down.toOrderHom i = y'.down.toOrderHom i
  have : ((if y.down.toOrderHom i = 0 then (0 : Fin (N + 3)) else 1 : Fin (N + 3)) : ℕ) =
      ((if y'.down.toOrderHom i = 0 then (0 : Fin (N + 3)) else 1 : Fin (N + 3)) : ℕ) :=
    congrArg (fun s : (nerve (Index.{u} ⦋N + 2⦌)) _⦋n⦌ ↦ Index.lo (s.obj i)) h
  generalize y.down.toOrderHom i = c at this ⊢
  generalize y'.down.toOrderHom i = c' at this ⊢
  fin_cases c <;> fin_cases c' <;> first | rfl | simp at this

/-- Extend a horn of correspondences to the edge from `[0, N + 2]` to `[1, N + 2]`. -/
lemma exists_firstStep [Quasicategory D] (q : D ⟶ S) [CategoricalFibration q]
    (σ₀ : (Λ[N + 2, 0] : SSet.{u}) ⟶ corr D F) (b : shape.obj ⦋N + 2⦌ ⟶ S)
    (hb : toTwistedArrow σ₀ ≫ q = hornInclusion 0 ≫ b)
    (hbe : (Edge.mk' (yonedaEquiv (firstStep N ≫ b))).IsEquivalence)
    (h₂ : (Edge.mk' (sndLeg (σ₀.app _ (hornEdge N)))).IsEquivalence) :
    ∃ e : Δ[1] ⟶ D, e ≫ q = firstStep N ≫ b ∧ (Edge.mk' (yonedaEquiv e)).IsEquivalence ∧
      ∀ (n : SimplexCategoryᵒᵖ) (x : (twistedArrow.obj (Λ[N + 2, 0] : SSet.{u})).obj n)
        (y : (Δ[1] : SSet.{u}).obj n), (hornInclusion 0).app n x = (firstStep N).app n y →
          (toTwistedArrow σ₀).app n x = e.app n y := by
  have hu := (range_hornInclusion.{u} (0 : Fin (N + 3))).ge
  have hmono : Mono (Y := nerve (properIntervals.Poset (Fin (N + 3)))) (hornInclusion.{u} 0) :=
    inferInstanceAs (Mono (hornInclusion.{u} 0))
  have H := (isAdmissible_toTwistedArrow σ₀).valid
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have hm : ComposableArrows.mk₀ (total.{u} 0) ∈
        (Subcomplex.range (hornInclusion.{u} (0 : Fin 3))).obj (op ⦋0⦌) :=
      hu _ ⟨1, by decide, fun _ ↦ ⟨show (0 : Fin 3) ≠ 1 by decide, show (2 : Fin 3) ≠ 1 by decide⟩⟩
    obtain ⟨z, hz⟩ := hm
    have hz' : (hornInclusion.{u} (0 : Fin 3)).app _ z =
        (firstStep 0).app _ (stdSimplex.obj₀Equiv.symm 0) := hz.trans (ComposableArrows.ext₀ rfl)
    have hsrc : S.δ 1 (yonedaEquiv (firstStep 0 ≫ b)) = q.app _ ((toTwistedArrow σ₀).app _ z) := by
      refine Eq.trans ?_ (ConcreteCategory.congr_hom (congr_app hb (op ⦋0⦌)) z).symm
      refine Eq.trans ?_ (congrArg (b.app _) hz').symm
      exact δ_one_yonedaEquiv _
    obtain ⟨x₁, e', he', heq⟩ := CategoricalFibration.exists_isEquivalence_lift (p := q)
      ((toTwistedArrow σ₀).app _ z) ((Edge.mk' (yonedaEquiv (firstStep 0 ≫ b))).ofEq hsrc rfl)
      ((Edge.isEquivalence_ofEq_iff _ _).2 hbe)
    refine ⟨yonedaEquiv.symm e'.edge, ?_, ?_, fun n x y h ↦ ?_⟩
    · apply yonedaEquiv.injective
      rw [yonedaEquiv_comp, Equiv.apply_symm_apply, heq]
      rfl
    · exact (Edge.isEquivalence_iff_of_edge_eq
        (by rw [Edge.mk'_edge, Equiv.apply_symm_apply])).2 he'
    · -- A chain in the horn cannot contain `[1, 2]`.
      have hy : y = (const (stdSimplex.obj₀Equiv.symm 0) : Δ[1] ⟶ Δ[1]).app n y := by
        obtain ⟨r, hr, hs⟩ := (range_hornInclusion.{u} (0 : Fin 3)).le n ⟨x, h⟩
        refine stdSimplex.ext _ _ fun i ↦ ?_
        have h₁ : (if y.down.toOrderHom i = 0 then (0 : Fin 3) else 1) ≠ r := (hs i).1
        have h₂ : (2 : Fin 3) ≠ r := (hs i).2
        change y.down.toOrderHom i = 0
        by_contra h₀
        rw [ite_eq_right h₀] at h₁
        have h₃ : r.val ≠ 0 := fun e ↦ hr (Fin.ext e)
        have h₄ : r.val ≠ 1 := fun e ↦ h₁ (Fin.ext e.symm)
        have h₅ : r.val ≠ 2 := fun e ↦ h₂ (Fin.ext e.symm)
        omega
      have hx : x = (const z : Δ[1] ⟶ _).app n y := by
        apply (mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app _).1 hmono n)
        refine h.trans ((congrArg _ hy).trans ?_)
        refine (app_const_app _ _ y).trans (Eq.trans ?_ (app_const_app _ _ y).symm)
        exact congrArg (fun v ↦ (const v : Δ[1] ⟶ _).app n y) hz'.symm
      rw [hx, hy]
      refine (app_const_app _ _ y).trans (Eq.trans ?_ (app_const_app _ _ y).symm)
      refine congrArg (fun v ↦ (const v : Δ[1] ⟶ _).app n y) ?_
      rw [← δ_one_yonedaEquiv, Equiv.apply_symm_apply, e'.src_eq]
  · obtain ⟨r, hr⟩ : ∃ r : Fin (N + 3), r.val = 2 := ⟨⟨2, by omega⟩, rfl⟩
    have h1 : ((1 : Fin (N + 3)) : ℕ) = 1 := rfl
    have hr₀ : r ≠ 0 := fun e ↦ by simp [e] at hr
    have hr₁ : 1 ≠ r := fun e ↦ by rw [← e] at hr; omega
    have hrl : Fin.last (N + 2) ≠ r := fun e ↦ by rw [← e, Fin.val_last] at hr; omega
    obtain ⟨t, ht⟩ := (Subcomplex.exists_comp_eq_iff_range_le _ _).mpr
      ((properIntervals.range_step_le_hornSupport_of_ne.{u} (Fin.zero_le 1) (le_refl 1) hr₀
        hr₀.symm hr₁ hr₁).trans hu)
    obtain ⟨t', ht'⟩ := (Subcomplex.exists_comp_eq_iff_range_le _ _).mpr
      ((properIntervals.range_step_le_hornSupport_of_ne.{u} (Fin.zero_le 1) (Fin.le_last 1) hr₀
        hr₀.symm hr₁ hrl).trans hu)
    refine ⟨t' ≫ toTwistedArrow σ₀, ?_, ?_, fun n x y h ↦ ?_⟩
    · rw [Category.assoc, hb, ← Category.assoc]
      exact congrArg (· ≫ b) ht'
    · refine H.isEquivalence_of_isEquivalence hu (Fin.le_last 1) hr₀ hr₁ hrl ht ht' ?_
      rwa [comp_toTwistedArrow_eq_right σ₀ t ht]
    · have : x = t'.app n y := by
        apply (mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app _).1 hmono n)
        exact h.trans (ConcreteCategory.congr_hom (congr_app ht' n) y).symm
      rw [this]
      rfl

/-- **Outer horns of correspondences.** Let `q` be a categorical fibration, and `σ₀` a horn
`Λ[N + 2, 0]` of correspondences whose edge from `0` to `1` is a span with `q`-Cartesian first leg
and invertible second leg. Every extension to all intervals of the diagram given by `σ₀` in the base
of `q` which inverts the edge from `[0, N + 2]` to `[1, N + 2]` lifts to a simplex of correspondences
extending `σ₀`. -/
theorem exists_lift_horn_zero [Quasicategory D] [Quasicategory S] (hF : IsGeometricSetup D F)
    (q : D ⟶ S) [CategoricalFibration q] (σ₀ : (Λ[N + 2, 0] : SSet.{u}) ⟶ corr D F)
    (b : shape.obj ⦋N + 2⦌ ⟶ S) (hb : toTwistedArrow σ₀ ≫ q = hornInclusion 0 ≫ b)
    (hbe : (Edge.mk' (yonedaEquiv (firstStep N ≫ b))).IsEquivalence)
    (h₁ : (Edge.mk' (fstLeg (σ₀.app _ (hornEdge N)))).IsCartesian q)
    (h₂ : (Edge.mk' (sndLeg (σ₀.app _ (hornEdge N)))).IsEquivalence) :
    ∃ σ : Δ[N + 2] ⟶ corr D F, Λ[N + 2, 0].ι ≫ σ = σ₀ ∧ (yonedaEquiv σ).val ≫ q = b := by
  have hu := (range_hornInclusion.{u} (0 : Fin (N + 3))).ge
  have hmono : Mono (Y := nerve (Index.{u} ⦋N + 2⦌)) (hornInclusion.{u} 0) :=
    inferInstanceAs (Mono (hornInclusion.{u} 0))
  have H := (isAdmissible_toTwistedArrow σ₀).valid
  obtain ⟨e, heq, he, hcompat⟩ := exists_firstStep q σ₀ b hb hbe h₂
  have hW : Subcomplex.range (Y := nerve (Index.{u} ⦋N + 2⦌)) (hornInclusion.{u} 0) ⊔
      Subcomplex.range (firstStep.{u} N) = outerHorn N := by
    rw [← hornSupport_sup_eq]
    exact congrArg (· ⊔ _) (range_hornInclusion _)
  obtain ⟨a, ha, ha'⟩ := Subcomplex.exists_desc_of_range_sup_eq _ _ hW _ _ hcompat
  have hr₀ : Fin.last (N + 2) ≠ 0 := by simp [Fin.ext_iff]
  have hr₁ : 1 ≠ Fin.last (N + 2) := by simp [Fin.ext_iff]
  have hab : a ≫ q = (outerHorn N).ι ≫ b := by
    refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun s ↦ ?_)
    obtain ⟨s, hs⟩ := s
    obtain ⟨x, rfl⟩ | ⟨y, rfl⟩ := hW.ge n hs
    · exact (congrArg (q.app n) (ConcreteCategory.congr_hom (congr_app ha n) x)).trans
        (ConcreteCategory.congr_hom (congr_app hb n) x)
    · exact (congrArg (q.app n) (ConcreteCategory.congr_hom (congr_app ha' n) y)).trans
        (ConcreteCategory.congr_hom (congr_app heq n) y)
  -- The coCartesian and Cartesian edges.
  have h₀' : (Edge.mk' (a.app _ ⟨_, firstEdge_mem⟩)).IsCoCartesian q := by
    refine Edge.IsEquivalence.isCoCartesian ?_ q
    refine (Edge.isEquivalence_iff_of_edge_eq (e' := Edge.mk' (yonedaEquiv e)) ?_).2 he
    rw [Edge.mk'_edge, Edge.mk'_edge, ← ha', yonedaEquiv_comp]
    exact congrArg (a.app _) (Subtype.ext edgeLE_eq_firstStep)
  have h₁' : (Edge.mk' (a.app _ ⟨_, lastEdge_mem⟩)).IsCartesian q := by
    have hr : Subcomplex.range (yonedaEquiv.symm
        (nerve.edgeLE (firstPart_le_bottom.{u} (N := N)))) ≤
          properIntervals.hornSupport (0 : Fin (N + 3)) := by
      rintro ⟨⟨n⟩⟩ _ ⟨s, rfl⟩
      have key (j : Fin 2) : properIntervals.supported (α := Fin (N + 3)) {Fin.last (N + 2)}ᶜ
          ((nerve.edgeLE (firstPart_le_bottom.{u} (N := N))).obj j) := by
        fin_cases j
        · exact ⟨hr₀.symm, hr₁⟩
        · exact ⟨hr₀.symm, hr₀.symm⟩
      exact ⟨Fin.last (N + 2), hr₀, fun i ↦ key (s.down.toOrderHom i)⟩
    obtain ⟨t, ht⟩ := (Subcomplex.exists_comp_eq_iff_range_le _ _).mpr (hr.trans hu)
    have : a.app _ ⟨_, lastEdge_mem⟩ = fstLeg (σ₀.app _ (hornEdge N)) := by
      rw [← comp_toTwistedArrow_eq_left σ₀ t ht, ← ha, ← Category.assoc, yonedaEquiv_comp]
      refine congrArg (a.app _) (Subtype.ext ?_)
      exact ((yonedaEquiv_comp _ _).trans ((congrArg yonedaEquiv ht).trans
        (Equiv.apply_symm_apply _ _))).symm
    rwa [this]
  obtain ⟨l, hl, hlq⟩ := exists_lift_outerHorn q a b hab h₀' h₁'
  have hul : hornInclusion 0 ≫ l = toTwistedArrow σ₀ := by
    rw [← ha, ← hl, ← Category.assoc]
    rfl
  have hel : firstStep N ≫ l = e := by
    rw [← ha', ← hl, ← Category.assoc]
    rfl
  obtain ⟨t, ht⟩ := (Subcomplex.exists_comp_eq_iff_range_le _ _).mpr
    ((properIntervals.range_step_le_hornSupport_of_ne.{u} (Fin.zero_le 1) (le_refl 1) hr₀
      hr₀.symm hr₁ hr₁).trans hu)
  have htl : properIntervals.step (α := Fin (N + 3)) (Fin.zero_le 1) (le_refl 1) ≫ l =
      t ≫ toTwistedArrow σ₀ := by
    rw [← hul]
    exact (congrArg (· ≫ l) ht.symm).trans (Category.assoc _ _ _)
  obtain ⟨hm, hc⟩ := H.mem_and_cartesian hF hu hul
    (by rwa [htl, comp_toTwistedArrow_eq_right σ₀ t ht]) (hel ▸ he)
  have hs : IsSimplex F l := isSimplex_of_cartesian hm hc
  refine ⟨ofTwistedArrow _ hs.isAdmissible, ?_, ?_⟩
  · refine (homEquiv _ _ _).injective (Subtype.ext ?_)
    change toTwistedArrow _ = toTwistedArrow _
    rw [toTwistedArrow_precomp, toTwistedArrow_ofTwistedArrow, ← hul]
    exact (hornInclusion_comp l).symm
  · refine Eq.trans ?_ hlq
    congr 1
    refine (diagram_twistedArrowIso_hom_comp l _).trans ?_
    have : stdSimplex.objEquiv (yonedaEquiv (𝟙 (Δ[N + 2] : SSet.{u}))) = 𝟙 _ :=
      stdSimplex.objEquiv_yonedaEquiv_id _
    exact (congrArg (fun θ ↦ shape.map θ ≫ l) this).trans
      ((congrArg (· ≫ l) (shape.map_id _)).trans (Category.id_comp _))

end corr

end SSet
