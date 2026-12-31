/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CoherentTower.WeakLimit
public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.PrLSequence

import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.AdjointFunctorTheorem
import TauCeti.AlgebraicTopology.Quasicategory.CategoricalEquivalence.Presentable
import TauCeti.AlgebraicTopology.Quasicategory.FullyFaithful.SmallDetection
import TauCeti.AlgebraicTopology.Quasicategory.LocallySmall.Limit
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.Functors
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.Limits
import TauCeti.AlgebraicTopology.Quasicategory.SmallSpaces.Coyoneda

/-!
# Limits along right adjoints are colimits along left adjoints

Let `κ` be an uncountable regular cardinal, and let `L n : C n ⟶ C (n + 1)` be a sequence of
functors between `κ`-presentable quasicategories that preserve small colimits and `κ`-compact
objects, with right adjoints `R n : C (n + 1) ⟶ C n`. We show that the coherent limit of the tower
of the functors `R n` is `κ`-presentable, that its projections have left adjoints that preserve
`κ`-compact objects, and that these left adjoints exhibit it as the colimit of the sequence of the
functors `L n`.

Let `P` be the colimit. Its inclusions have right adjoints, which form a cone over the tower. For a
small quasicategory `K`, functors from `K` are right adjoints on a quasicategory of copresheaves.
Hence the universal property of `P` shows that functors `K ⟶ P` are cones over the tower, as are
functors from `K` to the coherent limit. We conclude since equivalences are detected by functors out
of small quasicategories.

## Main results

* `SSet.QCat.isWeakLimitAt_mate`: a colimit along left adjoints is a limit along right adjoints.
* `SSet.QCat.exists_isWeakColimitAt_omega`: the coherent limit is the colimit, in the
  two-dimensional sense and in the quasicategory `PrLCardinal κ`.

## References

* J. Lurie, *Higher Topos Theory*, Theorem 5.5.3.18 and Corollary 5.5.3.4.
* P. Scholze, *Geometry and Higher Category Theory*, Definition 3.13.
-/

public section

universe w v

open CategoryTheory Simplicial Bicategory

namespace SSet.QCat

variable {C : ℕ → QCat.{max (w + 1) v}} {L : ∀ n, C n ⟶ C (n + 1)} {R : ∀ n, C (n + 1) ⟶ C n}
  (adj : ∀ n, L n ⊣ R n)

/-- **Colimits along left adjoints are limits along right adjoints.** Consider a cocone of left
adjoint functors over a sequence of left adjoint functors, which is a weak colimit for cocones of
left adjoint functors to locally small quasicategories with small colimits. Then the cone of right
adjoints is a weak limit at every small quasicategory. -/
theorem isWeakLimitAt_mate {P : QCat.{max (w + 1) v}} [∀ n, IsLocallySmall.{w} (C n).obj]
    [∀ n, HasLimitsOfSize.{w, max (w + 1) v} (C n).obj] [IsLocallySmall.{w} P.obj]
    [HasLimitsOfSize.{w, max (w + 1) v} P.obj] {c : TowerCocone L P}
    (hc : ∀ (M : QCat.{max (w + 1) v})
        [IsLocallySmall.{w} M.obj] [HasColimitsOfSize.{w, max (w + 1) v} M.obj],
      c.IsWeakColimitAt fun X (f : X ⟶ M) ↦ IsLeftAdjoint f)
    {p : ∀ n, P ⟶ C n} (a : ∀ n, c.ι n ⊣ p n) (K : QCat.{max (w + 1) v})
    [Small.{w} (Σ n : ℕ, K.obj _⦋n⦌)] :
    (c.mate adj a).IsWeakLimitAt fun X (_ : K ⟶ X) ↦ True := by
  obtain ⟨E, y, _, _, _, hy⟩ := exists_isPrecompEquivalence_isRightAdjoint K
  have hcomp {X Y Z : QCat.{max (w + 1) v}} {f : X ⟶ Y} {g : Y ⟶ Z} (hf : IsRightAdjoint f)
      {l : Z ⟶ Y} (b : l ⊣ g) : IsRightAdjoint (f ≫ g) :=
    .mk (b.comp (Adjunction.ofIsRightAdjoint f))
  exact ((hc E).mate adj a).of_isPrecompEquivalence (fun n ↦ hy (C n)) (hy P)
    (fun n _ hf ↦ hcomp hf (adj n)) fun n _ hf ↦ hcomp hf (a n)

/-- The coherent limit of a tower of locally small quasicategories is locally small. -/
theorem isLocallySmall_omega (R : ∀ n, C (n + 1) ⟶ C n) [∀ n, IsLocallySmall.{w} (C n).obj] :
    IsLocallySmall.{w} (omega R).obj := by
  let D := SectionDiagram.omega (fun n ↦ (C n).obj) fun n ↦ (R n).hom
  have h₁ (i : ℕ) : Quasicategory (D.obj i) := (C i).property
  have h₂ (i : ℕ) : IsLocallySmall.{w} (D.obj i) := inferInstanceAs (IsLocallySmall.{w} (C i).obj)
  have h₃ : IsLocallySmall.{w} D.sections := D.isLocallySmall_sections.{w, max (w + 1) v}
  exact h₃

/-- A cone over a tower of locally small quasicategories which is a weak limit at small
quasicategories is equivalent to the coherent limit. -/
theorem isCategoricalEquivalence_of_isWeakLimitAt [∀ n, IsLocallySmall.{w} (C n).obj]
    {P : QCat.{max (w + 1) v}} [IsLocallySmall.{w} P.obj] {d : TowerCone R P}
    (hd : ∀ (K : QCat.{max (w + 1) v}) [Small.{w} (Σ n : ℕ, K.obj _⦋n⦌)],
      d.IsWeakLimitAt fun X (_ : K ⟶ X) ↦ True)
    {Φ : P ⟶ omega R} (hΦ : ((omegaCone R).precomp Φ).Equivalent d) :
    IsCategoricalEquivalence Φ :=
  have := isLocallySmall_omega R
  isCategoricalEquivalence_of_small.{w} Φ
    (fun K _ g ↦ (hd K).exists_iso_comp (isWeakLimitAt_omegaCone R K) hΦ g)
    fun K _ _ _ ⟨e⟩ ↦ (hd K).nonempty_iso_of_comp hΦ e

/-- The coherent limit along right adjoints is equivalent to the colimit along left adjoints. -/
private theorem exists_equivalence_omega {κ : Cardinal.{w}} (hκ : Cardinal.aleph0 < κ)
    (hκ' : κ.IsRegular) (hC : ∀ n, cardinalPresentableObjects.{w, max (w + 1) v} κ (C n))
    (hL : ∀ n, preservesColimitsAndCompactObjects.{w} κ (L n)) :
    ∃ (P : QCat.{max (w + 1) v}) (hP : cardinalPresentableObjects.{w, max (w + 1) v} κ P)
      (c : TowerCocone L P)
      (hc : ∀ n, preservesColimitsAndCompactObjects.{w} κ (c.ι n))
      (_ : ∀ (M : QCat.{max (w + 1) v})
        [IsLocallySmall.{w} M.obj] [HasColimitsOfSize.{w, max (w + 1) v} M.obj],
        c.IsWeakColimitAt fun X (f : X ⟶ M) ↦ IsLeftAdjoint f)
      (_ : IsSequentialColimit (fun n ↦ prLEdge (hC n) (hC (n + 1)) (L n) (hL n))
        fun n ↦ prLEdge (hC n) hP (c.ι n) (hc n)) (p : ∀ n, P ⟶ C n)
      (a : ∀ n, c.ι n ⊣ p n) (e : P ≌ omega R),
      ((omegaCone R).precomp e.hom).Equivalent (c.mate adj a) := by
  have hC' (n : ℕ) := (hC n).isPresentable
  have (n : ℕ) : IsLocallySmall.{w} (C n).obj := (hC' n).toIsAccessible.isLocallySmall
  obtain ⟨P, hP, c, hc, hcM, hcs⟩ := exists_isWeakColimitAt_isLeftAdjoint hκ hκ' hC hL
  have := hP.isPresentable
  have : IsLocallySmall.{w} P.obj := hP.isPresentable.toIsAccessible.isLocallySmall
  have hι (n : ℕ) : IsLeftAdjoint (c.ι n) :=
    (preservesSmallColimits_iff_isLeftAdjoint.{w, max (w + 1) v} _).1 (hc n).1
  let a (n : ℕ) := Adjunction.ofIsLeftAdjoint (c.ι n)
  obtain ⟨Φ, -, hΦ⟩ := (isWeakLimitAt_omegaCone R P).exists_lift (c.mate adj a) fun _ ↦ trivial
  have hΦ' : IsCategoricalEquivalence Φ :=
    isCategoricalEquivalence_of_isWeakLimitAt (isWeakLimitAt_mate adj hcM a) hΦ
  obtain ⟨e, rfl⟩ := (isCategoricalEquivalence_iff_exists_equivalence Φ).1 hΦ'
  exact ⟨P, hP, c, hc, hcM, hcs, _, a, e, hΦ⟩

/-- **The coherent limit along right adjoints is the colimit along left adjoints.** Let `L n` be a
sequence of functors between `κ`-presentable quasicategories that preserve small colimits and
`κ`-compact objects, with right adjoints `R n`. Then the coherent limit of the tower of the functors
`R n` is `κ`-presentable, and its projections have left adjoints that preserve `κ`-compact objects.
The left adjoints form a cocone over the sequence, whose cone of right adjoints is the limit cone,
and which is a colimit for cocones of left adjoint functors to locally small quasicategories with
small colimits. It is also a colimit in the quasicategory `PrLCardinal κ`. -/
theorem exists_isWeakColimitAt_omega {κ : Cardinal.{w}} (hκ : Cardinal.aleph0 < κ)
    (hκ' : κ.IsRegular) (hC : ∀ n, cardinalPresentableObjects.{w, max (w + 1) v} κ (C n))
    (hL : ∀ n, preservesColimitsAndCompactObjects.{w} κ (L n)) :
    ∃ (hω : cardinalPresentableObjects.{w, max (w + 1) v} κ (omega R)) (c : TowerCocone L (omega R))
      (a : ∀ n, c.ι n ⊣ omegaProj R n)
      (hc : ∀ n, preservesColimitsAndCompactObjects.{w} κ (c.ι n)),
      c.mate adj a = omegaCone R ∧
      (∀ (M : QCat.{max (w + 1) v})
        [IsLocallySmall.{w} M.obj] [HasColimitsOfSize.{w, max (w + 1) v} M.obj],
        c.IsWeakColimitAt fun X (f : X ⟶ M) ↦ IsLeftAdjoint f) ∧
      IsSequentialColimit (fun n ↦ prLEdge (hC n) (hC (n + 1)) (L n) (hL n))
        fun n ↦ prLEdge (hC n) hω (c.ι n) (hc n) := by
  obtain ⟨P, hP, c, hc, hcM, hcs, p, a, e, he⟩ := exists_equivalence_omega adj hκ hκ' hC hL
  have he' : IsCategoricalEquivalence e.hom :=
    (isCategoricalEquivalence_iff_exists_equivalence _).2 ⟨e, rfl⟩
  have hω : cardinalPresentableObjects.{w, max (w + 1) v} κ (omega R) := by
    have := hP.isPresentable
    have := hP.1
    have := he'.isPresentable.{w, max (w + 1) v}
    exact ⟨he'.isCardinalAccessible.{w, max (w + 1) v} κ, inferInstance⟩
  obtain ⟨b, hb⟩ := TowerCocone.exists_postcomp_equivalent_comate adj a e he
  have he'' := he'.preservesColimitsAndCompactObjects.{w, max (w + 1) v} (κ := κ)
  have hb' (n : ℕ) : preservesColimitsAndCompactObjects.{w} κ (c.ι n ≫ e.hom) :=
    MorphismProperty.comp_mem _ _ _ (hc n) he''
  refine ⟨hω, TowerCocone.comate adj (omegaCone R) b, b, hb', TowerCocone.comate_mate adj _ b,
    fun M _ _ ↦ (hcM M).postcomp e.isPrecompEquivalence_isLeftAdjoint hb, ?_⟩
  refine hcs.of_isEquivalence (fun _ ↦ .id _) (fun _ ↦ Edge.isEquivalence_id _)
    (prLEdge hP hω e.hom he'') (isEquivalence_prLEdge.{w, max (w + 1) v} hP hω he' he'')
    (fun n ↦ ?_) fun n ↦ ?_
  · rw [HomotopyCategory.homMk_id, HomotopyCategory.homMk_id]
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  · rw [HomotopyCategory.homMk_id]
    exact (homMk_prLEdge_comp _ hP _ (hc n) he'' (hb' n)).trans (Category.id_comp _).symm

end SSet.QCat

end
