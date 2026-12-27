/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardCompletelyFlat
public import TauCeti.RingTheory.Prismatic.NygaardSuccessor

/-!
# Inductive detection of the divided images

For Bhatt–Scholze, Proposition 12.8 (4), detection at a given index
only needs agreement with the transported ideal at that index.
Starting at the unit ideal we obtain the entire image criterion
without lower bound hypotheses on the transported grades or their
ambient quotients. The comparison of the proposed steps is still
required, as is separatedness of the ambient quotients by those steps.
-/

public noncomputable section

open CategoryTheory DerivedCategory Ideal

universe w w' v v' u

namespace TauCeti.Prismatic.Nygaard

variable {A B : Type u} [CommRing A] [CommRing B]

variable [HasDerivedCategory.{w} (ModuleCat.{u} A)] [HasDerivedCategory.{w'} (ModuleCat.{u} B)]
  {I : Ideal A} {J : Ideal B} (hI : I.FG) (hJ : J.FG) (f : A →+* B)
  (hred : ∀ m : ℕ, FaithfulReduction f (I ^ m) (J ^ m))
  {φ : A →+* A} {ψ : B →+* B} {d : A} {b : B}
  (a : FrobeniusTransport (transportH0 (derivedCompletedBaseChange J hJ f)) φ ψ d b)
  (hd : IsRegular d) (hb : IsRegular b)
  (i : ℕ) (hi : transportIdeal (derivedCompletedBaseChange J hJ f) a.unit
    (fil φ (span {d}) i) = fil ψ (span {b}) i)
  (C : Submodule A (twist φ (A ⧸ span {d})))
  (D : Submodule B (twist ψ (B ⧸ span {b}))) (e : StepComparison a hd C D)
  (hsep : IsHausdorff I (twist φ (A ⧸ span {d}) ⧸ C))

local notation "G" => transportH0 (derivedCompletedBaseChange J hJ f)

variable [HasDerivedCategory.{v} (ModuleCat.{u} (A ⧸ I))]
  [HasDerivedCategory.{v'} (ModuleCat.{u} (B ⧸ J))]

include hI hred hi e hsep in
/-- Test the image at one index assuming agreement of the ideals at that index. -/
theorem range_gradeToTwist_iff_of_step
    (hg : IsDerivedComplete I (gr φ (span {d}) i)) (hc : IsDerivedComplete I C) :
    (gradeToTwist φ hd i).hom.range = C ↔ (gradeToTwist ψ hb i).hom.range = D := by
  have red := hred 1
  rw [pow_one, pow_one] at red
  let _ := red.alg
  have := red.flat
  have hr := a.range_grade_of_step hd hb i hi
  have aux (hle : (gradeToTwist φ hd i).hom.range ≤ C) :
      (gradeToTwist φ hd i).hom.range = C ↔ (gradeToTwist ψ hb i).hom.range = D := by
    rw [range_gradeToTwist_iff_completed hI hJ f red.comm a hd i C D e hg hc hle, ← hr]
    exact SetLike.coe_injective.eq_iff
  refine ⟨fun h ↦ (aux h.le).mp h, fun h ↦ (aux ?_).mpr h⟩
  let _ : ∀ m : ℕ, Algebra (A ⧸ I ^ m) (B ⧸ J ^ m) := fun m ↦ (hred m).alg
  let _ : ∀ m : ℕ, Module.FaithfullyFlat (A ⧸ I ^ m) (B ⧸ J ^ m) :=
    fun m ↦ (hred m).flat
  apply range_le_of_completed_range_le hJ f _ (fun m ↦ (hred m).comm) _ hsep
  rintro _ ⟨x, rfl⟩
  have hx : a.modEquiv hd ((G).map (gradeToTwist φ hd i) x) ∈ (D : Set _) := by
    rw [← h, hr]
    exact ⟨x, rfl⟩
  rw [← e.range] at hx
  obtain ⟨y, hy⟩ := hx
  exact ⟨y, (a.modEquiv hd).injective hy⟩

include hI hred in
/-- At every index one may check goodness on either side, even if the
choice of side varies with the index. The resulting equalities determine
both systems of images and all the transported ideals. -/
theorem grade_and_fil_of_cover
    (S : ℕ → Submodule A (twist φ (A ⧸ span {d})))
    (T : ℕ → Submodule B (twist ψ (B ⧸ span {b})))
    (E : ∀ n, StepComparison a hd (S n) (T n))
    (hs : ∀ n, IsHausdorff I (twist φ (A ⧸ span {d}) ⧸ S n))
    (hg : ∀ n, IsDerivedComplete I (gr φ (span {d}) n))
    (hc : ∀ n, IsDerivedComplete I (S n))
    (h : ∀ n, (gradeToTwist φ hd n).hom.range = S n ∨ (gradeToTwist ψ hb n).hom.range = T n)
    (n : ℕ) :
    transportIdeal (derivedCompletedBaseChange J hJ f) a.unit
        (fil φ (span {d}) n) = fil ψ (span {b}) n ∧
      (gradeToTwist φ hd n).hom.range = S n ∧ (gradeToTwist ψ hb n).hom.range = T n := by
  have step (k : ℕ) (hk : transportIdeal (derivedCompletedBaseChange J hJ f) a.unit
      (fil φ (span {d}) k) = fil ψ (span {b}) k) :
      (gradeToTwist φ hd k).hom.range = S k ∧ (gradeToTwist ψ hb k).hom.range = T k := by
    have he := range_gradeToTwist_iff_of_step hI hJ f hred a hd hb k hk (S k) (T k)
      (E k) (hs k) (hg k) (hc k)
    exact (h k).elim (fun l ↦ ⟨l, he.mp l⟩) (fun r ↦ ⟨he.mpr r, r⟩)
  induction n with
  | zero =>
    have h₀ : transportIdeal (derivedCompletedBaseChange J hJ f) a.unit
        (fil φ (span {d}) 0) = fil ψ (span {b}) 0 := by
      rw [fil_zero, fil_zero, transportIdeal_top]
    exact ⟨h₀, step 0 h₀⟩
  | succ n ih =>
    have hn := a.eq_fil_succ_of_step hd hb n ih.1 (E n) ih.2.1
    exact ⟨hn, step (n + 1) hn⟩

end TauCeti.Prismatic.Nygaard

namespace TauCeti.Prism.Hom

open Prismatic.Nygaard

variable {p : ℕ} [Fact p.Prime] {A B : Type u} [CommRing A] [CommRing B]
  [DeltaRing p A] [DeltaRing p B] {P : Prism p A} {Q : Prism p B}
  [HasDerivedCategory.{w} (ModuleCat.{u} A)] [HasDerivedCategory.{w'} (ModuleCat.{u} B)]
  [HasDerivedCategory.{v} (ModuleCat.{u} (A ⧸ (span {(p : A)} ⊔ P.ideal)))]
  [HasDerivedCategory.{v'} (ModuleCat.{u} (B ⧸ (span {(p : B)} ⊔ Q.ideal)))]
  (f : Hom P Q) (d : P.Orientation)
  [IsIso ((homologyFunctor (ModuleCat B) 0).map f.completedFrobenius)]

local notation "I" => (span (singleton (p : A)) ⊔ P.ideal)
local notation "J" => (span (singleton (p : B)) ⊔ Q.ideal)
local notation "φ" => DeltaRing.frobenius p A
local notation "ψ" => DeltaRing.frobenius p B

open TauCeti.DerivedDeRham

omit [HasDerivedCategory (ModuleCat A)] [HasDerivedCategory (ModuleCat B)]
  [HasDerivedCategory (ModuleCat (A ⧸ I))] [HasDerivedCategory (ModuleCat (B ⧸ J))]
  [IsIso ((homologyFunctor (ModuleCat B) 0).map f.completedFrobenius)] in
theorem map_completionIdeal : Ideal.map f.toRingHom I = J := by
  rw [Ideal.map_sup, f.map_ideal_eq, Ideal.map_span, Set.image_singleton, map_natCast]

/-- Detect the whole system of images along a completely faithfully
flat prism map, with compatible steps having separated ambient quotients.
No Tor estimates for the divided images enter the hypotheses. -/
theorem all_grade_images_iff
    (hf : IsCompletelyFaithfullyFlatModule A I
      ((ModuleCat.restrictScalars f.toRingHom).obj (.of B B)))
    {C : ℕ → Submodule A (twist φ (A ⧸ span {d.gen}))}
    {D : ℕ → Submodule B (twist ψ (B ⧸ span {(d.map f).gen}))}
    (e : ∀ i, StepComparison (f.nygaardTransport d) d.isRegular (C i) (D i))
    (hc : ∀ i, IsDerivedComplete I (C i))
    (hs : ∀ i, IsHausdorff I (twist φ (A ⧸ span {d.gen}) ⧸ C i)) :
    (∀ i, (gradeToTwist φ d.isRegular i).hom.range = C i) ↔
      ∀ i, (gradeToTwist ψ (d.map f).isRegular i).hom.range = D i := by
  have hg (n : ℕ) : IsDerivedComplete I (gr φ (span {d.gen}) n) := by
    rw [← d.ideal_eq]
    exact P.isDerivedComplete_nygaard_gr n
  have h := grade_and_fil_of_cover ((Submodule.fg_span_singleton _).sup P.fg_ideal)
    ((Submodule.fg_span_singleton _).sup Q.fg_ideal) f.toRingHom
    (FaithfulReduction.of_complete hf f.map_completionIdeal) (f.nygaardTransport d)
    d.isRegular (d.map f).isRegular C D e hs hg hc
  exact ⟨fun l i ↦ (h (fun n ↦ Or.inl (l n)) i).2.2,
    fun r i ↦ (h (fun n ↦ Or.inr (r n)) i).2.1⟩

end TauCeti.Prism.Hom
