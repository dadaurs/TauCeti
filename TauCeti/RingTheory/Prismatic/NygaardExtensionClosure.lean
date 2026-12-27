/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardDerivedMap
public import TauCeti.RingTheory.Prismatic.NygaardBoundedClosure
public import TauCeti.RingTheory.Prismatic.NygaardPrismBaseChange

/-!
# Closure of extended Nygaard ideals

Under the completed comparison hypotheses of Bhatt–Scholze, Proposition
12.8 (3), the source ideal generates the target ideal modulo every power
of the ideal of completion. Boundedness of the target prism then gives
an equality with the closure of the extended ideal.
-/

public noncomputable section

open CategoryTheory DerivedCategory Ideal

universe w w' u

namespace TauCeti.Prismatic.Nygaard

variable {A B : Type u} [CommRing A] [CommRing B]
  [HasDerivedCategory.{w} (ModuleCat.{u} A)] [HasDerivedCategory.{w'} (ModuleCat.{u} B)]
  {f : A →+* B} {I : Ideal B} (hI : I.FG) (hB : IsDerivedComplete I B)

local notation "S" => singleFunctor (ModuleCat B) 0
local notation "R" => ModuleCat.restrictScalars f
local notation "T" => derivedCompletedBaseChange I hI f

/-- A quotient killing the extended ideal also kills the image of the
derived completed tensor, provided the quotient is derived complete. -/
theorem completed_subtype_mkQ {K : Ideal A} {P : Ideal B} (hp : K.map f ≤ P)
    (hP : IsDerivedComplete I (B ⧸ P)) :
    (transport T).map (ModuleCat.ofHom K.subtype) ≫
      (derivedCompletedBaseChangeUnitIso I hI f hB).hom ≫
        (S).map (ModuleCat.ofHom P.mkQ) = 0 := by
  have hk : ModuleCat.ofHom K.subtype ≫ Functor.LaxMonoidal.ε (R) ≫
      (R).map (ModuleCat.ofHom P.mkQ) = 0 := by
    ext x
    change Ideal.Quotient.mk P (Functor.LaxMonoidal.ε (R) (x : A)) = 0
    rw [ModuleCat.restrictScalars_η]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hp (Ideal.mem_map_of_mem f x.property))
  rw [← derivedCompletedLift_unit, derivedCompletedLift_post _ _ _ _
    (Y' := ModuleCat.of B (B ⧸ P)) hP, Functor.comp_map, derivedCompletedLift_pre, hk]
  apply (derivedCompletedHomEquiv f hI _ (derivedComplete_singleFunctor_iff.mpr hP)).injective
  rw [derivedCompletedHomEquiv_lift, derivedCompletedHomEquiv_apply, Adjunction.homEquiv_unit]
  simp

variable {φ : A →+* A} {ψ : B →+* B} (hf : f.comp φ = ψ.comp f) (hψ : I ≤ I.comap ψ)
  [hF : IsIso ((homologyFunctor (ModuleCat B) 0).map
    (completedRelativeFrobenius hf hI hB hψ))]
  {d : A} (hd : IsRegular d) (hb : IsRegular (f d))
  (C : ℕ → Submodule A (twist φ (A ⧸ span {d})))
  (hC : ∀ i, (gradeToTwist φ hd i).hom.range = C i)
  (hc : ∀ i, ((transport (derivedCompletedBaseChange I hI f)).obj (.of A (C i))).IsGE 0)
  (hq : ∀ i, ((transport (derivedCompletedBaseChange I hI f)).obj
    (.of A (twist φ (A ⧸ span {d}) ⧸ C i))).IsGE 0)

local notation "E" => completedFilIso hd C hC f I hI
  (canonicalFrobeniusTransport hf hI hB hψ d) hb hc hq hB

include hF hC hc hq hb in
/-- Among ideals with derived complete quotient, the target Nygaard ideal
is the smallest one containing the extension of the source step. -/
theorem fil_le_of_map_le {P : Ideal B} (hP : IsDerivedComplete I (B ⧸ P)) (i : ℕ)
    (hp : (fil φ (span {d}) i).map f ≤ P) : fil ψ (span {f d}) i ≤ P := by
  have hz : ModuleCat.ofHom (fil ψ (span {f d}) i).subtype ≫ ModuleCat.ofHom P.mkQ = 0 := by
    apply (S).map_injective
    apply (cancel_epi (E i).hom).mp
    rw [Functor.map_comp, Functor.map_zero, Limits.comp_zero, ← Category.assoc,
      completedFilIso_subtype, Category.assoc, completed_subtype_mkQ hI hB hp hP]
  intro x hx
  exact Ideal.Quotient.eq_zero_iff_mem.mp (DFunLike.congr_fun
    (congrArg ModuleCat.Hom.hom hz) ⟨x, hx⟩)

include hF hC hc hq hb in
/-- Equality of images in each ordinary power quotient. -/
theorem map_fil_sup_pow (i r : ℕ) :
    (fil φ (span {d}) i).map f ⊔ I ^ r = fil ψ (span {f d}) i ⊔ I ^ r := by
  refine le_antisymm (sup_le_sup_right (Ideal.map_le_iff_le_comap.mpr
    (fil_le_comap_fil hf (map_span_le f d) i)) _) (sup_le ?_ le_sup_right)
  refine fil_le_of_map_le hI hB hf hψ hd hb C hC hc hq ?_ i le_sup_left
  apply IsDerivedComplete.of_pow_smul_eq_bot (k := r)
  rw [← Submodule.le_annihilator_iff, Submodule.annihilator_top]
  refine fun x hx ↦ Module.mem_annihilator.mpr fun y ↦ ?_
  change Ideal.Quotient.mk _ x * y = 0
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Submodule.mem_sup_right hx), zero_mul]

end TauCeti.Prismatic.Nygaard

namespace TauCeti.Prism

open Prismatic.Nygaard

variable {p : ℕ} [Fact p.Prime] {A B : Type u} [CommRing A] [CommRing B]
  [DeltaRing p A] [DeltaRing p B] {P : Prism p A} {Q : Prism p B}
  (f : Hom P Q) (d : P.Orientation)
  [HasDerivedCategory.{w} (ModuleCat.{u} A)] [HasDerivedCategory.{w'} (ModuleCat.{u} B)]
  [hF : IsIso ((homologyFunctor (ModuleCat B) 0).map f.completedFrobenius)]
  (C : ℕ → Submodule A (twist (DeltaRing.frobenius p A) (A ⧸ span {d.gen})))
  (hC : ∀ i, (gradeToTwist (DeltaRing.frobenius p A) d.isRegular i).hom.range = C i)
  (hc : ∀ i, ((transport f.completedExtension).obj (.of A (C i))).IsGE 0)
  (hq : ∀ i, ((transport f.completedExtension).obj (.of A
    (twist (DeltaRing.frobenius p A) (A ⧸ span {d.gen}) ⧸ C i))).IsGE 0)

include hF hC hc hq in
/-- For a bounded target the Nygaard filtration is the prismatic closure
of the ideal generated by the image of the source filtration. -/
theorem Hom.iInf_map_nygaard_sup_pow (hQ : Q.IsBounded) (i : ℕ) :
    (⨅ n : ℕ, (fil (DeltaRing.frobenius p A) P.ideal i).map f.toRingHom ⊔
      (span {(p : B)} ⊔ Q.ideal) ^ n) = fil (DeltaRing.frobenius p B) Q.ideal i := by
  refine Eq.trans ?_ ((d.map f).iInf_nygaard_sup_pow hQ i)
  apply iInf_congr
  intro n
  rw [d.ideal_eq]
  conv_rhs => lhs; rw [(d.map f).ideal_eq]
  exact map_fil_sup_pow ((Submodule.fg_span_singleton _).sup Q.fg_ideal)
    Q.isDerivedComplete f.comp_frobenius Q.le_comap_frobenius d.isRegular
    (d.map f).isRegular C hC hc hq i n

end TauCeti.Prism
