/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdicCompletion.MonoidAlgebraCoefficients
public import TauCeti.RingTheory.QCalculus.Framing.AdicTorusComplex
public import TauCeti.RingTheory.KoszulComplex.Semilinear

/-!
# Changing coefficients of completed logarithmic q-forms

A continuous change of coefficients carrying q to t intertwines the signed
logarithmic derivatives. An isomorphism of the adic coefficient rings therefore
identifies the two complexes after restriction of scalars.
-/

public noncomputable section

open CategoryTheory AddMonoidAlgebra

universe u

namespace TauCeti

variable {R S : Type u} [CommRing R] [CommRing S] (σ : R →+* S) (q : Rˣ) (t : Sˣ)

lemma QCrys.map_laurentQInteger (h : σ q = t) (n : ℤ) :
    σ (laurentQInteger q n) = laurentQInteger t n := by
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · rw [laurentQInteger_natCast, map_qInteger, h, laurentQInteger_natCast]
  · have ht : Units.map σ.toMonoidHom q = t := Units.ext h
    have he : σ (↑(q ^ (-(m : ℤ))) : R) = (↑(t ^ (-(m : ℤ))) : S) := by
      exact congrArg Units.val ((map_zpow (Units.map σ.toMonoidHom) q (-(m : ℤ))).trans
        (congrArg (· ^ (-(m : ℤ))) ht))
    rw [laurentQInteger_neg_natCast, laurentQInteger_neg_natCast, map_mul, map_neg, he,
      map_qInteger, h]

namespace QTorus

variable (I : Ideal R) (J : Ideal S) [IsAdicComplete I R] [IsAdicComplete J S]
  (hI : I.FG) (hσ : I ≤ J.radical.comap σ) (hq : σ q = t)
  (ι : Type*) [LinearOrder ι]

local notation "F" => completedMapCoefficients I J σ hI hσ

omit [LinearOrder ι] in
include hq in
theorem adicLogDerivative_changeCoefficients (i : ι)
    (x : I.extendedIdealCompletion (AddMonoidAlgebra R (ι → ℤ))) :
    adicLogDerivative J t i ((F) x) = (F) (adicLogDerivative I q i x) := by
  apply completedCoeff_ext J
  intro m
  rw [completedCoeff_adicLogDerivative, completedCoeff_mapCoefficients,
    completedCoeff_mapCoefficients, completedCoeff_adicLogDerivative, map_mul,
    QCrys.map_laurentQInteger σ q t hq]

/-- The coefficient map on integral logarithmic forms. -/
def completedLogChange :
    completedLogComplex I q ι ⟶
      ((ModuleCat.restrictScalars σ).mapHomologicalComplex _).obj (completedLogComplex J t ι) :=
  koszulSemilinearMap (fun i j _ ↦ adicLogDerivative_commute I q i j)
    (fun i j _ ↦ adicLogDerivative_commute J t i j) (F)
    (adicLogDerivative_changeCoefficients σ q t I J hI hσ hq ι)

theorem completedLogChange_apply (n : ℤ) (x : (completedLogComplex I q ι).X n)
    (s : Finset ι) :
    Subtype.val (show (completedLogComplex J t ι).X n from
      ((completedLogChange σ q t I J hI hσ hq ι).f n).hom x) s = (F) (x.val s) :=
  koszulSemilinearMap_f_apply_val _ _ _ _ n x s

/-- Bicontinuous changes of coefficient ring give chain isomorphisms. -/
def completedLogChangeIso (e : R ≃+* S) (he : I ≤ J.radical.comap e.toRingHom)
    (hJ : J.FG) (hi : J ≤ I.radical.comap e.symm.toRingHom) (ht : e q = t) :
    completedLogComplex I q ι ≅
      ((ModuleCat.restrictScalars e.toRingHom).mapHomologicalComplex _).obj
        (completedLogComplex J t ι) := by
  have : IsIso (completedLogChange e.toRingHom q t I J hI he ht ι) :=
    isIso_koszulSemilinearMap _ _ _ _ (bijective_completedMapCoefficients I J hI e he hJ hi)
  exact asIso (completedLogChange e.toRingHom q t I J hI he ht ι)

theorem completedLogChangeIso_inv_coeff (e : R ≃+* S) (he : I ≤ J.radical.comap e.toRingHom)
    (hJ : J.FG) (hi : J ≤ I.radical.comap e.symm.toRingHom) (ht : e q = t)
    (n : ℤ) (x : (completedLogComplex J t ι).X n) (s : Finset ι) (m : ι → ℤ) :
    completedCoeff I m (((completedLogChangeIso q t I J hI ι e he hJ hi ht).inv.f n x).val s) =
      e.symm (completedCoeff J m (x.val s)) := by
  let E := completedLogChangeIso q t I J hI ι e he hJ hi ht
  have h : E.inv.f n ≫ E.hom.f n = 𝟙 _ := by
    rw [← HomologicalComplex.comp_f, E.inv_hom_id, HomologicalComplex.id_f]
  have hf := completedLogChange_apply e.toRingHom q t I J hI he ht ι n (E.inv.f n x) s
  change Subtype.val (show (completedLogComplex J t ι).X n from (E.inv.f n ≫ E.hom.f n) x) s =
    _ at hf
  rw [h] at hf
  change x.val s = _ at hf
  apply e.injective
  rw [RingEquiv.apply_symm_apply, hf, completedCoeff_mapCoefficients]
  rfl

end QTorus

end TauCeti
