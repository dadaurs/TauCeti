/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardFiniteGrade

-- Compute the unit component of the canonical Frobenius transport.
import all TauCeti.RingTheory.Prismatic.NygaardCompletedFrobenius

/-!
# Base change of the tower of Nygaard quotients

The ring map induces a derived comparison on each quotient by a Nygaard ideal.
Under the hypotheses of the completed comparison on ideals, this map factors
through the completion unit by an isomorphism. These isomorphisms commute
with the transition maps. We use right exactness on degree-zero cohomology
and discreteness of the transported quotients as in Bhatt–Scholze,
Proposition 12.8 (3).
-/

public noncomputable section

open CategoryTheory DerivedCategory DerivedCategory.TStructure Ideal

universe w w' v u

namespace TauCeti.Prismatic.Nygaard

variable {A B : Type u} [CommRing A] [CommRing B] {f : A →+* B}
  {φ : A →+* A} {ψ : B →+* B} (hf : f.comp φ = ψ.comp f)
  {J : Ideal A} {K : Ideal B} (hJK : J.map f ≤ K)

local notation "R" => ModuleCat.restrictScalars f
local notation "εf" => Functor.LaxMonoidal.ε (ModuleCat.restrictScalars f)

/-- The ordinary quotient map on the rings modulo the Nygaard ideals. -/
def filQuotientMap (n : ℕ) :
    ModuleCat.of A (A ⧸ fil φ J n) ⟶ (R).obj (ModuleCat.of B (B ⧸ fil ψ K n)) := by
  let g := Ideal.quotientMap (fil ψ K n) f (fil_le_comap_fil hf hJK n)
  refine ModuleCat.ofHom (X := ModuleCat.of A (A ⧸ fil φ J n))
    (Y := (R).obj (ModuleCat.of B (B ⧸ fil ψ K n)))
    { toFun := g
      map_add' := map_add g
      map_smul' := ?_ }
  intro a x
  exact map_mul g (Ideal.Quotient.mk _ a) x

theorem filQuotientMap_mkQ (n : ℕ) :
    ModuleCat.ofHom (fil φ J n).mkQ ≫ filQuotientMap hf hJK n =
      εf ≫ (R).map (ModuleCat.ofHom (fil ψ K n).mkQ) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change Ideal.Quotient.mk (fil ψ K n) (f x) =
    Ideal.Quotient.mk (fil ψ K n) (show B from εf x)
  rw [ModuleCat.restrictScalars_η]

/-- The graded piece maps into the quotient by the next Nygaard ideal. -/
abbrev grToFilQuotient (φ : A →+* A) (J : Ideal A) (n : ℕ) :
    ModuleCat.of A (gr φ J n) ⟶ ModuleCat.of A (A ⧸ fil φ J (n + 1)) :=
  ModuleCat.ofHom ((Submodule.comap (fil φ J n).subtype (fil φ J (n + 1))).mapQ
    (fil φ J (n + 1)) (fil φ J n).subtype le_rfl)

theorem grProj_grToFilQuotient (φ : A →+* A) (J : Ideal A) (n : ℕ) :
    grProj φ J n ≫ grToFilQuotient φ J n =
      ModuleCat.ofHom (fil φ J n).subtype ≫ ModuleCat.ofHom (fil φ J (n + 1)).mkQ := rfl

variable [HasDerivedCategory.{w} (ModuleCat.{u} A)] [HasDerivedCategory.{w'} (ModuleCat.{u} B)]

local notation "S" => singleFunctor (ModuleCat B) 0
local notation "H" => homologyFunctor (ModuleCat B) 0
local notation "U" => transport (derivedExtendScalars f)

/-- The canonical map on derived scalar extension of a Nygaard quotient. -/
abbrev derivedFilQuotientMap (n : ℕ) := scalarLift (filQuotientMap hf hJK n)

theorem derivedFilQuotientMap_mkQ (n : ℕ) :
    (U).map (ModuleCat.ofHom (fil φ J n).mkQ) ≫ derivedFilQuotientMap hf hJK n =
      scalarLift (Y := ModuleCat.of B B) εf ≫ (S).map (ModuleCat.ofHom (fil ψ K n).mkQ) :=
  scalarLift_square (filQuotientMap_mkQ hf hJK n)

section Quotient

variable (F : DerivedCategory (ModuleCat.{u} A) ⥤ DerivedCategory (ModuleCat.{u} B))
  [F.CommShift ℤ] [F.IsTriangulated] [F.RightTExact t t]
  (e : (transportH0 F).obj (.of A A) ≅ ModuleCat.of B B)
  (he : transportIdeal F e J = K)

local notation "G" => transportH0 F

omit [F.CommShift ℤ] [F.IsTriangulated] [F.RightTExact t t] in
include he in
private theorem exact_transport_mkQ :
    Function.Exact ((G).map (ModuleCat.ofHom J.subtype)).hom
      (e.hom ≫ ModuleCat.ofHom K.mkQ).hom := by
  intro x
  change (Submodule.Quotient.mk (e.hom x) : B ⧸ K) = 0 ↔ _
  rw [Submodule.Quotient.mk_eq_zero, ← he]
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨y, e.toLinearEquiv.injective hy⟩
  · rintro ⟨y, rfl⟩
    exact ⟨y, rfl⟩

/-- H⁰ of the transported quotient is the quotient by the image ideal. -/
def transportQuotientEquiv : (G).obj (.of A (A ⧸ J)) ≃ₗ[B] B ⧸ K :=
  transportCokernelEquiv F J.shortExact_quotientShortComplex
    (e.hom ≫ ModuleCat.ofHom K.mkQ).hom (K.mkQ_surjective.comp e.toLinearEquiv.surjective)
    (exact_transport_mkQ F e he)

theorem transportQuotientEquiv_apply (x : (G).obj (.of A A)) :
    transportQuotientEquiv F e he (((G).map (ModuleCat.ofHom J.mkQ)).hom x) =
      Submodule.Quotient.mk (e.hom x) :=
  transportCokernelEquiv_apply F J.shortExact_quotientShortComplex _ _ _ x

variable (e₀ : (transport F).obj (.of A A) ≅ (singleFunctor (ModuleCat B) 0).obj (ModuleCat.of B B))
  (h : transportIdeal F ((homologyFunctor _ 0).mapIso e₀ ≪≫
    (singleFunctorCompHomologyFunctorIso _ 0).app _) J = K)
  (hQ : ((transport F).obj (.of A (A ⧸ J))).IsGE 0)

/-- Identification of the entire derived quotient once the lower bound holds. -/
def transportQuotientIso :
    (transport F).obj (.of A (A ⧸ J)) ≅ (S).obj (ModuleCat.of B (B ⧸ K)) :=
  have := hQ
  have := isLE_transport F (.of A (A ⧸ J))
  isoSingleFunctorHomology _ 0 ≪≫
    (S).mapIso (transportQuotientEquiv F _ h).toModuleIso

theorem transportQuotientIso_mkQ :
    (transport F).map (ModuleCat.ofHom J.mkQ) ≫ (transportQuotientIso F e₀ h hQ).hom =
      e₀.hom ≫ (S).map (ModuleCat.ofHom K.mkQ) := by
  have := isLE_transport F (.of A A)
  apply (homAddEquivOfIsLE _).injective
  rw [homAddEquivOfIsLE_comp, homAddEquivOfIsLE_apply, homAddEquivOfIsLE_apply,
    Functor.map_comp, Category.assoc]
  unfold transportQuotientIso
  simp only [Iso.trans_hom, Functor.mapIso_hom,
    homologyFunctor_map_isoSingleFunctorHomology_hom_comp]
  ext x
  exact transportQuotientEquiv_apply F _ h x

/-- The isomorphisms for nested ideals respect the maps between the quotients. -/
theorem transportQuotientIso_naturality {J' : Ideal A} {K' : Ideal B}
    (h' : transportIdeal F ((H).mapIso e₀ ≪≫
      (singleFunctorCompHomologyFunctorIso _ 0).app _) J' = K')
    (hQ' : ((transport F).obj (.of A (A ⧸ J'))).IsGE 0) (hj : J ≤ J') (hk : K ≤ K') :
    (transport F).map (ModuleCat.ofHom (Submodule.factor hj)) ≫
        (transportQuotientIso F e₀ h' hQ').hom =
      (transportQuotientIso F e₀ h hQ).hom ≫ (S).map (ModuleCat.ofHom (Submodule.factor hk)) := by
  have ha : ModuleCat.ofHom J.mkQ ≫ ModuleCat.ofHom (Submodule.factor hj) =
      ModuleCat.ofHom J'.mkQ := rfl
  have hb : ModuleCat.ofHom K.mkQ ≫ ModuleCat.ofHom (Submodule.factor hk) =
      ModuleCat.ofHom K'.mkQ := rfl
  apply transport_mkQ_ext F J
  rw [← Category.assoc, ← Functor.map_comp, ha, transportQuotientIso_mkQ, ← Category.assoc,
    transportQuotientIso_mkQ, Category.assoc, ← Functor.map_comp, hb]

end Quotient

variable {I : Ideal B} (hI : I.FG) (hB : IsDerivedComplete I B) (hψ : I ≤ I.comap ψ)
  [hF : IsIso ((homologyFunctor (ModuleCat B) 0).map
    (completedRelativeFrobenius hf hI hB hψ))]
  {d : A} (hd : IsRegular d) (hb : IsRegular (f d))
  (C : ℕ → Submodule A (twist φ (A ⧸ span {d})))
  (hC : ∀ i, (gradeToTwist φ hd i).hom.range = C i)
  (hc : ∀ i, ((transport (derivedCompletedBaseChange I hI f)).obj (.of A (C i))).IsGE 0)
  (hq : ∀ i, ((transport (derivedCompletedBaseChange I hI f)).obj
    (.of A (twist φ (A ⧸ span {d}) ⧸ C i))).IsGE 0)

local notation "T" => derivedCompletedBaseChange I hI f
local notation "E" => derivedCompletedBaseChangeUnitIso I hI f hB
local notation "M" => fil φ (span (singleton d))
local notation "L" => fil ψ (span (singleton (f d)))
local notation "a" => canonicalFrobeniusTransport hf hI hB hψ d

/-- Derived completed base change of each quotient by a Nygaard step. -/
def completedFilQuotientIso (n : ℕ) :
    (transport T).obj (.of A (A ⧸ M n)) ≅ (S).obj (ModuleCat.of B (B ⧸ L n)) :=
  transportQuotientIso T E
    (congrFun (transportIdeal_eq_fil hd C hC a hb hc hq) n)
    (isGE_transport_quotient T M fil_zero fil_antitone (isGE_transport_gr hd C hC hc) n)

local notation "Q" => completedFilQuotientIso hf hI hB hψ hd hb C hC hc hq

/-- The comparison recovers the quotient map under the unit identification. -/
theorem completedFilQuotientIso_mkQ (n : ℕ) :
    (transport T).map (ModuleCat.ofHom (M n).mkQ) ≫ (Q n).hom =
      (E).hom ≫ (S).map (ModuleCat.ofHom (L n).mkQ) :=
  transportQuotientIso_mkQ T E _ _

/-- Compatibility with passage to any earlier stage of the Nygaard quotient tower. -/
theorem completedFilQuotientIso_naturality {m n : ℕ} (hmn : m ≤ n) :
    (transport T).map (ModuleCat.ofHom (Submodule.factor
        (show M n ≤ M m from fil_antitone hmn))) ≫ (Q m).hom =
      (Q n).hom ≫ (S).map (ModuleCat.ofHom (Submodule.factor
        (show L n ≤ L m from fil_antitone hmn))) :=
  transportQuotientIso_naturality T E _ _ _ _ _ _

/-- Compatibility with the graded inclusion in the quotient tower. -/
theorem completedFilQuotientIso_grade (n : ℕ) :
    (transport T).map (grToFilQuotient φ (span {d}) n) ≫ (Q (n + 1)).hom =
      (completedGrIso hd C hC f I hI a hb hc hq n).hom ≫
        (S).map (grToFilQuotient ψ (span {f d}) n) := by
  apply transport_mkQ_ext T (Submodule.comap (M n).subtype (M (n + 1)))
  change (transport T).map (grProj φ (span {d}) n) ≫ _ =
    (transport T).map (grProj φ (span {d}) n) ≫ _
  rw [← Category.assoc, ← Functor.map_comp, grProj_grToFilQuotient, Functor.map_comp,
    Category.assoc, completedFilQuotientIso_mkQ, ← Category.assoc, ← completedFilIso_subtype
      hf hI hB hψ hd hb C hC hc hq, Category.assoc, ← Functor.map_comp,
    ← grProj_grToFilQuotient, Functor.map_comp, ← Category.assoc,
    ← completedGrIso_proj, Category.assoc]

local notation "P" => derivedFilQuotientMap hf (map_span_le f d)

/-- The quotient comparison is induced by the canonical map before completion. -/
theorem derivedFilQuotientMap_eq (n : ℕ) :
    P n = (derivedCompletionUnit I hI).app _ ≫ (Q n).hom := by
  have : (derivedExtendScalars f).RightTExact t t :=
    Functor.RightTExact.mk _ _ _ fun X hX ↦ isLE_derivedExtendScalars f X 0 hX
  apply transport_mkQ_ext (derivedExtendScalars f) (M n)
  rw [derivedFilQuotientMap_mkQ, ← unit_comp_lift hI (Y := ModuleCat.of B B) hB,
    derivedCompletedLift_unit, Category.assoc, ← completedFilQuotientIso_mkQ
      hf hI hB hψ hd hb C hC hc hq, ← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ (Q n).hom) ((derivedCompletionUnit I hI).naturality _).symm

include hF hC hc hq hb in
/-- The comparison on quotients is an isomorphism after any derived
scalar extension that kills a power of the ideal of completion. -/
theorem isIso_reduction_derivedFilQuotientMap {D : Type u} [CommRing D]
    [HasDerivedCategory.{v} (ModuleCat.{u} D)] (g : B →+* D)
    {r : ℕ} (hg : I ^ r ≤ RingHom.ker g) (n : ℕ) :
    IsIso ((derivedExtendScalars g).map (P n)) := by
  rw [derivedFilQuotientMap_eq hf hI hB hψ hd hb C hC hc hq]
  exact isIso_map_from_completion hI g hg _

include hF hC hc hq hb in
/-- The map on Nygaard quotients becomes invertible after derived completion. -/
theorem isIso_completion_derivedFilQuotientMap (n : ℕ) :
    IsIso ((derivedCompletion I hI).map (P n)) := by
  rw [derivedFilQuotientMap_eq hf hI hB hψ hd hb C hC hc hq, Functor.map_comp,
    ← derivedCompletionUnit_app_derivedCompletion_obj, isIso_comp_right_iff,
    isIso_derivedCompletionUnit_app_iff]
  exact derivedComplete_derivedCompletion_obj _ _ _

include hF hC hc hq hb in
/-- In the two-generator case the quotient comparison induces isomorphisms
of the iterated derived limits. -/
theorem isIso_limit_derivedFilQuotientMap [HasDerivedCategory.{v} (ModuleTower.{u} B)]
    (x y : B) (he : I = span {x} ⊔ span {y}) (n : ℕ) :
    IsIso ((powerQuotientLimit x ⋙ powerQuotientLimit y).map (P n)) := by
  have h := isIso_completion_derivedFilQuotientMap hf hI hB hψ hd hb C hC hc hq n
  subst I
  exact (NatIso.isIso_map_iff (derivedCompletionPairIsoLimit x y hI) _).mp h

end TauCeti.Prismatic.Nygaard
