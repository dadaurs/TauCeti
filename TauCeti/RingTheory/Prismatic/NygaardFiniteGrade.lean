/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardFiniteBaseChange

-- Compute the scalar extension adjunction and the two comparison isomorphisms.
import all TauCeti.RingTheory.Prismatic.NygaardDerivedMap
import all TauCeti.RingTheory.Prismatic.NygaardCompletedBaseChange
import all TauCeti.RingTheory.Prismatic.NygaardTransport

/-!
# The canonical map on derived Nygaard grades

We compare the map induced by an equivariant ring homomorphism on the Nygaard
grades with the completed comparison in Bhatt–Scholze, Proposition 12.8 (3).
The comparison is determined after precomposition with the quotient map
from the filtration step, by right exactness on degree-zero cohomology.
The resulting factorization through the completion unit gives derived
comparisons modulo every power and on the iterated limits for two generators.
The lower bounds concern the conjugate filtration steps and their cokernels.
-/

public noncomputable section

open CategoryTheory DerivedCategory DerivedCategory.TStructure Ideal

universe w w' v v' u

namespace TauCeti.Prismatic.Nygaard

variable {A B : Type u} [CommRing A] [CommRing B]
  {f : A →+* B} {φ : A →+* A} {ψ : B →+* B} (hf : f.comp φ = ψ.comp f)
  {J : Ideal A} {K : Ideal B} (hJK : J.map f ≤ K)

local notation "R" => ModuleCat.restrictScalars f

/-- The projection from a Nygaard step onto the corresponding grade. -/
abbrev grProj (φ : A →+* A) (J : Ideal A) (n : ℕ) :
    ModuleCat.of A (fil φ J n) ⟶ ModuleCat.of A (gr φ J n) :=
  ModuleCat.ofHom (Submodule.comap (fil φ J n).subtype (fil φ J (n + 1))).mkQ

/-- The structure map on Nygaard grades, with scalars restricted on the target. -/
def grMap (n : ℕ) :
    ModuleCat.of A (gr φ J n) ⟶ (R).obj (ModuleCat.of B (gr ψ K n)) :=
  ModuleCat.ofHom (Y := (R).obj (ModuleCat.of B (gr ψ K n)))
    (X := ModuleCat.of A (gr φ J n))
    (Submodule.liftQ _ (filMap hf hJK n ≫ (R).map (grProj ψ K n)).hom fun x hx ↦ by
      change (Submodule.Quotient.mk
        ⟨f x, fil_le_comap_fil hf hJK n x.property⟩ : gr ψ K n) = 0
      rw [Submodule.Quotient.mk_eq_zero]
      exact fil_le_comap_fil hf hJK (n + 1) hx)

theorem grMap_mk {n : ℕ} (x : fil φ J n) :
    grMap hf hJK n (Submodule.Quotient.mk x) =
      (Submodule.Quotient.mk ⟨f x, fil_le_comap_fil hf hJK n x.property⟩ : gr ψ K n) := by
  rfl

theorem grProj_grMap (n : ℕ) :
    grProj φ J n ≫ grMap hf hJK n = filMap hf hJK n ≫ (R).map (grProj ψ K n) := by
  ext
  rfl

variable [HasDerivedCategory.{w} (ModuleCat.{u} A)] [HasDerivedCategory.{w'} (ModuleCat.{u} B)]

local notation "S" => singleFunctor (ModuleCat B) 0
local notation "U" => transport (derivedExtendScalars f)

/-- Scalar extension takes a commutative square with semilinear vertical
maps to a commutative square in the derived category. -/
theorem scalarLift_square {X X' : ModuleCat.{u} A} {Y Y' : ModuleCat.{u} B}
    {g : X ⟶ (R).obj Y} {g' : X' ⟶ (R).obj Y'} {i : X ⟶ X'} {j : Y ⟶ Y'}
    (h : i ≫ g' = g ≫ (R).map j) :
    (U).map i ≫ scalarLift g' = scalarLift g ≫ (S).map j := by
  apply ((derivedExtendScalarsAdj f).homEquiv _ _).injective
  unfold transport
  rw [Functor.comp_map, Adjunction.homEquiv_naturality_left,
    Adjunction.homEquiv_naturality_right, scalarLift, scalarLift, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply, ← Category.assoc, ← Functor.map_comp, h, Functor.map_comp,
    Category.assoc, Category.assoc]
  exact congrArg (_ ≫ ·) (((R).mapDerivedCategorySingleFunctor 0).inv.naturality j)

/-- The derived map on Nygaard grades, before completion. -/
abbrev derivedGrMap (n : ℕ) := scalarLift (grMap hf hJK n)

/-- The derived grade map commutes with projection from the filtration step. -/
theorem derivedGrMap_proj (n : ℕ) :
    (U).map (grProj φ J n) ≫ derivedGrMap hf hJK n =
      derivedFilMap hf hJK n ≫ (S).map (grProj ψ K n) :=
  scalarLift_square (grProj_grMap hf hJK n)

/-- Maps to a discrete object from the transport of a quotient are determined
on the transport of its representatives. Only surjectivity on H⁰ is needed. -/
theorem transport_mkQ_ext
    (F : DerivedCategory (ModuleCat.{u} A) ⥤ DerivedCategory (ModuleCat.{u} B))
    [F.CommShift ℤ] [F.IsTriangulated] [F.RightTExact t t]
    {M : Type u} [AddCommGroup M] [Module A M] (N : Submodule A M)
    {Y : ModuleCat.{u} B} {a b : (transport F).obj (.of A (M ⧸ N)) ⟶ (S).obj Y}
    (h : (transport F).map (ModuleCat.ofHom N.mkQ) ≫ a =
      (transport F).map (ModuleCat.ofHom N.mkQ) ≫ b) : a = b := by
  have := isLE_transport F (.of A (M ⧸ N))
  have : Epi ((transportH0 F).map (ModuleCat.ofHom N.mkQ)) :=
    (ModuleCat.epi_iff_surjective _).mpr
      (rightExact_transportH0 F N.shortExact_quotientShortComplex).2
  apply (homAddEquivOfIsLE _).injective
  apply (cancel_epi ((transportH0 F).map (ModuleCat.ofHom N.mkQ))).mp
  unfold transportH0
  rw [homAddEquivOfIsLE_apply, homAddEquivOfIsLE_apply, Functor.comp_map,
    ← Category.assoc, ← Category.assoc, ← Functor.map_comp, ← Functor.map_comp, h]

omit [HasDerivedCategory (ModuleCat B)] in
private theorem gradeOfEq_mk {b : B} {L : ℕ → Ideal B} (h : L = fil ψ (span {b}))
    (n : ℕ) (x : L n) :
    gradeOfEq h n (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (LinearEquiv.ofEq _ _ (congrFun h n) x) := by
  subst L
  rfl

variable {I : Ideal B} (hI : I.FG) (hB : IsDerivedComplete I B) (hψ : I ≤ I.comap ψ)
  {d : A} (hd : IsRegular d) (hb : IsRegular (f d))
  (C : ℕ → Submodule A (twist φ (A ⧸ span {d})))
  (hC : ∀ i, (gradeToTwist φ hd i).hom.range = C i)
  (hc : ∀ i, ((transport (derivedCompletedBaseChange I hI f)).obj (.of A (C i))).IsGE 0)
  (hq : ∀ i, ((transport (derivedCompletedBaseChange I hI f)).obj
    (.of A (twist φ (A ⧸ span {d}) ⧸ C i))).IsGE 0)

local notation "T" => derivedCompletedBaseChange I hI f

/-- The completed comparison on grades is induced by the one on steps. -/
theorem completedGrIso_proj {b : B}
    (a : FrobeniusTransport (transportH0 T) φ ψ d b) (hb : IsRegular b) (n : ℕ) :
    (transport T).map (grProj φ (span {d}) n) ≫
        (completedGrIso hd C hC f I hI a hb hc hq n).hom =
      (completedFilIso hd C hC f I hI a hb hc hq hB n).hom ≫
        (S).map (grProj ψ (span {b}) n) := by
  have := isLE_transport T (.of A (fil φ (span {d}) n))
  apply (homAddEquivOfIsLE _).injective
  rw [homAddEquivOfIsLE_comp, homAddEquivOfIsLE_apply, homAddEquivOfIsLE_apply,
    Functor.map_comp, Category.assoc]
  unfold completedGrIso completedFilIso transportIdealIso
  simp only [Iso.trans_hom, Functor.mapIso_hom, Category.assoc,
    ← Functor.map_comp, homologyFunctor_map_isoSingleFunctorHomology_hom_comp]
  ext x
  change transportGrEquiv hd C hC a hb hc hq n
      (((transportH0 T).map (grProj φ (span {d}) n)).hom x) = _
  unfold transportGrEquiv grProj
  rw [LinearEquiv.trans_apply, transportGradeEquiv_apply, gradeOfEq_mk]
  rfl

variable [hF : IsIso ((homologyFunctor (ModuleCat B) 0).map
  (completedRelativeFrobenius hf hI hB hψ))]

local notation "G" => completedGrIso hd C hC f I hI
  (canonicalFrobeniusTransport hf hI hB hψ d) hb hc hq
local notation "M" => derivedGrMap hf (map_span_le f d)

/-- The canonical map on grades factors through the completion unit by
the comparison constructed from the transported conjugate step. -/
theorem derivedGrMap_eq (n : ℕ) :
    M n = (derivedCompletionUnit I hI).app _ ≫ (G n).hom := by
  have : (derivedExtendScalars f).RightTExact t t :=
    Functor.RightTExact.mk _ _ _ fun X hX ↦ isLE_derivedExtendScalars f X 0 hX
  apply transport_mkQ_ext (derivedExtendScalars f)
    (Submodule.comap (fil φ (span {d}) n).subtype (fil φ (span {d}) (n + 1)))
  refine (derivedGrMap_proj hf (map_span_le f d) n).trans ?_
  rw [derivedFilMap_eq hf hI hB hψ hd hb C hC hc hq, Category.assoc,
    ← completedGrIso_proj, ← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ (G n).hom) ((derivedCompletionUnit I hI).naturality _).symm

section Finite

variable {D E : Type u} [CommRing D] [CommRing E]
  [HasDerivedCategory.{v} (ModuleCat.{u} D)] (g : B →+* D)

include hF hC hc hq hb in
/-- After killing a power of the ideal the derived grade map is invertible. -/
theorem isIso_reduction_derivedGrMap {r : ℕ} (hg : I ^ r ≤ RingHom.ker g) (n : ℕ) :
    IsIso ((derivedExtendScalars g).map (M n)) := by
  rw [derivedGrMap_eq hf hI hB hψ hd hb C hC hc hq]
  exact isIso_map_from_completion hI g hg _

omit [HasDerivedCategory (ModuleCat D)] in
include hF hC hc hq hb in
/-- In particular, every derived reduction modulo a power is an isomorphism. -/
theorem isIso_power_derivedGrMap (r n : ℕ)
    [HasDerivedCategory.{v} (ModuleCat.{u} (B ⧸ I ^ r))] :
    IsIso ((derivedExtendScalars (Ideal.Quotient.mk (I ^ r))).map (M n)) :=
  isIso_reduction_derivedGrMap hf hI hB hψ hd hb C hC hc hq _
    (r := r) (by rw [Ideal.mk_ker]) n

variable [HasDerivedCategory.{v'} (ModuleCat.{u} E)]

omit hF in
/-- Compatibility with further reduction, in particular along maps between
successive power quotients. -/
theorem reduction_derivedGrMap_comp (k : D →+* E) (n : ℕ) :
    (derivedExtendScalars (k.comp g)).map (M n) ≫ (derivedExtendScalarsComp g k).hom.app _ =
      (derivedExtendScalarsComp g k).hom.app _ ≫
        (derivedExtendScalars k).map ((derivedExtendScalars g).map (M n)) :=
  (derivedExtendScalarsComp g k).hom.naturality _

end Finite

include hF hC hc hq hb in
/-- The canonical map becomes invertible after completing both sides. -/
theorem isIso_completion_derivedGrMap (n : ℕ) :
    IsIso ((derivedCompletion I hI).map (M n)) := by
  rw [derivedGrMap_eq hf hI hB hψ hd hb C hC hc hq, Functor.map_comp,
    ← derivedCompletionUnit_app_derivedCompletion_obj, isIso_comp_right_iff,
    isIso_derivedCompletionUnit_app_iff]
  exact derivedComplete_derivedCompletion_obj _ _ _

include hF hC hc hq hb in
/-- For `I = (x,y)`, the map induces an isomorphism on the derived limits
of the successive power quotient towers. -/
theorem isIso_limit_derivedGrMap [HasDerivedCategory.{v} (ModuleTower.{u} B)]
    (x y : B) (he : I = span {x} ⊔ span {y}) (n : ℕ) :
    IsIso ((powerQuotientLimit x ⋙ powerQuotientLimit y).map (M n)) := by
  have h := isIso_completion_derivedGrMap hf hI hB hψ hd hb C hC hc hq n
  subst I
  exact (NatIso.isIso_map_iff (derivedCompletionPairIsoLimit x y hI) _).mp h

end TauCeti.Prismatic.Nygaard
