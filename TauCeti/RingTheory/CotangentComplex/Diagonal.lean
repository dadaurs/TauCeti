/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.CotangentComplex.Basic
public import TauCeti.AlgebraicTopology.SimplicialObject.DiagonalHomotopy
import TauCeti.AlgebraicTopology.SimplicialObject.ChainHomotopy
import Mathlib.Algebra.Homology.Embedding.ExtendHomology
public import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings
public import TauCeti.RingTheory.CotangentComplex.DiagonalResolution
import Mathlib.RingTheory.Kaehler.Polynomial

/-!
# The diagonal cotangent complex with fixed coefficients

An arrow of commutative rings over `C` consists of `A → B → C`. In the vertical direction we
take the standard polynomial resolution `P•` of `B` over `A`, apply differentials and extend
scalars to `C`. This gives the simplicial `C`-module of terms `C ⊗[B] (B ⊗[Pₙ] Ω[Pₙ⁄A])`.
A commutative square over `C` acts on these modules through the actual maps of resolutions.

Applying this construction levelwise to a simplicial arrow over `C` gives a bisimplicial
`C`-module. Its diagonal yields a functorial complex. For a constant simplicial arrow
`A → B` with coefficients in `B`, this recovers the full model of the cotangent complex.
-/

public noncomputable section

open CategoryTheory Opposite AlgebraicTopology ComplexShape TauCeti
open CategoryTheory.SimplicialObject.Augmented

universe u w

namespace Algebra.CotangentComplex

namespace Diagonal

variable {C : Type u} [CommRing C]
  {A A' A'' : Type u} [CommRing A] [CommRing A'] [CommRing A'']
  {P : SimplicialObject.Augmented (CommAlgCat.{u} A)}
  {P' : SimplicialObject.Augmented (CommAlgCat.{u} A')}
  {P'' : SimplicialObject.Augmented (CommAlgCat.{u} A'')}

/-- The simplicial module of differentials of `P` with coefficients extended to `C`. -/
abbrev row (P : SimplicialObject.Augmented (CommAlgCat.{u} A)) (π : P.right →+* C) :
    SimplicialObject (ModuleCat.{u} C) :=
  P.differentials ⋙ ModuleCat.extendScalars π

/-- The distinguished generators `1 ⊗ (1 ⊗ dt)` in a row. -/
def D (P : SimplicialObject.Augmented (CommAlgCat.{u} A)) (π : P.right →+* C)
    (n : SimplexCategoryᵒᵖ) (t : P.left.obj n) : (row P π).obj n :=
  ModuleCat.ExtendScalars.oneTmul π (P.differentials.obj n) (differentials.D P n t)

variable {π : P.right →+* C} {π' : P'.right →+* C} {π'' : P''.right →+* C}

/-- Maps out of a row term are determined on the distinguished generators. -/
lemma hom_ext {n : SimplexCategoryᵒᵖ} {M : ModuleCat.{u} C} {f g : (row P π).obj n ⟶ M}
    (h : ∀ t, f.hom (D P π n t) = g.hom (D P π n t)) : f = g := by
  apply ((ModuleCat.extendRestrictScalarsAdj π).homEquiv (P.differentials.obj n) M).injective
  simp only [D, ModuleCat.ExtendScalars.oneTmul_apply] at h
  exact differentials.hom_ext h

/-- The vertical maps act through the simplicial algebra. -/
@[simp]
lemma row_map_D {n m : SimplexCategoryᵒᵖ} (θ : n ⟶ m) (t : P.left.obj n) :
    ((row P π).map θ).hom (D P π n t) = D P π m ((P.left.map θ).hom t) := by
  exact (ModuleCat.ExtendScalars.map_oneTmul π (P.differentials.map θ)
    (differentials.D P n t)).trans (congrArg (ModuleCat.ExtendScalars.oneTmul π
      (P.differentials.obj m)) (differentials_map_D P θ t))

/-- Extending coefficients by the identity gives back the original differential module. -/
def rowIdIso (P : SimplicialObject.Augmented (CommAlgCat.{u} A)) :
    row P (RingHom.id P.right) ≅ P.differentials :=
  Functor.isoWhiskerLeft P.differentials (ModuleCat.extendScalarsId P.right) ≪≫
    Functor.rightUnitor _

@[simp]
lemma rowIdIso_hom_D (n : SimplexCategoryᵒᵖ) (t : P.left.obj n) :
    ((rowIdIso P).hom.app n).hom (D P (RingHom.id P.right) n t) = differentials.D P n t :=
  ModuleCat.extendScalarsId_hom_app_oneTmul _ _

@[simp]
lemma rowIdIso_inv_D (n : SimplexCategoryᵒᵖ) (t : P.left.obj n) :
    ((rowIdIso P).inv.app n).hom (differentials.D P n t) = D P (RingHom.id P.right) n t :=
  (congrArg ((rowIdIso P).inv.app n).hom (rowIdIso_hom_D n t).symm).trans
    (ConcreteCategory.congr_hom (congr_app (rowIdIso P).hom_inv_id n) _)

section Maps

variable {φ : (toCommRingCat A).obj P ⟶ (toCommRingCat A').obj P'}
  {a : A →+* A'} {b : P.right →+* P'.right} (h : IsOver φ a b) (w : π'.comp b = π)

/-- The horizontal map over `C` associated to a commutative diagram of augmented algebras. -/
private def rowMapTerm (n : SimplexCategoryᵒᵖ) : (row P π).obj n ⟶ (row P' π').obj n :=
  ModuleCat.ofHom (X := (row P π).obj n) (Y := (row P' π').obj n) <|
    ModuleCat.ExtendScalars.mapSemilinear π
      (σ := b) (σ' := RingHom.id C) (f' := π') ((RingHom.id_comp _).trans w.symm)
      ((ModuleCat.semilinearMapAddEquiv b (P.differentials.obj n) (P'.differentials.obj n)).symm
        ((differentialsMap h).app n))

private lemma rowMapTerm_D (n : SimplexCategoryᵒᵖ) (t : P.left.obj n) :
    (rowMapTerm h w n).hom (D P π n t) = D P' π' n (ringMap φ n t) := by
  refine (ModuleCat.ExtendScalars.mapSemilinear_oneTmul
    (σ := b) (σ' := RingHom.id C) (f := π) (f' := π') ((RingHom.id_comp _).trans w.symm)
      ((ModuleCat.semilinearMapAddEquiv b (P.differentials.obj n) (P'.differentials.obj n)).symm
        ((differentialsMap h).app n)) (differentials.D P n t)).trans ?_
  exact congrArg (ModuleCat.ExtendScalars.oneTmul π' (P'.differentials.obj n))
    (differentialsMap_app_D h n t)

/-- The map of simplicial modules induced by a diagram of augmented algebras over `C`. -/
def rowMap : row P π ⟶ row P' π' where
  app n := rowMapTerm h w n
  naturality n m θ := by
    apply hom_ext
    intro t
    have e : ringMap φ m ((P.left.map θ).hom t) = (P'.left.map θ).hom (ringMap φ n t) :=
      congrArg (fun ψ ↦ ψ.hom t) (φ.left.naturality θ)
    exact ((congrArg (rowMapTerm h w m).hom (row_map_D (π := π) θ t)).trans
      (rowMapTerm_D h w m _)).trans ((congrArg (D P' π' m) e).trans
        ((congrArg ((row P' π').map θ).hom (rowMapTerm_D h w n t)).trans
          (row_map_D θ _)).symm)

/-- On generators the extended map acts by the original map of augmented algebras. -/
@[simp]
lemma rowMap_app_D (n : SimplexCategoryᵒᵖ) (t : P.left.obj n) :
    ((rowMap h w).app n).hom (D P π n t) = D P' π' n (ringMap φ n t) :=
  rowMapTerm_D h w n t

/-- A map over the identity gives the identity on rows when its simplicial part is the
identity. -/
lemma rowMap_id {φ : (toCommRingCat A).obj P ⟶ (toCommRingCat A).obj P}
    (hφ : φ = 𝟙 _) (h : IsOver φ (RingHom.id A) (RingHom.id P.right))
    (w : π.comp (RingHom.id P.right) = π) : rowMap h w = 𝟙 _ := by
  subst hφ
  ext n : 1
  exact hom_ext fun t ↦ rowMap_app_D h w n t

/-- The horizontal maps respect composition. -/
lemma rowMap_comp {ψ : (toCommRingCat A').obj P' ⟶ (toCommRingCat A'').obj P''}
    {χ : (toCommRingCat A).obj P ⟶ (toCommRingCat A'').obj P''}
    (hχ : χ = φ ≫ ψ) {a' : A' →+* A''} {b' : P'.right →+* P''.right}
    (h' : IsOver ψ a' b') (w' : π''.comp b' = π') (h'' : IsOver χ (a'.comp a) (b'.comp b))
    (w'' : π''.comp (b'.comp b) = π) : rowMap h'' w'' = rowMap h w ≫ rowMap h' w' := by
  subst hχ
  ext n : 1
  apply hom_ext
  intro t
  exact (rowMap_app_D h'' w'' n t).trans
    ((congrArg ((rowMap h' w').app n).hom (rowMap_app_D h w n t)).trans
      (rowMap_app_D h' w' n _)).symm

end Maps

/-! ## Polynomial resolutions of arrows over a common ring -/

variable {X Y Z : RingPair C}

/-- The standard simplicial cotangent model, extended to `C`, functorial in the arrow. -/
@[expose] def rows (C : Type u) [CommRing C] : RingPair C ⥤ SimplicialObject (ModuleCat.{u} C) where
  obj X := row (polynomial X) X.right.hom.hom
  map f := rowMap (isOver_polynomialMap f) (comm_coeff f)
  map_id X := rowMap_id (polynomialMap_id X) _ _
  map_comp f g := rowMap_comp (isOver_polynomialMap f) (comm_coeff f)
    (polynomialMap_comp f g) (isOver_polynomialMap g) (comm_coeff g) _ _

/-- The horizontal action on a generator uses the canonical map of polynomial resolutions. -/
@[simp]
lemma rows_map_app_D (f : X ⟶ Y) (n : SimplexCategoryᵒᵖ) (t : (polynomial X).left.obj n) :
    (((rows C).map f).app n).hom (D (polynomial X) X.right.hom.hom n t) =
      D (polynomial Y) Y.right.hom.hom n (ringMap (polynomialMap f) n t) :=
  rowMap_app_D (isOver_polynomialMap f) (comm_coeff f) n t

/-! ## Diagonal and constant comparison -/

/-- Apply the standard cotangent construction to each simplicial degree of an arrow over `C`.
The first index is the original simplicial degree and the second the resolution degree. -/
@[expose] def bisimplicial (C : Type u) [CommRing C] :
    SimplicialObject (RingPair C) ⥤ SimplicialObject (SimplicialObject (ModuleCat.{u} C)) :=
  (SimplicialObject.whiskering _ _).obj (rows C)

/-- The simplicial diagonal of the levelwise cotangent models. -/
@[expose] def diagonal (C : Type u) [CommRing C] :
    SimplicialObject (RingPair C) ⥤ SimplicialObject (ModuleCat.{u} C) :=
  bisimplicial C ⋙ SimplicialObject.diag _

/-- The cotangent complex of a simplicial arrow over `C`, computed by diagonalization. -/
@[expose] def complex (C : Type u) [CommRing C] :
    SimplicialObject (RingPair C) ⥤ CochainComplex (ModuleCat.{u} C) ℤ :=
  diagonal C ⋙ alternatingFaceMapComplex _ ⋙ embeddingDownNat.extendFunctor _

private lemma free_mvPolynomial {σ : Type u} (π : MvPolynomial σ A →+* C) :
    Module.Free C (tensorDifferentials A π) := by
  let := π.toAlgebra
  have : Module.Free (MvPolynomial σ A) Ω[MvPolynomial σ A⁄A] :=
    .of_basis (KaehlerDifferential.mvPolynomialBasis A σ)
  exact Module.Free.of_equiv
    (tensorDifferentials.isoTensorProduct (A := A) (π := π) rfl).symm.toLinearEquiv

/-- All the terms of each standard row remain free after an arbitrary extension of coefficients. -/
instance free_rows_obj (X : RingPair C) (n : SimplexCategoryᵒᵖ) :
    Module.Free C (((rows C).obj X).obj n) := by
  let P := polynomial X
  have : Module.Free P.right (P.differentials.obj n) := by
    have : Module.Free P.right
        (tensorDifferentials X.left.left (RingHomClass.toRingHom (P.augmentation n))) :=
      free_mvPolynomial (A := X.left.left) (C := P.right) _
    exact Module.Free.of_equiv (differentials.objIso P n).symm.toLinearEquiv
  exact ModuleCat.free_extendScalars_obj (R := P.right) X.right.hom.hom (P.differentials.obj n)

/-- In every degree the diagonal term is a free `C`-module. -/
instance free_diagonal_obj (S : SimplicialObject (RingPair C)) (n : SimplexCategoryᵒᵖ) :
    Module.Free C (((diagonal C).obj S).obj n) :=
  free_rows_obj (S.obj n) n

/-- The diagonal complex has no terms in positive degrees. -/
instance isStrictlyLE_complex (S : SimplicialObject (RingPair C)) :
    ((complex C).obj S).IsStrictlyLE 0 := by
  change CochainComplex.IsStrictlyLE (((alternatingFaceMapComplex _).obj
    ((diagonal C).obj S)).extend embeddingDownNat) 0
  infer_instance

/-- Every cochain term is free, including the zero objects introduced in positive degrees. -/
instance free_complex_X (S : SimplicialObject (RingPair C)) (i : ℤ) :
    Module.Free C (((complex C).obj S).X i) := by
  let K := (alternatingFaceMapComplex _).obj ((diagonal C).obj S)
  by_cases hi : ∃ n : ℕ, embeddingDownNat.f n = i
  · obtain ⟨n, rfl⟩ := hi
    have : Module.Free C (K.X n) := free_diagonal_obj S (op (.mk n))
    exact Module.Free.of_equiv (K.extendXIso embeddingDownNat (i := n) rfl).symm.toLinearEquiv
  · have : Subsingleton (((complex C).obj S).X i) :=
      ModuleCat.subsingleton_of_isZero (K.isZero_extend_X embeddingDownNat i
        fun n hn ↦ hi ⟨n, hn⟩)
    infer_instance

/-- The diagonal complex is K-flat without flatness assumptions on the ring maps. -/
instance isKFlat_complex (S : SimplicialObject (RingPair C)) :
    ((complex C).obj S).IsKFlat :=
  CochainComplex.isKFlat_of_boundedAbove_flat_moduleCat _ 0 fun _ ↦ inferInstance

/-- The action of a simplex map is the horizontal map followed by the vertical map. -/
lemma diagonal_map_D (S : SimplicialObject (RingPair C)) {n m : SimplexCategoryᵒᵖ}
    (θ : n ⟶ m) (t : (polynomial (S.obj n)).left.obj n) :
    (((diagonal C).obj S).map θ).hom
        (D (polynomial (S.obj n)) (S.obj n).right.hom.hom n t) =
      D (polynomial (S.obj m)) (S.obj m).right.hom.hom m
        (((polynomial (S.obj m)).left.map θ).hom (ringMap (polynomialMap (S.map θ)) n t)) :=
  (congrArg (((rows C).obj (S.obj m)).map θ).hom (rows_map_app_D (S.map θ) n t)).trans
    (row_map_D θ _)

/-- A simplicial homotopy equivalence of arrows gives a quasi-isomorphism on the diagonal
cotangent complexes. The contraction is passed through the rows and the diagonal before
taking alternating face maps. -/
lemma quasiIso_map_of_homotopyEquiv {S T : SimplicialObject (RingPair C)}
    (e : SimplicialObject.HomotopyEquiv S T) : QuasiIso ((complex C).map e.hom) := by
  have h := (e.whiskerRight (rows C)).diag.toChainHomotopyEquiv.quasiIso_hom
  rw [SimplicialObject.HomotopyEquiv.toChainHomotopyEquiv_hom,
    SimplicialObject.HomotopyEquiv.diag_hom, SimplicialObject.HomotopyEquiv.whiskerRight_hom] at h
  exact (HomologicalComplex.quasiIso_extendMap_iff _ embeddingDownNat).mpr h

/-- A constant simplicial arrow has constant horizontal direction, so its diagonal is the
original simplicial cotangent model with extended coefficients. -/
def diagonalConstIso (X : RingPair C) :
    (diagonal C).obj ((Functor.const _).obj X) ≅ (rows C).obj X :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun {n _} θ ↦ by
    change (((rows C).map (𝟙 X)).app n ≫ ((rows C).obj X).map θ) ≫ 𝟙 _ =
      𝟙 _ ≫ ((rows C).obj X).map θ
    rw [(rows C).map_id, NatTrans.id_app, Category.comp_id]

variable (A) (B : Type u) [CommRing B] [Algebra A B]

/-- The constant simplicial arrow `A → B` with coefficients in `B`. -/
@[expose] def constant : SimplicialObject (RingPair B) :=
  (Functor.const _).obj (pair (algebraMap A B) (RingHom.id B))

/-- For the constant arrow with coefficients in its target, the diagonal recovers the standard
simplicial module of differentials. -/
def constantIso : (diagonal B).obj (constant A B) ≅ (resolution A B).differentials :=
  diagonalConstIso (pair (algebraMap A B) (RingHom.id B)) ≪≫
    (eqToIso (show (rows B).obj (pair (algebraMap A B) (RingHom.id B)) =
        row (resolution A B) (RingHom.id B) from by
      change row (@resolution A B _ _ (algebraMap A B).toAlgebra) (RingHom.id B) = _
      rw [toAlgebra_algebraMap])) ≪≫
    rowIdIso (resolution A B)

/-- On a constant arrow the diagonal cochain complex recovers the full cotangent model. -/
def constantModelIso : (complex B).obj (constant A B) ≅ model A B :=
  (alternatingFaceMapComplex _ ⋙ embeddingDownNat.extendFunctor _).mapIso
    (constantIso A B) ≪≫ (resolution A B).differentialsComplexIso.symm

/-- A comparison of simplicial arrows with the constant arrow induces a comparison with the
standard cotangent model of the discrete rings. -/
def comparison {S : SimplicialObject (RingPair B)} (α : S ⟶ constant A B) :
    (complex B).obj S ⟶ model A B :=
  (complex B).map α ≫ (constantModelIso A B).hom

@[reassoc]
lemma comparison_naturality {S T : SimplicialObject (RingPair B)}
    (f : S ⟶ T) (α : T ⟶ constant A B) :
    (complex B).map f ≫ comparison A B α = comparison A B (f ≫ α) := by
  rw [comparison, comparison, Functor.map_comp, Category.assoc]

/-- The comparison is a quasi-isomorphism when the augmented simplicial arrow contracts
over the discrete arrow by a simplicial homotopy equivalence. -/
lemma quasiIso_comparison_of_homotopyEquiv {S : SimplicialObject (RingPair B)}
    (e : SimplicialObject.HomotopyEquiv S (constant A B)) :
    QuasiIso (comparison A B e.hom) := by
  have := quasiIso_map_of_homotopyEquiv e
  unfold comparison
  infer_instance

/-- For a constant simplicial arrow, realization in the derived category recovers the full
cotangent complex of discrete rings. -/
def constantDerivedIso [HasDerivedCategory.{w} (ModuleCat.{u} B)] :
    DerivedCategory.Q.obj ((complex B).obj (constant A B)) ≅ CotangentComplex A B :=
  DerivedCategory.Q.mapIso (constantModelIso A B)

end Diagonal

end Algebra.CotangentComplex
