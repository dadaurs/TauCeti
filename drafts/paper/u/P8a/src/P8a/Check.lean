import P8a.ProjectiveSpace
import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.TypeUnion
import TauCeti.RingTheory.Perfect.PointModule.Pow

/-! The statement of `Stmts83.lean` for P8a, from the general theorem. The stubs belong to D3. -/

open CategoryTheory AlgebraicGeometry TensorProduct TauCeti.AlgebraicGeometry

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

namespace TauCeti.AffineGrassmannian

open ProjectiveLattice

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

/-! Stubs, unit D3. -/

noncomputable def effectiveWittLatticeSubfunctor (p : ℕ) [Fact p.Prime] (n : ℕ) :
    Subfunctor (perfectWittLatticeFunctor.{u} p n) where
  obj A := {Λ | (show WittLattice n A from Λ) ≤ standard _ _ _}
  map := sorry

theorem wittTypeSubfunctor_le_effective (S : Set (Fin n → ℕ)) :
    wittTypeSubfunctor.{u} p n S ≤ effectiveWittLatticeSubfunctor p n := sorry

noncomputable def wittDetLine (p : ℕ) [Fact p.Prime] (n : ℕ) :
    PointModule (effectiveWittLatticeSubfunctor.{u} p n).toFunctor := sorry

theorem isVectorBundle_wittDetLine : (wittDetLine.{u} p n).IsVectorBundle 1 := sorry

noncomputable abbrev wittTypeι (p : ℕ) [Fact p.Prime] (n : ℕ) (S : Set (Fin n → ℕ)) :
    (wittTypeSubfunctor.{u} p n S).toFunctor ⟶ (effectiveWittLatticeSubfunctor p n).toFunctor :=
  Subfunctor.homOfLe (wittTypeSubfunctor_le_effective S)

noncomputable abbrev schubertDetPow (p : ℕ) [Fact p.Prime] (n : ℕ) (S : Set (Fin n → ℕ)) (m : ℕ) :
    PointModule (wittTypeSubfunctor.{u} p n S).toFunctor :=
  (PointModule.pullback (wittTypeι p n S)).obj (tensorPow (wittDetLine p n) m)

/-! The statement of `Stmts83.lean`. -/

theorem exists_hom_perfectPoints_projectiveSpace {S : Set (Fin n → ℕ)} {m N : ℕ}
    (s : Fin N → (schubertDetPow.{u} p n S m).sections)
    (hgen : ∀ (K : PerfAlg.{u} p) (_ : IsField K.obj)
      (Λ : (wittTypeSubfunctor p n S).toFunctor.obj K), ∃ i, PointModule.eval (s i) Λ ≠ 0) :
    ∃ Φ : (wittTypeSubfunctor.{u} p n S).toFunctor ⟶
        perfectPoints p (Proj (MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin N)) (Fp.{u} p))),
      (∀ (K : PerfAlg.{u} p) (_ : IsField K.obj)
        (Λ Λ' : (wittTypeSubfunctor p n S).toFunctor.obj K), Φ.app K Λ = Φ.app K Λ' ↔
          ∀ i j, (PointModule.eval (s i) Λ ⊗ₜ[K.obj] PointModule.eval (s j) Λ' :
            _ ⊗[K.obj] (schubertDetPow p n S m).value Λ') =
              PointModule.eval (s j) Λ ⊗ₜ[K.obj] PointModule.eval (s i) Λ') ∧
      ∃ O : InvertibleSheaf
          (Proj (MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin N)) (Fp.{u} p))),
        (LineBundleClass.mk O).IsAmple ∧
          Nonempty ((PointModule.pullback Φ).obj ((pointModuleFunctor p _).obj O.obj) ≅
            schubertDetPow p n S m) := by
  have hM : (schubertDetPow.{u} p n S m).IsVectorBundle 1 :=
    (isVectorBundle_wittDetLine.tensorPow_of_rank_one m).pullback _
  obtain ⟨Φ, h, hO⟩ := hM.exists_hom_perfectPoints_proj_isAmple (fun i ↦ s i.down)
    fun K hK y ↦ ULift.up_surjective.exists.mpr (hgen K hK y)
  exact ⟨Φ, fun K _ Λ Λ' ↦ (h K Λ Λ').trans
    ⟨fun h i j ↦ h ⟨i⟩ ⟨j⟩, fun h i j ↦ h i.down j.down⟩, hO⟩

end TauCeti.AffineGrassmannian

#print axioms TauCeti.PointModule.IsVectorBundle.exists_hom_perfectPoints_proj_isAmple
#print axioms TauCeti.PointModule.IsVectorBundle.existsUnique_hom_perfectPoints_proj
#print axioms TauCeti.PointModule.app_eq_app_iff_tmul_eval_eq
