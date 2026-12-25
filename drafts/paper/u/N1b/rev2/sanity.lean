module
public import TauCeti.AlgebraicGeometry.Frobenius.Perfect.PointModule.Gluing
public import TauCeti.AlgebraicGeometry.Frobenius.Perfect.PointModule.VectorBundle
public section
open CategoryTheory AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry
universe u
variable {p : ℕ} [Fact p.Prime] {Y : Scheme.{u}} [Y.IsPerfect p]
-- the two statements are inverse to each other and match the interface
example {r : ℕ} (M : PointModule (perfectPoints p Y)) :
    M.IsVectorBundle r → ∃ E : FiniteLocallyFreeSheaf Y, (∀ y, E.rank y = r) ∧
      ((pointModuleFunctor p Y).obj E.obj).IsVectorBundle r ∧
      Nonempty ((pointModuleFunctor p Y).obj E.obj ≅ M) := fun h ↦ by
  obtain ⟨E, hE, i⟩ := exists_pointModuleFunctor_iso M h
  exact ⟨E, hE, isVectorBundle_pointModuleFunctor E hE, i⟩
