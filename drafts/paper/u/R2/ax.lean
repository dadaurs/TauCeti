import TauCeti.AlgebraicGeometry.Descent.Perfection.PointModule
import Mathlib.Tactic.Linter
import Batteries.Tactic.Lint
#print axioms TauCeti.IsVLocallySurjective.exists_pullback_iso
#print axioms AlgebraicGeometry.IsVSurjective.exists_finiteLocallyFreeSheaf_pullback_iso
#check @TauCeti.IsVLocallySurjective.exists_pullback_iso
#check @AlgebraicGeometry.IsVSurjective.exists_finiteLocallyFreeSheaf_pullback_iso
#check @TauCeti.PointModule.DescentDatum.exists_pullback_iso_of_localDescent
universe u
open TauCeti CategoryTheory TauCeti.PointModule Opposite
variable {p : ℕ} [Fact p.Prime]
/-- the statement of Stmts83 -/
example {F G : PerfAlg.{u} p ⥤ Type u} {η : F ⟶ G}
    (hη : IsVLocallySurjective η) {M : PointModule F} {r : ℕ} (hM : M.IsVectorBundle r)
    (α : ∀ {A : PerfAlg.{u} p} (y y' : F.obj A), η.app A y = η.app A y' → (M.value y ⟶ M.value y'))
    (hα : ∀ {A B : PerfAlg.{u} p} (f : A ⟶ B) (y y' : F.obj A) (h : η.app A y = η.app A y')
      (h' : η.app B (F.map f y) = η.app B (F.map f y')) (m : M.value y),
      M.restrict f rfl (α y y' h m) = α (F.map f y) (F.map f y') h' (M.restrict f rfl m))
    (hrefl : ∀ {A : PerfAlg.{u} p} (y : F.obj A) (m : M.value y), α y y rfl m = m)
    (htrans : ∀ {A : PerfAlg.{u} p} (y₁ y₂ y₃ : F.obj A) (h : η.app A y₁ = η.app A y₂)
      (h' : η.app A y₂ = η.app A y₃) (m : M.value y₁),
      α y₂ y₃ h' (α y₁ y₂ h m) = α y₁ y₃ (h.trans h') m) :
    ∃ (N : PointModule G) (_ : N.IsVectorBundle r) (θ : (PointModule.pullback η).obj N ≅ M),
      ∀ {A : PerfAlg.{u} p} (y y' : F.obj A) (h : η.app A y = η.app A y')
        (h' : G.map (𝟙 A) (η.app A y) = η.app A y') (m : N.value (η.app A y)),
        θ.hom.app (op (op (F.elementsMk A y'))) (N.restrict (𝟙 A) h' m) =
          α y y' h (θ.hom.app (op (op (F.elementsMk A y))) m) :=
  hη.exists_pullback_iso hM ⟨α, hα, hrefl, htrans⟩
