import TauCeti.AlgebraicGeometry.Grassmannian.Perfect.Projective
import TauCeti.AlgebraicGeometry.Frobenius.Perfection.Points
import TauCeti.AlgebraicGeometry.Grassmannian.Relative.AffinePoints
import Mathlib.Tactic.Linter
import Batteries.Tactic.Lint
universe u
open CategoryTheory AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry Opposite
variable {p : ℕ} [Fact p.Prime]
-- the statement of Stmts83
theorem old {F F' : PerfAlg.{u} p ⥤ Type u} (X : Scheme.{u})
    [X.Over (Spec (.of (Fp.{u} p)))] [X.IsProjectiveOver (Fp.{u} p)] (hX : (p : Γ(X, ⊤)) = 0)
    (e : F ≅ perfectPoints p (X.perfection p hX)) {M : PointModule F} {r' r : ℕ}
    (hM : M.IsVectorBundle r') (π : F' ⟶ F) {N : PointModule F'} (hN : N.IsVectorBundle r)
    (q : (PointModule.pullback π).obj M ⟶ N)
    (hq : ∀ (A : PerfAlg.{u} p) (y : F'.obj A),
      Function.Surjective (q.app (op (op (F'.elementsMk A y)))))
    (huniv : ∀ (A : PerfAlg.{u} p) (x : F.obj A) (P : Module.Grassmannian A.obj (M.value x) r),
      ∃! y : F'.obj A, ∃ h : F.map (𝟙 A) x = π.app A y, ∀ m : M.value x,
        m ∈ P.toSubmodule ↔ q.app (op (op (F'.elementsMk A y))) (M.restrict (𝟙 A) h m) = 0)
    {a : LineBundleClass (X.perfection p hX)} (ha : a.IsAmple) :
    ∃ (X' : Scheme.{u}) (_ : X'.Over (Spec (.of (Fp.{u} p)))) (_ : X'.IsProjectiveOver (Fp.{u} p))
      (hX' : (p : Γ(X', ⊤)) = 0) (e' : F' ≅ perfectPoints p (X'.perfection p hX'))
      (g : X'.perfection p hX' ⟶ X.perfection p hX) (P : InvertibleSheaf (X'.perfection p hX'))
      (j : ℕ), 0 < j ∧
        π ≫ e.hom = e'.hom ≫ perfectPointsMap p g ∧
        Nonempty ((PointModule.pullback e'.hom).obj ((pointModuleFunctor p _).obj P.obj) ≅
          (PresheafOfModulesOfCommRing.exteriorPower r).obj N) ∧
        (LineBundleClass.pullback g a ^ j * LineBundleClass.mk P).IsAmple := by
  obtain ⟨X', o, h, hX', e', g, P, h₁, h₂, h₃⟩ :=
    PointModule.IsUniversalQuotient.exists_isProjectiveOver_iso_perfectPoints (Fp.{u} p)
      (q := q) ⟨hN, hq _, huniv _⟩ hM e
  obtain ⟨j, hj, hj'⟩ := h₃ a ha
  exact ⟨X', o, h, hX', e', g, P, j, hj, h₁, h₂, hj'⟩
#print axioms old
#print axioms TauCeti.isUniversalQuotient_pointModuleGrassmannianQuotientπ
#print axioms TauCeti.PointModule.appAt_pullbackExteriorPowerIso_hom_mk
#check @old
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mods := [`TauCeti.RingTheory.Perfect.PointModule.UniversalQuotient,`TauCeti.RingTheory.Perfect.PointModule.PullbackExteriorPower,`TauCeti.AlgebraicGeometry.Grassmannian.Relative.AffinePoints,`TauCeti.AlgebraicGeometry.Frobenius.Perfection.Points,`TauCeti.AlgebraicGeometry.Grassmannian.Perfect.Functor,`TauCeti.AlgebraicGeometry.Grassmannian.Perfect.Projective]
  for (n,_) in env.constants.map₁.toList do
    if let some i := env.getModuleIdxFor? n then
      let m := env.header.moduleNames[i.toNat]!
      if mods.contains m && !n.isInternal then
        let ax ← liftCoreM (collectAxioms n)
        logInfo m!"{n}: {ax.toList}"
#check @AlgebraicGeometry.Scheme.Modules.appAt_pointModuleGrassmannianQuotientπ
#lint only unusedArguments simpNF docBlame defLemma synTaut checkUnivs in all
