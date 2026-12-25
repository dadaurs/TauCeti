import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Resolution.Basic
open TauCeti TauCeti.ProjectiveLattice TauCeti.AffineGrassmannian CategoryTheory Finset
universe u
variable {p : ℕ} [Fact p.Prime] {n : ℕ}
-- `μ = 0`: exactly one point, the constant chain
example (A : PerfAlg.{u} p) : Nonempty (Unique ((demazureResolution p n (fun _ ↦ 0)).obj A)) := by
  refine ⟨⟨⟨⟨fun _ ↦ standard _ _ _, rfl, fun i ↦ by simp [isModification_zero_iff]⟩⟩, fun c ↦ ?_⟩⟩
  refine Subtype.ext (funext fun i ↦ ?_)
  have h := c.property.2.eq_of_sup_le (i := i) (by simp)
  have h0 := c.property.2.eq_of_sup_le (i := 0) (by simp)
  exact h.trans (h0.symm.trans c.property.1)
