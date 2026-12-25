module

public import TauCeti.AlgebraicGeometry.Modules.Sheaf
import TauCeti.AlgebraicGeometry.Modules.Tensor.Product
import Mathlib.CategoryTheory.Limits.Types.Pullbacks

public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} {P M N L : X.Modules} {a : P ⟶ M} {b : P ⟶ N} {c : M ⟶ L} {d : N ⟶ L}

theorem isPullback_of_isBasis (h : a ≫ c = b ≫ d) {κ : Type*} {V : κ → X.Opens}
    (hV : TopologicalSpace.Opens.IsBasis (Set.range V))
    (H : ∀ (k : κ) (x : Γ(M, V k)) (z : Γ(N, V k)), c.app (V k) x = d.app (V k) z →
      ∃! s : Γ(P, V k), a.app (V k) s = x ∧ b.app (V k) s = z) : IsPullback a b c d := by
  let φ : P ⟶ Limits.pullback c d := Limits.pullback.lift a b h
  have hφ (k : κ) (s : Γ(P, V k)) : (Limits.pullback.fst c d).app (V k) (φ.app (V k) s) = a.app (V k) s ∧
      (Limits.pullback.snd c d).app (V k) (φ.app (V k) s) = b.app (V k) s := by
    simp only [← ConcreteCategory.comp_apply, ← Hom.comp_app, φ, Limits.pullback.lift_fst,
      Limits.pullback.lift_snd, and_self]
  have hφ' (k : κ) (t : Γ(Limits.pullback c d, V k)) : c.app (V k) ((Limits.pullback.fst c d).app (V k) t) =
      d.app (V k) ((Limits.pullback.snd c d).app (V k) t) := by
    simp only [← ConcreteCategory.comp_apply, ← Hom.comp_app, Limits.pullback.condition]
  have : IsIso φ := by
    refine Hom.isIso_of_isBasis φ hV fun k ↦ (ConcreteCategory.isIso_iff_bijective _).2
      ⟨fun s s' hs ↦ ?_, fun t ↦ ?_⟩
    · exact (H k _ _ ((hφ' k (φ.app (V k) s)))).unique (by simp [hφ]) (by simp [hs, hφ])
    · obtain ⟨s, ⟨h₁, h₂⟩, -⟩ := H k _ _ (hφ' k t)
      -- Sections over an open preserve limits, so a section of the fibre product is determined by
      -- its two components.
      exact ⟨s, Types.ext_of_isPullback ((IsPullback.of_hasPullback c d).map
        (sectionsFunctor (V k) ⋙ CategoryTheory.forget _))
        ((hφ k s).1.trans h₁) ((hφ k s).2.trans h₂)⟩
  exact .of_iso_pullback ⟨h⟩ (asIso φ) (Limits.pullback.lift_fst ..) (Limits.pullback.lift_snd ..)

end AlgebraicGeometry.Scheme.Modules
