/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Frobenius.Perfect.Points
public import TauCeti.AlgebraicGeometry.Frobenius.Perfection
public import TauCeti.RingTheory.Perfect.PointModule.NoetherianCover

import Mathlib.AlgebraicGeometry.Noetherian
import TauCeti.AlgebraicGeometry.Scheme.ToSpecZMod

/-!
# Noetherian covers of functors of points of perfections

The functor of points of a perfect scheme whose underlying space is noetherian has a noetherian
cover in the sense of `TauCeti.HasNoetherianCover`: the points `Spec Γ(Y, V) ⟶ Y` for finitely many
affine opens `V` (`TauCeti.hasNoetherianCover_perfectPoints`). This applies to the perfection of a
noetherian scheme, which has the same underlying space.

The product of the perfections of two schemes `X`, `Y` of finite type over `𝔽_p` is the perfection
of `X ×_{𝔽_p} Y`, so the pairs of points of `X^perf` and `Y^perf` have a noetherian cover as well
(`TauCeti.hasNoetherianCover_prod_perfectPoints_perfection`).

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Section 3 and proof of Theorem 8.3.
-/

public section

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace TauCeti.AlgebraicGeometry

universe u

namespace TauCeti

variable {p : ℕ} [Fact p.Prime] {X Y : Scheme.{u}}

/-- **The functor of points of a perfect scheme with noetherian underlying space has a noetherian
cover**, by the rings of sections of finitely many affine opens. -/
theorem hasNoetherianCover_perfectPoints [Y.IsPerfect p] [NoetherianSpace Y] :
    HasNoetherianCover (perfectPoints p Y) := by
  obtain ⟨T, hT⟩ := (NoetherianSpace.isCompact (Set.univ : Set Y)).elim_finite_subcover
    (fun V : Y.affineOpens ↦ (V.val : Set Y)) (fun V ↦ V.val.isOpen) fun y _ ↦ by
      simpa using congr(y ∈ $(iSup_affineOpens_eq_top Y))
  have (V : T) : NoetherianSpace (PrimeSpectrum (perfectSections p Y V.val.val).obj) :=
    have := V.val.property.isOpenImmersion_fromSpec
    V.val.property.fromSpec.isOpenEmbedding.isInducing.noetherianSpace
  refine .of_finite (κ := T) (A := fun V ↦ perfectSections p Y V.val.val)
    (fun V ↦ V.val.property.fromSpec) fun K hK (y : Spec K.obj ⟶ Y) ↦ ?_
  let := hK.toField
  have : Subsingleton (Spec K.obj) := inferInstanceAs (Subsingleton (PrimeSpectrum K.obj))
  obtain ⟨V, hV, hyV⟩ := Set.mem_iUnion₂.mp (hT (Set.mem_univ (y (IsLocalRing.closedPoint K.obj))))
  obtain ⟨f, hf⟩ := V.property.exists_specMap_comp_fromSpec_eq (A := K) y fun z _ ↦
    Subsingleton.elim (IsLocalRing.closedPoint K.obj) z ▸ hyV
  exact ⟨⟨V, hV⟩, f, hf⟩

/-- **The pairs of points of the perfections of two schemes of finite type over `𝔽_p` have a
noetherian cover.** They are the points of the perfection of the fibre product over `𝔽_p`, which is
a noetherian scheme. -/
theorem hasNoetherianCover_prod_perfectPoints_perfection (f : X ⟶ Spec (.of (Fp.{u} p)))
    [LocallyOfFiniteType f] [QuasiCompact f] (g : Y ⟶ Spec (.of (Fp.{u} p)))
    [LocallyOfFiniteType g] [QuasiCompact g] (hX : (p : Γ(X, ⊤)) = 0) (hY : (p : Γ(Y, ⊤)) = 0) :
    HasNoetherianCover (FunctorToTypes.prod (perfectPoints p (X.perfection p hX))
      (perfectPoints p (Y.perfection p hY))) := by
  have hP : (p : Γ(pullback f g, ⊤)) = 0 := Scheme.natCast_eq_zero_of_hom (pullback.fst f g) hX
  have : CompactSpace ↥(pullback f g) := (quasiCompact_iff_compactSpace (pullback.fst f g ≫ f)).mp
    inferInstance
  have : IsNoetherian (pullback f g) :=
    { LocallyOfFiniteType.isLocallyNoetherian (pullback.fst f g ≫ f) with }
  have : NoetherianSpace ((pullback f g).perfection p hP) :=
    (IsUniversalHomeomorphism.isHomeomorph
      ((pullback f g).fromPerfection p hP)).isInducing.noetherianSpace
  refine .of_surjective (κ := Unit) (fun _ ↦ hasNoetherianCover_perfectPoints)
    (fun _ ↦ FunctorToTypes.prod.lift (perfectPointsMap p ((pullback.fst f g).perfection p hP hX))
      (perfectPointsMap p ((pullback.snd f g).perfection p hP hY))) fun K hK q ↦ ?_
  let x : Spec K.obj ⟶ X.perfection p hX := q.1
  let y : Spec K.obj ⟶ Y.perfection p hY := q.2
  -- Any two points agree over `𝔽_p`, so `x` and `y` define a point of the fibre product.
  let z : Spec K.obj ⟶ pullback f g := pullback.lift (x ≫ X.fromPerfection p hX)
    (y ≫ Y.fromPerfection p hY) (Subsingleton.elim _ _)
  let w : Spec K.obj ⟶ (pullback f g).perfection p hP := (Scheme.homPerfectionEquiv _ p hP _).symm z
  have hx : w ≫ (pullback.fst f g).perfection p hP hX = x :=
    Scheme.perfection_hom_ext (by simp [w, z])
  have hy : w ≫ (pullback.snd f g).perfection p hP hY = y :=
    Scheme.perfection_hom_ext (by simp [w, z])
  exact ⟨(), w, Prod.ext hx hy⟩

end TauCeti
