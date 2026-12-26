/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Frobenius.Perfect.Points
public import TauCeti.AlgebraicGeometry.Frobenius.Perfection.Basic
public import TauCeti.RingTheory.Perfect.PointModule.NoetherianCover

import TauCeti.AlgebraicGeometry.Scheme.NatCastLocus
import TauCeti.AlgebraicGeometry.Scheme.ToSpecZMod

/-!
# Noetherian covers of functors of points of perfections

The functor of points on perfect rings of a scheme `Y` whose underlying space is noetherian has a
noetherian cover in the sense of `TauCeti.HasNoetherianCover`
(`TauCeti.hasNoetherianCover_perfectPoints`). If `Y` is perfect, then the points `Spec Γ(Y, V) ⟶ Y`
for finitely many affine opens `V` are such a cover. In general, `Y` has the same points on perfect
rings as the perfection of its closed subscheme `p = 0`, whose underlying space is noetherian too.

If `X` is of finite type over `𝔽_p` and `Y` is a noetherian scheme with `p = 0`, for instance also
of finite type over `𝔽_p`, then `X ×_{𝔽_p} Y` is noetherian. The product of the perfections of `X`
and `Y` is the perfection of this scheme, so the pairs of points of `X^perf` and `Y^perf` have a
noetherian cover as well (`TauCeti.hasNoetherianCover_prod_perfectPoints_perfection`).

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Section 3 and proof of Theorem 8.3.
-/

public section

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace TauCeti.AlgebraicGeometry

universe u

namespace TauCeti

variable {p : ℕ} [Fact p.Prime] {X Y : Scheme.{u}}

/-- The case of a perfect scheme in `TauCeti.hasNoetherianCover_perfectPoints`: the rings of
sections of finitely many affine opens give a noetherian cover. -/
private theorem hasNoetherianCover_perfectPoints_of_isPerfect [Y.IsPerfect p] [NoetherianSpace Y] :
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

/-- **The functor of points on perfect rings of a scheme with noetherian underlying space has a
noetherian cover.** -/
theorem hasNoetherianCover_perfectPoints [NoetherianSpace Y] :
    HasNoetherianCover (perfectPoints p Y) := by
  obtain ⟨Z, i, _, -, hZ, hi⟩ := Y.exists_isClosedImmersion_natCast_eq_zero p
  let π := Z.fromPerfection p hZ
  have : NoetherianSpace Z := i.isClosedEmbedding.isInducing.noetherianSpace
  have : NoetherianSpace (Z.perfection p hZ) :=
    (IsUniversalHomeomorphism.isHomeomorph π).isInducing.noetherianSpace
  refine .of_surjective (κ := Unit) (fun _ ↦ hasNoetherianCover_perfectPoints_of_isPerfect)
    (fun _ ↦ perfectPointsMap p (π ≫ i)) fun K _ (y : Spec K.obj ⟶ Y) ↦ ?_
  obtain ⟨z, rfl⟩ := hi y (PerfAlg.isPerfect_Spec K).natCast_eq_zero
  obtain ⟨w, rfl⟩ := (Scheme.bijective_comp_fromPerfection (hX := hZ)).surjective z
  exact ⟨(), w, (Category.assoc w π i).symm⟩

/-- **The pairs of points of the perfections of a scheme `X` of finite type over `𝔽_p` and a
noetherian scheme `Y` with `p = 0` have a noetherian cover.** They are the points of the perfection
of the fibre product over `𝔽_p`, which is of finite type over `Y` and hence noetherian. For
instance, `Y` can be of finite type over `𝔽_p` too. -/
theorem hasNoetherianCover_prod_perfectPoints_perfection (f : X ⟶ Spec (.of (Fp.{u} p)))
    [LocallyOfFiniteType f] [QuasiCompact f] [IsNoetherian Y] (hX : (p : Γ(X, ⊤)) = 0)
    (hY : (p : Γ(Y, ⊤)) = 0) :
    HasNoetherianCover (FunctorToTypes.prod (perfectPoints p (X.perfection p hX))
      (perfectPoints p (Y.perfection p hY))) := by
  let g : Y ⟶ Spec (.of (Fp.{u} p)) := Y.toSpecZMod hY
  have hP : (p : Γ(pullback f g, ⊤)) = 0 := Scheme.natCast_eq_zero_of_hom (pullback.fst f g) hX
  have : CompactSpace ↥(pullback f g) :=
    QuasiCompact.compactSpace_of_compactSpace (pullback.snd f g)
  have : IsNoetherian (pullback f g) :=
    { LocallyOfFiniteType.isLocallyNoetherian (pullback.snd f g) with }
  have : NoetherianSpace ((pullback f g).perfection p hP) :=
    (IsUniversalHomeomorphism.isHomeomorph
      ((pullback f g).fromPerfection p hP)).isInducing.noetherianSpace
  refine .of_surjective (κ := Unit) (fun _ ↦ hasNoetherianCover_perfectPoints)
    (fun _ ↦ FunctorToTypes.prod.lift (perfectPointsMap p ((pullback.fst f g).perfection p hP hX))
      (perfectPointsMap p ((pullback.snd f g).perfection p hP hY))) fun K _ q ↦ ?_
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
