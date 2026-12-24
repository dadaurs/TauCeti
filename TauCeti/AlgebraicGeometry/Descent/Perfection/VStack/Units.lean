/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.TensorProduct.Basic
public import TauCeti.AlgebraicGeometry.Frobenius.Perfect
public import TauCeti.AlgebraicGeometry.LineBundle.Affine.Automorphisms
public import TauCeti.AlgebraicGeometry.Morphisms.VSurjective
import Mathlib.AlgebraicGeometry.Morphisms.Descent
import TauCeti.AlgebraicGeometry.Descent.Perfection.VStack.Perfect
import TauCeti.AlgebraicGeometry.Descent.QuasicoherentSheaf.PullHom
import TauCeti.AlgebraicGeometry.Frobenius.Perfection
import TauCeti.RingTheory.Perfect.VCoverDescent

/-!
# Global functions and units on perfect schemes satisfy v-descent

Let `p` be a prime, let `Y` be a perfect quasi-separated scheme over `𝔽_p` and let `f i : X i ⟶ Y`
be a finite v-surjective family of reduced quasi-compact schemes. No flatness is assumed. This file
shows that `Γ(Y, 𝒪)` is the equalizer of the two pullback maps from the product of the `Γ(X i, 𝒪)`
to the product of the `Γ(X i ×[Y] X j, 𝒪)`, and that the same holds for the groups of units.

If the `X i` are perfect and quasi-separated as well, then invertible modules and their morphisms
satisfy descent along `f`
(`AlgebraicGeometry.IsVSurjective.isEquivalence_toDescentData_invertiblePseudofunctor`). The
endomorphisms of the structure sheaf of a scheme are the multiplications by global functions, and
its automorphisms are the multiplications by global units, so the statements are descent of the
endomorphisms and of the automorphisms of the trivial line bundle. The general case follows by
covering each `X i` by an affine perfect scheme, because a function on a reduced scheme is
determined by its pullback along a surjective morphism.

For a v-cover `A →+* B` of a perfect ring `A` with `B` reduced both sides are explicit: an
automorphism of the structure sheaf of `Spec B` is a unit `u` of `B`, and it is the pullback of an
automorphism of the structure sheaf of `Spec A` if and only if `u ⊗ 1 = 1 ⊗ u` in `B ⊗[A] B`.

## Main results

* `AlgebraicGeometry.IsVSurjective.existsUnique_appTop_eq_of_isPerfect`: gluing of global functions
  along `f`.
* `AlgebraicGeometry.IsVSurjective.existsUnique_units_appTop_eq_of_isPerfect`: gluing of global
  units along `f`.
* `RingHom.IsVCover.existsUnique_mapAut_pullback_eq_iff`: descent of automorphisms of invertible
  sheaves, for instance of the structure sheaf, along a v-cover of a perfect ring.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Theorem 4.1 (i) in degree zero and Corollary 4.4, both for Witt vectors of length one.
-/

public section

universe w u

open CategoryTheory Limits MonoidalCategory Opposite TauCeti.AlgebraicGeometry
  TauCeti.AlgebraicGeometry.Descent
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat (pullHom)

namespace AlgebraicGeometry.IsVSurjective

/-- Endomorphisms of an invertible module are the multiplications by global functions. -/
private theorem bijective_homMk_qcohSmul {Z : Scheme.{u}}
    (M : invertiblePseudofunctor.obj (.mk (op Z))) :
    Function.Bijective fun r : Γ(Z, ⊤) ↦ (ObjectProperty.homMk (qcohSmul M.obj r) : M ⟶ M) := by
  have hM : SheafOfModules.isInvertible Z M.obj.obj := M.property
  refine ⟨fun r s h ↦ Scheme.Modules.globalSectionsSmul_injective M.obj.obj
    congr(($h).hom.hom), fun φ ↦ ?_⟩
  obtain ⟨r, hr, -⟩ := Scheme.Modules.existsUnique_globalSectionsSmul_eq M.obj.obj φ.hom.hom
  exact ⟨r, ObjectProperty.hom_ext _ (ObjectProperty.hom_ext _ hr)⟩

/-- A function on a reduced scheme is determined by its pullbacks along a jointly surjective
family. -/
private theorem eq_of_forall_appTop_eq {ι : Type*} {Y : Scheme.{u}} [IsReduced Y]
    {X : ι → Scheme.{u}} {f : ∀ i, X i ⟶ Y} (hf : ∀ y : Y, ∃ i, y ∈ Set.range (f i)) {s t : Γ(Y, ⊤)}
    (h : ∀ i, (f i).appTop s = (f i).appTop t) : s = t := by
  rw [← sub_eq_zero, ← basicOpen_eq_bot_iff, eq_bot_iff]
  intro y hy
  obtain ⟨i, x, rfl⟩ := hf y
  have hx : x ∈ f i ⁻¹ᵁ Y.basicOpen (s - t) := hy
  have h0 : (f i).app ⊤ (s - t) = 0 := by rw [map_sub, sub_eq_zero]; exact h i
  rwa [Scheme.Hom.preimage_basicOpen, h0, Scheme.basicOpen_zero] at hx

/-- A quasi-compact scheme over `𝔽_p` has a v-cover by an affine perfect scheme: the perfection of
the disjoint union of a finite affine open cover. -/
private theorem exists_isAffine_isPerfect_isVSurjective (p : ℕ) [Fact p.Prime] (X : Scheme.{u})
    [CompactSpace X] (hX : (p : Γ(X, ⊤)) = 0) :
    ∃ (Z : Scheme.{u}) (g : Z ⟶ X), IsAffine Z ∧ Z.IsPerfect p ∧
      IsVSurjective fun _ : Unit ↦ g := by
  -- Instance search does not identify the eta-expanded form of the property `Flat`.
  have : IsZariskiLocalAtSource @Flat.{u} := HasRingHomProperty.instIsZariskiLocalAtSource
  have : MorphismProperty.ContainsIdentities @Flat.{u} :=
    MorphismProperty.IsMultiplicative.toContainsIdentities
  obtain ⟨W, q, _, hq, _⟩ := X.exists_hom_isAffine_of_isZariskiLocalAtSource @Flat
  have hW : (p : Γ(W, ⊤)) = 0 := Scheme.natCast_eq_zero_of_hom q hX
  have h₁ : IsVSurjective fun _ : Unit ↦ q := .of_flat (fun _ ↦ hq) fun x ↦ ⟨(), q.surjective x⟩
  have h₂ : IsVSurjective fun _ : Unit ↦ W.fromPerfection p hW :=
    .of_universallyClosed (fun _ ↦ inferInstance) fun x ↦ ⟨(), (W.fromPerfection p hW).surjective x⟩
  exact ⟨W.perfection p hW, W.fromPerfection p hW ≫ q,
    isAffine_of_isAffineHom (W.fromPerfection p hW), inferInstance,
    (h₁.comp fun _ ↦ h₂).of_refinement fun _ ↦ ⟨(), 𝟙 _, Category.id_comp _⟩⟩

variable (p : ℕ) [Fact p.Prime] {ι : Type w} [Finite ι] {Y : Scheme.{u}} {X : ι → Scheme.{u}}
  [QuasiSeparatedSpace Y] [Y.IsPerfect p] [∀ i, CompactSpace (X i)] {f : ∀ i, X i ⟶ Y}

include p in
/-- Gluing of global functions when the `X i` are perfect and quasi-separated as well. This is
descent of the endomorphisms of the trivial line bundle. -/
private theorem existsUnique_appTop_eq_of_forall_isPerfect [∀ i, QuasiSeparatedSpace (X i)]
    [∀ i, (X i).IsPerfect p] (hf : IsVSurjective f) (r : ∀ i, Γ(X i, ⊤))
    (hr : ∀ i j, (pullback.fst (f i) (f j)).appTop (r i) =
      (pullback.snd (f i) (f j)).appTop (r j)) :
    ∃! s : Γ(Y, ⊤), ∀ i, (f i).appTop s = r i := by
  let O : invertiblePseudofunctor.obj (.mk (op Y)) :=
    (invertiblePseudofunctorEquiv Y).inverse.obj (𝟙_ (InvertibleSheaf Y))
  -- The multiplications by the `r i` are a descent datum of endomorphisms of the structure sheaf.
  have h := hf.existsUnique_map_eq_of_isPerfect p invertiblePseudofunctor (M := O) (N := O)
    (fun i ↦ ObjectProperty.homMk (qcohSmul _ (r i))) fun i j ↦ by
      apply ObjectProperty.hom_ext
      exact (pullHom_qcohSmul (M := O.obj) (r i) _ _ rfl).trans
        ((congrArg _ (hr i j)).trans
          (pullHom_qcohSmul (M := O.obj) (r j) _ _ pullback.condition.symm).symm)
  refine (existsUnique_congr fun s ↦ forall_congr' fun i ↦ ?_).1
    ((bijective_homMk_qcohSmul O).existsUnique_iff.1 h)
  refine Iff.trans ?_ (bijective_homMk_qcohSmul
    ((invertiblePseudofunctor.map (f i).op.toLoc).toFunctor.obj O)).1.eq_iff
  exact Eq.congr_left (ObjectProperty.hom_ext _ (map_qcohSmul (f i) O.obj s))

variable [∀ i, IsReduced (X i)]

include p in
/-- **Global functions on perfect schemes glue along v-covers.** Let `Y` be a perfect
quasi-separated scheme over `𝔽_p` and `f i : X i ⟶ Y` a finite v-surjective family of reduced
quasi-compact schemes. Global functions `r i` on the `X i` whose pullbacks to `X i ×[Y] X j` agree
are the pullbacks of a unique global function on `Y`. -/
theorem existsUnique_appTop_eq_of_isPerfect (hf : IsVSurjective f) (r : ∀ i, Γ(X i, ⊤))
    (hr : ∀ i j, (pullback.fst (f i) (f j)).appTop (r i) =
      (pullback.snd (f i) (f j)).appTop (r j)) :
    ∃! s : Γ(Y, ⊤), ∀ i, (f i).appTop s = r i := by
  -- Replace each `X i` by an affine perfect scheme covering it.
  choose Z g hZ hZp hg using fun i ↦ exists_isAffine_isPerfect_isVSurjective p (X i)
    (Scheme.natCast_eq_zero_of_hom (f i) Scheme.IsPerfect.natCast_eq_zero)
  have hgf : IsVSurjective fun i ↦ g i ≫ f i :=
    (hf.comp hg).reindex (e := fun i ↦ ⟨i, ()⟩) fun ⟨i, _⟩ ↦ ⟨i, rfl⟩
  have key := hgf.existsUnique_appTop_eq_of_forall_isPerfect p (fun i ↦ (g i).appTop (r i))
    fun i j ↦ by
      have h := congr((pullback.map (g i ≫ f i) (g j ≫ f j) (f i) (f j) (g i) (g j) (𝟙 Y)
        (by simp) (by simp)).appTop $(hr i j))
      simpa only [← ConcreteCategory.comp_apply, ← Scheme.Hom.comp_appTop, pullback.lift_fst,
        pullback.lift_snd] using h
  refine (existsUnique_congr fun s ↦ forall_congr' fun i ↦ ?_).1 key
  rw [Scheme.Hom.comp_appTop, ConcreteCategory.comp_apply]
  exact ⟨fun h ↦ eq_of_forall_appTop_eq (hg i).exists_mem_range fun _ ↦ h, congrArg _⟩

include p in
/-- **Global units on perfect schemes glue along v-covers.** Let `Y` be a perfect quasi-separated
scheme over `𝔽_p` and `f i : X i ⟶ Y` a finite v-surjective family of reduced quasi-compact schemes.
Global units `u i` on the `X i` whose pullbacks to `X i ×[Y] X j` agree are the pullbacks of a
unique global unit on `Y`. This is descent of the automorphisms of the trivial line bundle. -/
theorem existsUnique_units_appTop_eq_of_isPerfect (hf : IsVSurjective f) (u : ∀ i, Γ(X i, ⊤)ˣ)
    (hu : ∀ i j, (pullback.fst (f i) (f j)).appTop (u i : Γ(X i, ⊤)) =
      (pullback.snd (f i) (f j)).appTop (u j : Γ(X j, ⊤))) :
    ∃! v : Γ(Y, ⊤)ˣ, ∀ i, (f i).appTop (v : Γ(Y, ⊤)) = u i := by
  obtain ⟨a, ha, -⟩ := hf.existsUnique_appTop_eq_of_isPerfect p (fun i ↦ (u i : Γ(X i, ⊤))) hu
  -- The inverses of the `u i` agree on the fibre products as well.
  obtain ⟨b, hb, -⟩ := hf.existsUnique_appTop_eq_of_isPerfect p (fun i ↦ (↑(u i)⁻¹ : Γ(X i, ⊤)))
    fun i j ↦ Units.inv_unique
      (u₁ := Units.map (pullback.fst (f i) (f j)).appTop.hom.toMonoidHom (u i))
      (u₂ := Units.map (pullback.snd (f i) (f j)).appTop.hom.toMonoidHom (u j)) (hu i j)
  have : IsReduced Y := Scheme.IsPerfect.isReduced (p := p)
  have hinj {s t : Γ(Y, ⊤)} (h : ∀ i, (f i).appTop s = (f i).appTop t) : s = t :=
    eq_of_forall_appTop_eq hf.exists_mem_range h
  have hab : a * b = 1 := hinj fun i ↦ by rw [map_mul, ha, hb, Units.mul_inv, map_one]
  exact ⟨.mkOfMulEqOne a b hab, ha, fun v hv ↦
    Units.ext (hinj fun i ↦ (hv i).trans (ha i).symm)⟩

end AlgebraicGeometry.IsVSurjective

open AlgebraicGeometry Scheme.Modules TensorProduct in
/-- **Descent of automorphisms of invertible sheaves along v-covers of perfect rings.** Let `A` be a
perfect ring in which `p = 0`, `A →+* B` a v-cover with `B` reduced, and `M` an invertible sheaf on
`Spec A`, for instance the structure sheaf. The automorphism of the pullback of `M` to `Spec B`
given by a unit `u` of `B` is the pullback of an automorphism of `M`, which is then unique, if and
only if `u ⊗ 1 = 1 ⊗ u` in `B ⊗[A] B`. -/
theorem RingHom.IsVCover.existsUnique_mapAut_pullback_eq_iff {A B : Type u} [CommRing A]
    [CommRing B] [Algebra A B] (p : ℕ) [Fact p.Prime] [PerfectRing A p] [IsReduced B]
    (h : (algebraMap A B).IsVCover) (hA : (p : A) = 0) (M : (Spec (.of A)).Modules)
    [SheafOfModules.isInvertible (Spec (.of A)) M] (u : Bˣ) :
    (∃! a : Aut M,
      (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap A B)))).mapAut M a =
        unitsMulEquivAut (R := .of B) _ u) ↔ (u : B) ⊗ₜ[A] (1 : B) = 1 ⊗ₜ (u : B) :=
  (h.isEffective_of_perfectRing p hA).existsUnique_mapAut_pullback_eq_iff
    (h.injective_algebraMap_of_perfectRing p hA) M u
