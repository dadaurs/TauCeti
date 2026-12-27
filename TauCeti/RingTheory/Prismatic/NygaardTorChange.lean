/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Monoidal.Tor.ChangeOfRings
public import TauCeti.CategoryTheory.Abelian.LeftDerived.Comp
import TauCeti.Algebra.Category.ModuleCat.Monoidal.ChangeOfRings
import TauCeti.Algebra.Category.ModuleCat.Monoidal.Tor.Basic

/-!
# Change of rings for the Tor test in completed base change

Extension need only be acyclic on the module being resolved. This
allows changing the base ring in the Tor test without assuming flatness
of the change of rings. The resulting Tor comparison is an isomorphism
of modules over the original ring.
-/

public noncomputable section

open CategoryTheory Limits MonoidalCategory HomologicalComplex

universe u

namespace TauCeti.Prismatic.Nygaard

section Resolution

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasProjectiveResolutions C] (F : C ⥤ D) [F.Additive] [PreservesFiniteColimits F]
  [F.PreservesProjectiveObjects] {X : C} (P : ProjectiveResolution X)
  (h : ∀ n : ℕ, 0 < n → IsZero ((F.leftDerived n).obj X))

/-- An additive right exact functor preserving projectives sends
a resolution of an acyclic object to a projective resolution. -/
@[expose] def acyclicResolution : ProjectiveResolution (F.obj X) where
  complex := (F.mapHomologicalComplex _).obj P.complex
  projective n := F.projective_obj_of_projective (P.projective n)
  π := (ChainComplex.toSingle₀Equiv _ _).symm ⟨F.map (P.π.f 0), by
    dsimp
    rw [← F.map_comp, P.complex_d_comp_π_f_zero, F.map_zero]⟩
  quasiIso := by
    constructor
    intro n
    cases n with
    | zero =>
      rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros']
      · dsimp
        rw [ShortComplex.exact_and_epi_g_iff_g_is_cokernel]
        refine ⟨IsColimit.ofIsoColimit
          (CokernelCofork.mapIsColimit _ P.isColimitCokernelCofork F) ?_⟩
        refine Cofork.ext (Iso.refl _) ?_
        refine (Category.comp_id (F.map (P.π.f 0))).trans ?_
        exact (ChainComplex.toSingle₀Equiv_symm_apply_f_zero
          (C := (F.mapHomologicalComplex _).obj P.complex) (F.map (P.π.f 0))
          (by dsimp; rw [← F.map_comp, P.complex_d_comp_π_f_zero, F.map_zero])).symm
      all_goals first | rfl |
        exact ((F.mapHomologicalComplex _).obj P.complex).shape 0 0 (by simp)
    | succ n =>
      rw [quasiIsoAt_iff_exactAt' _ _ (ChainComplex.exactAt_succ_single_obj _ _),
        HomologicalComplex.exactAt_iff_isZero_homology]
      exact (h _ n.succ_pos).of_iso (P.isoLeftDerivedObj F _).symm

end Resolution

variable {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B)
  (X : ModuleCat.{u} A) (Y : ModuleCat.{u} B)
  (h : ∀ n : ℕ, 0 < n → IsZero (((Tor (ModuleCat.{u} A) n).obj X).obj
    ((ModuleCat.restrictScalars f).obj (ModuleCat.of B B))))

local notation "E" => (ModuleCat.extendScalars f : ModuleCat A ⥤ ModuleCat B)
local notation "R" => (ModuleCat.restrictScalars f : ModuleCat B ⥤ ModuleCat A)

include h in
theorem isZero_leftDerived_extend (n : ℕ) (hn : 0 < n) :
    IsZero (((E).leftDerived n).obj X) := by
  have hz := (h n hn).of_iso ((leftDerivedExtendScalarsIsoTor f n).app X)
  exact (IsZero.iff_id_eq_zero _).mpr ((R).map_injective (hz.eq_of_src _ _))

/-- Under Tor independence of `X` and `B` over `A`, the projection
formula computes Tor against an arbitrary `B`-module `Y`. -/
def torChangeIso (n : ℕ) :
    (R).obj (((Tor (ModuleCat.{u} B) n).obj Y).obj ((E).obj X)) ≅
      ((Tor (ModuleCat.{u} A) n).obj ((R).obj Y)).obj X := by
  have := (ModuleCat.extendRestrictScalarsAdj.{u, u, u} f).isLeftAdjoint
  have : (E).PreservesProjectiveObjects :=
    Functor.preservesProjectiveObjects_of_adjunction_of_preservesEpimorphisms
      (ModuleCat.extendRestrictScalarsAdj f)
  let P := projectiveResolution X
  let Q := acyclicResolution (E) P (isZero_leftDerived_extend f X h)
  exact (Functor.leftDerivedCompIso (tensorLeft Y) (R) (tensorLeft Y ⋙ R)
      (Iso.refl _) n).app ((E).obj X) ≪≫
    Q.isoLeftDerivedObj (tensorLeft Y ⋙ R) n ≪≫
    (HomologicalComplex.homologyFunctor (ModuleCat A) _ n).mapIso
      ((Functor.mapHomologicalComplexCompIso
        (ModuleCat.extendScalarsCompTensorLeftIso f Y) _).app P.complex) ≪≫
    (P.isoLeftDerivedObj (tensorLeft ((R).obj Y)) n).symm

include h in
theorem isZero_torChange_iff (n : ℕ) :
    IsZero (((Tor (ModuleCat.{u} A) n).obj ((R).obj Y)).obj X) ↔
      IsZero (((Tor (ModuleCat.{u} B) n).obj Y).obj ((E).obj X)) := by
  rw [← (torChangeIso f X Y h n).isZero_iff]
  exact ⟨fun hz ↦ (IsZero.iff_id_eq_zero _).mpr ((R).map_injective (hz.eq_of_src _ _)),
    fun hz ↦ (R).map_isZero hz⟩

variable {S : Type u} [CommRing S] (g : S →+* B) (Z : ModuleCat.{u} S)
  (hs : ∀ n : ℕ, 0 < n → IsZero (((Tor (ModuleCat.{u} S) n).obj Z).obj
    ((ModuleCat.restrictScalars g).obj (ModuleCat.of B B))))
  (e : (ModuleCat.extendScalars f).obj X ≅ (ModuleCat.extendScalars g).obj Z)

include h hs e in
/-- Two successive changes of rings. If the derived reductions of `X`
and `Z` agree as discrete modules, Tor testing against `Y` can be moved
from `A` to `S`. -/
theorem isZero_tor_iff_of_common_reduction (n : ℕ) :
    IsZero (((Tor (ModuleCat.{u} A) n).obj ((R).obj Y)).obj X) ↔
      IsZero (((Tor (ModuleCat.{u} S) n).obj ((ModuleCat.restrictScalars g).obj Y)).obj Z) := by
  rw [isZero_torChange_iff f X Y h, isZero_torChange_iff g Z Y hs]
  exact (((Tor (ModuleCat.{u} B) n).obj Y).mapIso e).isZero_iff

include h hs e in
theorem isZero_tor_of_flat_restriction
    [Module.Flat S ((ModuleCat.restrictScalars g).obj Y)] (n : ℕ) (hn : 0 < n) :
    IsZero (((Tor (ModuleCat.{u} A) n).obj ((R).obj Y)).obj X) := by
  rw [isZero_tor_iff_of_common_reduction f X Y h g Z hs e]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact ModuleCat.isZero_Tor_succ_of_flat _ _ m

end TauCeti.Prismatic.Nygaard
