/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import TauCeti.AlgebraicGeometry.Modules.Pullback.Flat
import TauCeti.AlgebraicGeometry.Modules.Stalk.Exact
import TauCeti.AlgebraicGeometry.Modules.Stalk.Pushforward
import TauCeti.Topology.Sheaves.ClosedEmbedding

/-!
# The restriction of a sheaf of modules along a morphism

For a morphism of schemes `g : T ⟶ S` and a sheaf of modules `M` on `S`, this file names the unit
`M ⟶ g_* g^* M` of the adjunction `g^* ⊣ g_*`, with its source and target written as `M` and
`g_* g^* M` instead of as values of composite functors (`AlgebraicGeometry.Scheme.Modules.res`), and
computes it on sections (`AlgebraicGeometry.Scheme.Modules.res_app_apply`).

For a closed immersion `g` the restriction is an epimorphism, for every sheaf of modules `M`
(`AlgebraicGeometry.Scheme.Modules.epi_res_of_isClosedImmersion`), and its kernel consists of the
sections of `M` that vanish on `T`. The proof is on stalks. At a point `g t` the restriction is the
map `M_{g t} ⟶ 𝒪_{T,t} ⊗ M_{g t}`, which is surjective because `𝒪_{S,g t} ⟶ 𝒪_{T,t}` is. Away from
the closed subset `g(T)` the stalk of `g_* g^* M` is zero.
-/

public section

open CategoryTheory
open TauCeti.SheafOfModules (pullbackStalkEquiv stalkAlgebra toPullbackStalk toPullbackStalk_apply
  toPullbackStalk_germ)

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {S T : Scheme.{u}} (g : T ⟶ S)

/-- The restriction `M ⟶ g_* g^* M` along a morphism of schemes `g`: the unit of `g^* ⊣ g_*`. -/
noncomputable abbrev res (M : S.Modules) : M ⟶ (pushforward g).obj ((pullback g).obj M) :=
  (pullbackPushforwardAdjunction g).unit.app M

/-- On sections, the restriction `M ⟶ g_* g^* M` is pullback of sections along `g`. -/
lemma res_app_apply (M : S.Modules) (V : S.Opens) (s : Γ(M, V)) :
    (res g M).app V s = g.pullbackSections M V s :=
  (g.pullbackSections_apply M V s).symm

/-- The restriction `M ⟶ g_* g^* M` is natural in `M`. -/
@[reassoc]
lemma res_naturality {M N : S.Modules} (a : M ⟶ N) :
    a ≫ res g N = res g M ≫ (pushforward g).map ((pullback g).map a) :=
  (pullbackPushforwardAdjunction g).unit.naturality a

/-! ### Restriction to a closed subscheme -/

/-- If `𝒪_{S,g t} ⟶ 𝒪_{T,t}` is surjective, then so is the map `M_{g t} ⟶ (g^* M)_t` of stalks,
since `(g^* M)_t` is the extension of scalars of `M_{g t}`. -/
private lemma toPullbackStalk_surjective (M : S.Modules) (t : T)
    (h : Function.Surjective (g.stalkMap t)) :
    Function.Surjective (toPullbackStalk g.toRingCatSheafHom M t) := by
  let := stalkAlgebra g.toRingCatSheafHom t
  intro z
  obtain ⟨w, rfl⟩ := (pullbackStalkEquiv g.toRingCatSheafHom M t).surjective z
  obtain ⟨m, rfl⟩ := TensorProduct.mk_surjective _ _ _
    (by simpa [RingHom.algebraMap_toAlgebra] using h) w
  exact ⟨m, toPullbackStalk_apply g.toRingCatSheafHom M t m⟩

/-- On stalks at `g t`, the restriction `M ⟶ g_* g^* M` followed by `(g_* g^* M)_{g t} ⟶ (g^* M)_t`
is the canonical map `M_{g t} ⟶ (g^* M)_t`. -/
private lemma stalkPushforwardₛₗ_stalkₗ_res (M : S.Modules) (t : T)
    (m : M.presheaf.stalk (g t)) :
    stalkPushforwardₛₗ g ((pullback g).obj M) t ((res g M).stalkₗ (g t) m) =
      toPullbackStalk g.toRingCatSheafHom M t m := by
  obtain ⟨U, hU, m, rfl⟩ := M.presheaf.exists_germ_eq m
  rw [Hom.stalkₗ_germ]
  exact (stalkPushforwardₛₗ_germ g _ t U hU _).trans
    (toPullbackStalk_germ g.toRingCatSheafHom M t U hU m).symm

/-- **Restriction to a closed subscheme is surjective**: for a closed immersion `g` and any sheaf of
modules `M`, the restriction `M ⟶ g_* g^* M` is an epimorphism. -/
instance epi_res_of_isClosedImmersion [IsClosedImmersion g] (M : S.Modules) : Epi (res g M) := by
  refine Preadditive.epi_of_isZero_cokernel _ ((isZero_iff_forall_subsingleton_stalk _).2 fun s ↦
    (res g M).subsingleton_stalk_cokernel_of_surjective_stalkₗ ?_)
  by_cases hs : s ∈ Set.range g
  · obtain ⟨t, rfl⟩ := hs
    intro z
    obtain ⟨m, hm⟩ := toPullbackStalk_surjective g M t (g.stalkMap_surjective t)
      (stalkPushforwardₛₗ g _ t z)
    exact ⟨m, (stalkPushforwardₛₗ_bijective g _ t g.isEmbedding.isInducing).1
      ((stalkPushforwardₛₗ_stalkₗ_res g M t m).trans hm)⟩
  · have := AddCommGrpCat.subsingleton_of_isZero
      (TauCeti.Topology.isZero_stalk_pushforward_of_notMem_closure_range g.base
        ((TauCeti.AlgebraicGeometry.Scheme.Modules.toSheaf T).obj ((pullback g).obj M))
        (y := s) (by rwa [g.isClosedEmbedding.isClosed_range.closure_eq]))
    exact fun z ↦ ⟨0, this.elim _ _⟩

end AlgebraicGeometry.Scheme.Modules
