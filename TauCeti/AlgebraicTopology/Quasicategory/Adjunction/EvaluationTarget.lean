/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.FunctorCategory
public import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.Limit
public import TauCeti.AlgebraicTopology.Quasicategory.Stable

/-!
# The target of an edge is a left adjoint

For a quasicategory `C`, the evaluation `Fun(Δ[1], C) ⟶ C` at the vertex `1`, which sends an edge
to its target, is left adjoint to the inclusion of the identities. So it preserves all colimits
that exist in `Fun(Δ[1], C)`, without any assumption on the colimits of `C`.

## Main results

* `SSet.coslice.isColimit_evalAt_last`: evaluation at the last vertex of `Δ[n]` preserves
  colimit cocones.
* `SSet.IsPushoutSquare.comp_evalAt_one`: the target functor preserves pushout squares.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial
open Opposite

namespace SSet

open QCat Homotopy

private abbrev simplex (n : ℕ) : QCat.{u} := ⟨Δ[n], inferInstance⟩

private noncomputable abbrev toPoint (n : ℕ) : simplex.{u} n ⟶ simplex 0 :=
  ObjectProperty.homMk (stdSimplex.isTerminalObj₀.from _)

private noncomputable abbrev last (n : ℕ) : simplex.{u} 0 ⟶ simplex n :=
  ObjectProperty.homMk (const (stdSimplex.obj₀Equiv.symm (Fin.last n)))

/-- The inclusion of the last vertex of a simplex is right adjoint to the map to the point. -/
private noncomputable def lastAdjunction (n : ℕ) :
    Bicategory.Adjunction (toPoint.{u} n) (last n) := by
  let H : Homotopy (𝟙 (Δ[n] : SSet.{u}))
      (stdSimplex.isTerminalObj₀.from _ ≫ const (stdSimplex.obj₀Equiv.symm (Fin.last n))) :=
    .mk' (stdSimplex.contractionLast n).h (by simp) (by simp)
  let J : Homotopy (const (stdSimplex.obj₀Equiv.symm (Fin.last n)) ≫
      stdSimplex.isTerminalObj₀.from _) (𝟙 (Δ[0] : SSet.{u})) :=
    .mk' (fst _ _) (stdSimplex.isTerminalObj₀.hom_ext _ _) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  refine .ofHomotopies (F := toPoint n) (G := last n) H J ?_ ?_
  · let K : Homotopy (toPoint.{u} n).hom (toPoint n).hom := .mk' (fst _ _ ≫ (toPoint n).hom)
      (stdSimplex.isTerminalObj₀.hom_ext _ _) (stdSimplex.isTerminalObj₀.hom_ext _ _)
    exact (homotopyClass₂_comp_eq_of_h_eq (f := toPoint n) (g := toPoint n ≫ last n ≫ toPoint n)
      (by ext1; exact stdSimplex.isTerminalObj₀.hom_ext _ _) _ _
      (stdSimplex.isTerminalObj₀.hom_ext _ _) K (stdSimplex.isTerminalObj₀.hom_ext _ _)).trans
        (homotopyClass₂_eq_id (f := toPoint n) K rfl)
  · let K : Homotopy (last.{u} n).hom (last n).hom :=
      .mk' (fst _ _ ≫ (last n).hom) (by simp) (by simp)
    have h : (const (stdSimplex.obj₀Equiv.symm (Fin.last n)) : Δ[0] ⟶ (Δ[n] : SSet.{u})) ▷
        Δ[1] = lift (const (stdSimplex.obj₀Equiv.symm (Fin.last n))) (snd _ _) := by
      ext : 1 <;> simp
    have h' : (const (stdSimplex.obj₀Equiv.symm (Fin.last n)) : Δ[0] ⟶ (Δ[n] : SSet.{u})) ▷
        Δ[1] ≫ (stdSimplex.contractionLast n).h =
          fst _ _ ≫ const (stdSimplex.obj₀Equiv.symm (Fin.last n)) := by
      rw [h, stdSimplex.lift_const_last_contractionLast_h, comp_const]
    refine Eq.trans (homotopyClass₂_comp_eq_of_h_eq (f := last n)
      (g := last n ≫ toPoint n ≫ last n) (by ext1; exact comp_const _ _) _ _ ?_ K ?_)
      (homotopyClass₂_eq_id (f := last n) K rfl)
    · exact (Homotopy.postcomp_h J _).trans (congrArg (· ≫ (last n).hom) (Homotopy.mk'_h _ _ _))
    · exact (Homotopy.precomp_h H _).trans ((congrArg (const _ ▷ Δ[1] ≫ ·)
        (Homotopy.mk'_h _ _ _)).trans (h'.trans (Homotopy.mk'_h _ _ _).symm))

variable {C K : SSet.{u}} [Quasicategory C]

/-- **Evaluation at the last vertex preserves colimits.** The image of a colimit cocone in
`Fun(Δ[n], C)` under evaluation at the last vertex is a colimit cocone in `C`. No colimits are
assumed to exist in `C`. -/
theorem coslice.isColimit_evalAt_last (n : ℕ) {p : K ⟶ (ihom Δ[n]).obj C} {c : (coslice p) _⦋0⦌}
    (hc : IsColimit p c) : IsColimit (p ≫ evalAt (stdSimplex.obj₀Equiv.symm (Fin.last n)) C)
      ((map (𝟙 K) (evalAt (stdSimplex.obj₀Equiv.symm (Fin.last n)) C)
        (Category.id_comp _)).app _ c) := by
  have h := ((lastAdjunction n).precompose ⟨C, inferInstance⟩).leftAdjoint_isColimit_map hc
  let v := evalAt (Z := C) (stdSimplex.const 0 0 (op ⦋0⦌))
  have hv : (pre (const (stdSimplex.obj₀Equiv.symm (Fin.last n)))).app C ≫ v =
      evalAt (stdSimplex.obj₀Equiv.symm (Fin.last n)) C := by
    rw [pre_app_comp_evalAt]
    simp
  refine (coslice.isColimit_iff_of_val_eq ?_).1
    ((coslice.isColimit_map_iff_of_isIso (𝟙 K) v (Category.id_comp _) _).2 h)
  rw [objEquiv_map_app_coe, objEquiv_map_app_coe, objEquiv_map_app_coe, ← hv]
  simp

/-- **The target functor preserves pushout squares.** -/
theorem IsPushoutSquare.comp_evalAt_one {τ : Δ[1] ⊗ Δ[1] ⟶ (ihom Δ[1]).obj C}
    (h : IsPushoutSquare τ) : IsPushoutSquare (τ ≫ evalAt (stdSimplex.const 1 1 _) C) :=
  (isPushoutSquare_comp_iff_isColimit _ _).2
    (coslice.isColimit_evalAt_last 1 ((isPushoutSquare_iff _).1 h))

end SSet
