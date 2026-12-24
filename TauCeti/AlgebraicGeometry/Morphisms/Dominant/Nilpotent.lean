/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.AlgebraicGeometry.Properties

import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import TauCeti.AlgebraicGeometry.Scheme.Opens

/-!
# Pulling back functions along a dominant morphism from a reduced scheme

Let `g : X' ⟶ X` be a dominant morphism, and suppose that `X'` is reduced. A function on a
quasi-compact open of `X` is nilpotent if and only if its pullback to `X'` is zero: its pullback is
zero if and only if the locus where the function does not vanish has empty inverse image in `X'`,
and this locus is open. Examples are the inclusion of the reduced subscheme, and the perfection of
a scheme over `𝔽_p`.

So if a morphism `f' : X' ⟶ Y'` lies over `f : X ⟶ Y`, then a function on `Y` vanishes on `X'` if
and only if some power of it vanishes on `X`.

## Main results

* `AlgebraicGeometry.Scheme.Hom.appLE_eq_zero_iff_isNilpotent`: a function on a quasi-compact open
  pulls back to zero if and only if it is nilpotent.
* `AlgebraicGeometry.Scheme.Hom.comap_ker_app_eq_radical_ker_app`: for a morphism `f'` over `f`,
  the ideal of functions on `Y` which vanish on `X'` is the radical of the ideal of functions which
  vanish on `X`.
-/

public section

universe u

open CategoryTheory

namespace AlgebraicGeometry.Scheme.Hom

variable {X X' Y Y' : Scheme.{u}}

/-- Let `g : X' ⟶ X` be a dominant morphism from a reduced scheme, for example a surjective one. A
function on a quasi-compact open `U` of `X` pulls back to zero on `X'` if and only if it is
nilpotent. -/
theorem appLE_eq_zero_iff_isNilpotent (g : X' ⟶ X) [IsDominant g] [IsReduced X'] {U : X.Opens}
    (hU : IsCompact (U : Set X)) {U' : X'.Opens} (hU' : U' = g ⁻¹ᵁ U) {x : Γ(X, U)} :
    g.appLE U U' hU'.le x = 0 ↔ IsNilpotent x := by
  subst hU'
  rw [appLE_eq_app, isNilpotent_iff_basicOpen_eq_bot_of_isCompact hU, ← basicOpen_eq_bot_iff,
    ← preimage_basicOpen, ← TopologicalSpace.Opens.not_nonempty_iff_eq_bot,
    ← TopologicalSpace.Opens.not_nonempty_iff_eq_bot, not_iff_not]
  refine ⟨fun ⟨y, hy⟩ ↦ ⟨g y, hy⟩, fun h ↦ ?_⟩
  obtain ⟨y, hy⟩ := g.denseRange.exists_mem_open (X.basicOpen x).isOpen h
  exact ⟨y, hy⟩

/-- Let `f' : X' ⟶ Y'` be a morphism over `f : X ⟶ Y`, where `X'` is reduced and `X' ⟶ X` is
dominant, for example surjective. Let `V` be an open of `Y` such that `f ⁻¹ᵁ V` is quasi-compact.
Then a function on `V` vanishes on `X'` if and only if some power of it vanishes on `X`. -/
theorem comap_ker_app_eq_radical_ker_app {f : X ⟶ Y} {f' : X' ⟶ Y'} {g : X' ⟶ X} {h : Y' ⟶ Y}
    [IsDominant g] [IsReduced X'] (w : f' ≫ h = g ≫ f) {V : Y.Opens}
    (hV : IsCompact (f ⁻¹ᵁ V : Set X)) {V' : Y'.Opens} (hV' : V' = h ⁻¹ᵁ V) :
    (RingHom.ker (f'.app V').hom).comap (h.appLE V V' hV'.le).hom =
      (RingHom.ker (f.app V).hom).radical := by
  have hU : f' ⁻¹ᵁ V' = g ⁻¹ᵁ f ⁻¹ᵁ V :=
    hV' ▸ TauCeti.AlgebraicGeometry.preimage_preimage_eq_of_comp_eq w.symm V
  have hw : h.appLE V V' hV'.le ≫ f'.app V' = f.app V ≫ g.appLE (f ⁻¹ᵁ V) (f' ⁻¹ᵁ V') hU.le := by
    simp only [← appLE_eq_app, appLE_comp_appLE, w]
  ext x
  have hx : f'.app V' (h.appLE V V' hV'.le x) = g.appLE _ _ hU.le (f.app V x) := congr($hw x)
  rw [Ideal.mem_comap, RingHom.mem_ker]
  refine (Eq.congr_left hx).trans ((g.appLE_eq_zero_iff_isNilpotent hV hU).trans ?_)
  simp [IsNilpotent, Ideal.mem_radical_iff]

end AlgebraicGeometry.Scheme.Hom
