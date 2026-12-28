/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Basic
public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.PushforwardSquare
public import TauCeti.AlgebraicTopology.SimplicialSet.Homotopy.Component
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Composition
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Cancellation
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Families
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.PullbackDescent

/-!
# CoCartesian transport over a base

Let `q : Y ⟶ B` be a coCartesian fibration and `θ : T × Δ[1] ⟶ B` a homotopy from `τ` to `τ'`.
Transport along `θ` is a map over `T` from the base change of `q` along `τ` to the base change
along `τ'`. For a point `T` it is the transport of the fibres along an edge
(`SSet.CoCartesianTransport`). In general, a relative transport `R : SSet.RelativeTransport q t r θ`
of `t : K ⟶ Y` over `r : K ⟶ T` is a homotopy `K × Δ[1] ⟶ Y` over `θ` which starts at `t` and
whose edges `{x} × Δ[1]` are coCartesian.

## Main definitions

* `SSet.RelativeTransport`: relative transports.
* `SSet.RelativeTransport.functor`: the map from `K` to the base change of `q` along `τ'`.
* `SSet.RelativeTransport.square`: the image of an edge of `K`, a square in `Y`.
* `SSet.RelativeTransport.transportAt`: the transport of the fibres over a vertex of `T`.

## Main results

* `SSet.RelativeTransport.exists_extension`: relative transports exist, and extend a given one on
  a simplicial subset of `K`.
* `SSet.RelativeTransport.isCoCartesian_map_functor`: if `K` is the base change of `q` along `τ`,
  then `functor` preserves coCartesian edges.

## References

* J. Lurie, *Higher Topos Theory*, Proposition 3.3.2.8 and §2.4.2.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Opposite Simplicial

universe u

namespace SSet

variable {Y B K T : SSet.{u}}

/-- A coCartesian lift `K × Δ[1] ⟶ Y` of the homotopy `θ : T × Δ[1] ⟶ B`, pulled back along
`r : K ⟶ T`, which starts at `t : K ⟶ Y`. -/
structure RelativeTransport (q : Y ⟶ B) (t : K ⟶ Y) (r : K ⟶ T) (θ : T ⊗ Δ[1] ⟶ B) where
  /-- The homotopy from `t` to the transported map. -/
  homotopy : K ⊗ Δ[1] ⟶ Y
  ι₀_homotopy : ι₀ ≫ homotopy = t
  homotopy_comp : homotopy ≫ q = r ▷ _ ≫ θ
  /-- The edges `{x} × Δ[1]` of the homotopy are coCartesian. -/
  isCoCartesian (x : K _⦋0⦌) :
    (Edge.mk' (yonedaEquiv (lift (const x) (𝟙 Δ[1]) ≫ homotopy))).IsCoCartesian q

namespace RelativeTransport

attribute [reassoc (attr := simp)] ι₀_homotopy homotopy_comp

variable {q : Y ⟶ B} {t : K ⟶ Y} {r : K ⟶ T} {θ : T ⊗ Δ[1] ⟶ B}

/-- The restriction of a relative transport along a map `i : A ⟶ K`. -/
def precomp (R : RelativeTransport q t r θ) {A : SSet.{u}} (i : A ⟶ K) :
    RelativeTransport q (i ≫ t) (i ≫ r) θ where
  homotopy := i ▷ _ ≫ R.homotopy
  ι₀_homotopy := by rw [ι₀_comp_assoc, R.ι₀_homotopy]
  homotopy_comp := by rw [Category.assoc, R.homotopy_comp, comp_whiskerRight_assoc]
  isCoCartesian x := by
    refine (R.isCoCartesian (i.app _ x)).of_edge_eq ?_
    simp only [Edge.mk'_edge]
    rw [lift_whiskerRight_assoc, const_comp]

@[simp]
lemma precomp_homotopy (R : RelativeTransport q t r θ) {A : SSet.{u}} (i : A ⟶ K) :
    (R.precomp i).homotopy = i ▷ _ ≫ R.homotopy :=
  (rfl)

/-- Relative transports along a coCartesian fibration exist, and can be chosen to extend a given
one along a monomorphism `i : A ⟶ K`. -/
theorem exists_extension [CoCartesianFibration q] (ht : t ≫ q = r ≫ ι₀ ≫ θ) {A : SSet.{u}}
    (i : A ⟶ K) [Mono i] (R₀ : RelativeTransport q (i ≫ t) (i ≫ r) θ) :
    ∃ R : RelativeTransport q t r θ, i ▷ _ ≫ R.homotopy = R₀.homotopy := by
  obtain ⟨H, h, h₀, h₁, h₂⟩ := CoCartesianFibration.exists_lift_homotopy_extension q i t
    (r ▷ _ ≫ θ) (by rw [ht, ι₀_comp_assoc]) R₀.homotopy R₀.ι₀_homotopy
    (by rw [R₀.homotopy_comp, comp_whiskerRight_assoc]) R₀.isCoCartesian
  exact ⟨⟨H, h₀, h₁, h₂⟩, h⟩

/-- Relative transports along a coCartesian fibration exist. -/
theorem nonempty [CoCartesianFibration q] (ht : t ≫ q = r ≫ ι₀ ≫ θ) :
    Nonempty (RelativeTransport q t r θ) := by
  obtain ⟨H, h₀, h₁, h₂⟩ := CoCartesianFibration.exists_lift_homotopy q t (r ▷ _ ≫ θ)
    (by rw [ht, ι₀_comp_assoc])
  exact ⟨⟨H, h₀, h₁, h₂⟩⟩

variable (R : RelativeTransport q t r θ)

/-- The transport from `K` to the base change of `q` along the end of `θ`. -/
noncomputable def functor : K ⟶ pullback q (ι₁ ≫ θ) :=
  pullback.lift (ι₁ ≫ R.homotopy) r (by rw [Category.assoc, R.homotopy_comp, ι₁_comp_assoc])

@[reassoc (attr := simp)]
lemma functor_fst : R.functor ≫ pullback.fst _ _ = ι₁ ≫ R.homotopy := pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
lemma functor_snd : R.functor ≫ pullback.snd _ _ = r := pullback.lift_snd _ _ _

/-- The transport of the simplex of `K` given by a map `i : Δ[n] ⟶ K`. -/
lemma functor_fst_app_yonedaEquiv {n : ℕ} (i : Δ[n] ⟶ K) :
    (R.functor ≫ pullback.fst _ _).app _ (yonedaEquiv i) =
      yonedaEquiv (ι₁ ≫ i ▷ _ ≫ R.homotopy) := by
  rw [← yonedaEquiv_comp, functor_fst, ι₁_comp_assoc]

/-- The square in `Y` given by an edge of `K`: it connects the image of this edge under `t` with the
transported edge by coCartesian edges. -/
noncomputable def square {a b : K _⦋0⦌} (c : Edge a b) : Δ[1] ⊗ Δ[1] ⟶ Y :=
  yonedaEquiv.symm c.edge ▷ _ ≫ R.homotopy

variable {a b : K _⦋0⦌} (c : Edge a b)

lemma square_edgeFst_zero : (square.edgeFst (R.square c) 0).edge = t.app _ c.edge := by
  rw [square.edgeFst_edge, square, lift_whiskerRight_assoc,
    ← stdSimplex.obj₀Equiv_symm_apply, lift_const_zero_eq_comp_ι₀, Category.id_comp, Category.assoc,
    R.ι₀_homotopy, yonedaEquiv_comp, Equiv.apply_symm_apply]

lemma square_edgeFst_one : (square.edgeFst (R.square c) 1).edge =
    (R.functor ≫ pullback.fst _ _).app _ c.edge := by
  rw [square.edgeFst_edge, square, lift_whiskerRight_assoc,
    ← stdSimplex.obj₀Equiv_symm_apply, lift_const_one_eq_comp_ι₁, Category.id_comp, Category.assoc,
    R.functor_fst, yonedaEquiv_comp, Equiv.apply_symm_apply]

lemma square_edgeSnd (i : Fin 2) : (square.edgeSnd (R.square c) i).edge =
    yonedaEquiv (lift (const ((yonedaEquiv.symm c.edge).app _ (stdSimplex.const 1 i _))) (𝟙 Δ[1]) ≫
      R.homotopy) := by
  rw [square.edgeSnd_edge, square, lift_whiskerRight_assoc, const_comp]

lemma isCoCartesian_edgeSnd_square (i : Fin 2) :
    (square.edgeSnd (R.square c) i).IsCoCartesian q := by
  refine (R.isCoCartesian ((yonedaEquiv.symm c.edge).app _ (stdSimplex.const 1 i _))).of_edge_eq ?_
  rw [square_edgeSnd, Edge.mk'_edge]

lemma square_comp : R.square c ≫ q = yonedaEquiv.symm (r.app _ c.edge) ▷ _ ≫ θ := by
  rw [square, Category.assoc, R.homotopy_comp, ← comp_whiskerRight_assoc, yonedaEquiv_symm_comp]

/-- Relative transport preserves coCartesian edges. -/
theorem isCoCartesian_map_functor [CoCartesianFibration q] [Quasicategory B] [Quasicategory T]
    (sq : IsPullback t r q (ι₀ ≫ θ)) (hc : c.IsCoCartesian r) :
    (c.map R.functor).IsCoCartesian (pullback.snd q (ι₁ ≫ θ)) := by
  have ht : (c.map t).IsCoCartesian q := by
    obtain ⟨z, g, hg, hge⟩ := CoCartesianFibration.exists_isCoCartesian_lift (p := q)
      ((c.map t).map q)
    exact hc.map_of_isPullback sq ⟨z, g, hg, by simpa using hge⟩
  obtain ⟨d, s, s', -, -⟩ := square.exists_compStruct (R.square c)
  have h₀ : (square.edgeFst (R.square c) 0).IsCoCartesian q :=
    ht.of_edge_eq (R.square_edgeFst_zero c).symm
  have h₁ := (R.isCoCartesian_edgeSnd_square c 0).right_of_compStruct
    (h₀.of_compStruct (R.isCoCartesian_edgeSnd_square c 1) s) s'
  exact .of_isPullback (IsPullback.of_hasPullback q (ι₁ ≫ θ))
    (h₁.of_edge_eq ((R.square_edgeFst_one c).trans (NatTrans.comp_app_apply _ _ _ _)))

/-! ### The transport over a vertex -/

/-- The edge `{j} × Δ[1]` of a homotopy `θ` which starts at `τ`, for a vertex `j` of `T`. -/
noncomputable def _root_.SSet.homotopyEdge {τ : T ⟶ B} (hθ : ι₀ ≫ θ = τ) (j : T _⦋0⦌) :
    Edge (τ.app _ j) ((ι₁ ≫ θ).app _ j) :=
  (Homotopy.mk' θ hθ rfl).component j

lemma _root_.SSet.homotopyEdge_edge {τ : T ⟶ B} (hθ : ι₀ ≫ θ = τ) (j : T _⦋0⦌) :
    (homotopyEdge hθ j).edge = yonedaEquiv (lift (const j) (𝟙 Δ[1]) ≫ θ) :=
  Homotopy.component_edge _ _

section fiberι

variable {τ : T ⟶ B}

/-- The inclusion in `K` of the fibre of `q` over the image of a vertex of `T`, if `K` is the base
change of `q`. -/
noncomputable def fiberι (sq : IsPullback t r q τ) (j : T _⦋0⦌) :
    (fiber q (τ.app _ j) : SSet.{u}) ⟶ K :=
  sq.lift (fiber q _).ι (const j) (by rw [fiber.ι_comp, const_comp])

variable (sq : IsPullback t r q τ) (hθ : ι₀ ≫ θ = τ) (j : T _⦋0⦌)

@[reassoc (attr := simp)]
lemma fiberι_comp_left : fiberι sq j ≫ t = (fiber q _).ι := sq.lift_fst _ _ _

@[reassoc (attr := simp)]
lemma fiberι_comp_right : fiberι sq j ≫ r = const j := sq.lift_snd _ _ _

instance mono_fiberι : Mono (fiberι sq j) :=
  have : Mono (fiberι sq j ≫ t) := by rw [fiberι_comp_left]; infer_instance
  mono_of_mono _ t

/-- A map to `K` over a vertex `j` factors through the fibre. -/
lemma exists_comp_fiberι_eq {W : SSet.{u}} (g : W ⟶ K) (hg : g ≫ r = const j) :
    ∃ g', g' ≫ fiberι sq j = g :=
  ⟨fiber.lift (g ≫ t) q _ (by rw [Category.assoc, sq.w, reassoc_of% hg, const_comp]),
    sq.hom_ext (by simp) (by rw [Category.assoc, fiberι_comp_right, comp_const, hg])⟩

lemma exists_fiberι_app_eq (a : K _⦋0⦌) (ha : r.app _ a = j) :
    ∃ a', (fiberι sq j).app _ a' = a := by
  obtain ⟨g, hg⟩ := exists_comp_fiberι_eq sq j (yonedaEquiv.symm a) (by
    rw [yonedaEquiv_symm_comp, ha, yonedaEquiv_symm_zero])
  exact ⟨yonedaEquiv g, by rw [← yonedaEquiv_comp, hg, Equiv.apply_symm_apply]⟩

/-- The transport of the fibres over a vertex `j` of `T`, a transport along the edge
`{j} × Δ[1]`. -/
noncomputable def transportAt : CoCartesianTransport q (homotopyEdge hθ j) where
  functor := fiber.lift (fiberι sq j ≫ R.functor ≫ pullback.fst _ _) q _ (by
    rw [Category.assoc, Category.assoc, pullback.condition, functor_snd_assoc,
      fiberι_comp_right_assoc, const_comp])
  homotopy := fiberι sq j ▷ _ ≫ R.homotopy
  ι₀_homotopy := by rw [ι₀_comp_assoc, R.ι₀_homotopy, fiberι_comp_left]
  ι₁_homotopy := by rw [ι₁_comp_assoc, fiber.lift_ι, functor_fst]
  homotopy_comp := by
    rw [Category.assoc, R.homotopy_comp, ← comp_whiskerRight_assoc, fiberι_comp_right,
      homotopyEdge_edge, Equiv.symm_apply_apply, ← Category.assoc]
    refine congrArg (· ≫ θ) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
    · simp [comp_const]
    · simp
  isCoCartesian x := by
    refine (R.isCoCartesian ((fiberι sq j).app _ x)).of_edge_eq ?_
    simp only [Edge.mk'_edge]
    rw [lift_whiskerRight_assoc, const_comp]

@[reassoc]
lemma transportAt_functor_ι : (R.transportAt sq hθ j).functor ≫ (fiber q _).ι =
    fiberι sq j ≫ R.functor ≫ pullback.fst _ _ :=
  fiber.lift_ι _ _ _ _

end fiberι

end RelativeTransport

end SSet
