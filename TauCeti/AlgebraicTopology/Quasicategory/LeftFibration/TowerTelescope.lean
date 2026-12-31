/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Limit.Basic
public import TauCeti.AlgebraicTopology.Quasicategory.Limit.RelativeColimit
public import TauCeti.AlgebraicTopology.SimplicialSet.InfiniteSpine
import TauCeti.AlgebraicTopology.Quasicategory.InitialVertex
import TauCeti.AlgebraicTopology.Quasicategory.Limit.Telescope
import TauCeti.AlgebraicTopology.Quasicategory.Slice
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.Join
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.Slice
import TauCeti.AlgebraicTopology.SimplicialSet.Subcomplex
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Lift

/-!
# Colimits over the infinite spine from towers of left fibrations

Let `⋯ ⟶ E₂ ⟶ E₁ ⟶ E₀` be a tower of left fibrations between simplicial sets that are left
fibrations over `X`, and let `cₙ` be an initial vertex of `Eₙ`. Initiality gives edges from `cₙ` to
the image of `cₙ₊₁` in `Eₙ`, and their images in `X` form a diagram indexed by the infinite spine.
The limit of the tower is then equivalent over `X` to the simplicial set of cocones under this
diagram. When `Eₙ` corepresents the functor `Map(aₙ, -)`, this says that a sequential colimit of the
`aₙ` corepresents the limit of the functors `Map(aₙ, -)`.

The proof is the one of HTT, Proposition 4.4.2.6 in
`TauCeti.AlgebraicTopology.Quasicategory.Limit.Telescope`, where the tower consists of the
simplicial sets of cocones under the stages of a filtration.

## Main definitions

* `SSet.TowerOver X`: towers of simplicial sets over `X`.
* `SSet.TowerOver.Telescope E`: sequences of edges `eₙ` of `Eₙ`, such that the target of `eₙ` is the
  image of the source of `eₙ₊₁`.
* `SSet.TowerOver.Telescope.pointDiagram`: the diagram in `X` indexed by the infinite spine.

## Main results

* `SSet.TowerOver.Telescope.isColimit_pointDiagram`: a cocone under this diagram, given by
  compatible cones over the edges `eₙ` whose cone points form an initial vertex of the limit of the
  tower, is a colimit cocone.

## References

* J. Lurie, *Higher Topos Theory*, Propositions 4.4.2.6 and 4.4.4.5.
-/

public section

universe u

open CategoryTheory Limits MorphismProperty Simplicial

namespace SSet

variable {X A : SSet.{u}}

/-- A *tower over* `X`: a sequence of simplicial sets over `X` and of maps over `X` between them,
indexed by the opposite of the natural numbers. -/
structure TowerOver (X : SSet.{u}) where
  /-- The simplicial sets of the tower. -/
  obj : ℕ → SSet.{u}
  /-- The projections to the base. -/
  proj (n : ℕ) : obj n ⟶ X
  /-- The maps of the tower. -/
  map (n : ℕ) : obj (n + 1) ⟶ obj n
  /-- The maps of the tower are maps over the base. -/
  map_proj (n : ℕ) : map n ≫ proj n = proj (n + 1)

namespace TowerOver

open coslice hiding map map_π Telescope

attribute [reassoc (attr := simp)] map_proj

variable (E : TowerOver X)

/-- A *telescope* in a tower over `X`: an edge in every simplicial set of the tower, such that the
target of each edge is the image of the source of the next one. -/
structure Telescope where
  /-- The `n`-th edge of the telescope. -/
  edge (n : ℕ) : join (Δ[0] : SSet.{u}) Δ[0] ⟶ E.obj n
  /-- The target of the `n`-th edge is the image of the source of the next edge. -/
  inr_edge (n : ℕ) : join.inr _ _ ≫ edge n = join.inl _ _ ≫ edge (n + 1) ≫ E.map n

namespace Telescope

variable {E}

variable (T : Telescope E)

/-- The `n`-th vertex of a telescope, the source of its `n`-th edge. -/
noncomputable def point (n : ℕ) : (E.obj n) _⦋0⦌ :=
  yonedaEquiv (join.inl _ _ ≫ T.edge n)

/-- The `n`-th vertex of a telescope is the source of its `n`-th edge. Not `@[simp]`: the left side
simplifies to `SSet.const (T.point n)` by `SSet.yonedaEquiv_symm_zero`. -/
lemma yonedaEquiv_symm_point (n : ℕ) : yonedaEquiv.symm (T.point n) = join.inl _ _ ≫ T.edge n :=
  yonedaEquiv.symm_apply_apply _

/-- The *diagram of cone points* of a telescope, indexed by the infinite spine: the image in `X`
of its sequence of edges. -/
noncomputable def pointDiagram : infiniteSpine.{u} ⟶ X :=
  infiniteSpine.desc (fun n ↦ T.edge n ≫ E.proj n) fun n ↦ by
    rw [reassoc_of% T.inr_edge n, E.map_proj]

/-- The `n`-th edge of the diagram of cone points is the image of the `n`-th edge of the
telescope. -/
@[reassoc (attr := simp)]
lemma edge_pointDiagram (n : ℕ) :
    infiniteSpine.edge n ≫ T.pointDiagram = T.edge n ≫ E.proj n := by
  rw [pointDiagram, infiniteSpine.edge_desc]

/-- Restriction of cocones under the `n`-th edge of a telescope to its source. -/
noncomputable def restrictZero (n : ℕ) :
    coslice (T.edge n) ⟶ coslice (join.inl _ _ ≫ T.edge n) :=
  coslice.map (join.inl _ _) (𝟙 _) (by rw [Category.comp_id])

/-- Restriction of cocones under the `n`-th edge of a telescope to its target. -/
noncomputable def restrictOne (n : ℕ) :
    coslice (T.edge n) ⟶ coslice (join.inl _ _ ≫ T.edge (n + 1) ≫ E.map n) :=
  coslice.map (join.inr _ _) (𝟙 _) (by rw [Category.comp_id, T.inr_edge])

/-- Restriction of cocones under the source of the `(n + 1)`-st edge of a telescope, from the stage
`n + 1` to the stage `n`. -/
noncomputable def transport (n : ℕ) :
    coslice (join.inl _ _ ≫ T.edge (n + 1)) ⟶
      coslice (join.inl _ _ ≫ T.edge (n + 1) ≫ E.map n) :=
  coslice.map (𝟙 _) (E.map n) (by rw [Category.id_comp, Category.assoc])

/-- Restriction to the source of an edge leaves the cone point unchanged. -/
@[reassoc]
lemma restrictZero_π (n : ℕ) : T.restrictZero n ≫ π _ = π (T.edge n) := by
  rw [restrictZero, coslice.map_π, Category.comp_id]

/-- Restriction to the target of an edge leaves the cone point unchanged. -/
@[reassoc]
lemma restrictOne_π (n : ℕ) : T.restrictOne n ≫ π _ = π (T.edge n) := by
  rw [restrictOne, coslice.map_π, Category.comp_id]

/-- Restricting a cocone under the source of the next edge to the stage `n` sends its cone point
to the image of the cone point. -/
@[reassoc]
lemma transport_π (n : ℕ) :
    T.transport n ≫ π _ = π (join.inl _ _ ≫ T.edge (n + 1)) ≫ E.map n := by
  rw [transport, coslice.map_π]

/-- The simplicial set of *compatible cocones* of a telescope: sequences of cocones under its
edges, such that the restriction of the `n`-th cocone to the target of its edge is the restriction
of the `(n + 1)`-st cocone to the source of its edge. -/
noncomputable abbrev cocones : SSet.{u} :=
  equalizer (Pi.lift fun n ↦ Pi.π (fun n ↦ coslice (T.edge n)) n ≫ T.restrictOne n)
    (Pi.lift fun n ↦ Pi.π (fun n ↦ coslice (T.edge n)) (n + 1) ≫
      T.restrictZero (n + 1) ≫ T.transport n)

/-- The `n`-th component of a compatible cocone, a cocone under the `n`-th edge. -/
noncomputable def toEdge (n : ℕ) : T.cocones ⟶ coslice (T.edge n) :=
  equalizer.ι _ _ ≫ Pi.π _ n

/-- Consecutive components of a compatible cocone agree on the common vertex of their edges. -/
@[reassoc]
lemma toEdge_restrictOne (n : ℕ) :
    T.toEdge n ≫ T.restrictOne n = T.toEdge (n + 1) ≫ T.restrictZero (n + 1) ≫ T.transport n := by
  have h := equalizer.condition
    (Pi.lift fun n ↦ Pi.π (fun n ↦ coslice (T.edge n)) n ≫ T.restrictOne n)
    (Pi.lift fun n ↦ Pi.π (fun n ↦ coslice (T.edge n)) (n + 1) ≫
      T.restrictZero (n + 1) ≫ T.transport n) =≫ Pi.π _ n
  rw [Category.assoc, Category.assoc, Pi.lift_comp_π, Pi.lift_comp_π] at h
  simpa only [toEdge, Category.assoc] using h

/-- A map to the compatible cocones of a telescope, from its components. -/
noncomputable def mkHom (f : ∀ n, A ⟶ coslice (T.edge n))
    (hf : ∀ n, f n ≫ T.restrictOne n = f (n + 1) ≫ T.restrictZero (n + 1) ≫ T.transport n) :
    A ⟶ T.cocones :=
  equalizer.lift (Pi.lift f) (Pi.hom_ext _ _ fun n ↦ by simp [hf])

/-- The components of `SSet.TowerOver.Telescope.mkHom` are the given maps. -/
@[reassoc (attr := simp)]
lemma mkHom_toEdge (f : ∀ n, A ⟶ coslice (T.edge n)) (hf) (n : ℕ) :
    T.mkHom f hf ≫ T.toEdge n = f n := by
  rw [mkHom, toEdge, equalizer.lift_ι_assoc, Pi.lift_comp_π]

/-- Maps to the compatible cocones of a telescope are determined by their components. -/
lemma cocones_hom_ext {f g : A ⟶ T.cocones} (h : ∀ n, f ≫ T.toEdge n = g ≫ T.toEdge n) :
    f = g :=
  equalizer.hom_ext (Pi.hom_ext _ _ fun n ↦ by
    rw [Category.assoc, Category.assoc]
    exact h n)

/-- The cone point of the `n`-th component of a compatible cocone. -/
noncomputable def toStage (n : ℕ) : T.cocones ⟶ E.obj n :=
  T.toEdge n ≫ π (T.edge n)

/-- The cone points of the components of a compatible cocone form a compatible sequence of
vertices of the tower. -/
@[reassoc (attr := simp)]
lemma toStage_map (n : ℕ) : T.toStage (n + 1) ≫ E.map n = T.toStage n := by
  rw [toStage, toStage, Category.assoc, ← T.restrictZero_π_assoc, ← transport_π,
    ← T.toEdge_restrictOne_assoc, restrictOne_π]

/-- The image in `X` of a cocone under the `n`-th edge of a telescope. -/
noncomputable def mapEdge (n : ℕ) : coslice (T.edge n) ⟶ coslice (T.edge n ≫ E.proj n) :=
  coslice.map (𝟙 _) (E.proj n) (Category.id_comp _)

/-- Restriction of cocones under the diagram of cone points to its `n`-th edge. -/
noncomputable def restrictPoint (n : ℕ) :
    coslice T.pointDiagram ⟶ coslice (T.edge n ≫ E.proj n) :=
  coslice.map (infiniteSpine.edge n) (𝟙 X) (by rw [Category.comp_id, edge_pointDiagram])

/-- The images in `X` of the components of a compatible cocone glue to a cocone under the diagram of
cone points. -/
lemma exists_comp_restrictPoint_eq :
    ∃ g : T.cocones ⟶ coslice T.pointDiagram,
      ∀ n, g ≫ T.restrictPoint n = T.toEdge n ≫ T.mapEdge n := by
  refine (exists_infiniteSpine_hom T.edge_pointDiagram (fun n ↦ T.toEdge n ≫ T.mapEdge n)
    fun n ↦ ?_).imp fun g hg n ↦ by simpa only [restrictPoint] using hg n
  have h := congrArg (fun φ ↦ (homEquiv φ).val) (T.toEdge_restrictOne n)
  rw [restrictZero, transport, map_comp, restrictOne, homEquiv_comp_map_coe,
    homEquiv_comp_map_coe] at h
  simp only [Category.comp_id, Category.id_comp] at h
  simp only [mapEdge, homEquiv_comp_map_coe, join.map_id, Category.id_comp]
  rw [reassoc_of% h, E.map_proj]

/-- **Comparison with the limit of the tower.** If the vertices of a telescope are initial, any map
from the compatible cocones to the limit of the tower that records the cone points is a trivial
fibration: it has the right lifting property with respect to all monomorphisms. -/
theorem rlp_of_toStage {L : SSet.{u}} {s : ∀ n, L ⟶ E.obj n}
    (hs : ∀ n, s (n + 1) ≫ E.map n = s n)
    (hL : ∀ ⦃B : SSet.{u}⦄ ⦃f g : B ⟶ L⦄, (∀ n, f ≫ s n = g ≫ s n) → f = g)
    (hc : ∀ n, (E.obj n).IsInitialVertex (T.point n))
    {g : T.cocones ⟶ L} (hg : ∀ n, g ≫ s n = T.toStage n) :
    (monomorphisms SSet.{u}).rlp g := by
  intro P Q i hi
  refine ⟨fun {a β} S ↦ ?_⟩
  have hc' (n : ℕ) : (monomorphisms SSet.{u}).rlp (π (join.inl _ _ ≫ T.edge n)) := by
    have h := (isInitialVertex_iff_rlp_monomorphisms_π _).1 (hc n)
    rwa [yonedaEquiv_symm_point] at h
  -- First lift the components to cocones under the vertices of the telescope.
  have hf (n : ℕ) : ∃ f : Q ⟶ coslice (join.inl _ _ ≫ T.edge n),
      i ≫ f = a ≫ T.toEdge n ≫ T.restrictZero n ∧ f ≫ π _ = β ≫ s n := by
    have := hc' n i hi
    have hg' : g ≫ s n = T.toEdge n ≫ π (T.edge n) := by rw [hg, toStage]
    have sq : CommSq (a ≫ T.toEdge n ≫ T.restrictZero n) i (π _) (β ≫ s n) :=
      ⟨by rw [Category.assoc, Category.assoc, restrictZero_π, ← hg', reassoc_of% S.w]⟩
    exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩
  choose f hf₁ hf₂ using hf
  -- Then fill the edges of the telescope, whose sources are initial.
  have hσ (n : ℕ) : ∃ σ : Q ⟶ coslice (T.edge n), i ≫ σ = a ≫ T.toEdge n ∧
      σ ≫ T.restrictZero n = f n ∧ σ ≫ T.restrictOne n = f (n + 1) ≫ T.transport n := by
    have : HasLiftingProperty i (pullback.lift (T.restrictZero n) (T.restrictOne n)
        (by rw [restrictZero_π, restrictOne_π])) :=
      rlp_lift_map_inl_map_inr (hc' n) (T.edge n) rfl (T.inr_edge n) i hi
    have sq : CommSq (a ≫ T.toEdge n) i
        (pullback.lift (T.restrictZero n) (T.restrictOne n) (by rw [restrictZero_π, restrictOne_π]))
        (pullback.lift (f n) (f (n + 1) ≫ T.transport n) (by
          rw [hf₂, Category.assoc, transport_π, reassoc_of% hf₂, hs])) :=
      ⟨pullback.hom_ext (by simpa using (hf₁ n).symm) (by
        simp only [Category.assoc, pullback.lift_snd]
        rw [T.toEdge_restrictOne, reassoc_of% hf₁])⟩
    obtain ⟨h₁, h₂⟩ := comp_eq_of_comp_eq_pullback_lift (pullback.lift_fst _ _ _)
      (pullback.lift_snd _ _ _) sq.fac_right
    exact ⟨sq.lift, sq.fac_left, h₁, h₂⟩
  choose σ hσ₁ hσ₂ hσ₃ using hσ
  exact ⟨⟨{ l := T.mkHom σ fun n ↦ by rw [hσ₃, reassoc_of% hσ₂ (n + 1)]
            fac_left := T.cocones_hom_ext fun n ↦ by rw [Category.assoc, mkHom_toEdge, hσ₁]
            fac_right := hL fun n ↦ by
              rw [Category.assoc, hg, toStage, mkHom_toEdge_assoc, ← T.restrictZero_π,
                reassoc_of% hσ₂, hf₂] }⟩⟩

/-- The image in `X` of a cocone under the source of the `n`-th edge of a telescope. -/
private noncomputable abbrev mapVertex (n : ℕ) :
    coslice (join.inl _ _ ≫ T.edge n) ⟶ coslice (join.inl _ _ ≫ T.edge n ≫ E.proj n) :=
  coslice.map (𝟙 _) (E.proj n) (by rw [Category.id_comp, Category.assoc])

/-- Restriction of cocones under the image of the `n`-th edge of a telescope to its source. -/
private noncomputable abbrev pointZero (n : ℕ) :
    coslice (T.edge n ≫ E.proj n) ⟶ coslice (join.inl _ _ ≫ T.edge n ≫ E.proj n) :=
  coslice.map (join.inl _ _) (𝟙 X) (by rw [Category.comp_id])

/-- The inductive step of `SSet.TowerOver.Telescope.rlp_of_restrictPoint`: a lift at the source of
the `n`-th edge extends to a lift over the `n`-th edge, and to a lift at the source of the next
edge. -/
private lemma exists_lift_succ [∀ n, LeftFibration (E.proj n)] [∀ n, LeftFibration (E.map n)]
    {P Q : SSet.{u}} {i : P ⟶ Q}
    (hi : monomorphisms SSet.{u} i) {a : P ⟶ T.cocones} {β : Q ⟶ coslice T.pointDiagram}
    {g : T.cocones ⟶ coslice T.pointDiagram} (S : a ≫ g = i ≫ β)
    (hg : ∀ n, g ≫ T.restrictPoint n = T.toEdge n ≫ T.mapEdge n) (n : ℕ)
    (f : Q ⟶ coslice (join.inl _ _ ≫ T.edge n)) (hf₁ : i ≫ f = a ≫ T.toEdge n ≫ T.restrictZero n)
    (hf₂ : f ≫ T.mapVertex n = β ≫ T.restrictPoint n ≫ T.pointZero n) :
    ∃ (σ : Q ⟶ coslice (T.edge n)) (f' : Q ⟶ coslice (join.inl _ _ ≫ T.edge (n + 1))),
      (i ≫ σ = a ≫ T.toEdge n ∧ σ ≫ T.restrictZero n = f ∧
        σ ≫ T.mapEdge n = β ≫ T.restrictPoint n ∧ σ ≫ T.restrictOne n = f' ≫ T.transport n) ∧
      i ≫ f' = a ≫ T.toEdge (n + 1) ≫ T.restrictZero (n + 1) ∧
      f' ≫ T.mapVertex (n + 1) = β ≫ T.restrictPoint (n + 1) ≫ T.pointZero (n + 1) := by
  -- Extend `f` over the `n`-th edge: its source is a left anodyne extension.
  obtain ⟨σ, hσ₁, hσ₂, hσ₃⟩ : ∃ σ : Q ⟶ coslice (T.edge n), i ≫ σ = a ≫ T.toEdge n ∧
      σ ≫ T.restrictZero n = f ∧ σ ≫ T.mapEdge n = β ≫ T.restrictPoint n := by
    have : HasLiftingProperty i (restrictionMap (join.inl _ _) (E.proj n) (T.edge n)) :=
      rlp_restrictionMap_of_anodyneExtensions
        (leftAnodyneExtensions_le_anodyneExtensions _ (join.leftAnodyneExtensions_inl _)) _ _ i hi
    have sq : CommSq (a ≫ T.toEdge n) i (restrictionMap (join.inl _ _) (E.proj n) (T.edge n))
        (pullback.lift f (β ≫ T.restrictPoint n) (by rw [Category.assoc]; exact hf₂)) :=
      ⟨pullback.hom_ext (by
        simp only [Category.assoc, restrictionMap_fst, pullback.lift_fst]
        exact hf₁.symm) (by
        simp only [Category.assoc, restrictionMap_snd, pullback.lift_snd]
        exact (a ≫= hg n).symm.trans (by rw [reassoc_of% S]))⟩
    obtain ⟨h₁, h₂⟩ := comp_eq_of_comp_eq_pullback_lift (restrictionMap_fst _ _ _)
      (restrictionMap_snd _ _ _) sq.fac_right
    exact ⟨sq.lift, sq.fac_left, h₁, h₂⟩
  -- Then lift the restriction to the target along the left fibration `E.map n`.
  obtain ⟨f', hf'₁, hf'₂⟩ : ∃ f' : Q ⟶ coslice (join.inl _ _ ≫ T.edge (n + 1)),
      i ≫ f' = a ≫ T.toEdge (n + 1) ≫ T.restrictZero (n + 1) ∧
        f' ≫ T.transport n = σ ≫ T.restrictOne n := by
    have : HasLiftingProperty i (T.transport n) :=
      rlp_map_of_leftFibration (E.map n) _ _ i hi
    have sq : CommSq (a ≫ T.toEdge (n + 1) ≫ T.restrictZero (n + 1)) i (T.transport n)
        (σ ≫ T.restrictOne n) :=
      ⟨by rw [Category.assoc, Category.assoc, ← T.toEdge_restrictOne, reassoc_of% hσ₁]⟩
    exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩
  refine ⟨σ, f', ⟨hσ₁, hσ₂, hσ₃, hf'₂.symm⟩, hf'₁, coslice.hom_ext ?_⟩
  have e₁ := congrArg (fun φ ↦ (homEquiv φ).val) hf'₂
  have e₂ := congrArg (fun φ ↦ (homEquiv φ).val) hσ₃
  simp only [transport, restrictOne, mapEdge, restrictPoint, homEquiv_comp_map_coe, join.map_id,
    Category.id_comp, Category.comp_id] at e₁ e₂
  simp only [mapVertex, restrictPoint, pointZero, map_comp, homEquiv_comp_map_coe, join.map_id,
    Category.id_comp, Category.comp_id]
  rw [← E.map_proj n, reassoc_of% e₁, e₂, ← join.map_comp_assoc, Category.comp_id,
    infiniteSpine.inr_edge]

/-- **Transfer of cocones to the diagram of cone points.** For a tower of left
fibrations, any map from the compatible cocones of a telescope to the cocones under its diagram of
cone points whose restrictions to the edges are the images of the components is a trivial fibration:
it has the right lifting property with respect to all monomorphisms. -/
theorem rlp_of_restrictPoint [∀ n, LeftFibration (E.proj n)]
    [∀ n, LeftFibration (E.map n)] {g : T.cocones ⟶ coslice T.pointDiagram}
    (hg : ∀ n, g ≫ T.restrictPoint n = T.toEdge n ≫ T.mapEdge n) :
    (monomorphisms SSet.{u}).rlp g := by
  intro P Q i hi
  refine ⟨fun {a β} S ↦ ?_⟩
  let Good (n : ℕ) (f : Q ⟶ coslice (join.inl _ _ ≫ T.edge n)) : Prop :=
    i ≫ f = a ≫ T.toEdge n ≫ T.restrictZero n ∧
      f ≫ T.mapVertex n = β ≫ T.restrictPoint n ≫ T.pointZero n
  -- The lift at the source of the first edge, along the left fibration of the cone points.
  have h₀ : ∃ f, Good 0 f := by
    have : HasLiftingProperty i (T.mapVertex 0) :=
      rlp_map_of_leftFibration (E.proj 0) _ _ i hi
    have sq : CommSq (a ≫ T.toEdge 0 ≫ T.restrictZero 0) i (T.mapVertex 0)
        (β ≫ T.restrictPoint 0 ≫ T.pointZero 0) := ⟨by
      have e : T.restrictZero 0 ≫ T.mapVertex 0 = T.mapEdge 0 ≫ T.pointZero 0 := by
        rw [restrictZero, mapVertex, mapEdge, pointZero, map_comp, map_comp]
        exact map_eq_map (by simp) (by simp) _ _
      rw [Category.assoc, Category.assoc, e, ← reassoc_of% (hg 0), reassoc_of% S.w]⟩
    exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩
  choose σ f' hσ hf' using fun n (f : {f // Good n f}) ↦
    T.exists_lift_succ hi S.w hg n f.val f.property.1 f.property.2
  let fs : ∀ n, {f // Good n f} := fun n ↦ Nat.rec ⟨h₀.choose, h₀.choose_spec⟩
    (fun n f ↦ ⟨f' n f, hf' n f⟩) n
  exact ⟨⟨{ l := T.mkHom (fun n ↦ σ n (fs n)) fun n ↦ by
              rw [(hσ n (fs n)).2.2.2, reassoc_of% (hσ (n + 1) (fs (n + 1))).2.1]
            fac_left := T.cocones_hom_ext fun n ↦ by
              rw [Category.assoc, mkHom_toEdge, (hσ n (fs n)).1]
            fac_right := infiniteSpine_hom_ext T.edge_pointDiagram fun n ↦ by
              have h₁ := hg n
              have h₂ := (hσ n (fs n)).2.2.1
              rw [restrictPoint] at h₁ h₂
              rw [Category.assoc, h₁, mkHom_toEdge_assoc, h₂] }⟩⟩


/-- **Sequential colimits from towers of left fibrations** (cf. HTT, Proposition 4.4.2.6). Let `E`
be a tower of left fibrations over `X` with limit `L`, and let `T` be a telescope in `E` whose
vertices are initial. Let `b n` be cocones under the edges of `T`, compatible in the tower, whose
cone points form an initial vertex `t` of `L`. Then every cocone `c` in `X` glued from the images of
the `b n` is a colimit cocone under the diagram of the vertices of `T`. -/
theorem isColimit_pointDiagram [∀ n, LeftFibration (E.proj n)] [∀ n, LeftFibration (E.map n)]
    {L : SSet.{u}} {s : ∀ n, L ⟶ E.obj n} (hs : ∀ n, s (n + 1) ≫ E.map n = s n)
    (hL : ∀ ⦃B : SSet.{u}⦄ ⦃f g : B ⟶ L⦄, (∀ n, f ≫ s n = g ≫ s n) → f = g)
    (hL' : ∀ ⦃B : SSet.{u}⦄ (φ : ∀ n, B ⟶ E.obj n), (∀ n, φ (n + 1) ≫ E.map n = φ n) →
      ∃ f : B ⟶ L, ∀ n, f ≫ s n = φ n)
    (hT : ∀ n, (E.obj n).IsInitialVertex (T.point n)) (b : ∀ n, Δ[0] ⟶ coslice (T.edge n))
    (hb : ∀ n, b n ≫ T.restrictOne n = b (n + 1) ≫ T.restrictZero (n + 1) ≫ T.transport n)
    {t : Δ[0] ⟶ L} (ht : L.IsInitialVertex (yonedaEquiv t))
    (hbt : ∀ n, b n ≫ π (T.edge n) = t ≫ s n) {c : Δ[0] ⟶ coslice T.pointDiagram}
    (hc : ∀ n, c ≫ T.restrictPoint n = b n ≫ T.mapEdge n) :
    IsColimit T.pointDiagram (yonedaEquiv c) := by
  obtain ⟨g₁, hg₁⟩ := hL' T.toStage T.toStage_map
  obtain ⟨g₂, hg₂⟩ := T.exists_comp_restrictPoint_eq
  have h₁ : T.mkHom b hb ≫ g₁ = t := hL fun n ↦ by
    rw [Category.assoc, hg₁, toStage, mkHom_toEdge_assoc, hbt]
  have h₂ : T.mkHom b hb ≫ g₂ = c := infiniteSpine_hom_ext T.edge_pointDiagram fun n ↦ by
    have h := hg₂ n
    have h' := hc n
    rw [restrictPoint] at h h'
    rw [Category.assoc, h, mkHom_toEdge_assoc, h']
  rw [isColimit_iff, ← h₂, yonedaEquiv_comp,
    isInitialVertex_app_iff_of_rlp_monomorphisms (T.rlp_of_restrictPoint hg₂),
    ← isInitialVertex_app_iff_of_rlp_monomorphisms (T.rlp_of_toStage hs hL hT hg₁),
    ← yonedaEquiv_comp, h₁]
  exact ht

end Telescope

/-- **Sequential colimits from towers of left fibrations**, in terms of cocones. Let `E` be a tower
of left fibrations over `X` with limit `L`. Let `β n` be triangles in the `E n`, whose first
vertices are initial, such that the last edge of `β n` is the image of the first edge of
`β (n + 1)`. If the last vertices of the triangles form an initial vertex of `L`, then the cocone
`φ` under the infinite spine in `X` glued from the images of the `β n` is a colimit cocone. -/
theorem isColimitCocone_infiniteSpine [∀ n, LeftFibration (E.proj n)]
    [∀ n, LeftFibration (E.map n)]
    {L : SSet.{u}} {s : ∀ n, L ⟶ E.obj n} (hs : ∀ n, s (n + 1) ≫ E.map n = s n)
    (hL : ∀ ⦃B : SSet.{u}⦄ ⦃f g : B ⟶ L⦄, (∀ n, f ≫ s n = g ≫ s n) → f = g)
    (hL' : ∀ ⦃B : SSet.{u}⦄ (φ : ∀ n, B ⟶ E.obj n), (∀ n, φ (n + 1) ≫ E.map n = φ n) →
      ∃ f : B ⟶ L, ∀ n, f ≫ s n = φ n)
    (β : ∀ n, join (join Δ[0] Δ[0]) Δ[0] ⟶ E.obj n)
    (hβ : ∀ n, (E.obj n).IsInitialVertex (yonedaEquiv (join.inl _ _ ≫ join.inl _ _ ≫ β n)))
    (hβ' : ∀ n, join.map (join.inr _ _) (𝟙 _) ≫ β n =
      join.map (join.inl _ _) (𝟙 _) ≫ β (n + 1) ≫ E.map n)
    {t : Δ[0] ⟶ L} (ht : L.IsInitialVertex (yonedaEquiv t))
    (hβt : ∀ n, join.inr _ _ ≫ β n = t ≫ s n) {φ : join infiniteSpine Δ[0] ⟶ X}
    (hφ : ∀ n, join.map (infiniteSpine.edge n) (𝟙 _) ≫ φ = β n ≫ E.proj n) :
    IsColimitCocone φ := by
  let T : E.Telescope :=
    { edge n := join.inl _ _ ≫ β n
      inr_edge n := by
        have := join.inl _ _ ≫= hβ' n
        rwa [join.inl_map_assoc, join.inl_map_assoc] at this }
  have hT : join.inl _ _ ≫ φ = T.pointDiagram := infiniteSpine.hom_ext fun n ↦ by
    have := join.inl _ _ ≫= hφ n
    rw [join.inl_map_assoc] at this
    rw [Telescope.edge_pointDiagram, this, Category.assoc]
  rw [isColimitCocone_iff_of_eq hT]
  have := T.isColimit_pointDiagram hs hL hL' hβ (fun n ↦ coslice.homEquiv.symm ⟨β n, rfl⟩)
    (fun n ↦ coslice.hom_ext ?_) ht (fun n ↦ ?_)
    (c := coslice.homEquiv.symm ⟨φ, hT⟩) fun n ↦ coslice.hom_ext ?_
  · convert this
    rw [Equiv.symm_apply_eq, coslice.objEquiv_apply, Equiv.symm_apply_apply,
      Equiv.apply_symm_apply]
  · simp only [Telescope.restrictOne, Telescope.restrictZero, Telescope.transport, map_comp,
      homEquiv_comp_map_coe, Equiv.apply_symm_apply, Category.comp_id, Category.id_comp]
    exact hβ' n
  · rw [coslice.comp_π, Equiv.apply_symm_apply]
    exact hβt n
  · simp only [Telescope.restrictPoint, Telescope.mapEdge,
      homEquiv_comp_map_coe, Equiv.apply_symm_apply, Category.comp_id, Category.id_comp,
      join.map_id]
    exact hφ n

end TowerOver

end SSet
