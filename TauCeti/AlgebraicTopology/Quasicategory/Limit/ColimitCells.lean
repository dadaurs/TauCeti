/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Limit.Shapes
public import TauCeti.AlgebraicTopology.SimplicialSet.CardinalFiltered.Coslice
public import TauCeti.AlgebraicTopology.SimplicialSet.ShapeMarked.Single
import TauCeti.AlgebraicTopology.Quasicategory.CategoricalFibration.Core
import TauCeti.AlgebraicTopology.SimplicialSet.Join.Dimension
import TauCeti.AlgebraicTopology.SimplicialSet.Join.Small
import TauCeti.AlgebraicTopology.SimplicialSet.SmallSimplices

/-!
# Attaching colimit cocones to simplicial sets

Let `K i` be a family of simplicial sets. We consider simplicial sets with marked cocones
`K i ⋆ Δ[0] ⟶ X`, and describe a set of morphisms between them, the *colimit cells*: inner horn
inclusions, the inclusions of the `K i` into the marked cocones, and the inclusions that make marked
cocones colimit cocones. An object `X` with the extension property for these morphisms is
*saturated*: it is a quasicategory, its marked cocones are colimit cocones, and every diagram
indexed by one of the `K i` has a marked cocone. The colimit cells lift against categorical
fibrations between quasicategories with colimits that preserve the colimits.

## Main definitions

* `SSet.markColimits K X`: the simplicial set `X`, where the colimit cocones are marked.
* `SSet.IsSaturated`: saturated simplicial sets with marked cocones.
* `SSet.colimitCellMap K`: the colimit cells.

## Main results

* `SSet.isSaturated_of_exists_extension`: objects with the extension property for the colimit cells
  are saturated.
* `SSet.hasLiftingProperty_colimitCellMap`: the lifting property of the colimit cells.
-/

public section

open CategoryTheory Limits MonoidalClosed MorphismProperty Simplicial

universe w u w'

namespace SSet

section

variable {ι : Type w'} (K : ι → SSet.{u})

/-- A simplicial set whose marked maps are the colimit cocones. -/
@[expose]
def markColimits (X : SSet.{u}) : ShapeMarked fun i ↦ join (K i) Δ[0] :=
  .mk X (fun i ↦ {φ : join (K i) Δ[0] ⟶ X // IsColimitCocone φ}) fun _ φ ↦ φ.val

variable {K}

lemma isColimitCocone_marked_markColimits {X : SSet.{u}} {i : ι} (m : (markColimits K X).Label i) :
    IsColimitCocone (X := X) ((markColimits K X).marked m) :=
  Subtype.property (p := fun φ ↦ IsColimitCocone φ) m

/-- A map that preserves colimits sends marked cocones to marked cocones. -/
@[expose]
def markColimitsMap {X Y : SSet.{u}} {p : X ⟶ Y} (hp : PreservesColimitsOfShapes K p) :
    markColimits K X ⟶ markColimits K Y :=
  ShapeMarked.homMk p (fun i φ ↦ ⟨φ.val ≫ p, hp i _ φ.property⟩) fun _ _ ↦ rfl

section

variable (L : SSet.{u}) (n : ℕ)

/-- The pushout-join of `L ⟶ L ⋆ Δ[0]` and `∂Δ[n] ⟶ Δ[n]`. -/
private noncomputable abbrev pushoutJoin : (join (join L Δ[0]) Δ[n]).Subcomplex :=
  (Subcomplex.range (join.inl L Δ[0])).unionJoin ∂Δ[n]

private noncomputable abbrev pushoutJoinInl : join (join L Δ[0]) ∂Δ[n] ⟶ pushoutJoin L n :=
  Subcomplex.unionJoin.ι₂ _ _

private noncomputable abbrev pushoutJoinInr : join L Δ[n] ⟶ pushoutJoin L n :=
  join.map (Subcomplex.toRange (join.inl L Δ[0])) (𝟙 _) ≫ Subcomplex.unionJoin.ι₁ _ _

private lemma isPushout_pushoutJoin : IsPushout (join.map (join.inl L Δ[0]) (𝟙 (∂Δ[n] : SSet)))
    (join.map (𝟙 L) ∂Δ[n].ι) (pushoutJoinInl L n) (pushoutJoinInr L n) := by
  let e := Subcomplex.toRange (join.inl L Δ[0])
  have (M : SSet.{u}) : IsIso (join.map e (𝟙 M)) :=
    ⟨join.map (inv e) (𝟙 M), by simp [← join.map_comp], by simp [← join.map_comp]⟩
  refine (Subcomplex.unionJoin.isPushout _ _).flip.of_iso' (asIso (join.map e (𝟙 _)))
    (Iso.refl _) (asIso (join.map e (𝟙 _))) (Iso.refl _) ?_ ?_ ?_ ?_
  · simp [← join.map_comp, e]
  · simp [← join.map_comp]
  · simp
  · simp [e]

end

section

variable (K)

/-- The inclusion of `K i` into the marked cocone `K i ⋆ Δ[0]`. -/
private noncomputable def coneCell (i : ι) :
    ShapeMarked.unmarked (fun i ↦ join (K i) Δ[0]) (K i) ⟶
      ShapeMarked.single (T := fun i ↦ join (K i) Δ[0]) (i := i) (𝟙 _) :=
  ShapeMarked.unmarkedDesc (A := .single (T := fun i ↦ join (K i) Δ[0]) (i := i) (𝟙 _))
    (join.inl (K i) Δ[0])

private lemma pushoutJoin_cocone_ι (L : SSet.{u}) (n : ℕ) :
    (join.inl _ _ ≫ pushoutJoinInl L n) ≫ (pushoutJoin L n).ι = join.inl (join L Δ[0]) Δ[n] := by
  rw [Category.assoc, Subcomplex.unionJoin.ι₂_ι, join.inl_map, Category.id_comp]

/-- The pushout-join of `K i ⟶ K i ⋆ Δ[0]` and `∂Δ[n] ⟶ Δ[n]`, with marked cocone `K i ⋆ Δ[0]`. -/
private noncomputable def fillCell (i : ι) (n : ℕ) :
    ShapeMarked.single (T := fun i ↦ join (K i) Δ[0]) (i := i)
        (join.inl _ _ ≫ pushoutJoinInl (K i) n) ⟶
      ShapeMarked.single (T := fun i ↦ join (K i) Δ[0]) (i := i)
        (join.inl (join (K i) Δ[0]) Δ[n]) :=
  ShapeMarked.singleDesc
    (A := .single (T := fun i ↦ join (K i) Δ[0]) (i := i) (join.inl (join (K i) Δ[0]) Δ[n]))
    (pushoutJoin (K i) n).ι (ShapeMarked.singleLabel _)
    ((pushoutJoin_cocone_ι (K i) n).trans (ShapeMarked.marked_singleLabel _).symm)

end

section Lifting

variable {X S : SSet.{u}} {p : X ⟶ S} (hp : PreservesColimitsOfShapes K p)

private lemma hasLiftingProperty_unmarked {U V : SSet.{u}} (f : U ⟶ V) [HasLiftingProperty f p] :
    HasLiftingProperty
      (ShapeMarked.unmarkedDesc (A := .unmarked (fun i ↦ join (K i) Δ[0]) V) f)
      (markColimitsMap hp) := by
  refine ⟨fun {a b} sq ↦ ?_⟩
  let a' : U ⟶ X := a.right
  let b' : V ⟶ S := b.right
  have sq' : CommSq a' f p b' := ⟨congrArg (·.right) sq.w⟩
  exact ⟨⟨ShapeMarked.unmarkedDesc (A := markColimits K X) sq'.lift,
    ShapeMarked.unmarked_hom_ext sq'.fac_left, ShapeMarked.unmarked_hom_ext sq'.fac_right⟩⟩

private lemma hasLiftingProperty_coneCell [Quasicategory X] [Quasicategory S]
    [CategoricalFibration p] (hX : HasColimitsOfShapes K X) (i : ι) :
    HasLiftingProperty (coneCell K i) (markColimitsMap hp) := by
  refine ⟨fun {a b} sq ↦ ?_⟩
  let a' : K i ⟶ X := a.right
  let b' : join (K i) Δ[0] ⟶ S := b.right
  have w : join.inl (K i) Δ[0] ≫ b' = a' ≫ p := (congrArg (·.right) sq.w).symm
  have hb := (Category.id_comp b').symm.trans (ShapeMarked.marked_single_comp b)
  have hb' : IsColimitCocone b' := hb ▸ isColimitCocone_marked_markColimits _
  obtain ⟨φ, hφ, hφ'⟩ := hX i a'
  obtain ⟨l, hl, hl₁, hl₂⟩ := exists_isColimitCocone_lift hφ hφ' (hp i _ hφ') hb' w
  exact ⟨⟨ShapeMarked.singleDesc (A := markColimits K X) l ⟨l, hl⟩ (Category.id_comp l),
    ShapeMarked.unmarked_hom_ext hl₁,
    ShapeMarked.single_hom_ext hl₂ (Subtype.ext (hl₂.trans hb))⟩⟩

private lemma hasLiftingProperty_fillCell [InnerFibration p] (i : ι) (n : ℕ) :
    HasLiftingProperty (fillCell K i n) (markColimitsMap hp) := by
  refine ⟨fun {a b} sq ↦ ?_⟩
  let a' : (pushoutJoin (K i) n : SSet.{u}) ⟶ X := a.right
  let b' : join (join (K i) Δ[0]) Δ[n] ⟶ S := b.right
  have sq' : CommSq a' (pushoutJoin (K i) n).ι p b' := ⟨congrArg (·.right) sq.w⟩
  have ha := ShapeMarked.marked_single_comp a
  have hb := ShapeMarked.marked_single_comp b
  have ha' : IsColimitCocone ((join.inl _ _ ≫ pushoutJoinInl (K i) n) ≫ a') :=
    ha ▸ isColimitCocone_marked_markColimits _
  have hb' : IsColimitCocone (join.inl _ _ ≫ b') := hb ▸ isColimitCocone_marked_markColimits _
  rw [Category.assoc] at ha'
  have := IsColimitCocone.hasLift (isPushout_pushoutJoin (K i) n)
    (Subcomplex.unionJoin.ι₂_ι _ _) (by
      rw [Category.assoc, Subcomplex.unionJoin.ι₁_ι, ← join.map_comp, Category.id_comp,
        Subcomplex.toRange_ι]) sq' ha' hb'
  have h : join.inl _ _ ≫ sq'.lift = (join.inl _ _ ≫ pushoutJoinInl (K i) n) ≫ a' := by
    rw [← pushoutJoin_cocone_ι, Category.assoc, sq'.fac_left]
  have hS : (markColimits K X).marked (a.left.app ⟨i⟩ (ShapeMarked.singleLabel _)) ≫ p =
      (markColimits K S).marked (b.left.app ⟨i⟩ (ShapeMarked.singleLabel _)) := by
    rw [← ha, ← hb]
    exact (congrArg (· ≫ p) h.symm).trans
      ((Category.assoc _ _ _).trans (congrArg (join.inl _ _ ≫ ·) sq'.fac_right))
  exact ⟨⟨ShapeMarked.singleDesc (A := markColimits K X) sq'.lift
      (a.left.app ⟨i⟩ (ShapeMarked.singleLabel _)) (h.trans ha),
    ShapeMarked.single_hom_ext sq'.fac_left rfl,
    ShapeMarked.single_hom_ext sq'.fac_right (Subtype.ext hS)⟩⟩

end Lifting

/-- Index set of the generating maps. -/
abbrev ColimitCell (ι : Type w') : Type w' :=
  ULift {x : Σ n : ℕ, Fin (n + 3) // 0 < x.2 ∧ x.2 < Fin.last _} ⊕ ι ⊕ ι × ℕ

/-- The sources of the generating maps. -/
noncomputable def colimitCellSrc (K : ι → SSet.{u}) (z : ColimitCell ι) :
    ShapeMarked fun i ↦ join (K i) Δ[0] :=
  Sum.casesOn z (fun x ↦ .unmarked _ Λ[x.down.val.1 + 2, x.down.val.2]) fun z ↦
    Sum.casesOn z (fun i ↦ .unmarked _ (K i)) fun x ↦
      .single (T := fun i ↦ join (K i) Δ[0]) (i := x.1)
        (join.inl _ _ ≫ pushoutJoinInl (K x.1) x.2)

/-- The targets of the generating maps. -/
noncomputable def colimitCellTgt (K : ι → SSet.{u}) (z : ColimitCell ι) :
    ShapeMarked fun i ↦ join (K i) Δ[0] :=
  Sum.casesOn z (fun x ↦ .unmarked _ Δ[x.down.val.1 + 2]) fun z ↦
    Sum.casesOn z (fun i ↦ .single (T := fun i ↦ join (K i) Δ[0]) (i := i) (𝟙 _)) fun x ↦
      .single (T := fun i ↦ join (K i) Δ[0]) (i := x.1) (join.inl (join (K x.1) Δ[0]) Δ[x.2])

/-- The generating maps: inner horn inclusions, the inclusions of the `K i` into the marked cocones,
and the pushout-joins of the inclusions of the `K i` into the marked cocones and `∂Δ[n] ⟶ Δ[n]`. -/
noncomputable def colimitCellMap (K : ι → SSet.{u}) (z : ColimitCell ι) :
    colimitCellSrc K z ⟶ colimitCellTgt K z :=
  Sum.casesOn z
    (fun x ↦ ShapeMarked.unmarkedDesc (A := .unmarked _ _) Λ[x.down.val.1 + 2, x.down.val.2].ι)
    fun z ↦ Sum.casesOn z (fun i ↦ coneCell K i) fun x ↦ fillCell K x.1 x.2

/-- The maps of simplicial sets underlying the generating maps are monomorphisms. -/
lemma mono_colimitCellMap_right (K : ι → SSet.{u}) (z : ColimitCell ι) :
    Mono (colimitCellMap K z).right := by
  obtain x | i | x := z
  · exact inferInstanceAs (Mono Λ[x.down.val.1 + 2, x.down.val.2].ι)
  · exact inferInstanceAs (Mono (join.inl (K i) Δ[0]))
  · exact inferInstanceAs (Mono (pushoutJoin (K x.1) x.2).ι)

/-- The generating maps lift against a categorical fibration that preserves colimits. -/
lemma hasLiftingProperty_colimitCellMap {X S : SSet.{u}} [Quasicategory X] [Quasicategory S]
    {p : X ⟶ S} [CategoricalFibration p] (hX : HasColimitsOfShapes K X)
    (hp : PreservesColimitsOfShapes K p) (z : ColimitCell ι) :
    HasLiftingProperty (colimitCellMap K z) (markColimitsMap hp) := by
  obtain x | i | x := z
  · have : HasLiftingProperty Λ[x.down.val.1 + 2, x.down.val.2].ι p :=
      mem_innerFibrations p _ (horn_ι_mem_innerHornInclusions x.down.property.1 x.down.property.2)
    exact hasLiftingProperty_unmarked hp _
  · exact hasLiftingProperty_coneCell hp hX i
  · exact hasLiftingProperty_fillCell hp x.1 x.2

end

section Saturated

variable {ι : Type w'} (K : ι → SSet.{u})

/-- A simplicial set with marked cocones is *saturated* if it is a quasicategory whose marked
cocones are colimit cocones, and every diagram indexed by one of the `K i` has a marked cocone. -/
structure IsSaturated (M : ShapeMarked fun i ↦ join (K i) Δ[0]) : Prop where
  /-- The underlying simplicial set is a quasicategory. -/
  quasicategory : Quasicategory M.right
  /-- The marked cocones are colimit cocones. -/
  isColimitCocone {i : ι} (m : M.Label i) : IsColimitCocone (X := M.right) (M.marked m)
  /-- Every diagram has a marked cocone. -/
  exists_marked {i : ι} (f : K i ⟶ M.right) :
    ∃ m : M.Label i, join.inl (K i) Δ[0] ≫ M.marked m = f

variable {K}

lemma IsSaturated.hasColimitsOfShapes {M : ShapeMarked fun i ↦ join (K i) Δ[0]}
    (h : IsSaturated K M) : HasColimitsOfShapes K M.right := fun _ f ↦
  have ⟨m, hm⟩ := h.exists_marked f
  ⟨_, hm, h.isColimitCocone m⟩

/-- A morphism from a saturated object to a quasicategory preserves colimits if it sends the marked
cocones to colimit cocones. -/
lemma IsSaturated.preservesColimitsOfShapes {M : ShapeMarked fun i ↦ join (K i) Δ[0]}
    (h : IsSaturated K M) {Y : SSet.{u}} [Quasicategory Y] (p : M.right ⟶ Y)
    (hp : ∀ i (m : M.Label i), IsColimitCocone (M.marked m ≫ p)) :
    PreservesColimitsOfShapes K p := fun i φ hφ ↦ by
  have := h.quasicategory
  obtain ⟨m, hm⟩ := h.exists_marked (join.inl _ _ ≫ φ)
  exact (h.isColimitCocone m).comp_of_comp hφ hm (hp i m)

/-- Morphisms between saturated objects preserve colimits. -/
lemma IsSaturated.preservesColimitsOfShapes_right {M N : ShapeMarked fun i ↦ join (K i) Δ[0]}
    (hM : IsSaturated K M) (hN : IsSaturated K N) (f : M ⟶ N) :
    PreservesColimitsOfShapes K f.right :=
  have := hN.quasicategory
  hM.preservesColimitsOfShapes _ fun _ m ↦ ShapeMarked.marked_comp f m ▸ hN.isColimitCocone _

/-- A quasicategory with colimits, where the colimit cocones are marked, is saturated. -/
lemma isSaturated_markColimits {X : SSet.{u}} [Quasicategory X] (hX : HasColimitsOfShapes K X) :
    IsSaturated K (markColimits K X) where
  quasicategory := ‹_›
  isColimitCocone _ := isColimitCocone_marked_markColimits _
  exists_marked {i} f := by
    obtain ⟨φ, hφ, hφ'⟩ := hX i f
    exact ⟨⟨φ, hφ'⟩, hφ⟩

/-- Simplicial sets with the extension property for the colimit cells are saturated. -/
theorem isSaturated_of_exists_extension (M : ShapeMarked fun i ↦ join (K i) Δ[0])
    (hM : ∀ z (g : colimitCellSrc K z ⟶ M), ∃ l, colimitCellMap K z ≫ l = g) : IsSaturated K M where
  isColimitCocone {i} m := by
    refine isColimitCocone_of_exists_extension fun n a b ha hab ↦ ?_
    have sq := isPushout_pushoutJoin (K i) n
    let g : (pushoutJoin (K i) n : SSet.{u}) ⟶ M.right := sq.desc a b hab
    have hg₁ : pushoutJoinInl (K i) n ≫ g = a := sq.inl_desc _ _ _
    have hg₂ : pushoutJoinInr (K i) n ≫ g = b := sq.inr_desc _ _ _
    obtain ⟨l, hl⟩ := hM (.inr (.inr (i, n))) (ShapeMarked.singleDesc (A := M) g m
      ((Category.assoc _ _ _).trans ((congrArg (join.inl _ _ ≫ ·) hg₁).trans ha)))
    let l' : join (join (K i) Δ[0]) Δ[n] ⟶ M.right := l.right
    have hl' : (pushoutJoin (K i) n).ι ≫ l' = g := congrArg (·.right) hl
    refine ⟨l', ?_, ?_⟩
    · rw [← hg₁, ← hl', Subcomplex.unionJoin.ι₂_ι_assoc]
    · rw [← hg₂, ← hl', Category.assoc, Subcomplex.unionJoin.ι₁_ι_assoc, ← join.map_comp_assoc,
        Category.id_comp, Subcomplex.toRange_ι]
  exists_marked {i} f := by
    obtain ⟨l, hl⟩ := hM (.inr (.inl i)) (ShapeMarked.unmarkedDesc (A := M) f)
    exact ⟨_, (congrArg (join.inl _ _ ≫ ·) ((ShapeMarked.marked_single_comp l).symm.trans
      (Category.id_comp _))).trans (congrArg (·.right) hl)⟩
  quasicategory := ⟨fun n j σ h₀ h₁ ↦ by
    obtain ⟨l, hl⟩ := hM (.inl ⟨⟨n, j⟩, h₀, h₁⟩) (ShapeMarked.unmarkedDesc (A := M) σ)
    exact ⟨l.right, (congrArg (·.right) hl).symm⟩⟩

end Saturated

section Small

variable {ι : Type w'} {K : ι → SSet.{u}} {κ : Cardinal.{w}} [Fact κ.IsRegular]

private lemma hasCardinalLT_N_stdSimplex (n : ℕ) : HasCardinalLT (Δ[n] : SSet.{u}).N κ :=
  hasCardinalLT_of_finite _ κ (Fact.out : κ.IsRegular).aleph0_le

omit [Fact κ.IsRegular] in
private lemma hasCardinalLT_N_subcomplex {X : SSet.{u}} (A : X.Subcomplex)
    (hX : HasCardinalLT X.N κ) : HasCardinalLT (A : SSet.{u}).N κ :=
  hasCardinalLT_N_of_mono A.ι hX

/-- The sources of the colimit cells are `κ`-small if the `K i` are. -/
lemma hasCardinalLT_N_colimitCellSrc (hK : ∀ i, HasCardinalLT (K i).N κ) (z : ColimitCell ι) :
    HasCardinalLT (colimitCellSrc K z).right.N κ := by
  obtain x | i | x := z
  · exact hasCardinalLT_N_subcomplex Λ[x.down.val.1 + 2, x.down.val.2]
      (hasCardinalLT_N_stdSimplex _)
  · exact hK i
  · exact hasCardinalLT_N_subcomplex (pushoutJoin (K x.1) x.2) (hasCardinalLT_N_join
      (hasCardinalLT_N_join (hK _) (hasCardinalLT_N_stdSimplex 0)) (hasCardinalLT_N_stdSimplex _))

/-- The targets of the colimit cells are `κ`-small if the `K i` are. -/
lemma hasCardinalLT_N_colimitCellTgt (hK : ∀ i, HasCardinalLT (K i).N κ) (z : ColimitCell ι) :
    HasCardinalLT (colimitCellTgt K z).right.N κ := by
  obtain x | i | x := z
  · exact hasCardinalLT_N_stdSimplex _
  · exact hasCardinalLT_N_join (hK _) (hasCardinalLT_N_stdSimplex 0)
  · exact hasCardinalLT_N_join
      (hasCardinalLT_N_join (hK _) (hasCardinalLT_N_stdSimplex 0)) (hasCardinalLT_N_stdSimplex _)

omit [Fact κ.IsRegular] in
/-- The colimit cells are of finite dimension if the `K i` are. -/
lemma exists_hasDimensionLT_colimitCell {a : ℕ} (hK : ∀ i, (K i).HasDimensionLT a)
    (z : ColimitCell ι) : ∃ n, (colimitCellSrc K z).right.HasDimensionLT n ∧
      (colimitCellTgt K z).right.HasDimensionLT n := by
  have h (i : ι) : (join (K i) Δ[0]).HasDimensionLT (a + 1) := hasDimensionLT_join a 1
  obtain x | i | x := z
  · exact ⟨x.down.val.1 + 2 + 1,
      inferInstanceAs (HasDimensionLT Λ[x.down.val.1 + 2, x.down.val.2] _),
      inferInstanceAs (HasDimensionLT Δ[x.down.val.1 + 2] _)⟩
  · exact ⟨a + 1, hasDimensionLT_of_le (K i) a _, h i⟩
  · have := hasDimensionLT_join (K := join (K x.1) Δ[0]) (L := Δ[x.2]) (a + 1) (x.2 + 1)
    exact ⟨_, inferInstanceAs (HasDimensionLT (pushoutJoin (K x.1) x.2) _), this⟩

private lemma subsingleton_sigma_label_unmarked (X : SSet.{u}) :
    Subsingleton (Σ i, (ShapeMarked.unmarked (fun i ↦ join (K i) Δ[0]) X).Label i) :=
  ⟨fun x ↦ isEmptyElim x.2⟩

private lemma subsingleton_sigma_label_single {i : ι} {X : SSet.{u}} (c : join (K i) Δ[0] ⟶ X) :
    Subsingleton (Σ j, (ShapeMarked.single (T := fun i ↦ join (K i) Δ[0]) c).Label j) := by
  refine ⟨?_⟩
  rintro ⟨j, ⟨⟨hj⟩⟩⟩ ⟨j', ⟨⟨hj'⟩⟩⟩
  obtain rfl : j = i := hj
  obtain rfl : j' = j := hj'
  rfl

/-- The sources of the colimit cells have at most one marked cocone. -/
lemma subsingleton_label_colimitCellSrc (z : ColimitCell ι) :
    Subsingleton (Σ i, (colimitCellSrc K z).Label i) := by
  obtain x | i | x := z
  · exact subsingleton_sigma_label_unmarked _
  · exact subsingleton_sigma_label_unmarked _
  · exact subsingleton_sigma_label_single _

/-- The targets of the colimit cells have at most one marked cocone. -/
lemma subsingleton_label_colimitCellTgt (z : ColimitCell ι) :
    Subsingleton (Σ i, (colimitCellTgt K z).Label i) := by
  obtain x | i | x := z
  · exact subsingleton_sigma_label_unmarked _
  · exact subsingleton_sigma_label_single _
  · exact subsingleton_sigma_label_single _

end Small

section UniverseSmall

variable {ι : Type w'} (K : ι → SSet.{max w u}) [∀ i, Small.{w} (Σ n : ℕ, K i _⦋n⦌)]

/-- The sources of the colimit cells are small if the `K i` are. -/
instance small_sigma_colimitCellSrc (z : ColimitCell ι) :
    Small.{w} (Σ m : ℕ, (colimitCellSrc K z).right _⦋m⦌) := by
  have hΔ (n : ℕ) := small_sigma_stdSimplex.{w, max w u} n
  obtain x | i | x := z
  · exact small_sigma_subcomplex.{w} Λ[x.down.val.1 + 2, x.down.val.2]
  · exact inferInstanceAs (Small.{w} (Σ m : ℕ, K i _⦋m⦌))
  · exact small_sigma_subcomplex.{w} (pushoutJoin (K x.1) x.2)

/-- The targets of the colimit cells are small if the `K i` are. -/
instance small_sigma_colimitCellTgt (z : ColimitCell ι) :
    Small.{w} (Σ m : ℕ, (colimitCellTgt K z).right _⦋m⦌) := by
  have hΔ (n : ℕ) := small_sigma_stdSimplex.{w, max w u} n
  obtain x | i | x := z
  · exact hΔ _
  · exact inferInstanceAs (Small.{w} (Σ m : ℕ, (join (K i) Δ[0]) _⦋m⦌))
  · exact inferInstanceAs (Small.{w} (Σ m : ℕ, (join (join (K x.1) Δ[0]) Δ[x.2]) _⦋m⦌))

omit [∀ i, Small.{w} (Σ n : ℕ, K i _⦋n⦌)] in
instance small_label_colimitCellSrc (z : ColimitCell ι) (i : ι) :
    Small.{w} ((colimitCellSrc K z).Label i) :=
  have := subsingleton_label_colimitCellSrc (K := K) z
  small_of_injective (sigma_mk_injective (β := fun i ↦ (colimitCellSrc K z).Label i))

omit [∀ i, Small.{w} (Σ n : ℕ, K i _⦋n⦌)] in
instance small_label_colimitCellTgt (z : ColimitCell ι) (i : ι) :
    Small.{w} ((colimitCellTgt K z).Label i) :=
  have := subsingleton_label_colimitCellTgt (K := K) z
  small_of_injective (sigma_mk_injective (β := fun i ↦ (colimitCellTgt K z).Label i))

end UniverseSmall

end SSet
