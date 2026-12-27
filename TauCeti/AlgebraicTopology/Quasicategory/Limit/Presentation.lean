/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Limit.Shapes
import TauCeti.AlgebraicTopology.Quasicategory.CategoricalFibration.Core
import TauCeti.AlgebraicTopology.SimplicialSet.Join.Small
import TauCeti.AlgebraicTopology.SimplicialSet.ShapeMarked.Single

/-!
# Quasicategories with colimits presented by generators and relations

Let `K i` be a small family of small simplicial sets. Let `A` be a small simplicial set with a small
set of cocones `K i ⋆ Δ[0] ⟶ A`. We construct a small quasicategory `B` with colimits of the
diagrams indexed by the `K i` and a map `k : A ⟶ B` that sends the given cocones to colimit
cocones, and that is universal with this property.

The universal property is formulated as a lifting property. Let `p : X ⟶ S` be a categorical
fibration of quasicategories such that `X` has colimits of the diagrams indexed by the `K i` and `p`
preserves them. Then `k` lifts against `p`, for maps `A ⟶ X` that send the given cocones to colimit
cocones and maps `B ⟶ S` that preserve the colimits. For the restriction
`Fun(L, Y) ⟶ Fun(L', Y)` along a monomorphism `L' ⟶ L`, this says that restriction along `k` from
colimit preserving functors `B ⟶ Y` to functors `A ⟶ Y` that send the given cocones to colimit
cocones is a trivial fibration.

The construction is the small object argument for simplicial sets with marked cocones. We attach
fillers of inner horns, marked cocones under all diagrams, and the simplices that make the marked
cocones colimit cocones.

## Main definitions

* `SSet.IsColimitPresentation K R k`: the universal property.

## Main results

* `SSet.exists_isColimitPresentation`: the construction.
* `SSet.IsColimitPresentation.exists_extension`: the universal property for quasicategories of
  functors.

## References

* J. Lurie, *Higher Topos Theory*, Proposition 5.3.6.2.
-/

public section

open CategoryTheory Limits MonoidalClosed MorphismProperty Simplicial

universe w u w'

namespace SSet

/-- Let `R` be a class of cocones `K i ⋆ Δ[0] ⟶ A`. A map `k : A ⟶ B` *presents* the quasicategory
`B` with colimits of the diagrams indexed by the `K i` by the generators `A` and the relations `R`
if `k` sends the cocones in `R` to colimit cocones and is universal with this property. The
universal property is a lifting property against the categorical fibrations that preserve
colimits. -/
structure IsColimitPresentation {ι : Type w'} (K : ι → SSet.{u}) {A B : SSet.{u}}
    (R : ∀ i, (join (K i) Δ[0] ⟶ A) → Prop) (k : A ⟶ B) : Prop where
  /-- The presented simplicial set is a quasicategory. -/
  quasicategory : Quasicategory B
  /-- It has the colimits. -/
  hasColimitsOfShapes : HasColimitsOfShapes K B
  /-- The cocones in `R` become colimit cocones. -/
  isColimitCocone {i : ι} (φ : join (K i) Δ[0] ⟶ A) (hφ : R i φ) : IsColimitCocone (φ ≫ k)
  /-- The lifting property. -/
  exists_lift ⦃X S : SSet.{u}⦄ [Quasicategory X] [Quasicategory S] (p : X ⟶ S)
    [CategoricalFibration p] (hX : HasColimitsOfShapes K X) (hp : PreservesColimitsOfShapes K p)
    (s : A ⟶ X) (t : B ⟶ S) (w : s ≫ p = k ≫ t)
    (hs : ∀ i φ, R i φ → IsColimitCocone (φ ≫ s)) (ht : PreservesColimitsOfShapes K t) :
    ∃ l : B ⟶ X, k ≫ l = s ∧ l ≫ p = t ∧ PreservesColimitsOfShapes K l

section

variable {ι : Type w'} (K : ι → SSet.{u})

/-- A simplicial set whose marked maps are the colimit cocones. -/
private def markColimits (X : SSet.{u}) : ShapeMarked fun i ↦ join (K i) Δ[0] :=
  .mk X (fun i ↦ {φ : join (K i) Δ[0] ⟶ X // IsColimitCocone φ}) fun _ φ ↦ φ.val

variable {K}

private lemma isColimitCocone_marked {X : SSet.{u}} {i : ι} (m : (markColimits K X).Label i) :
    IsColimitCocone (X := X) ((markColimits K X).marked m) :=
  Subtype.property (p := fun φ ↦ IsColimitCocone φ) m

private def markColimitsMap {X Y : SSet.{u}} {p : X ⟶ Y} (hp : PreservesColimitsOfShapes K p) :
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
private noncomputable def colimitCell (i : ι) (n : ℕ) :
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
  have hb' : IsColimitCocone b' := hb ▸ isColimitCocone_marked _
  obtain ⟨φ, hφ, hφ'⟩ := hX i a'
  obtain ⟨l, hl, hl₁, hl₂⟩ := exists_isColimitCocone_lift hφ hφ' (hp i _ hφ') hb' w
  exact ⟨⟨ShapeMarked.singleDesc (A := markColimits K X) l ⟨l, hl⟩ (Category.id_comp l),
    ShapeMarked.unmarked_hom_ext hl₁,
    ShapeMarked.single_hom_ext hl₂ (Subtype.ext (hl₂.trans hb))⟩⟩

private lemma hasLiftingProperty_colimitCell [InnerFibration p] (i : ι) (n : ℕ) :
    HasLiftingProperty (colimitCell K i n) (markColimitsMap hp) := by
  refine ⟨fun {a b} sq ↦ ?_⟩
  let a' : (pushoutJoin (K i) n : SSet.{u}) ⟶ X := a.right
  let b' : join (join (K i) Δ[0]) Δ[n] ⟶ S := b.right
  have sq' : CommSq a' (pushoutJoin (K i) n).ι p b' := ⟨congrArg (·.right) sq.w⟩
  have ha := ShapeMarked.marked_single_comp a
  have hb := ShapeMarked.marked_single_comp b
  have ha' : IsColimitCocone ((join.inl _ _ ≫ pushoutJoinInl (K i) n) ≫ a') :=
    ha ▸ isColimitCocone_marked _
  have hb' : IsColimitCocone (join.inl _ _ ≫ b') := hb ▸ isColimitCocone_marked _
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
private abbrev Cell (ι : Type w') : Type w' :=
  ULift {x : Σ n : ℕ, Fin (n + 3) // 0 < x.2 ∧ x.2 < Fin.last _} ⊕ ι ⊕ ι × ℕ

/-- The sources of the generating maps. -/
private noncomputable def cellSrc (K : ι → SSet.{u}) (z : Cell ι) :
    ShapeMarked fun i ↦ join (K i) Δ[0] :=
  Sum.casesOn z (fun x ↦ .unmarked _ Λ[x.down.val.1 + 2, x.down.val.2]) fun z ↦
    Sum.casesOn z (fun i ↦ .unmarked _ (K i)) fun x ↦
      .single (T := fun i ↦ join (K i) Δ[0]) (i := x.1)
        (join.inl _ _ ≫ pushoutJoinInl (K x.1) x.2)

/-- The targets of the generating maps. -/
private noncomputable def cellTgt (K : ι → SSet.{u}) (z : Cell ι) :
    ShapeMarked fun i ↦ join (K i) Δ[0] :=
  Sum.casesOn z (fun x ↦ .unmarked _ Δ[x.down.val.1 + 2]) fun z ↦
    Sum.casesOn z (fun i ↦ .single (T := fun i ↦ join (K i) Δ[0]) (i := i) (𝟙 _)) fun x ↦
      .single (T := fun i ↦ join (K i) Δ[0]) (i := x.1) (join.inl (join (K x.1) Δ[0]) Δ[x.2])

/-- The generating maps: inner horn inclusions, the inclusions of the `K i` into the marked cocones,
and the pushout-joins of the inclusions of the `K i` into the marked cocones and `∂Δ[n] ⟶ Δ[n]`. -/
private noncomputable def cellMap (K : ι → SSet.{u}) (z : Cell ι) : cellSrc K z ⟶ cellTgt K z :=
  Sum.casesOn z
    (fun x ↦ ShapeMarked.unmarkedDesc (A := .unmarked _ _) Λ[x.down.val.1 + 2, x.down.val.2].ι)
    fun z ↦ Sum.casesOn z (fun i ↦ coneCell K i) fun x ↦ colimitCell K x.1 x.2

/-- The generating maps lift against a categorical fibration that preserves colimits. -/
private lemma hasLiftingProperty_cellMap {X S : SSet.{u}} [Quasicategory X] [Quasicategory S]
    {p : X ⟶ S} [CategoricalFibration p] (hX : HasColimitsOfShapes K X)
    (hp : PreservesColimitsOfShapes K p) (z : Cell ι) :
    HasLiftingProperty (cellMap K z) (markColimitsMap hp) := by
  obtain x | i | x := z
  · have : HasLiftingProperty Λ[x.down.val.1 + 2, x.down.val.2].ι p :=
      mem_innerFibrations p _ (horn_ι_mem_innerHornInclusions x.down.property.1 x.down.property.2)
    exact hasLiftingProperty_unmarked hp _
  · exact hasLiftingProperty_coneCell hp hX i
  · exact hasLiftingProperty_colimitCell hp x.1 x.2

end

section Main

variable {ι : Type w} (K : ι → SSet.{max w u}) [∀ i, Small.{w} (Σ n : ℕ, K i _⦋n⦌)]

private lemma small_stdSimplex (n : ℕ) : Small.{w} (Σ m : ℕ, (Δ[n] : SSet.{max w u}) _⦋m⦌) :=
  have (m : ℕ) : Small.{w} ((Δ[n] : SSet.{max w u}) _⦋m⦌) :=
    small_of_injective stdSimplex.objEquiv.injective
  inferInstance

private lemma small_subcomplex {X : SSet.{max w u}} [Small.{w} (Σ m : ℕ, X _⦋m⦌)]
    (A : X.Subcomplex) : Small.{w} (Σ m : ℕ, (A : SSet.{max w u}) _⦋m⦌) :=
  small_of_injective (f := fun x : Σ m : ℕ, (A : SSet.{max w u}) _⦋m⦌ ↦
    (⟨x.1, x.2.val⟩ : Σ m : ℕ, X _⦋m⦌)) (by
      rintro ⟨m, x⟩ ⟨m', x'⟩ h
      obtain rfl : m = m' := congrArg Sigma.fst h
      exact congrArg (Sigma.mk m) (Subtype.ext (eq_of_heq (Sigma.mk.inj h).2)))

/-- Auxiliary form of `exists_isColimitPresentation`. Let `K i` be a small
family of small simplicial sets, `A` a small simplicial set and `r` a small set of cocones
`K i ⋆ Δ[0] ⟶ A`. There is a map `k : A ⟶ B` to a small quasicategory `B` with colimits of the
diagrams indexed by the `K i`, such that `k` sends the cocones `r` to colimit cocones, and such
that `k` lifts against every categorical fibration `p : X ⟶ S` for which `X` has the colimits
and `p` preserves them, by a map that preserves the colimits: here `s : A ⟶ X` sends the cocones `r`
to colimit cocones and `t : B ⟶ S` preserves the colimits. -/
private theorem exists_colimitPresentation (A : SSet.{w}) (R : ι → Type w)
    (r : ∀ i, R i → (join (K i) Δ[0] ⟶ SSet.uliftFunctor.{u, w}.obj A)) :
    ∃ (B : SSet.{w}) (k : A ⟶ B),
      Quasicategory (SSet.uliftFunctor.{u, w}.obj B) ∧
      HasColimitsOfShapes K (SSet.uliftFunctor.{u, w}.obj B) ∧
      (∀ i m, IsColimitCocone (r i m ≫ SSet.uliftFunctor.{u, w}.map k)) ∧
      ∀ ⦃X S : SSet.{max w u}⦄ [Quasicategory X] [Quasicategory S] (p : X ⟶ S)
        [CategoricalFibration p], HasColimitsOfShapes K X → PreservesColimitsOfShapes K p →
        ∀ (s : SSet.uliftFunctor.{u, w}.obj A ⟶ X) (t : SSet.uliftFunctor.{u, w}.obj B ⟶ S),
          s ≫ p = SSet.uliftFunctor.{u, w}.map k ≫ t →
          (∀ i m, IsColimitCocone (r i m ≫ s)) → PreservesColimitsOfShapes K t →
          ∃ l : SSet.uliftFunctor.{u, w}.obj B ⟶ X,
            SSet.uliftFunctor.{u, w}.map k ≫ l = s ∧ l ≫ p = t ∧
              PreservesColimitsOfShapes K l := by
  have hΔ (n : ℕ) := small_stdSimplex.{w, u} n
  have hJ (n : ℕ) (i : ι) : Small.{w} (Σ m : ℕ, (join (join (K i) Δ[0]) Δ[n]) _⦋m⦌) :=
    inferInstance
  choose T eT using fun i ↦ SSet.exists_iso_uliftFunctor_obj.{w, u} (join (K i) Δ[0])
  let e (i : ι) := (eT i).some.symm
  have (z : Cell ι) : Small.{w} (Σ m : ℕ, (cellSrc K z).right _⦋m⦌) := by
    obtain x | i | x := z
    · exact small_subcomplex.{w, u} _
    · exact inferInstanceAs (Small.{w} (Σ m : ℕ, K i _⦋m⦌))
    · exact small_subcomplex.{w, u} _
  have (z : Cell ι) : Small.{w} (Σ m : ℕ, (cellTgt K z).right _⦋m⦌) := by
    obtain x | i | x := z
    · exact hΔ _
    · exact inferInstanceAs (Small.{w} (Σ m : ℕ, (join (K i) Δ[0]) _⦋m⦌))
    · exact hJ _ _
  have (z : Cell ι) (i : ι) : Small.{w} ((cellSrc K z).Label i) := by
    obtain x | i | x := z
    · exact inferInstanceAs (Small.{w} PEmpty)
    · exact inferInstanceAs (Small.{w} PEmpty)
    · exact ShapeMarked.instSmallLabelSingle _ _
  have (z : Cell ι) (i : ι) : Small.{w} ((cellTgt K z).Label i) := by
    obtain x | i | x := z
    · exact inferInstanceAs (Small.{w} PEmpty)
    · exact ShapeMarked.instSmallLabelSingle _ _
    · exact ShapeMarked.instSmallLabelSingle _ _
  let A' : ShapeMarked T := .mk A R fun i m ↦
    SSet.uliftFunctor.{u, w}.preimage ((e i).inv ≫ r i m)
  let U := ShapeMarked.uliftFunctor.{w, u} e
  have hA' (i : ι) (m : (U.obj A').Label i) :
      (U.obj A').marked m = r i (ShapeMarked.uliftLabelEquiv e A' i m) :=
    (ShapeMarked.marked_uliftFunctor e A' m).trans
      ((congrArg ((e i).hom ≫ ·) (SSet.uliftFunctor.{u, w}.map_preimage _)).trans
        (Iso.hom_inv_id_assoc _ _))
  obtain ⟨B, k, hB, hk⟩ := ShapeMarked.exists_small_replacement e (cellMap K) A'
  let Y : SSet.{max w u} := SSet.uliftFunctor.{u, w}.obj B.right
  -- The marked cocones of `B` are colimit cocones.
  have hY (i : ι) (m : (U.obj B).Label i) : IsColimitCocone (X := Y) ((U.obj B).marked m) := by
    refine isColimitCocone_of_exists_extension fun n a b ha hab ↦ ?_
    have sq := isPushout_pushoutJoin (K i) n
    let g : (pushoutJoin (K i) n : SSet.{max w u}) ⟶ Y := sq.desc a b hab
    have hg₁ : pushoutJoinInl (K i) n ≫ g = a := sq.inl_desc _ _ _
    have hg₂ : pushoutJoinInr (K i) n ≫ g = b := sq.inr_desc _ _ _
    obtain ⟨l, hl⟩ := hB (.inr (.inr (i, n))) (ShapeMarked.singleDesc (A := U.obj B) g m
      ((Category.assoc _ _ _).trans ((congrArg (join.inl _ _ ≫ ·) hg₁).trans ha)))
    let l' : join (join (K i) Δ[0]) Δ[n] ⟶ Y := l.right
    have hl' : (pushoutJoin (K i) n).ι ≫ l' = g := congrArg (·.right) hl
    refine ⟨l', ?_, ?_⟩
    · rw [← hg₁, ← hl', Subcomplex.unionJoin.ι₂_ι_assoc]
    · rw [← hg₂, ← hl', Category.assoc, Subcomplex.unionJoin.ι₁_ι_assoc, ← join.map_comp_assoc,
        Category.id_comp, Subcomplex.toRange_ι]
  -- Every diagram has a marked cocone.
  have hY' (i : ι) (f : K i ⟶ Y) : ∃ m : (U.obj B).Label i,
      join.inl _ _ ≫ (U.obj B).marked m = f := by
    obtain ⟨l, hl⟩ := hB (.inr (.inl i)) (ShapeMarked.unmarkedDesc (A := U.obj B) f)
    exact ⟨_, (congrArg (join.inl _ _ ≫ ·) ((ShapeMarked.marked_single_comp l).symm.trans
      (Category.id_comp _))).trans (congrArg (·.right) hl)⟩
  have : Quasicategory Y := ⟨fun n j σ h₀ h₁ ↦ by
    obtain ⟨l, hl⟩ := hB (.inl ⟨⟨n, j⟩, h₀, h₁⟩) (ShapeMarked.unmarkedDesc (A := U.obj B) σ)
    exact ⟨l.right, (congrArg (·.right) hl).symm⟩⟩
  refine ⟨B.right, k.right, this, fun i f ↦ ?_, fun i m ↦ ?_, ?_⟩
  · obtain ⟨m, hm⟩ := hY' i f
    exact ⟨_, hm, hY i m⟩
  · obtain ⟨m, rfl⟩ := (ShapeMarked.uliftLabelEquiv e A' i).surjective m
    have h := ShapeMarked.marked_comp (U.map k) m
    rw [hA'] at h
    exact h ▸ hY i _
  · intro X S _ _ p _ hX hp s t w hs ht
    let s' : U.obj A' ⟶ markColimits K X := ShapeMarked.homMk s
      (fun i m ↦ ⟨(U.obj A').marked m ≫ s, by rw [hA']; exact hs i _⟩) fun _ _ ↦ rfl
    let t' : U.obj B ⟶ markColimits K S := ShapeMarked.homMk t
      (fun i m ↦ ⟨(U.obj B).marked m ≫ t, ht i _ (hY i m)⟩) fun _ _ ↦ rfl
    have := hk (markColimitsMap hp) (hasLiftingProperty_cellMap hX hp)
    have sq : CommSq s' (U.map k) (markColimitsMap hp) t' :=
      ⟨ShapeMarked.hom_ext w fun i m ↦ Subtype.ext ((Category.assoc _ _ _).trans
        ((congrArg ((U.obj A').marked m ≫ ·) w).trans ((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ t) (ShapeMarked.marked_comp (U.map k) m)))))⟩
    let l : Y ⟶ X := sq.lift.right
    refine ⟨l, congrArg (·.right) sq.fac_left, congrArg (·.right) sq.fac_right, fun i φ hφ ↦ ?_⟩
    obtain ⟨m, hm⟩ := hY' i (join.inl _ _ ≫ φ)
    refine (hY i m).comp_of_comp hφ hm ?_
    exact ShapeMarked.marked_comp sq.lift m ▸ isColimitCocone_marked _

/-- **Quasicategories with colimits presented by generators and relations.** Let `K i` be a small
family of small simplicial sets, `A` a small simplicial set and `R` a class of cocones
`K i ⋆ Δ[0] ⟶ A`. There is a small quasicategory `B` with a map `k : A ⟶ B` that is
universal among the maps to quasicategories with colimits of the diagrams indexed by the `K i` that
send the cocones in `R` to colimit cocones. -/
theorem exists_isColimitPresentation (A : SSet.{w})
    (R : ∀ i, (join (K i) Δ[0] ⟶ SSet.uliftFunctor.{u, w}.obj A) → Prop) :
    ∃ (B : SSet.{w}) (k : A ⟶ B),
      IsColimitPresentation K R (SSet.uliftFunctor.{u, w}.map k) := by
  have hΔ := small_stdSimplex.{w, u} 0
  choose T eT using fun i ↦ SSet.exists_iso_uliftFunctor_obj.{w, u} (join (K i) Δ[0])
  let e (i : ι) := (eT i).some.symm
  obtain ⟨B, k, h₁, h₂, h₃, h₄⟩ := exists_colimitPresentation.{w, u} K A
    (fun i ↦ {c : T i ⟶ A // R i ((e i).hom ≫ SSet.uliftFunctor.{u, w}.map c)})
    fun i c ↦ (e i).hom ≫ SSet.uliftFunctor.{u, w}.map c.val
  have hR {i : ι} (φ : join (K i) Δ[0] ⟶ SSet.uliftFunctor.{u, w}.obj A) (hφ : R i φ) :
      ∃ c : {c : T i ⟶ A // R i ((e i).hom ≫ SSet.uliftFunctor.{u, w}.map c)},
        (e i).hom ≫ SSet.uliftFunctor.{u, w}.map c.val = φ := by
    have hc : (e i).hom ≫ SSet.uliftFunctor.{u, w}.map
        (SSet.uliftFunctor.{u, w}.preimage ((e i).inv ≫ φ)) = φ := by
      rw [Functor.map_preimage, Iso.hom_inv_id_assoc]
    exact ⟨⟨_, hc.symm ▸ hφ⟩, hc⟩
  refine ⟨B, k, h₁, h₂, fun {i} φ hφ ↦ ?_, fun X S _ _ p _ hX hp s t w hs ht ↦ h₄ p hX hp s t w
    (fun i c ↦ hs i _ c.property) ht⟩
  obtain ⟨c, rfl⟩ := hR φ hφ
  exact h₃ i c

end Main

section Functors

variable {ι : Type w'} {K : ι → SSet.{u}} {A B : SSet.{u}} {R : ∀ i, (join (K i) Δ[0] ⟶ A) → Prop}
  {k : A ⟶ B}

/-- **The universal property on quasicategories of functors.** Let `k : A ⟶ B` be the universal map
that sends the cocones in `R` to colimit cocones, and `Y` a quasicategory with colimits of the
given shapes. Restriction along `k`, from colimit preserving functors `B ⟶ Y` to maps `A ⟶ Y` that
send the cocones in `R` to colimit cocones, is a trivial fibration. -/
theorem IsColimitPresentation.exists_extension (h : IsColimitPresentation K R k) {Y : SSet.{u}}
    [Quasicategory Y] (hY : HasColimitsOfShapes K Y) {S T : SSet.{u}} (j : S ⟶ T) [Mono j]
    (s : T ⟶ (ihom A).obj Y) (t : S ⟶ (ihom B).obj Y) (w : j ≫ s = t ≫ (pre k).app Y)
    (hs : ∀ (x : T _⦋0⦌) (i) (φ : join (K i) Δ[0] ⟶ A), R i φ →
      IsColimitCocone (φ ≫ ihomObj₀Equiv _ _ (s.app _ x)))
    (ht : ∀ x : S _⦋0⦌, PreservesColimitsOfShapes K (ihomObj₀Equiv _ _ (t.app _ x))) :
    ∃ l : T ⟶ (ihom B).obj Y, j ≫ l = t ∧ l ≫ (pre k).app Y = s ∧
      ∀ x : T _⦋0⦌, PreservesColimitsOfShapes K (ihomObj₀Equiv _ _ (l.app _ x)) := by
  have := h.quasicategory
  have hk {U : SSet.{u}} (x : U ⟶ (ihom B).obj Y) : k ≫ ihomSwapEquiv B U Y x =
      ihomSwapEquiv A U Y (x ≫ (pre k).app Y) := (ihomSwapEquiv_comp_pre_app k x).symm
  have hj {C : SSet.{u}} (x : T ⟶ (ihom C).obj Y) : ihomSwapEquiv C T Y x ≫ (pre j).app Y =
      ihomSwapEquiv C S Y (j ≫ x) := (ihomSwapEquiv_comp j x).symm
  obtain ⟨l, hl₁, hl₂, hl₃⟩ := h.exists_lift ((pre j).app Y) (hY.hasColimitsOfShapes_ihom T)
    (hY.preservesColimitsOfShapes_pre_app j) (ihomSwapEquiv A T Y s) (ihomSwapEquiv B S Y t)
    (by rw [hk, hj, w]) (fun i φ hφ ↦ isColimitCocone_of_forall_evalAt _ fun x ↦ by
      rw [Category.assoc, ihomSwapEquiv_evalAt]
      exact hs x i φ hφ)
    ((hY.preservesColimitsOfShapes_iff_forall_evalAt _).2 fun x ↦ by
      rw [ihomSwapEquiv_evalAt]
      exact ht x)
  obtain ⟨l, rfl⟩ := (ihomSwapEquiv B T Y).surjective l
  refine ⟨l, (ihomSwapEquiv B S Y).injective ?_, (ihomSwapEquiv A T Y).injective ?_, fun x ↦ ?_⟩
  · rw [← hj, hl₂]
  · rw [← hk, hl₁]
  · rw [← ihomSwapEquiv_evalAt]
    exact (hY.preservesColimitsOfShapes_iff_forall_evalAt _).1 hl₃ x

/-- An edge between colimit preserving functors `B ⟶ Y` is an equivalence if its restriction along
the universal map `k : A ⟶ B` is one. -/
theorem IsColimitPresentation.isEquivalence_map_pre_iff (h : IsColimitPresentation K R k)
    {Y : SSet.{u}} [Quasicategory Y] (hY : HasColimitsOfShapes K Y)
    {F G : ((ihom B).obj Y) _⦋0⦌} (hF : PreservesColimitsOfShapes K (ihomObj₀Equiv _ _ F))
    (hG : PreservesColimitsOfShapes K (ihomObj₀Equiv _ _ G)) (e : Edge F G) :
    (e.map ((pre k).app Y)).IsEquivalence ↔ e.IsEquivalence := by
  let P (F : ((ihom B).obj Y) _⦋0⦌) : Prop := PreservesColimitsOfShapes K (ihomObj₀Equiv _ _ F)
  let Q (F : ((ihom A).obj Y) _⦋0⦌) : Prop := ∀ (i) (φ : join (K i) Δ[0] ⟶ A), R i φ →
    IsColimitCocone (φ ≫ ihomObj₀Equiv _ _ F)
  have hPQ (F) (hF : P F) : Q (((pre k).app Y).app _ F) := fun i φ hφ ↦ by
    have : ihomObj₀Equiv _ _ (((pre k).app Y).app _ F) = k ≫ ihomObj₀Equiv _ _ F := by
      obtain ⟨f, rfl⟩ := (ihomObj₀Equiv _ _).symm.surjective F
      rw [pre_app_app_ihomObj₀Equiv_symm, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rw [this, ← Category.assoc]
    exact hF i _ (h.isColimitCocone φ hφ)
  let q := fullEnhancedSubcategory.map ((pre k).app Y) hPQ
  have hq : (monomorphisms SSet.{u}).rlp q := fun S T j hj ↦ ⟨fun {t s} sq ↦ by
    have : Mono j := hj
    obtain ⟨l, hl₁, hl₂, hl₃⟩ := h.exists_extension hY j (s ≫ Subcomplex.ι _)
      (t ≫ Subcomplex.ι _) (by
        rw [← Category.assoc, ← sq.w, Category.assoc, Category.assoc,
          fullEnhancedSubcategory.map_ι])
      (fun x ↦ (mem_fullEnhancedSubcategory_obj_zero_iff Q _).1 (s.app _ x).property)
      fun x ↦ (mem_fullEnhancedSubcategory_obj_zero_iff P _).1 (t.app _ x).property
    refine ⟨⟨Subcomplex.lift l ((range_le_fullEnhancedSubcategory_iff P l).2 hl₃), ?_, ?_⟩⟩
    · rw [← cancel_mono (Subcomplex.ι _), Category.assoc, Subcomplex.lift_ι, hl₁]
    · rw [← cancel_mono (Subcomplex.ι _), Category.assoc, fullEnhancedSubcategory.map_ι,
        Subcomplex.lift_ι_assoc, hl₂]⟩
  have hq' := QCat.IsCategoricalEquivalence.of_rlp_monomorphisms
    (X := ⟨((ihom B).obj Y).fullEnhancedSubcategory P, inferInstance⟩)
    (Y := ⟨((ihom A).obj Y).fullEnhancedSubcategory Q, inferInstance⟩)
    (p := ObjectProperty.homMk q) hq
  have hPe : e.edge ∈ (((ihom B).obj Y).fullEnhancedSubcategory P).obj _ :=
    (Edge.mem_fullEnhancedSubcategory_obj_iff P e).2 ⟨hF, hG⟩
  let e' : Edge (X := (((ihom B).obj Y).fullEnhancedSubcategory P : SSet))
      ⟨F, (mem_fullEnhancedSubcategory_obj_zero_iff P _).2 hF⟩
      ⟨G, (mem_fullEnhancedSubcategory_obj_zero_iff P _).2 hG⟩ :=
    .mk ⟨e.edge, hPe⟩ (Subtype.ext e.src_eq) (Subtype.ext e.tgt_eq)
  have h₁ := Edge.isEquivalence_map_fullEnhancedSubcategory_ι_iff P e'
  have h₂ := Edge.isEquivalence_map_fullEnhancedSubcategory_ι_iff Q (e'.map q)
  have h₃ : (((e'.map q).map (Subcomplex.ι _)).edge : _) = (e.map ((pre k).app Y)).edge :=
    congrArg (fun f : (((ihom B).obj Y).fullEnhancedSubcategory P : SSet) ⟶ (ihom A).obj Y ↦
      f.app _ e'.edge) (fullEnhancedSubcategory.map_ι _ hPQ)
  rw [← Edge.isEquivalence_iff_of_edge_eq h₃]
  exact h₂.trans ((hq'.isEquivalence_map_iff e').trans h₁.symm)

end Functors

end SSet
