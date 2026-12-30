/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.SegalCondition
public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.SegalRestriction
public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import Mathlib.AlgebraicTopology.SimplicialSet.PushoutProduct
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.FamilyFiber
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.FamilyRestriction
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.FunctorFibration
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.SegalProduct

/-!
# Extension of cones of functors over Segal decompositions

Let `q : X ⟶ B` be a coCartesian fibration, `C` a simplicial set which contracts onto a vertex `v₀`,
with edges `e i : v₀ ⟶ v i`, and let `β : K × C ⟶ B` be a map such that `q` satisfies the Segal
condition along the edges `β(k, e i)` for all `k`. Then the functors `K × C ⟶ X` over `β` which send
the edges in the direction of `C` to coCartesian edges are determined by their restrictions to the
`K × {v i}`. We prove this for families of functors, and relative to a simplicial subset `K₀` of `K`
on which the functors are given. This is used for modules over a given algebra.

## Main results

* `SSet.exists_segalExtension`: the extension of families of functors.

## References

* J. Lurie, *Higher Algebra*, Definition 2.0.0.7.
-/

public section

universe u

open CategoryTheory Limits MorphismProperty MonoidalCategory CartesianMonoidalCategory Simplicial
  Opposite

namespace SSet

variable {X B C K K₀ U V : SSet.{u}}

/-- The union of `K × U` and `K₀ × V` in `K × V`. -/
private lemma exists_isPushout_union (a : K₀ ⟶ K) (i : U ⟶ V) [Mono a] [Mono i] :
    ∃ (W : SSet.{u}) (j : W ⟶ K ⊗ V) (l : K ⊗ U ⟶ W) (r : K₀ ⊗ V ⟶ W), Mono j ∧
      IsPushout (a ▷ U) (K₀ ◁ i) l r ∧ l ≫ j = K ◁ i ∧ r ≫ j = a ▷ V := by
  let S := Subcomplex.range a
  let T := Subcomplex.range i
  let ea : K₀ ≅ S := asIso (Subcomplex.toRange a)
  let ei : U ≅ T := asIso (Subcomplex.toRange i)
  have ha : ea.hom ≫ S.ι = a := Subcomplex.toRange_ι a
  have hi : ei.hom ≫ T.ι = i := Subcomplex.toRange_ι i
  have ha' : ea.inv ≫ a = S.ι := by rw [← ha, ea.inv_hom_id_assoc]
  have hi' : ei.inv ≫ i = T.ι := by rw [← hi, ei.inv_hom_id_assoc]
  have h₁ : Subcomplex.unionProd.ι₁ S T ≫ (S.unionProd T).ι = K ◁ T.ι := rfl
  have h₂ : Subcomplex.unionProd.ι₂ S T ≫ (S.unionProd T).ι = S.ι ▷ V := rfl
  refine ⟨S.unionProd T, (S.unionProd T).ι, K ◁ ei.hom ≫ Subcomplex.unionProd.ι₁ S T,
    ea.hom ▷ V ≫ Subcomplex.unionProd.ι₂ S T, inferInstance, ?_, ?_, ?_⟩
  · refine (Subcomplex.unionProd.isPushout S T).of_iso (ea.symm ⊗ᵢ ei.symm)
      (whiskerLeftIso K ei.symm) (whiskerRightIso ea.symm V) (Iso.refl _) ?_ ?_ ?_ ?_
    · dsimp
      rw [tensorHom_def', Category.assoc, ← comp_whiskerRight, ha', whisker_exchange]
      rfl
    · dsimp
      rw [tensorHom_def, Category.assoc, ← MonoidalCategory.whiskerLeft_comp, hi',
        ← whisker_exchange]
      rfl
    · dsimp
      change _ = K ◁ ei.inv ≫ _
      rw [← MonoidalCategory.whiskerLeft_comp_assoc, ei.inv_hom_id,
        MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.comp_id]
    · dsimp
      change _ = ea.inv ▷ V ≫ _
      rw [← comp_whiskerRight_assoc, ea.inv_hom_id, id_whiskerRight, Category.id_comp,
        Category.comp_id]
  · rw [Category.assoc, h₁, ← MonoidalCategory.whiskerLeft_comp, hi]
  · rw [Category.assoc, h₂, ← comp_whiskerRight, ha]

/-- The exchange of the first two factors of a product. -/
private def exch (C K W : SSet.{u}) : C ⊗ (K ⊗ W) ⟶ K ⊗ (C ⊗ W) :=
  lift (snd _ _ ≫ fst _ _) (lift (fst _ _) (snd _ _ ≫ snd _ _))

private lemma exch_exch (C K W : SSet.{u}) : exch C K W ≫ exch K C W = 𝟙 _ := rfl

private lemma whiskerLeft_comp_ev {Z W W' : SSet.{u}} {q : X ⟶ B} {f : K ⊗ Z ⟶ B}
    {M : Set (K _⦋1⦌)} (g : W ⟶ W') (b : W' ⟶ markedFamily q f M) :
    K ◁ ((g ≫ b) ≫ markedFamily.ι q _ _) ≫ ihomFamily.ev q _ =
      K ◁ g ≫ K ◁ (b ≫ markedFamily.ι q _ _) ≫ ihomFamily.ev q _ := by
  rw [Category.assoc, MonoidalCategory.whiskerLeft_comp_assoc]

/-- **Extension of cones of functors.** Let `c` be a contraction of `C` onto a vertex `v₀`, and let
`e i : v₀ ⟶ v i` be edges such that `q` satisfies the Segal condition along the edges `β(k, e i)`.
Let `u`, `y` and `w` be functors defined on `K × C × U`, `K₀ × C × V` and `K × {v i} × V`, which
agree on the intersections, such that `u` and `y` send the edges in the direction of `C` to
coCartesian edges. Then there is a common extension `l` to `K × C × V` which sends the edges in the
direction of `C` to coCartesian edges. An edge in the direction of `K` is sent to a coCartesian edge
if this is the case at the `v i`. -/
theorem exists_segalExtension {q : X ⟶ B} [B.Quasicategory] [K.Quasicategory]
    [CoCartesianFibration q] {v₀ : C _⦋0⦌} (c : C ⊗ Δ[1] ⟶ C) (hc₀ : ι₀ ≫ c = const v₀)
    (hc₁ : ι₁ ≫ c = 𝟙 _) (hc : lift (const v₀) (𝟙 Δ[1]) ≫ c = const v₀) {J : Type u}
    {v : J → C _⦋0⦌} (hv : Function.Injective v) (e : ∀ i, Edge v₀ (v i)) (β : K ⊗ C ⟶ B)
    (h : ∀ k : K _⦋0⦌, IsSegalAlong q fun i ↦ ((Edge.id k).tensor (e i)).map β)
    (a : K₀ ⟶ K) [Mono a] (i : U ⟶ V) [Mono i]
    (u : K ⊗ (C ⊗ U) ⟶ X) (y : K₀ ⊗ (C ⊗ V) ⟶ X)
    (w : K ⊗ ((Functor.const SimplexCategoryᵒᵖ).obj J ⊗ V) ⟶ X)
    (hu : u ≫ q = K ◁ fst _ _ ≫ β) (hy : y ≫ q = a ▷ _ ≫ K ◁ fst _ _ ≫ β)
    (hw : w ≫ q = K ◁ (points v ▷ _ ≫ fst _ _) ≫ β)
    (huy : a ▷ _ ≫ u = K₀ ◁ (C ◁ i) ≫ y) (huw : K ◁ (points v ▷ _) ≫ u = K ◁ (_ ◁ i) ≫ w)
    (hyw : K₀ ◁ (points v ▷ _) ≫ y = a ▷ _ ≫ w)
    (huC : ∀ (k : K _⦋0⦌) (d : U _⦋0⦌) ⦃x x' : C _⦋0⦌⦄ (ε : Edge x x'),
      (((Edge.id k).tensor (ε.tensor (Edge.id d))).map u).IsCoCartesian q)
    (hyC : ∀ (k : K₀ _⦋0⦌) (d : V _⦋0⦌) ⦃x x' : C _⦋0⦌⦄ (ε : Edge x x'),
      (((Edge.id k).tensor (ε.tensor (Edge.id d))).map y).IsCoCartesian q) :
    ∃ l : K ⊗ (C ⊗ V) ⟶ X, l ≫ q = K ◁ fst _ _ ≫ β ∧ K ◁ (C ◁ i) ≫ l = u ∧ a ▷ _ ≫ l = y ∧
      K ◁ (points v ▷ _) ≫ l = w ∧
      (∀ (k : K _⦋0⦌) (d : V _⦋0⦌) ⦃x x' : C _⦋0⦌⦄ (ε : Edge x x'),
        (((Edge.id k).tensor (ε.tensor (Edge.id d))).map l).IsCoCartesian q) ∧
      ∀ ⦃k k' : K _⦋0⦌⦄ (g : Edge k k') (d : V _⦋0⦌),
        (∀ j : J, ((g.tensor ((Edge.id (X := (Functor.const SimplexCategoryᵒᵖ).obj J) j).tensor
          (Edge.id d))).map w).IsCoCartesian q) →
        ∀ x : C _⦋0⦌, ((g.tensor ((Edge.id x).tensor (Edge.id d))).map l).IsCoCartesian q := by
  let D : SSet.{u} := (Functor.const SimplexCategoryᵒᵖ).obj J
  let f : C ⊗ K ⟶ B := (β_ C K).hom ≫ β
  let t := markedFamily.restr q (f := f) (points v) rfl (M := Set.univ) (M' := ∅) fun _ h ↦ h.elim
  have ht : (monomorphisms SSet.{u}).rlp t :=
    markedFamily.rlp_restr_points c hc₀ hc₁ hc hv e fun k ↦ h k
  let u' : K ⊗ U ⟶ markedFamily q f Set.univ :=
    markedFamily.lift (fst _ _) (exch C K U ≫ u) (by rw [Category.assoc, hu]; rfl)
      fun d x x' ε _ ↦ (huC d.1 d.2 ε).of_edge_eq
        (congrArg₂ (fun z z' ↦ u.app _ (z, ε.edge, z')) (const_app_one d.1 ε.edge).symm
          (const_app_one d.2 ε.edge).symm)
  let y' : K₀ ⊗ V ⟶ markedFamily q f Set.univ :=
    markedFamily.lift (fst _ _ ≫ a) (exch C K₀ V ≫ y) (by rw [Category.assoc, hy]; rfl)
      fun d x x' ε _ ↦ (hyC d.1 d.2 ε).of_edge_eq
        (congrArg₂ (fun z z' ↦ y.app _ (z, ε.edge, z')) (const_app_one d.1 ε.edge).symm
          (const_app_one d.2 ε.edge).symm)
  let w' : K ⊗ V ⟶ markedFamily q (points v ▷ K ≫ f) ∅ :=
    markedFamily.lift (fst _ _) (exch D K V ≫ w) (by rw [Category.assoc, hw]; rfl)
      fun _ _ _ _ h ↦ h.elim
  have hu'v : C ◁ (u' ≫ markedFamily.ι q _ _) ≫ ihomFamily.ev q _ = exch C K U ≫ u := by
    rw [markedFamily.lift_ι, ihomFamily.whiskerLeft_lift_ev]
  have hy'v : C ◁ (y' ≫ markedFamily.ι q _ _) ≫ ihomFamily.ev q _ = exch C K₀ V ≫ y := by
    rw [markedFamily.lift_ι, ihomFamily.whiskerLeft_lift_ev]
  have hw'v : D ◁ (w' ≫ markedFamily.ι q _ _) ≫ ihomFamily.ev q _ = exch D K V ≫ w := by
    rw [markedFamily.lift_ι, ihomFamily.whiskerLeft_lift_ev]
  have hu'π : u' ≫ markedFamily.ι q _ _ ≫ ihomFamily.π q _ = fst _ _ := by
    rw [markedFamily.lift_ι_assoc, ihomFamily.lift_π]
  have hy'π : y' ≫ markedFamily.ι q _ _ ≫ ihomFamily.π q _ = fst _ _ ≫ a := by
    rw [markedFamily.lift_ι_assoc, ihomFamily.lift_π]
  have hw'π : w' ≫ markedFamily.ι q _ _ ≫ ihomFamily.π q _ = fst _ _ := by
    rw [markedFamily.lift_ι_assoc, ihomFamily.lift_π]
  have htπ : t ≫ markedFamily.ι q _ _ ≫ ihomFamily.π q _ =
      markedFamily.ι q _ _ ≫ ihomFamily.π q _ := by
    rw [markedFamily.restr_ι_assoc, ihomFamily.restr_π]
  obtain ⟨W, j, jl, jr, hj, hpo, hjl, hjr⟩ := exists_isPushout_union a i
  have h₁ : a ▷ U ≫ u' = K₀ ◁ i ≫ y' := by
    refine markedFamily.hom_ext ?_ ?_
    · rw [Category.assoc, hu'π, Category.assoc, hy'π]
      rfl
    · rw [whiskerLeft_comp_ev, whiskerLeft_comp_ev, hu'v, hy'v]
      exact congrArg (exch C K₀ U ≫ ·) huy
  let g : W ⟶ markedFamily q f Set.univ := hpo.desc u' y' h₁
  have hgl : jl ≫ g = u' := hpo.inl_desc _ _ _
  have hgr : jr ≫ g = y' := hpo.inr_desc _ _ _
  have sq : CommSq g j t w' := ⟨by
    refine hpo.hom_ext ?_ ?_
    · rw [reassoc_of% hgl, reassoc_of% hjl]
      refine markedFamily.hom_ext ?_ ?_
      · rw [Category.assoc, htπ, hu'π, Category.assoc, hw'π]
        rfl
      · rw [Category.assoc, markedFamily.whiskerLeft_comp_restr_ev, hu'v, whiskerLeft_comp_ev, hw'v]
        exact congrArg (exch D K U ≫ ·) huw
    · rw [reassoc_of% hgr, reassoc_of% hjr]
      refine markedFamily.hom_ext ?_ ?_
      · rw [Category.assoc, htπ, hy'π, Category.assoc, hw'π]
        rfl
      · rw [Category.assoc, markedFamily.whiskerLeft_comp_restr_ev, hy'v, whiskerLeft_comp_ev, hw'v]
        exact congrArg (exch D K₀ V ≫ ·) hyw⟩
  have := ht j (.infer_property _)
  let l' : K ⊗ V ⟶ markedFamily q f Set.univ := sq.lift
  have hl'l : K ◁ i ≫ l' = u' := by rw [← hjl, Category.assoc, sq.fac_left, hgl]
  have hl'r : a ▷ V ≫ l' = y' := by rw [← hjr, Category.assoc, sq.fac_left, hgr]
  have hl't : l' ≫ t = w' := sq.fac_right
  have hl'π : l' ≫ markedFamily.ι q _ _ ≫ ihomFamily.π q _ = fst _ _ := by
    rw [← htπ, reassoc_of% hl't, hw'π]
  let l : K ⊗ (C ⊗ V) ⟶ X :=
    exch K C V ≫ C ◁ (l' ≫ markedFamily.ι q _ _) ≫ ihomFamily.ev q _
  have hlw : K ◁ (points v ▷ _) ≫ l = w := by
    have h₂ := markedFamily.whiskerLeft_comp_restr_ev (M := Set.univ) (M' := ∅) (points v) rfl
      (fun _ h ↦ h.elim) l'
    have h₃ : l' ≫ t ≫ markedFamily.ι q _ _ = w' ≫ markedFamily.ι q _ _ := by
      rw [reassoc_of% hl't]
    rw [h₃, hw'v] at h₂
    exact (congrArg (exch K D V ≫ ·) h₂).symm
  refine ⟨l, ?_, ?_, ?_, hlw, fun k d x x' ε ↦ ?_, fun k k' g d hg x ↦ ?_⟩
  · rw [Category.assoc, markedFamily.whiskerLeft_ev_comp, hl'π]
    rfl
  · have h₂ : C ◁ (K ◁ i) ≫ C ◁ (l' ≫ markedFamily.ι q _ _) ≫ ihomFamily.ev q _ =
        exch C K U ≫ u := by
      rw [← whiskerLeft_comp_ev, hl'l, hu'v]
    exact congrArg (exch K C U ≫ ·) h₂
  · have h₂ : C ◁ (a ▷ V) ≫ C ◁ (l' ≫ markedFamily.ι q _ _) ≫ ihomFamily.ev q _ =
        exch C K₀ V ≫ y := by
      rw [← whiskerLeft_comp_ev, hl'r, hy'v]
    exact congrArg (exch K₀ C V ≫ ·) h₂
  · refine (markedFamily.isCoCartesian_of_app l' (k, d) ε (Set.mem_univ _)).of_edge_eq ?_
    exact congrArg₂ (fun z z' ↦ (ihomFamily.ev q _).app _ (ε.edge,
      (l' ≫ markedFamily.ι q _ _).app _ (z, z'))) (const_app_one k ε.edge) (const_app_one d ε.edge)
  · let φ := (g.tensor (Edge.id d)).map l'
    have hφ : φ.IsCoCartesian (markedFamily.ι q f Set.univ ≫ ihomFamily.π q _) := by
      have h₂ : (φ.map t).IsCoCartesian (markedFamily.ι q _ ∅ ≫ ihomFamily.π q _) := by
        refine (markedFamily.isCoCartesian_iff_forall_evalAt _).2 fun i ↦ ?_
        refine (hg i).of_edge_eq ?_
        refine .trans ?_ (markedFamily.map_map_evalAt_edge (l' ≫ t) (g.tensor (Edge.id d))
          (X := X) (K := D) i).symm
        rw [hl't, hw'v]
        rfl
      have h₃ := (Edge.isCoCartesian_of_rlp ht φ).comp h₂
      rwa [htπ] at h₃
    refine ((markedFamily.isCoCartesian_iff_forall_evalAt φ).1 hφ x).of_edge_eq ?_
    exact markedFamily.map_map_evalAt_edge l' (g.tensor (Edge.id d)) x

end SSet
