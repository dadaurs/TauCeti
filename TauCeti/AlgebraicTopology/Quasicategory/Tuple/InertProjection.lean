/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.MappingSpace.PostcompositionLift
public import TauCeti.AlgebraicTopology.Quasicategory.Tuple.LastEntryAdmissible

/-!
# Postcomposition with the projection of a tuple to an entry

Let `(C, E)` be a geometric setup, and let `y` be an object of `Corr(C, E)^⊗`, that is, a finite
tuple of objects of `C`. For an entry `a` of `y` there is a canonical edge from `y` to the tuple
consisting of this entry (`SSet.corrOperad.entryEdge`). We show that postcomposition with this edge
is given by restriction of the last object of a simplex to the entry `a`: this restriction is the
target of a natural family of composition triangles (`SSet.corrOperad.entrySimplices`).

## References

* C. Heyer, L. Mann, *6-Functor Formalisms and Smooth Representations*, Proposition 2.3.3.
-/

@[expose] public section

universe u

open CategoryTheory Opposite Simplicial SimplexCategory TauCeti

namespace SSet.corrOperad

open corr tuple

variable {C : SSet.{u}} {E : Set (C _⦋1⦌)} {n m l k : SimplexCategory}

/-- The diagram of pointed sets of a simplex of correspondences of tuples is local. -/
lemma isLocal_base (s : (corrOperad C E).obj (op n)) : IsLocal (base s.val) :=
  isLocal_functorOfDiagram (tuple.proj C) (F := tuple.edges E) (fun _ he ↦ he.1) s.property

/-- An entry of the tuple at the last object of a simplex. -/
abbrev IsEntryAt (s : (corrOperad C E).obj (op n)) (a : ℕ) : Prop :=
  IsLastElement (base s.val) a

lemma base_map (φ : m ⟶ n) (s : (corrOperad C E).obj (op n)) :
    base ((corrOperad C E).map φ.op s).val = indexMap φ ⋙ base s.val :=
  functorOfDiagram_map_comp φ (s.val ≫ tuple.proj C)

lemma isEntryAt_map_iff {φ : m ⟶ n} (hφ : φ.toOrderHom (Fin.last _) = Fin.last _)
    (s : (corrOperad C E).obj (op n)) (a : ℕ) :
    IsEntryAt ((corrOperad C E).map φ.op s) a ↔ IsEntryAt s a := by
  have h : ((indexMap φ ⋙ base s.val).obj (interval (Fin.last _) (Fin.last _) le_rfl)) =
      (base s.val).obj (interval (Fin.last _) (Fin.last _) le_rfl) :=
    congrArg (base s.val).obj (by
      apply ULift.ext
      apply OrderDual.ofDual.injective
      apply NonemptyInterval.toProd_injective
      exact Prod.ext hφ hφ)
  unfold IsEntryAt
  rw [base_map]
  exact ⟨fun H ↦ ⟨by rw [← h]; exact H.lt, H.ne_zero⟩, fun H ↦ ⟨by rw [h]; exact H.lt, H.ne_zero⟩⟩

variable [Quasicategory C] (hE : IsGeometricSetup C E)

/-- The simplex obtained from `s` by restriction along `θ` and replacement of the tuples at the
vertices in `S` by their entry `a`. -/
noncomputable def restrictLast (s : (corrOperad C E).obj (op n)) {θ : m ⟶ n}
    {S : Fin (m.len + 1) → Prop} (H : IsLast θ S) {a : ℕ} (ha : IsEntryAt s a) :
    (corrOperad C E).obj (op m) :=
  ⟨lastEntry (isLocal_base s) H ha, isSimplex_lastEntry _ H ha s.property hE⟩

variable (s : (corrOperad C E).obj (op n)) {θ : m ⟶ n} {S : Fin (m.len + 1) → Prop}
  (H : IsLast θ S) {a : ℕ} (ha : IsEntryAt s a)

lemma restrictLast_congr {θ' : m ⟶ n} (hθ : θ = θ') {S' : Fin (m.len + 1) → Prop} (hS : S = S')
    (H' : IsLast θ' S') : restrictLast hE s H ha = restrictLast hE s H' ha := by
  subst hθ hS
  rfl

lemma map_restrictLast (φ : l ⟶ m) :
    (corrOperad C E).map φ.op (restrictLast hE s H ha) = restrictLast hE s (H.comp φ) ha :=
  Subtype.ext (map_lastEntry (isLocal_base s) H ha φ)

lemma restrictLast_of_notMem (hS : ∀ j, ¬ S j) :
    restrictLast hE s H ha = (corrOperad C E).map θ.op s :=
  Subtype.ext (lastEntry_of_notMem (isLocal_base s) H ha hS)

omit [Quasicategory C] in
private lemma entry_base_congr {P Q : Type u} [SmallCategory P] [SmallCategory Q] {h : P ⥤ Q}
    {G : nerve Q ⟶ tuple C} {B B' : Q ⥤ FinPointed.{u}ᵒᵖ} (hBB : B = B')
    (hB : G ≫ tuple.proj C = nerveMap B) (hB' : G ≫ tuple.proj C = nerveMap B') {U : P → Prop}
    {x x' : P → ℕ} (hx : x = x') (H : IsEntry (h ⋙ B) U x) (H' : IsEntry (h ⋙ B') U x') :
    entry h G hB H = entry h G hB' H' := by
  subst hBB hx
  rfl

/-- The construction applied to a restriction of a simplex along a map preserving the last
vertex. -/
lemma restrictLast_map (φ : n ⟶ k) (hφ : φ.toOrderHom (Fin.last _) = Fin.last _)
    (s : (corrOperad C E).obj (op k)) (H : IsLast θ S) (H' : IsLast (θ ≫ φ) S)
    (ha : IsEntryAt ((corrOperad C E).map φ.op s) a) :
    restrictLast hE ((corrOperad C E).map φ.op s) H ha =
      restrictLast hE s H' ((isEntryAt_map_iff hφ s a).1 ha) := by
  have h := base_map φ s
  have h' : (nerveMap (indexMap φ) ≫ s.val) ≫ tuple.proj C =
      nerveMap (indexMap φ ⋙ base s.val) :=
    (congrArg (nerveMap (indexMap φ) ≫ ·)
      (nerveMap_functorOfDiagram (s.val ≫ tuple.proj C)).symm :)
  have H₀ := isEntry_lastElement (isLocal_base s) H' ((isEntryAt_map_iff hφ s a).1 ha)
  have H₁ : IsEntry (indexMap θ ⋙ indexMap φ ⋙ base s.val) (fun v ↦ S (Index.top v))
      (fun v ↦ lastElement (base s.val) a ((indexMap (θ ≫ φ)).obj v)) := H₀
  have hx : (fun v ↦ lastElement (base ((corrOperad C E).map φ.op s).val) a
      ((indexMap θ).obj v)) =
      fun v ↦ lastElement (base s.val) a ((indexMap (θ ≫ φ)).obj v) := by
    rw [h]
    rfl
  exact Subtype.ext ((entry_base_congr h
    (nerveMap_functorOfDiagram (((corrOperad C E).map φ.op s).val ≫ tuple.proj C)).symm
      h' hx _ H₁).trans
    (entry_comp (indexMap θ) (indexMap φ) s.val
      (nerveMap_functorOfDiagram (s.val ≫ tuple.proj C)).symm h' H₁))

/-! ### The projection to an entry -/

/-- The condition of being the last vertex. -/
abbrev isLastVertex (n : SimplexCategory) (j : Fin (n.len + 1)) : Prop := j = Fin.last n.len

lemma isLast_isLastVertex {θ : m ⟶ n} (hθ : θ.toOrderHom (Fin.last _) = Fin.last _) :
    IsLast θ (isLastVertex m) where
  mono h hi := le_antisymm (Fin.le_last _) (hi ▸ h)
  eq_last := by
    rintro _ rfl
    exact hθ

variable {a : ℕ}

/-- The tuple consisting of the entry `a` of the tuple `y`. -/
noncomputable def entryObj {y : (corrOperad C E) _⦋0⦌} (ha : IsEntryAt y a) :
    (corrOperad C E) _⦋0⦌ :=
  restrictLast hE y (isLast_isLastVertex (θ := 𝟙 ⦋0⦌) rfl) ha

/-- The simplex obtained from `s` by replacing the last object by its entry `a`. -/
noncomputable def restrictEntry (s : (corrOperad C E).obj (op n)) (ha : IsEntryAt s a) :
    (corrOperad C E).obj (op n) :=
  restrictLast hE s (isLast_isLastVertex (θ := 𝟙 n) rfl) ha

/-- The map collapsing the additional final vertex to the last vertex. -/
def collapse (n : SimplexCategory) : joinVertex.obj n ⟶ n := σ (Fin.last n.len)

lemma collapse_last (n : SimplexCategory) :
    (collapse n).toOrderHom (Fin.last _) = Fin.last _ := Fin.predAbove_right_last

lemma joinVertexInl_comp_collapse (n : SimplexCategory) :
    joinVertexInl n ≫ collapse n = 𝟙 n :=
  joinVertexInl_comp_σ_last n

lemma joinVertex_map_comp_collapse (φ : m ⟶ n) (hφ : φ.toOrderHom (Fin.last _) = Fin.last _) :
    joinVertex.map φ ≫ collapse n = collapse m ≫ φ :=
  joinVertex_map_comp_σ_last φ hφ

lemma isLastVertex_comp_joinVertex_map (φ : m ⟶ n) :
    isLastVertex (joinVertex.obj n) ∘ (joinVertex.map φ).toOrderHom =
      isLastVertex (joinVertex.obj m) :=
  funext fun i ↦ propext (joinVertex_map_eq_last_iff φ i)

/-- The simplex obtained from `s` by appending the entry `a` of its last object. -/
noncomputable def appendEntry (s : (corrOperad C E).obj (op n)) (ha : IsEntryAt s a) :
    (corrOperad C E).obj (op (joinVertex.obj n)) :=
  restrictLast hE s (isLast_isLastVertex (collapse_last n)) ha

/-- The face of `appendEntry` opposite to the last vertex. -/
lemma map_inl_appendEntry (s : (corrOperad C E).obj (op n)) (ha : IsEntryAt s a) :
    (corrOperad C E).map (joinVertexInl n).op (appendEntry hE s ha) = s := by
  rw [appendEntry, map_restrictLast, restrictLast_of_notMem, joinVertexInl_comp_collapse, op_id,
    Functor.map_id_apply]
  intro j hj
  exact Fin.castSucc_ne_last j ((joinVertexInl_apply n j).symm.trans hj)

/-- The construction `appendEntry` is compatible with maps preserving the last vertex. -/
lemma map_appendEntry (φ : m ⟶ n) (hφ : φ.toOrderHom (Fin.last _) = Fin.last _)
    (s : (corrOperad C E).obj (op n)) (ha : IsEntryAt s a) :
    (corrOperad C E).map (joinVertex.map φ).op (appendEntry hE s ha) =
      appendEntry hE ((corrOperad C E).map φ.op s) ((isEntryAt_map_iff hφ s a).2 ha) := by
  have h : IsLast (collapse m ≫ φ) (isLastVertex (joinVertex.obj m)) :=
    isLast_isLastVertex ((congrArg φ.toOrderHom (collapse_last m)).trans hφ)
  rw [appendEntry, map_restrictLast, appendEntry, restrictLast_map hE φ hφ s _ h]
  exact restrictLast_congr hE s _ _ (joinVertex_map_comp_collapse φ hφ)
    (isLastVertex_comp_joinVertex_map φ) h

/-- The face of `appendEntry` opposite to the vertex before the last one. -/
lemma map_map_inl_appendEntry (s : (corrOperad C E).obj (op (joinVertex.obj n)))
    (ha : IsEntryAt s a) :
    (corrOperad C E).map (joinVertex.map (joinVertexInl n)).op (appendEntry hE s ha) =
      restrictEntry hE s ha := by
  have h : joinVertex.map (joinVertexInl n) ≫ collapse (joinVertex.obj n) =
      𝟙 (joinVertex.obj n) := by
    refine hom_ext_castSucc_last (m := n) (fun i ↦ ?_) ?_
    · refine (congrArg (collapse (joinVertex.obj n)).toOrderHom
        ((joinVertex_map_castSucc _ i).trans
          (congrArg Fin.castSucc (joinVertexInl_apply n i)))).trans ?_
      exact Fin.predAbove_castSucc_of_le _ _ (Fin.le_last _)
    · exact (congrArg (collapse (joinVertex.obj n)).toOrderHom (joinVertex_map_last _)).trans
        (collapse_last _)
  rw [appendEntry, map_restrictLast, restrictEntry]
  exact restrictLast_congr hE s _ _ h (isLastVertex_comp_joinVertex_map _) _

/-- The canonical edge from a tuple to one of its entries. -/
noncomputable def entryEdge {y : (corrOperad C E) _⦋0⦌} (ha : IsEntryAt y a) :
    (corrOperad C E).Edge y (entryObj hE ha) :=
  .mk (appendEntry hE y ha) (by
    have := map_inl_appendEntry hE y ha
    rw [joinVertexInl_mk] at this
    exact this) (by
    have : (corrOperad C E).δ 0 (appendEntry (n := ⦋0⦌) hE y ha) = _ :=
      map_restrictLast hE y _ ha (δ 0)
    refine this.trans (restrictLast_congr hE y _ _ (Subsingleton.elim _ _) (funext fun i ↦ ?_) _)
    fin_cases i
    exact propext ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩)

/-! ### Composition triangles -/

variable {x y : (corrOperad C E) _⦋0⦌}

lemma joinVertexInr_last (m : SimplexCategory) :
    (joinVertexInr m).toOrderHom (Fin.last _) = Fin.last (joinVertex.obj m).len := by
  induction m using SimplexCategory.rec with | _ m
  rw [joinVertexInr_mk]
  rfl

omit [Quasicategory C] in
lemma isEntryAt_of_rightMappingSpace (ha : IsEntryAt y a) {m : SimplexCategory}
    (t : ((corrOperad C E).rightMappingSpace x y : SSet.{u}).obj (op m)) :
    IsEntryAt (E := E) (n := joinVertex.obj m) t.val a := by
  refine (isEntryAt_map_iff (joinVertexInr_last m) _ a).1 ?_
  rw [((mem_rightMappingSpace_obj_iff _).1 t.property).2]
  exact ha

/-- The composition triangles with last edge the canonical edge from `y` to one of its entries,
given by appending the entry. -/
noncomputable def entrySimplices (ha : IsEntryAt y a) :
    rightMappingSpace.postcompSpace.Simplices (entryEdge hE ha)
      (𝟙 ((corrOperad C E).rightMappingSpace x y : SSet.{u})) where
  simplex m t := appendEntry (n := joinVertex.obj m) hE t.val (isEntryAt_of_rightMappingSpace ha t)
  map_simplex f t := map_appendEntry hE (joinVertex.map f) (joinVertex_map_last f) t.val _
  map_inl m t := map_inl_appendEntry (n := joinVertex.obj m) hE t.val _
  map_inr m t := by
    refine (map_appendEntry hE (joinVertexInr m) (joinVertexInr_last m) t.val _).trans ?_
    have h := ((mem_rightMappingSpace_obj_iff _).1 t.property).2
    generalize_proofs h'
    revert h'
    rw [h]
    exact fun _ ↦ rfl

/-- Appending the entry `a` gives a natural choice of composites with the canonical edge from `y`
to this entry. These composites are obtained by replacing the last object by the entry. -/
lemma entrySimplices_lift_tgt_app_coe (ha : IsEntryAt y a) {m : SimplexCategory}
    (t : ((corrOperad C E).rightMappingSpace x y : SSet.{u}).obj (op m)) :
    (((entrySimplices hE ha).lift ≫
      rightMappingSpace.postcompSpace.tgt x (entryEdge hE ha)).app _ t).val =
      restrictEntry (n := joinVertex.obj m) hE t.val (isEntryAt_of_rightMappingSpace ha t) :=
  ((entrySimplices hE ha).lift_tgt_app_coe t).trans (map_map_inl_appendEntry hE t.val _)

end SSet.corrOperad
