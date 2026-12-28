/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Tuple.LocalEntry
public import TauCeti.AlgebraicTopology.Quasicategory.InfinityOperad.SegalMap
import TauCeti.AlgebraicTopology.Quasicategory.FullyFaithful
import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.HomotopyInvariance

/-!
# The Segal condition for correspondences of tuples

Let `(C, E)` be a geometric setup, let `x` and `y` be objects of `Corr(C, E)^⊗`, and let `e` be a
map of finite pointed sets between their images. A map `x ⟶ y` over `e` is determined by its
underlying diagram of finite pointed sets together with the maps from `x` to the entries of `y`
obtained by restriction, and these can be prescribed independently. Since the diagrams of finite
pointed sets with given chain form a contractible Kan complex, restriction to the entries is a
trivial fibration on mapping spaces (`SSet.corrOperad.rlp_restriction`). It computes the Segal map
of the canonical edges from `y` to its entries, which is therefore a weak homotopy equivalence
(`SSet.corrOperad.isWeakHomotopyEquivalence_segalMap`).

## References

* C. Heyer, L. Mann, *6-Functor Formalisms and Smooth Representations*, Proposition 2.3.3.
-/

@[expose] public section

universe u

open CategoryTheory Opposite Simplicial SimplexCategory TauCeti Limits

namespace SSet

/-- Let `f : X ⟶ Y` and `g i : X ⟶ Z i` be maps of simplicial sets which exhibit `X` as the product
of `Y` and the `Z i`. If all maps to `Y` extend along monomorphisms, then the map
`X ⟶ ∏ᵢ Z i` is a trivial fibration. -/
lemma rlp_piLift_of_existsUnique {X Y : SSet.{u}} {ι : Type*} {Z : ι → SSet.{u}} [HasProduct Z]
    (f : X ⟶ Y)
    (g : ∀ i, X ⟶ Z i)
    (hY : ∀ {U V : SSet.{u}} (i : U ⟶ V) [Mono i] (r : U ⟶ Y), ∃ r' : V ⟶ Y, i ≫ r' = r)
    (h : ∀ (m : SimplexCategoryᵒᵖ) (a : Y.obj m) (b : ∀ i, (Z i).obj m),
      ∃! x, f.app m x = a ∧ ∀ i, (g i).app m x = b i) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (Pi.lift g) := by
  intro U V i hi
  have : Mono i := hi
  refine ⟨fun {s t} sq ↦ ?_⟩
  obtain ⟨r, hr⟩ := hY i (s ≫ f)
  choose l hl hl' using fun (m : SimplexCategoryᵒᵖ) (v : V.obj m) ↦
    h m (r.app m v) fun j ↦ (t ≫ Pi.π Z j).app m v
  let L : V ⟶ X :=
    { app m := ↾(l m)
      naturality m m' φ := ConcreteCategory.hom_ext _ _ fun v ↦ by
        refine (hl' m' _ _ ⟨?_, fun j ↦ ?_⟩).symm
        · refine (f.naturality_apply φ _).trans ((congrArg _ (hl m v).1).trans ?_)
          exact (r.naturality_apply φ v).symm
        · refine ((g j).naturality_apply φ _).trans ((congrArg _ ((hl m v).2 j)).trans ?_)
          exact ((t ≫ Pi.π Z j).naturality_apply φ v).symm }
  refine ⟨⟨⟨L, ?_, ?_⟩⟩⟩
  · refine NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun v ↦ ?_)
    refine (hl' m _ _ ⟨?_, fun j ↦ ?_⟩).symm
    · exact (ConcreteCategory.congr_hom (congr_app hr m) v).symm
    · have := congrArg (· ≫ Pi.π Z j) sq.w
      simp only [Category.assoc, limit.lift_π, Fan.mk_π_app] at this
      exact ConcreteCategory.congr_hom (congr_app this m) v
  · refine Pi.hom_ext _ _ fun j ↦ ?_
    rw [Category.assoc, limit.lift_π, Fan.mk_π_app]
    exact NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun v ↦ (hl m v).2 j)

namespace rightMappingSpaceOver

/-- For a trivial fibration `p`, maps to a space of maps lying over an edge extend along
monomorphisms. -/
lemma exists_extension_of_rlp {X S : SSet.{u}} {p : X ⟶ S}
    (hp : (MorphismProperty.monomorphisms SSet.{u}).rlp p) {x y : X _⦋0⦌}
    (e : Edge (p.app _ x) (p.app _ y)) {U V : SSet.{u}} (i : U ⟶ V) [Mono i]
    (r : U ⟶ (rightMappingSpaceOver p e : SSet.{u})) :
    ∃ r' : V ⟶ (rightMappingSpaceOver p e : SSet.{u}), i ≫ r' = r := by
  have := rightMappingSpace.rlp_map hp x y i (MorphismProperty.monomorphisms.infer_property _)
  have hr : (r ≫ (rightMappingSpaceOver p e).ι) ≫ rightMappingSpace.map x y p =
      const (rightMappingSpace.obj₀Equiv.symm e) := by
    rw [← range_le_fiber_iff, ← rightMappingSpaceOver_eq_fiber]
    simpa only [Subcomplex.range_comp, Subfunctor.range_ι] using
      (Subcomplex.image_le_range (Subcomplex.range r) (rightMappingSpaceOver p e).ι)
  have sq : CommSq (r ≫ (rightMappingSpaceOver p e).ι) i (rightMappingSpace.map x y p)
      (const (rightMappingSpace.obj₀Equiv.symm e)) := ⟨hr.trans (comp_const _ _).symm⟩
  refine ⟨Subcomplex.lift sq.lift ?_, ?_⟩
  · refine le_of_le_of_eq ?_ (rightMappingSpaceOver_eq_fiber p e).symm
    exact (range_le_fiber_iff _ _ _).2 sq.fac_right
  · rw [← cancel_mono (rightMappingSpaceOver p e).ι, Category.assoc, Subcomplex.lift_ι,
      sq.fac_left]

/-- A simplex of the right mapping space lies over `e` if and only if its image is the edge `e`,
degenerated at the first vertex. -/
lemma mem_obj_iff {X S : SSet.{u}} {p : X ⟶ S} {x y : X _⦋0⦌}
    (e : Edge (p.app _ x) (p.app _ y)) {m : SimplexCategory}
    (t : (X.rightMappingSpace x y : SSet.{u}).obj (op m)) :
    t ∈ (rightMappingSpaceOver p e).obj (op m) ↔ p.app (op (joinVertex.obj m)) t.val =
      S.map (joinVertex.map (SimplexCategory.const m ⦋0⦌ 0)).op e.edge := by
  rw [rightMappingSpaceOver_eq_fiber, mem_fiber_iff, Subtype.ext_iff,
    rightMappingSpace.map_app_coe]
  have h := rightMappingSpace.obj₀Equiv_symm_apply_coe e
  exact (Eq.congr_right (congrArg
    (S.map (joinVertex.map (SimplexCategory.const m ⦋0⦌ 0)).op) h) :)

lemma map_app_coe {X Y S : SSet.{u}} {p : X ⟶ S} {q : Y ⟶ S} {x y : X _⦋0⦌} (F : X ⟶ Y)
    (hF : F ≫ q = p) {e : Edge (p.app _ x) (p.app _ y)}
    {e' : Edge (q.app _ (F.app _ x)) (q.app _ (F.app _ y))} (he : e'.edge = e.edge)
    {m : SimplexCategory} (t : (rightMappingSpaceOver p e : SSet.{u}).obj (op m)) :
    ((map F hF he).app _ t).val.val = F.app (op (joinVertex.obj m)) t.val.val := by
  have h := ConcreteCategory.congr_hom (congr_app (map_ι F hF he) (op m)) t
  exact (congrArg Subtype.val h).trans (rightMappingSpace.map_app_coe F _)

end rightMappingSpaceOver

namespace corrOperad

open corr tuple

variable {n : SimplexCategory}

/-- The restriction of a diagram to the face opposite to the last vertex is determined by its
restriction to the intervals not containing the last element. -/
lemma map_inl_comp_eq {m : SimplexCategory} {D : SSet.{u}}
    {f g : shape.obj (joinVertex.obj m) ⟶ D}
    (h : (avoid (containsLast (joinVertex.obj m))).ι ≫ f =
      (avoid (containsLast (joinVertex.obj m))).ι ≫ g) :
    shape.map (joinVertexInl m) ≫ f = shape.map (joinVertexInl m) ≫ g := by
  ext d s
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h d)
    ⟨(shape.map (joinVertexInl m)).app d s, fun j hj ↦
      Fin.castSucc_ne_last _ ((joinVertexInl_apply m _).symm.trans hj)⟩

variable {C : SSet.{u}} {E : Set (C _⦋1⦌)}

/-- The simplices of the mapping space of maps out of `x` are constant with value `x` on the
intervals not containing the last element. -/
lemma avoid_ι_comp_eq_const {D : SSet.{u}} {F : Set (D _⦋1⦌)} {x y : (corr D F) _⦋0⦌}
    {m : SimplexCategory} (t : ((corr D F).rightMappingSpace x y : SSet.{u}).obj (op m)) :
    (avoid (containsLast (joinVertex.obj m))).ι ≫ t.val.val = const (obj x) := by
  refine (avoid_ι_comp_eq (g := const (obj x)) ?_).trans (comp_const _ _)
  refine (congrArg Subtype.val ((mem_rightMappingSpace_obj_iff _).1 t.property).1).trans ?_
  refine (congrArg (shape.map (SimplexCategory.const m ⦋0⦌ 0) ≫ ·) (val_eq_const x)).trans ?_
  exact (comp_const _ _).trans (comp_const _ _).symm

variable (C E) in
/-- The diagram of finite pointed sets underlying a chain of correspondences of tuples. -/
noncomputable abbrev toLocal : corrOperad C E ⟶ localDiagram FinPointed.{u} :=
  toLocalDiagram (tuple.proj C) fun _ he ↦ he.1

variable [Quasicategory C] (hE : IsGeometricSetup C E) {k : FinPointed.{u}}
  {x y : (corrOperad C E) _⦋0⦌} (hy : (proj C E).app _ y = k.vertex)
  (e : Edge ((proj C E).app _ x) ((proj C E).app _ y))

/-- The restriction of maps `x ⟶ y` over `e` to the entry `i` of `y`. -/
noncomputable def restriction (i : Fin k.len) :
    (rightMappingSpaceOver (proj C E) e : SSet.{u}) ⟶ (rightMappingSpaceOver (proj C E)
      (nerve.homEquiv.symm (nerve.homEquiv e ≫ nerve.homEquiv
        ((entryEdge hE (isEntryAt_of_app_eq hy i)).map (proj C E)))) : SSet.{u}) :=
  rightMappingSpaceOver.postcompSpace.lift (entryEdge hE (isEntryAt_of_app_eq hy i)) e (𝟙 _)
      ((rightMappingSpaceOver (proj C E) e).ι ≫
        (entrySimplices hE (isEntryAt_of_app_eq hy i)).lift)
      (by simp) ≫
    rightMappingSpaceOver.postcompSpace.tgt _ e (Equiv.apply_symm_apply _ _).symm

lemma restriction_ι (i : Fin k.len) :
    restriction hE hy e i ≫ (rightMappingSpaceOver (proj C E) _).ι =
      (rightMappingSpaceOver (proj C E) e).ι ≫
        (entrySimplices hE (isEntryAt_of_app_eq hy i)).lift ≫
          rightMappingSpace.postcompSpace.tgt _ _ := by
  simp [restriction]

lemma restriction_app_coe (i : Fin k.len) {m : SimplexCategory}
    (t : (rightMappingSpaceOver (proj C E) e : SSet.{u}).obj (op m)) :
    ((restriction hE hy e i).app _ t).val.val =
      restrictEntry (n := joinVertex.obj m) hE t.val.val
        (isEntryAt_of_rightMappingSpace (isEntryAt_of_app_eq hy i) t.val) := by
  refine Eq.trans ?_ (entrySimplices_lift_tgt_app_coe hE (isEntryAt_of_app_eq hy i) t.val)
  have h := ConcreteCategory.congr_hom (congr_app (restriction_ι hE hy e i) (op m)) t
  exact congrArg Subtype.val h

lemma restrictEntry_congr {n : SimplexCategory} {s s' : (corrOperad C E).obj (op n)} (h : s = s')
    {a : ℕ} (ha : IsEntryAt s a) (ha' : IsEntryAt s' a) :
    restrictEntry hE s ha = restrictEntry hE s' ha' := by
  subst h
  rfl

lemma obj_last_of_map_inr {m : SimplexCategory}
    {B : Index.{u} (joinVertex.obj m) ⥤ FinPointed.{u}ᵒᵖ} {B' : Index.{u} ⦋0⦌ ⥤ FinPointed.{u}ᵒᵖ}
    (h : indexMap (joinVertexInr m) ⋙ B = B') {k : FinPointed.{u}} (hk : ∀ I, B'.obj I = op k) :
    B.obj (interval (Fin.last _) (Fin.last _) le_rfl) = op k := by
  refine Eq.trans (congrArg B.obj ?_) ((congrArg (fun F : Index.{u} ⦋0⦌ ⥤ _ ↦
    F.obj (interval 0 0 le_rfl)) h).trans (hk _))
  apply ULift.ext
  apply OrderDual.ofDual.injective
  apply NonemptyInterval.toProd_injective
  exact Prod.ext (joinVertexInr_last m).symm (joinVertexInr_last m).symm

lemma containsLast_zero (I : Index.{u} ⦋0⦌) : containsLast ⦋0⦌ I :=
  Subsingleton.elim (α := Fin 1) _ _

/-- The last object of a simplex is determined by its underlying pointed set and by its
entries. -/
lemma map_inr_eq {m : SimplexCategory} {t : (corrOperad C E).obj (op (joinVertex.obj m))}
    (h : base ((corrOperad C E).map (joinVertexInr m).op t).val = base y.val)
    (hi : ∀ (i : Fin k.len) (ha : IsEntryAt t (i + 1)),
      (corrOperad C E).map (joinVertexInr m).op (restrictEntry hE t ha) =
        entryObj hE (isEntryAt_of_app_eq hy i)) :
    (corrOperad C E).map (joinVertexInr m).op t = y := by
  refine Subtype.ext (ext_lastEntry (isLocal_base _) (isLocal_base y) h
    ((congrArg (fun F : Index.{u} ⦋0⦌ ⥤ _ ↦ F.obj _) h).trans (base_obj_of_app_eq hy _))
    ?_ fun i ha _ ↦ ?_)
  · ext d s
    exact absurd (containsLast_zero _) (s.property 0)
  · have hr := restrictLast_map hE (joinVertexInr m) (joinVertexInr_last m) t (isLast_id ⦋0⦌)
      (isLast_isLastVertex (by rw [Category.id_comp, joinVertexInr_last])) ha
    refine congrArg Subtype.val (hr.trans (Eq.trans ?_ (hi i
      ((isEntryAt_map_iff (joinVertexInr_last m) t _).1 ha))))
    refine Eq.trans ?_ (map_restrictLast hE t _ _ (joinVertexInr m)).symm
    refine restrictLast_congr hE t _ _
      ((Category.id_comp _).trans (Category.comp_id _).symm) (funext fun j ↦ propext ?_) _
    obtain rfl : j = Fin.last 0 := Subsingleton.elim (α := Fin 1) _ _
    exact ⟨fun _ ↦ joinVertexInr_last m, fun _ ↦ rfl⟩

/-- A map `x ⟶ y` is determined by its underlying diagram of pointed sets and by its
restrictions to the entries of `y`, which can be prescribed arbitrarily. -/
lemma existsUnique_of_restriction {m : SimplexCategory}
    (r : (rightMappingSpaceOver (localDiagram.chain FinPointed.{u}) (x := (toLocal C E).app _ x)
      (y := (toLocal C E).app _ y) e : SSet.{u}).obj (op m))
    (b : ∀ i : Fin k.len, (rightMappingSpaceOver (proj C E)
      (nerve.homEquiv.symm (nerve.homEquiv e ≫ nerve.homEquiv
        ((entryEdge hE (isEntryAt_of_app_eq hy i)).map (proj C E)))) : SSet.{u}).obj (op m)) :
    ∃! t, (rightMappingSpaceOver.map (toLocal C E) (toLocalDiagram_chain _ _) (e := e)
      (e' := e) rfl).app _ t = r ∧ ∀ i, (restriction hE hy e i).app _ t = b i := by
  obtain ⟨⟨⟨B, hB⟩, hr⟩, hr'⟩ := r
  obtain ⟨hr₀, hr₁⟩ := (mem_rightMappingSpace_obj_iff _).1 hr
  have hB₁ : indexMap (joinVertexInr m) ⋙ B = base y.val := congrArg Subtype.val hr₁
  have hk : B.obj (interval (Fin.last _) (Fin.last _) le_rfl) = op k :=
    obj_last_of_map_inr hB₁ (base_obj_of_app_eq hy)
  have hB₀ : indexMap (joinVertexInl m) ⋙ B =
      indexMap (SimplexCategory.const m ⦋0⦌ 0) ⋙ base x.val := congrArg Subtype.val hr₀
  have hx : (avoid (containsLast (joinVertex.obj m))).ι ≫ nerveMap B =
      const ((tuple.proj C).app _ (obj x)) := by
    refine (avoid_ι_comp_eq (g := const ((tuple.proj C).app _ (obj x))) ?_).trans (comp_const _ _)
    refine Eq.trans (congrArg nerveMap hB₀ :) ?_
    refine Eq.trans (congrArg (shape.map (SimplexCategory.const m ⦋0⦌ 0) ≫ ·)
      ((nerveMap_functorOfDiagram (x.val ≫ tuple.proj C)).trans
        ((congrArg (· ≫ tuple.proj C) (val_eq_const x)).trans (const_comp _ _)))) ?_
    exact (comp_const _ _).trans (comp_const _ _).symm
  have hG (i : Fin k.len) : base (b i).val.val.val = entryDiagram hB hk i := by
    refine congrArg Subtype.val (localDiagram_ext
      (G := (toLocal C E).app (op (joinVertex.obj m)) (b i).val.val)
      (G' := ⟨entryDiagram hB hk i, isLocal_entryDiagram hB hk i⟩) ?_ ?_ ?_)
    · refine ((rightMappingSpaceOver.mem_obj_iff _ _).1 (b i).property).trans
        (chain_entryDiagram hB hk i e ((entryEdge hE (isEntryAt_of_app_eq hy i)).map (proj C E)) _
          ((rightMappingSpaceOver.mem_obj_iff _ _).1 hr')
          (map_entryEdge hE hy i _) (Equiv.apply_symm_apply _ _).symm).symm
    · refine Subtype.ext ((base_map (joinVertexInl m) (b i).val.val).symm.trans ?_)
      refine (congrArg (fun s ↦ base (Subtype.val s))
        ((mem_rightMappingSpace_obj_iff _).1 (b i).val.property).1).trans ?_
      refine (base_map _ x).trans (hB₀.symm.trans ?_)
      exact (indexMap_comp_entryDiagram hB hk i (joinVertexInl m) fun j hj ↦
        Fin.castSucc_ne_last j ((joinVertexInl_apply m j).symm.trans hj)).symm
    · refine obj_last_of_map_inr ((base_map (joinVertexInr m) (b i).val.val).symm.trans
        (congrArg (fun s ↦ base (Subtype.val s))
          ((mem_rightMappingSpace_obj_iff _).1 (b i).val.property).2))
            (base_obj_of_app_eq ((inertProjectionLifts hE hy).app_color i))
  obtain ⟨F, hF, hF₀, hFs, hFG⟩ := exists_of_lastEntry hB hk hx hE (fun i ↦ (b i).val.val.val)
    (fun i ↦ (nerveMap_functorOfDiagram _).symm.trans (congrArg nerveMap (hG i)))
    (fun i ↦ avoid_ι_comp_eq_const (b i).val) fun i ↦ (b i).val.val.property
  let t₀ : (corrOperad C E).obj (op (joinVertex.obj m)) := ⟨F, hFs⟩
  have ht₀ : t₀ ∈ ((corrOperad C E).rightMappingSpace x y).obj (op m) := by
    refine (mem_rightMappingSpace_obj_iff _).2 ⟨Subtype.ext ?_, map_inr_eq hE hy ?_ fun i ha ↦ ?_⟩
    · refine (map_inl_comp_eq (g := const (obj x)) (hF₀.trans (comp_const _ _).symm)).trans ?_
      refine Eq.trans ?_ (congrArg (shape.map (SimplexCategory.const m ⦋0⦌ 0) ≫ ·)
        (val_eq_const x).symm)
      exact (comp_const _ _).trans (comp_const _ _).symm
    · exact (base_map _ t₀).trans ((congrArg (indexMap (joinVertexInr m) ⋙ ·) hF).trans hB₁)
    · refine (congrArg ((corrOperad C E).map (joinVertexInr m).op)
        (Subtype.ext (hFG i (isLocal_base t₀) ha))).trans ?_
      exact ((mem_rightMappingSpace_obj_iff _).1 (b i).val.property).2
  refine ⟨⟨⟨t₀, ht₀⟩, (rightMappingSpaceOver.mem_obj_iff _ _).2 ?_⟩, ⟨?_, fun i ↦ ?_⟩, ?_⟩
  · refine Eq.trans ?_ ((rightMappingSpaceOver.mem_obj_iff
      (p := localDiagram.chain FinPointed.{u}) _ _).1 hr')
    exact congrArg ((localDiagram.chain _).app _)
      (Subtype.ext (a1 := ((toLocal C E).app _ t₀)) (a2 := ⟨B, hB⟩) hF)
  · refine Subtype.ext (Subtype.ext ((rightMappingSpaceOver.map_app_coe _ _ _ _).trans ?_))
    exact Subtype.ext hF
  · refine Subtype.ext (Subtype.ext ((restriction_app_coe hE hy e i _).trans ?_))
    exact Subtype.ext (hFG i (isLocal_base t₀)
      (isEntryAt_of_rightMappingSpace (isEntryAt_of_app_eq hy i) ⟨t₀, ht₀⟩))
  · rintro t ⟨ht, ht'⟩
    refine Subtype.ext (Subtype.ext (Subtype.ext ?_))
    have h₁ : base t.val.val.val = B := congrArg Subtype.val
      ((rightMappingSpaceOver.map_app_coe _ _ _ t).symm.trans
        (congrArg (fun s ↦ s.val.val) ht))
    refine ext_lastEntry (isLocal_base _) (isLocal_base t₀) (h₁.trans hF.symm)
      ((congrArg (fun B : Index.{u} (joinVertex.obj m) ⥤ FinPointed.{u}ᵒᵖ ↦
        B.obj (interval (Fin.last _) (Fin.last _) le_rfl)) h₁).trans hk)
      ((avoid_ι_comp_eq_const t.val).trans hF₀.symm) fun i ha ha' ↦ ?_
    refine Eq.trans ?_ (hFG i _ ha').symm
    exact congrArg Subtype.val ((restriction_app_coe hE hy e i t).symm.trans
      (congrArg (fun s ↦ s.val.val) (ht' i)))

/-- **Restriction to the entries is a trivial fibration** from the space of maps `x ⟶ y` over `e`
to the product of the spaces of maps from `x` to the entries of `y`. -/
theorem rlp_restriction :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (Pi.lift (restriction hE hy e)) :=
  rlp_piLift_of_existsUnique (rightMappingSpaceOver.map (toLocal C E) (toLocalDiagram_chain _ _)
    (e := e) (e' := e) rfl) _
    (rightMappingSpaceOver.exists_extension_of_rlp (p := localDiagram.chain FinPointed.{u})
      (x := (toLocal C E).app _ x) (y := (toLocal C E).app _ y)
      localDiagram.rlp_monomorphisms_chain e)
    fun _ r b ↦ existsUnique_of_restriction hE hy e r b

/-- The Segal maps of the canonical edges from a tuple to its entries are weak homotopy
equivalences. -/
theorem isWeakHomotopyEquivalence_segalMap :
    haveI := innerFibration_proj hE
    IsWeakHomotopyEquivalence ((inertProjectionLifts hE hy).segalMap x e) := by
  have := innerFibration_proj hE
  obtain ⟨H⟩ := (inertProjectionLifts hE hy).exists_homotopy_segalMap x e
    (fun i ↦ rightMappingSpaceOver.postcompSpace.lift (entryEdge hE (isEntryAt_of_app_eq hy i)) e
      (𝟙 _) ((rightMappingSpaceOver (proj C E) e).ι ≫
        (entrySimplices hE (isEntryAt_of_app_eq hy i)).lift) (by simp))
    fun i ↦ rightMappingSpaceOver.postcompSpace.lift_src _ _ _ _ _
  exact (isWeakHomotopyEquivalence_iff_of_homotopy H).1
    (isWeakHomotopyEquivalence_of_rlp_monomorphisms (rlp_restriction hE hy e))

end corrOperad

end SSet
