/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.WeightedNerve
public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.MonoidULift
public import TauCeti.AlgebraicTopology.Quasicategory.InfinityOperad.Algebras
import TauCeti.AlgebraicTopology.SimplicialSet.Coslice.ULift

/-!
# Commutative algebras in universe lifts

The nerve of finite pointed sets does not depend on the universe. Hence the quasicategory of
commutative algebras in a symmetric monoidal quasicategory, regarded in a larger universe, is the
quasicategory of commutative algebras in its universe lift.

## Main definitions

* `TauCeti.FinPointed.nerveULiftIso`: the nerves of finite pointed sets in two universes.
* `SSet.weightedNerveULiftIso`: the weighted nerve of the universe lift of a diagram.
* `SSet.uliftCommAlgebras`: the universe lift of commutative algebras.
* `SSet.uliftCommAlgebrasIso`: the isomorphism in the case of a weighted nerve.

## Main results

* `SSet.isIso_uliftCommAlgebras`

## References

* J. Lurie, *Higher Algebra*, Definition 2.1.3.1.
-/


universe w u v

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Functor
  TauCeti SSet.InfinityOperad

public section

/-- The nerve of finite pointed sets does not depend on the universe. -/
@[expose]
def TauCeti.FinPointed.nerveULiftIso :
    SSet.uliftFunctor.{v}.obj (nerve FinPointed.{u}) ≅ nerve FinPointed.{max u v} where
  hom := { app _ := ↾fun x ↦ x.down ⋙ FinPointed.changeUniverse, naturality _ _ _ := rfl }
  inv := { app _ := ↾fun x ↦ ⟨x ⋙ FinPointed.changeUniverse⟩, naturality _ _ _ := rfl }
  hom_inv_id := rfl
  inv_hom_id := rfl

namespace SSet

open TauCeti.FinPointed

section

variable (L : FinPointed.{u} ⥤ SSet.{u})

/-- The weighted nerve of the universe lift of a diagram is the universe lift of its weighted
nerve. -/
@[expose]
def weightedNerveULiftIso :
    uliftFunctor.{v}.obj (weightedNerve L) ≅ weightedNerve (uliftMonoid.{u, v} L) where
  hom :=
    { app _ := ↾fun s ↦
        { base := s.down.base ⋙ FinPointed.changeUniverse
          fib j := ⟨s.down.fib j⟩
          map_app_fib h := congrArg ULift.up (s.down.map_app_fib h) }
      naturality _ _ _ := rfl }
  inv :=
    { app _ := ↾fun s ↦ ⟨
        { base := s.base ⋙ FinPointed.changeUniverse
          fib j := (s.fib j).down
          map_app_fib h := congrArg ULift.down (s.map_app_fib h) }⟩
      naturality _ _ _ := rfl }
  hom_inv_id := rfl
  inv_hom_id := rfl

lemma weightedNerveULiftIso_hom_π :
    (weightedNerveULiftIso.{u, v} L).hom ≫ weightedNerve.π _ =
      uliftFunctor.{v}.map (weightedNerve.π L) ≫ nerveULiftIso.hom := by
  refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
  refine (weightedNerve.π_app _).trans ?_
  exact congrArg (fun b : ComposableArrows _ _ ↦ b ⋙ FinPointed.changeUniverse)
    (weightedNerve.π_app x.down).symm

end

end SSet

end

namespace SSet

open TauCeti.FinPointed

variable {X W W₁ : SSet.{u}} {X' : SSet.{max u v}} (α : uliftFunctor.{v}.obj X ≅ X')

/-- The universe lift of a simplex. -/
private abbrev up {A : SSet.{u}} {n : SimplexCategoryᵒᵖ} (a : A.obj n) :
    (uliftFunctor.{v}.obj A).obj n := ⟨a⟩

/-- The universe lift of a simplex of a product. -/
private def upProd {n : SimplexCategoryᵒᵖ} (x : (nerve FinPointed.{u} ⊗ W : SSet.{u}).obj n) :
    (nerve FinPointed.{max u v} ⊗ uliftFunctor.{v}.obj W : SSet.{max u v}).obj n :=
  (nerveULiftIso.{u, v}.hom.app n (up x.1), up x.2)

/-- The simplex of a product with a given universe lift. -/
private def downProd {n : SimplexCategoryᵒᵖ}
    (x : (nerve FinPointed.{max u v} ⊗ uliftFunctor.{v}.obj W : SSet.{max u v}).obj n) :
    (nerve FinPointed.{u} ⊗ W : SSet.{u}).obj n :=
  ((nerveULiftIso.{u, v}.inv.app n x.1).down, x.2.down)

/-- The universe lift of a family of sections. -/
private def lift' (g : nerve FinPointed.{u} ⊗ W ⟶ X) :
    nerve FinPointed.{max u v} ⊗ uliftFunctor.{v}.obj W ⟶ X' where
  app n := ↾fun x ↦ α.hom.app n (up (g.app n (downProd x)))
  naturality m n f := by
    refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    let z : (nerve FinPointed.{u} ⊗ W : SSet.{u}).obj m := downProd x
    have h : g.app n ((nerve FinPointed.{u} ⊗ W : SSet.{u}).map f z) = X.map f (g.app m z) :=
      ConcreteCategory.congr_hom (g.naturality f) z
    exact (congrArg (fun y : X.obj n ↦ α.hom.app n (up y)) h).trans
      (ConcreteCategory.congr_hom (α.hom.naturality f) (up (A := X) (g.app m z)))

private lemma lift'_app (g : nerve FinPointed.{u} ⊗ W ⟶ X) (n)
    (x : (nerve FinPointed.{u} ⊗ W : SSet.{u}).obj n) :
    (lift' α g).app n (upProd x) = α.hom.app n (up (g.app n x)) :=
  rfl

private lemma whiskerLeft_lift' (h : W₁ ⟶ W) (g : nerve FinPointed.{u} ⊗ W ⟶ X) :
    _ ◁ uliftFunctor.{v}.map h ≫ lift' α g = lift' α (_ ◁ h ≫ g) := rfl

private lemma bijective_lift' : Function.Bijective (lift' (W := W) α) := by
  have h₂ (n) (y) : α.inv.app n (α.hom.app n y) = y :=
    ConcreteCategory.congr_hom (NatTrans.congr_app α.hom_inv_id n) y
  refine ⟨fun g g' h ↦ ?_, fun g ↦ ⟨
    { app n := ↾fun x ↦ (α.inv.app n (g.app n (upProd x))).down
      naturality m n f := ConcreteCategory.hom_ext _ _ fun x ↦ ?_ }, ?_⟩⟩
  · refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
    have h₁ := congrArg (α.inv.app n) (ConcreteCategory.congr_hom (NatTrans.congr_app h n)
      (upProd x))
    exact congrArg ULift.down ((h₂ _ _).symm.trans (h₁.trans (h₂ _ _)))
  · let z : (nerve FinPointed.{max u v} ⊗ uliftFunctor.{v}.obj W : SSet.{max u v}).obj m :=
      upProd x
    have h : g.app n ((nerve FinPointed.{max u v} ⊗ uliftFunctor.{v}.obj W :
        SSet.{max u v}).map f z) = X'.map f (g.app m z) :=
      ConcreteCategory.congr_hom (g.naturality f) z
    exact congrArg ULift.down ((congrArg (α.inv.app n) h).trans
      (ConcreteCategory.congr_hom (α.inv.naturality f) (g.app m z)))
  · refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
    exact ConcreteCategory.congr_hom (NatTrans.congr_app α.inv_hom_id n) (g.app n x)

variable {q : X ⟶ nerve FinPointed.{u}} {q' : X' ⟶ nerve FinPointed.{max u v}}
  (hq : α.hom ≫ q' = uliftFunctor.{v}.map q ≫ nerveULiftIso.hom)

include hq

private lemma lift'_comp_iff (g : nerve FinPointed.{u} ⊗ W ⟶ X) :
    lift' α g ≫ q' = fst _ _ ≫ 𝟙 _ ↔ g ≫ q = fst _ _ ≫ 𝟙 _ := by
  have h (n) (y : X.obj n) : q'.app n (α.hom.app n (up y)) =
      nerveULiftIso.{u, v}.hom.app n (up (q.app n y)) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hq n) (up (A := X) y)
  constructor
  · intro H
    refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
    exact congrArg (fun b ↦ (nerveULiftIso.{u, v}.inv.app n b).down) ((h _ _).symm.trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app H n) (upProd (W := W) x)))
  · intro H
    refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
    exact (h _ _).trans (congrArg (fun b ↦ nerveULiftIso.{u, v}.hom.app n (up b))
      (ConcreteCategory.congr_hom (NatTrans.congr_app H n) (downProd (W := W) x)))

omit hq in
/-- The values on edges of a member of a family of sections. -/
private lemma member_edge {A B D : SSet.{w}} (g : A ⊗ B ⟶ D) (b : B _⦋0⦌) {x y : A _⦋0⦌}
    (e : Edge x y) : (e.map (lift (𝟙 _) (const b) ≫ g)).edge =
      g.app _ ((e.edge, B.map (SimplexCategory.σ 0).op b) : (A ⊗ B : SSet.{w}) _⦋1⦌) :=
  (Edge.map_edge _ _).trans (congrArg (g.app _) ((lift_id_const_app_one b e.edge).trans
    (congrArg (Prod.mk _) (Edge.id_edge b))))

omit hq in
/-- The universe lift of a family of commutative algebras: the condition on inert maps. -/
private lemma lift'_mem_iff
    (hα : ∀ e : X _⦋1⦌, (Edge.mk' (α.hom.app _ ⟨e⟩)).IsCoCartesian q' ↔
      (Edge.mk' e).IsCoCartesian q)
    (g : nerve FinPointed.{u} ⊗ W ⟶ X) (w : W _⦋0⦌) :
    (∀ ⦃x y : (nerve FinPointed.{max u v}) _⦋0⦌⦄ (e : Edge x y),
      FinPointed.inert e.edge.hom →
        (e.map (lift (𝟙 _) (const (up w)) ≫ lift' α g)).IsCoCartesian q') ↔
      ∀ ⦃x y : (nerve FinPointed.{u}) _⦋0⦌⦄ (e : Edge x y), FinPointed.inert e.edge.hom →
        (e.map (lift (𝟙 _) (const w) ≫ g)).IsCoCartesian q := by
  constructor
  · intro H x y e he
    have he' := (Hom.isInert_iff _).1 ((inert_iff _).1 he)
    refine ((hα (g.app _ ((e.edge, W.map (SimplexCategory.σ 0).op w) :
      (nerve FinPointed.{u} ⊗ W : SSet.{u}) _⦋1⦌))).1
        ((H (Edge.mk' (nerveULiftIso.{u, v}.hom.app _ (up e.edge)))
      ((inert_iff _).2 ((Hom.isInert_iff _).2 he'))).of_edge_eq ?_)).of_edge_eq ?_
    · exact member_edge _ _ _
    · exact (member_edge _ _ _).symm
  · intro H x y e he
    have he' := (Hom.isInert_iff _).1 ((inert_iff _).1 he)
    refine ((hα (g.app _ (((nerveULiftIso.{u, v}.inv.app _ e.edge).down,
      W.map (SimplexCategory.σ 0).op w) : (nerve FinPointed.{u} ⊗ W : SSet.{u}) _⦋1⦌))).2
        ((H (Edge.mk' (nerveULiftIso.{u, v}.inv.app _ e.edge).down)
      ((inert_iff _).2 ((Hom.isInert_iff _).2 he'))).of_edge_eq ?_)).of_edge_eq ?_
    · exact member_edge _ _ _
    · exact (member_edge (lift' α g) (up w) e).symm

/-- The family of sections of a map to the quasicategory of commutative algebras. -/
private noncomputable abbrev fam (F : W ⟶ commAlgebras q) : nerve FinPointed.{u} ⊗ W ⟶ X :=
  (ihomOver.homEquiv (F ≫ (commAlgebras q).ι)).val

omit hq in
private lemma fam_mem (F : W ⟶ commAlgebras q) (w : W _⦋0⦌) ⦃x y : (nerve FinPointed.{u}) _⦋0⦌⦄
    (e : Edge x y) (he : FinPointed.inert e.edge.hom) :
    (e.map (lift (𝟙 _) (const w) ≫ fam F)).IsCoCartesian q := by
  have h := (mem_commAlgebras_obj₀_iff (q := q) _).1 (F.app _ w).property e he
  refine h.of_edge_eq ?_
  rw [Edge.map_edge, Edge.map_edge]
  refine congrArg (fun k : nerve FinPointed.{u} ⟶ X ↦ k.app _ e.edge) ?_
  exact ihomOver.obj₀Equiv_app_coe (F ≫ (commAlgebras q).ι) w

omit hq in
/-- A family of sections all of whose members are commutative algebras. -/
private lemma exists_fam_eq (g : nerve FinPointed.{u} ⊗ W ⟶ X) (hg : g ≫ q = fst _ _ ≫ 𝟙 _)
    (h : ∀ (w : W _⦋0⦌) ⦃x y : (nerve FinPointed.{u}) _⦋0⦌⦄ (e : Edge x y),
      FinPointed.inert e.edge.hom → (e.map (lift (𝟙 _) (const w) ≫ g)).IsCoCartesian q) :
    ∃ F : W ⟶ commAlgebras q, fam F = g := by
  let G : W ⟶ (coherentSections q : SSet) := ihomOver.homEquiv.symm ⟨g, hg⟩
  have hG' : (ihomOver.homEquiv G).val = g :=
    congrArg Subtype.val (ihomOver.homEquiv.apply_symm_apply _)
  have hG : Subcomplex.range G ≤ commAlgebras q := by
    rw [commAlgebras_eq_fullEnhancedSubcategory]
    refine (range_le_fullEnhancedSubcategory_iff _ _).2 fun w x y e he ↦ ?_
    refine (h w e he).of_edge_eq ?_
    rw [Edge.map_edge, Edge.map_edge]
    refine congrArg (fun k : nerve FinPointed.{u} ⟶ X ↦ k.app _ e.edge) ?_
    refine .trans ?_ (ihomOver.obj₀Equiv_app_coe G w).symm
    exact congrArg (_ ≫ ·) hG'.symm
  refine ⟨Subcomplex.lift G hG, ?_⟩
  rw [fam, Subcomplex.lift_ι, hG']

omit hq in
private lemma fam_injective {F F' : W ⟶ commAlgebras q} (h : fam F = fam F') : F = F' :=
  (cancel_mono (commAlgebras q).ι).1 (ihomOver.homEquiv.injective (Subtype.ext h))

omit hq in
private lemma fam_comp (h : W₁ ⟶ W) (F : W ⟶ commAlgebras q) : fam (h ≫ F) = _ ◁ h ≫ fam F := by
  rw [fam, Category.assoc, ihomOver.homEquiv_comp_coe]

public section

variable (hα : ∀ e : X _⦋1⦌, (Edge.mk' (α.hom.app _ ⟨e⟩)).IsCoCartesian q' ↔
  (Edge.mk' e).IsCoCartesian q)

include hα in
private lemma exists_uliftCommAlgebras : ∃ φ : uliftFunctor.{v}.obj (commAlgebras q : SSet) ⟶
    commAlgebras q', fam φ = lift' α (fam (𝟙 (commAlgebras q : SSet))) :=
  exists_fam_eq (q := q') _ ((lift'_comp_iff α hq _).2 (ihomOver.homEquiv _).property)
    fun w ↦ (lift'_mem_iff α hα _ w.down).2 (fam_mem _ w.down)

/-- The universe lift of commutative algebras. Here `α` is an isomorphism over `N(Fin_*)` of the
universe lift of `q` with `q'` which preserves and detects coCartesian edges. -/
noncomputable def uliftCommAlgebras :
    uliftFunctor.{v}.obj (commAlgebras q : SSet) ⟶ commAlgebras q' :=
  (exists_uliftCommAlgebras α hq hα).choose

/-- The underlying section of the universe lift of a commutative algebra. -/
lemma obj₀Equiv_uliftCommAlgebras_app (A : (commAlgebras q : SSet) _⦋0⦌) {n : SimplexCategoryᵒᵖ}
    (b : (nerve FinPointed.{u}).obj n) :
    (ihomOver.obj₀Equiv ((uliftCommAlgebras α hq hα).app _ ⟨A⟩).val).val.app n
      (nerveULiftIso.{u, v}.hom.app n ⟨b⟩) =
        α.hom.app n ⟨(ihomOver.obj₀Equiv A.val).val.app n b⟩ := by
  have h₁ := ihomOver.obj₀Equiv_app_coe (uliftCommAlgebras α hq hα ≫ (commAlgebras q').ι) ⟨A⟩
  have h₂ := ihomOver.obj₀Equiv_app_coe (𝟙 _ ≫ (commAlgebras q).ι) A
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app h₁ n) _).trans ?_
  refine .trans ?_ (congrArg (fun z : X.obj n ↦ α.hom.app n (up (A := X) z))
    (ConcreteCategory.congr_hom (NatTrans.congr_app h₂ n) b)).symm
  exact ConcreteCategory.congr_hom (NatTrans.congr_app
    (exists_uliftCommAlgebras α hq hα).choose_spec n) _

/-- **Commutative algebras in universe lifts.** The universe lift of the quasicategory of
commutative algebras in `q` is the quasicategory of commutative algebras in the universe lift of
`q`. -/
instance isIso_uliftCommAlgebras : IsIso (uliftCommAlgebras α hq hα) := by
  have key {W : SSet.{u}} (F : W ⟶ commAlgebras q) :
      fam (uliftFunctor.{v}.map F ≫ uliftCommAlgebras α hq hα) = lift' α (fam F) := by
    rw [fam_comp, uliftCommAlgebras, (exists_uliftCommAlgebras α hq hα).choose_spec,
      whiskerLeft_lift', ← fam_comp, Category.comp_id]
  refine isIso_of_bijective_uliftFunctor_map_comp _ fun W ↦ ⟨fun F F' h ↦ ?_, fun G ↦ ?_⟩
  · refine fam_injective ((bijective_lift' α).1 ?_)
    rw [← key, ← key]
    exact congrArg fam h
  · obtain ⟨g, hg⟩ := (bijective_lift' α).2 (fam G)
    obtain ⟨F, hF⟩ := exists_fam_eq g
      ((lift'_comp_iff α hq g).1 (hg ▸ (ihomOver.homEquiv _).property))
      fun w ↦ (lift'_mem_iff α hα g w).1 (hg ▸ fam_mem G (up w))
    exact ⟨F, fam_injective ((key F).trans ((congrArg _ hF).trans hg))⟩

omit hq in
lemma isCoCartesian_weightedNerveULiftIso_iff (L : FinPointed.{u} ⥤ SSet.{u})
    [∀ n, Quasicategory (L.obj n)] (e : (weightedNerve L) _⦋1⦌) :
    (Edge.mk' ((weightedNerveULiftIso.{u, v} L).hom.app _ ⟨e⟩)).IsCoCartesian
      (weightedNerve.π (uliftMonoid.{u, v} L)) ↔
        (Edge.mk' e).IsCoCartesian (weightedNerve.π L) := by
  rw [weightedNerve.isCoCartesian_iff, weightedNerve.isCoCartesian_iff]
  refine Iff.trans ?_ (Edge.isEquivalence_uliftEquiv_iff.{v} _)
  refine Edge.isEquivalence_iff_of_edge_eq (Eq.trans ?_ (Edge.uliftEquiv_edge _).symm)
  exact ULift.ext (uliftFunctorObjEquiv_down _ _ _).symm

omit hq in
/-- The universe lift of the quasicategory of commutative algebras in the weighted nerve of a
diagram of quasicategories is the quasicategory of commutative algebras in the weighted nerve of
the universe lift of the diagram. -/
noncomputable def uliftCommAlgebrasIso (L : FinPointed.{u} ⥤ SSet.{u})
    [∀ n, Quasicategory (L.obj n)] :
    uliftFunctor.{v}.obj (commAlgebras (weightedNerve.π L) : SSet) ≅
      commAlgebras (weightedNerve.π (uliftMonoid.{u, v} L)) :=
  asIso (uliftCommAlgebras (weightedNerveULiftIso.{u, v} L) (weightedNerveULiftIso_hom_π L)
    (isCoCartesian_weightedNerveULiftIso_iff L))

end

end SSet
