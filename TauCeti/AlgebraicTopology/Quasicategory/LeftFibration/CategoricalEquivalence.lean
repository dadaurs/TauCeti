/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.FullyFaithful.Equivalence
public import TauCeti.AlgebraicTopology.Quasicategory.Comma.FullyFaithful
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.RightFibration
import TauCeti.AlgebraicTopology.Quasicategory.CategoricalFibration
import TauCeti.AlgebraicTopology.Quasicategory.RightFibration.Whitehead
import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.Pullback

/-!
# Base change of categorical equivalences along left fibrations

The base change of a categorical equivalence along a left fibration is a categorical equivalence.
Hence a categorical equivalence `f : X ⟶ Y` induces a categorical equivalence of the undercategories
`X_{x/} ⟶ Y_{f x/}`.

## Main definitions

* `SSet.comma.mapUnder f x`: the functor `X_{x/} ⟶ Y_{f x/}`.

## Main results

* `SSet.rightMappingSpace.exists_isPullback_map`: mapping spaces of a pullback.
* `SSet.QCat.IsCategoricalEquivalence.of_isPullback_of_leftFibration`
* `SSet.comma.isCategoricalEquivalence_mapUnder`: equivalences of undercategories.

## References

* J. Lurie, *Higher Topos Theory*, Proposition 3.3.1.3.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory Simplicial Opposite SimplexCategory

namespace SSet

variable {E' E X Y : SSet.{u}} {g : E' ⟶ E} {q' : E' ⟶ X} {q : E ⟶ Y} {f : X ⟶ Y}

private lemma app_ext (sq : IsPullback g q' q f) {n : SimplexCategoryᵒᵖ} {a b : E'.obj n}
    (h₁ : g.app n a = g.app n b) (h₂ : q'.app n a = q'.app n b) : a = b := by
  let m : ℕ := n.unop.len
  let a' : E' _⦋m⦌ := a
  let b' : E' _⦋m⦌ := b
  suffices yonedaEquiv.symm a' = yonedaEquiv.symm b' from yonedaEquiv.symm.injective this
  refine sq.hom_ext ?_ ?_
  · rw [yonedaEquiv_symm_comp, yonedaEquiv_symm_comp]
    exact congrArg yonedaEquiv.symm h₁
  · rw [yonedaEquiv_symm_comp, yonedaEquiv_symm_comp]
    exact congrArg yonedaEquiv.symm h₂

/-- The right mapping spaces of a pullback are pullbacks of right mapping spaces. -/
theorem rightMappingSpace.exists_isPullback_map (sq : IsPullback g q' q f) (x y : E' _⦋0⦌) :
    ∃ e : (Y.rightMappingSpace (f.app _ (q'.app _ x)) (f.app _ (q'.app _ y)) : SSet.{u}) ≅
        Y.rightMappingSpace (q.app _ (g.app _ x)) (q.app _ (g.app _ y)),
      IsPullback (rightMappingSpace.map x y g) (rightMappingSpace.map x y q')
        (rightMappingSpace.map (g.app _ x) (g.app _ y) q)
        (rightMappingSpace.map (q'.app _ x) (q'.app _ y) f ≫ e.hom) := by
  have h (z : E' _⦋0⦌) : f.app _ (q'.app _ z) = q.app _ (g.app _ z) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app sq.w (op ⦋0⦌)) z).symm
  let e := Subcomplex.eqToIso (congrArg₂ Y.rightMappingSpace (h x) (h y))
  have he : e.hom ≫ (Y.rightMappingSpace _ _).ι = (Y.rightMappingSpace _ _).ι := by
    rw [Subcomplex.eqToIso_hom, Subcomplex.homOfLE_ι]
  have sq' : IsPullback (Functor.whiskerLeft joinVertex.op g) (Functor.whiskerLeft joinVertex.op q')
      (Functor.whiskerLeft joinVertex.op q) (Functor.whiskerLeft joinVertex.op f) :=
    sq.map ((Functor.whiskeringLeft _ _ (Type u)).obj joinVertex.op)
  have w : rightMappingSpace.map x y g ≫ rightMappingSpace.map (g.app _ x) (g.app _ y) q =
      rightMappingSpace.map x y q' ≫ rightMappingSpace.map (q'.app _ x) (q'.app _ y) f ≫
        e.hom := by
    rw [← cancel_mono (Y.rightMappingSpace _ _).ι]
    simp only [Category.assoc, he, rightMappingSpace.map_ι, rightMappingSpace.map_ι_assoc]
    exact congrArg (_ ≫ ·) sq'.w
  have hw (s : PullbackCone (rightMappingSpace.map (g.app _ x) (g.app _ y) q)
      (rightMappingSpace.map (q'.app _ x) (q'.app _ y) f ≫ e.hom)) :
      (s.fst ≫ (E.rightMappingSpace _ _).ι) ≫ Functor.whiskerLeft joinVertex.op q =
        (s.snd ≫ (X.rightMappingSpace _ _).ι) ≫ Functor.whiskerLeft joinVertex.op f := by
    have := congrArg (· ≫ (Y.rightMappingSpace _ _).ι) s.condition
    simpa only [Category.assoc, he, rightMappingSpace.map_ι] using this
  have key (s : PullbackCone (rightMappingSpace.map (g.app _ x) (g.app _ y) q)
      (rightMappingSpace.map (q'.app _ x) (q'.app _ y) f ≫ e.hom)) :
      ∃ L : s.pt ⟶ E'.rightMappingSpace x y,
        L ≫ (E'.rightMappingSpace x y).ι = sq'.lift _ _ (hw s) := by
    refine ⟨Subcomplex.lift (sq'.lift _ _ (hw s)) ?_, Subcomplex.lift_ι _ _⟩
    rintro n _ ⟨t, rfl⟩
    let z : E'.obj (op (joinVertex.obj n.unop)) := (sq'.lift _ _ (hw s)).app n t
    have h₁ : g.app _ z = (s.fst.app n t).val :=
      ConcreteCategory.congr_hom (NatTrans.congr_app (sq'.lift_fst _ _ (hw s)) n) t
    have h₂ : q'.app _ z = (s.snd.app n t).val :=
      ConcreteCategory.congr_hom (NatTrans.congr_app (sq'.lift_snd _ _ (hw s)) n) t
    have a₁ := (mem_rightMappingSpace_obj_iff _).1 (s.fst.app n t).property
    have a₂ := (mem_rightMappingSpace_obj_iff _).1 (s.snd.app n t).property
    rw [← h₁] at a₁
    rw [← h₂] at a₂
    have nat {A B : SSet.{u}} (k : A ⟶ B) {m m' : SimplexCategoryᵒᵖ} (φ : m ⟶ m') (a : A.obj m) :
        k.app m' (A.map φ a) = B.map φ (k.app m a) :=
      ConcreteCategory.congr_hom (k.naturality φ) a
    refine (mem_rightMappingSpace_obj_iff (m := n.unop) z).2 ⟨app_ext sq ?_ ?_, app_ext sq ?_ ?_⟩
    · rw [nat, nat]
      exact a₁.1
    · rw [nat, nat]
      exact a₂.1
    · rw [nat]
      exact a₁.2
    · rw [nat]
      exact a₂.2
  choose L hL using key
  refine ⟨e, IsPullback.of_isLimit (PullbackCone.IsLimit.mk w L (fun s ↦ ?_) (fun s ↦ ?_)
    fun s m h₁ h₂ ↦ ?_)⟩
  · rw [← cancel_mono (E.rightMappingSpace _ _).ι, Category.assoc, rightMappingSpace.map_ι,
      reassoc_of% hL s]
    exact sq'.lift_fst _ _ _
  · rw [← cancel_mono (X.rightMappingSpace _ _).ι, Category.assoc, rightMappingSpace.map_ι,
      reassoc_of% hL s]
    exact sq'.lift_snd _ _ _
  · rw [← cancel_mono (E'.rightMappingSpace _ _).ι, hL s]
    refine sq'.hom_ext ?_ ?_
    · rw [Category.assoc, ← rightMappingSpace.map_ι, reassoc_of% h₁]
      exact (sq'.lift_fst _ _ _).symm
    · rw [Category.assoc, ← rightMappingSpace.map_ι, reassoc_of% h₂]
      exact (sq'.lift_snd _ _ _).symm

/-- **Base change along left fibrations.** The base change of a categorical equivalence along a left
fibration is a categorical equivalence. -/
theorem QCat.IsCategoricalEquivalence.of_isPullback_of_leftFibration [X.Quasicategory]
    [Y.Quasicategory] [E.Quasicategory] [E'.Quasicategory] (sq : IsPullback g q' q f)
    [LeftFibration q] (hf : IsCategoricalEquivalence (X := ⟨X, inferInstance⟩)
      (Y := ⟨Y, inferInstance⟩) (ObjectProperty.homMk f)) :
    IsCategoricalEquivalence (X := ⟨E', inferInstance⟩) (Y := ⟨E, inferInstance⟩)
      (ObjectProperty.homMk g) := by
  refine (isCategoricalEquivalence_iff _).2 ⟨fun x y ↦ ?_, fun z ↦ ?_⟩
  · obtain ⟨e, h⟩ := rightMappingSpace.exists_isPullback_map sq x y
    have : IsWeakHomotopyEquivalence (rightMappingSpace.map (q'.app _ x) (q'.app _ y) f) :=
      ((isCategoricalEquivalence_iff _).1 hf).1 _ _
    have : KanComplex (Y.rightMappingSpace (q.app _ (g.app _ x)) (q.app _ (g.app _ y)) : SSet) :=
      inferInstance
    have := RightFibration.fibration_of_kanComplex
      (rightMappingSpace.map (g.app _ x) (g.app _ y) q)
    exact isWeakHomotopyEquivalence_fst_of_isPullback h
  · obtain ⟨x, e, he⟩ := ((isCategoricalEquivalence_iff _).1 hf).2 (q.app _ z)
    let I := he.invStruct
    obtain ⟨z', l, -, hl⟩ := CoCartesianFibration.exists_isCoCartesian_lift (p := q) I.inv
    have hz : q.app _ z' = f.app _ x :=
      (l.map q).tgt_eq.symm.trans ((congrArg _ hl).trans I.inv.tgt_eq)
    obtain ⟨y, hy, -⟩ :=
      Types.exists_of_isPullback (sq.map ((evaluation _ _).obj (op ⦋0⦌))) z' x hz
    have hy' : g.app _ y = z' := hy
    subst hy'
    have hl' : l.IsEquivalence := by
      rw [← Edge.isEquivalence_map_iff_of_leftFibration q]
      exact (Edge.isEquivalence_iff_of_edge_eq hl).2 I.invStructInv.isEquivalence
    exact ⟨y, hl'.invStruct.inv, hl'.invStruct.invStructInv.isEquivalence⟩

namespace LeftFibration

variable {A B S : SSet.{u}} {p : A ⟶ S} {q : B ⟶ S} {f : A ⟶ B}

/-- A map of left fibrations over a quasicategory which induces weak homotopy equivalences on the
fibres is a categorical equivalence. -/
theorem isCategoricalEquivalence_of_fiberMap [A.Quasicategory] [B.Quasicategory] [LeftFibration p]
    [LeftFibration q] (hf : f ≫ q = p)
    (h : ∀ s : S _⦋0⦌, IsWeakHomotopyEquivalence (fiber.map f hf s)) :
    QCat.IsCategoricalEquivalence (X := ⟨A, inferInstance⟩) (Y := ⟨B, inferInstance⟩)
      (ObjectProperty.homMk f) := by
  obtain ⟨T, i, a, b, hia, hib, -, ha, -, hb⟩ := exists_trivial_graph_factorization hf h
  have := (CategoricalFibration.of_rlp_monomorphisms ha).toInnerFibration
  have : T.Quasicategory := quasicategory_of_innerFibration a
  let i' : (⟨A, inferInstance⟩ : QCat.{u}) ⟶ ⟨T, inferInstance⟩ := ObjectProperty.homMk i
  let a' : (⟨T, inferInstance⟩ : QCat.{u}) ⟶ ⟨A, inferInstance⟩ := ObjectProperty.homMk a
  let b' : (⟨T, inferInstance⟩ : QCat.{u}) ⟶ ⟨B, inferInstance⟩ := ObjectProperty.homMk b
  have ha' : QCat.IsCategoricalEquivalence a' := .of_rlp_monomorphisms ha
  have hb' : QCat.IsCategoricalEquivalence b' := .of_rlp_monomorphisms hb
  have h₁ : i' ≫ a' = 𝟙 _ := ObjectProperty.hom_ext _ hia
  have hi : QCat.IsCategoricalEquivalence i' := .of_comp_right ha' (h₁ ▸ .id _)
  have h₂ : i' ≫ b' = ObjectProperty.homMk f := ObjectProperty.hom_ext _ hib
  exact h₂ ▸ hi.comp hb'

end LeftFibration

namespace comma

variable (f : X ⟶ Y) (x : X _⦋0⦌)

/-- The functor `X_{x/} ⟶ Y_{f x/}` of undercategories induced by `f : X ⟶ Y`. -/
noncomputable def mapUnder : comma (𝟙 X) x ⟶ comma (𝟙 Y) (f.app _ x) :=
  postcomp (𝟙 X) f x ≫ map f ((Category.comp_id _).trans (Category.id_comp _).symm)

@[reassoc (attr := simp)]
lemma mapUnder_π : mapUnder f x ≫ π _ _ = π _ _ ≫ f := by
  rw [mapUnder, Category.assoc, map_π, postcomp_π_assoc]

/-- **Equivalences of undercategories.** A categorical equivalence `f : X ⟶ Y` induces a categorical
equivalence `X_{x/} ⟶ Y_{f x/}`. -/
theorem isCategoricalEquivalence_mapUnder [X.Quasicategory] [Y.Quasicategory]
    (hf : QCat.IsCategoricalEquivalence (X := ⟨X, inferInstance⟩) (Y := ⟨Y, inferInstance⟩)
      (ObjectProperty.homMk f)) :
    QCat.IsCategoricalEquivalence (X := ⟨comma (𝟙 X) x, inferInstance⟩)
      (Y := ⟨comma (𝟙 Y) (f.app _ x), inferInstance⟩) (ObjectProperty.homMk (mapUnder f x)) := by
  have h₁ := LeftFibration.isCategoricalEquivalence_of_fiberMap (postcomp_π (𝟙 X) f x)
    fun k ↦ isWeakHomotopyEquivalence_fiberMap_postcomp (𝟙 X) f x k
      (((QCat.isCategoricalEquivalence_iff _).1 hf).1 _ _)
  have h₂ := hf.of_isPullback_of_leftFibration (isPullback_map (b := f.app _ x) f
    ((Category.comp_id _).trans (Category.id_comp (X := X) f).symm)).flip
  exact h₁.comp h₂

end comma

end SSet
