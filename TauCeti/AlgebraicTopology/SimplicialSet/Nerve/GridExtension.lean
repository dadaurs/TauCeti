/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.MarkedDiagrams.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.GridParameters
import TauCeti.AlgebraicTopology.SimplicialSet.MarkedDiagrams.Extension
import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.BoxExtension

/-!
# Extension of diagrams from the simultaneous boxes to all grid parameters

We mark the edges of the simplicial set of grid parameters along which the diagonal of shapes
is constant. Restriction of marked diagrams in a quasicategory from all the parameters to the
simultaneous boxes is a trivial fibration. For this we identify the parameters with the
product of the nerve of the square of the index and the nerve of the lattice of shapes, and
apply the extension theorem for the union of boxes.

## References

* Y. Liu, W. Zheng, *Gluing restricted nerves of ∞-categories*, arXiv:1211.5294,
  Lemma 5.35 and the lifting problem (5.13).
-/

public section

open CategoryTheory Cartesianization Cartesianization.Shape MonoidalCategory Simplicial Opposite
  SSet

universe w

namespace TauCeti.GridParameters

variable {P : Type} [LinearOrder P] [OrderTop P]

variable (P) in
/-- The edges of parameters with constant diagonal of shapes. -/
@[expose]
def marked : Set ((space.{w} P) _⦋1⦌) := {z | z.down.x 0 = z.down.x 1}

lemma mem_marked_iff (z : (space.{w} P) _⦋1⦌) : z ∈ marked P ↔ z.down.x 0 = z.down.x 1 := Iff.rfl

attribute [local instance high] Preorder.smallCategory

/-- Lift an index to a larger universe. -/
private def up : P →o ULift.{w} P := ⟨ULift.up, fun _ _ h ↦ h⟩

/-- Lower an index to the original universe. -/
private def down : ULift.{w} P →o P := ⟨ULift.down, fun _ _ h ↦ h⟩

private lemma map_down_up (x : Shape (P × P)) :
    Shape.map (down.{w}.prodMap down) (Shape.map (up.prodMap up) x) = x := by
  change ((Shape.map _).comp (Shape.map _)) x = _
  rw [← Shape.map_comp]
  exact congrArg (fun f : Shape (P × P) →o Shape (P × P) ↦ f x) Shape.map_id

/-- The parameters form a product of nerves. -/
private def toNerve : space.{w} P ⟶ nerve (ULift.{w} P × ULift.{w} P) ⊗
    nerve (Set.Iic (UpperSet.Ici (⊤ : ULift.{w} P × ULift.{w} P))) where
  app _ := TypeCat.ofHom fun z ↦
    ⟨((up.comp z.down.p).prod (up.comp z.down.q)).monotone.functor,
      ((Shape.map (up.prodMap up)).comp z.down.x).monotone.functor⟩
  naturality _ _ _ := rfl

/-- The three chains of a pair of simplices. -/
private def ofNerve : nerve (ULift.{w} P × ULift.{w} P) ⊗
    nerve (Set.Iic (UpperSet.Ici (⊤ : ULift.{w} P × ULift.{w} P))) ⟶ space.{w} P where
  app _ := TypeCat.ofHom fun z ↦ ⟨
    { p := down.comp (OrderHom.fst.comp z.1.toOrderHom)
      q := down.comp (OrderHom.snd.comp z.1.toOrderHom)
      x := (Shape.map (down.prodMap down)).comp z.2.toOrderHom }⟩
  naturality _ _ _ := rfl

private lemma toNerve_ofNerve : toNerve.{w} (P := P) ≫ ofNerve = 𝟙 _ := by
  refine NatTrans.ext (funext fun n ↦ ?_)
  apply ConcreteCategory.hom_ext
  intro z
  refine congrArg ULift.up ?_
  congr 1
  exact OrderHom.ext _ _ (funext fun i ↦ map_down_up _)

variable [OrderBot P] [Finite P]

private lemma mem_box_iff {Q : Type w} [LinearOrder Q] [OrderTop Q] [OrderBot Q] [Finite Q]
    (a : Q × Q) (x : Shape (Q × Q)) :
    principal _ (a.1, ⊥) ⊓ principal _ (⊥, a.2) ≤ x ∧ π _ x ≤ a ↔
      nerve.upperSetBoxLower Q a ≤ x ∧ x ≤ nerve.upperSetBoxUpper Q a := by
  refine and_congr Iff.rfl ?_
  rw [nerve.le_upperSetBoxUpper_iff]
  constructor
  · intro h
    have hne : (x.val : Set (Q × Q)).Nonempty := ⟨⊤, top_mem x⟩
    obtain ⟨b, hb, hb'⟩ := Set.exists_min_image _ Prod.fst (Set.toFinite _) hne
    obtain ⟨c, hc, hc'⟩ := Set.exists_min_image _ Prod.snd (Set.toFinite _) hne
    constructor
    · refine x.val.upper (show b ≤ (a.1, ⊤) from ⟨?_, le_top⟩) hb
      exact (((le_apply_π_iff Prod.fst (fun _ _ ↦ rfl)).mpr hb').trans h.1)
    · refine x.val.upper (show c ≤ (⊤, a.2) from ⟨le_top, ?_⟩) hc
      exact (((le_apply_π_iff Prod.snd (fun _ _ ↦ rfl)).mpr hc').trans h.2)
  · rintro ⟨h, h'⟩
    exact ⟨(π_le_of_mem h).1, (π_le_of_mem h').2⟩

private lemma ofNerve_mem_box {n : SimplexCategoryᵒᵖ} (s : (nerve (ULift.{w} P × ULift.{w} P) ⊗
      nerve (Set.Iic (UpperSet.Ici (⊤ : ULift.{w} P × ULift.{w} P)))).obj n)
    (hs : s ∈ (nerve.simultaneousBoxes (ULift.{w} P)).obj n) :
    ofNerve.app n s ∈ (box.{w} P).obj n := by
  have hs := (nerve.mem_simultaneousBoxes_iff s.1).mp hs
  have : InBox (OrderHom.fst.comp s.1.toOrderHom) (OrderHom.snd.comp s.1.toOrderHom)
      s.2.toOrderHom := fun i j ↦ (mem_box_iff _ _).mpr (hs i j)
  exact this.map down

private lemma toNerve_mem_simultaneousBoxes {n : SimplexCategoryᵒᵖ} (z : (space.{w} P).obj n)
    (hz : z ∈ (box.{w} P).obj n) :
    toNerve.app n z ∈ (nerve.simultaneousBoxes (ULift.{w} P)).obj n :=
  (nerve.mem_simultaneousBoxes_iff _).mpr fun i j ↦ (mem_box_iff _ _).mp
    ((InBox.map hz up) i j)

/-- **Liu–Zheng, (5.13)**. Restriction of marked diagrams in a quasicategory from all the grid
parameters to the simultaneous boxes is a trivial fibration. -/
theorem rlp_monomorphisms_pre_box (P : Type) [LinearOrder P] [OrderTop P] [OrderBot P]
    [Finite P] (Q : SSet.{w}) [Q.Quasicategory] :
    (MorphismProperty.monomorphisms SSet.{w}).rlp
      (markedDiagrams.pre (W := marked P) (W' := {z | (box P).ι.app _ z ∈ marked P}) Q
        (box P).ι (fun _ h ↦ h)) := by
  refine markedDiagrams.rlp_monomorphisms_pre fun R T f hf ↦ ?_
  let e := (α_ R (nerve (ULift.{w} P × ULift.{w} P))
    (nerve (Set.Iic (UpperSet.Ici (⊤ : ULift.{w} P × ULift.{w} P))))).hom
  let D := (T.unionProd (nerve.simultaneousBoxes (ULift.{w} P))).preimage e
  let g : (D : SSet) ⟶ (T.unionProd (box.{w} P) : SSet) :=
    Subcomplex.lift (D.ι ≫ e ≫ R ◁ ofNerve) (by
      rintro n _ ⟨⟨z, hz⟩, rfl⟩
      exact (Subcomplex.mem_unionProd_iff _ _ _).mpr
        (((Subcomplex.mem_unionProd_iff _ _ _).mp hz).imp_left (ofNerve_mem_box _)))
  obtain ⟨t, ht, ht'⟩ := ParameterFamily.exists_extension_parameter (Q := Q)
    (F := nerve.boxFamily (ULift.{w} P))
    (strongInnerAnodyneExtensions_le_innerAnodyneExtensions _
      (nerve.strongInnerAnodyneExtensions_upperSetBoxNerve (ULift.{w} P)))
    nerve.mem_upperSetBoxNerve_vertex (nerve.finite_boxFamily_fibers (ULift.{w} P))
    (fun _ h => nerve.anodyneExtensions_boxFamily h) T (f := g ≫ f) (by
      intro r x h
      exact hf r.1 _ (g.app _ ⟨_, h⟩).property rfl)
  refine ⟨R ◁ toNerve ≫ (α_ _ _ _).inv ≫ t, ?_, fun r w hw ↦ ?_⟩
  · refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_)
    let z' : (D : SSet).obj n := ⟨((z.val.1, (toNerve.app _ z.val.2).1), (toNerve.app _ z.val.2).2),
      (Subcomplex.mem_unionProd_iff _ _ _).mpr
        (((Subcomplex.mem_unionProd_iff _ _ _).mp z.property).imp_left
          (toNerve_mem_simultaneousBoxes _))⟩
    refine (congrArg (fun a : (D : SSet) ⟶ Q ↦ a.app n z') ht').trans (congrArg (f.app n) ?_)
    exact Subtype.ext (Prod.ext rfl (congrArg (fun a ↦ a.app n z.val.2) toNerve_ofNerve))
  · have hs := (isSharp_iff t).mp ht (r, (toNerve.app _ w).1)
      ((nerve _).δ 0 (toNerve.app _ w).2)
    refine (Edge.isEquivalence_iff_of_edge_eq ?_).mp hs
    refine congrArg (t.app _) (Prod.ext rfl ?_)
    refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
    have hw : w.down.x 0 = w.down.x 1 := hw
    fin_cases i
    · exact congrArg (Shape.map (up.prodMap up)) hw.symm
    · rfl

end TauCeti.GridParameters
