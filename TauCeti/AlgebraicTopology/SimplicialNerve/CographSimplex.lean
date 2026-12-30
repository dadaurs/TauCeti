/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.SimplicialCategory.Cograph
public import TauCeti.AlgebraicTopology.SimplicialNerve.ElementsPoint

/-!
# Simplices of the simplicial nerve of a cograph

Let `Θ` be a contravariant diagram, indexed by a category `L`, of simplicial copresheaves on a
simplicial category `D`. A simplex of the simplicial nerve of the cograph of `Θ` amounts to a cut of
`{0, …, n}` in a left part and a right part, a functor from the left part to `L`, a homotopy
coherent diagram `F` in `D` on the right part, and coherent points of `Θ(λ i)` along `F` for the
elements `i` of the left part, which are compatible with the maps of `Θ`. We construct the simplex
given by such data. For simplicity the functors are defined on all of `{0, …, n}`.

## Main definitions

* `CategoryTheory.CopresheafDiagram.CutData`: a cut with functors and coherent points.
* `CategoryTheory.CopresheafDiagram.CutData.functor`: the simplicial functor to the cograph.

## Main results

* `CategoryTheory.CopresheafDiagram.CutData.functor_restrict`: its restriction along a monotone map.

## References

* J. Lurie, *Higher Topos Theory*, §2.2.1 and §4.2.4.
-/

public section

open CategoryTheory EnrichedCategory MonoidalCategory CartesianMonoidalCategory Simplicial
  Opposite SimplicialNerve SSet

universe v u

namespace CategoryTheory

/-- Simplicial functors on the thickening of `{0, 1}` are equal if they agree on the objects and on
the mapping simplicial set from `0` to `1`. -/
lemma SimplicialThickening.functor_ext_of_two {C : Type u} [EnrichedCategory SSet.{v} C]
    {F G : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin 2))) C}
    (h : ∀ i, F.obj i = G.obj i) (h' : F.map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩ ≫ eqToHom (by rw [h, h]) =
      G.map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩) : F = G := by
  obtain ⟨o, m, h₁, h₂⟩ := F
  obtain ⟨o', m', h₁', h₂'⟩ := G
  obtain rfl : o = o' := funext h
  replace h' : m ⟨⟨0⟩⟩ ⟨⟨1⟩⟩ = m' ⟨⟨0⟩⟩ ⟨⟨1⟩⟩ := (Category.comp_id _).symm.trans h'
  have key (i) : m i i = m' i i := (cancel_epi (eId SSet i)).1 ((h₁ i).trans (h₁' i).symm)
  obtain rfl : m = m' := by
    funext i j
    obtain ⟨⟨i⟩⟩ := i
    obtain ⟨⟨j⟩⟩ := j
    fin_cases i <;> fin_cases j
    · exact key _
    · exact h'
    · ext q s
      exact absurd (SimplicialThickening.Path.le ((show ComposableArrows
        (SimplicialThickening.Path (⟨1⟩ : ULift.{v} (Fin 2)) ⟨0⟩) _ from s).obj 0)) (by decide)
    · exact key _
  rfl

namespace CopresheafDiagram

variable {L : Type u} [Category.{v} L] {D : Type u} [Category.{v} D] [SimplicialCategory D]

/-- A cut of `{0, …, n}`, a functor `left` to `L`, a homotopy coherent diagram `right` in `D`, and
coherent points of the copresheaves `Θ(left i)` along `right` for the elements `i` before the
cut. -/
structure CutData (Θ : CopresheafDiagram L D) (n : ℕ) where
  /-- The elements after the cut. -/
  cut : ULift.{v} (Fin (n + 1)) → Bool
  cut_mono (i j) : i ≤ j → cut i = true → cut j = true
  /-- The functor to `L`. -/
  left : ULift.{v} (Fin (n + 1)) ⥤ L
  /-- The diagram in `D`. -/
  right : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin (n + 1)))) D
  /-- The coherent points. -/
  point (i) (hi : cut i = false) :
    SimplicialCopresheaf.CoherentPoint (Θ.obj (left.obj i)) right
  point_map (i j) (h : i ⟶ j) (hi : cut i = false) (hj : cut j = false) :
    (point j hj).postcomp (Θ.map (left.map h)) = point i hi

namespace CutData

variable {Θ : CopresheafDiagram L D} {n : ℕ} (d : CutData Θ n)

open Cograph

/-- The object of the cograph at `i`, before or after the cut. -/
@[expose]
def obj (b : Bool) (i : ULift.{v} (Fin (n + 1))) : Cograph Θ :=
  match b with
  | false => .left (d.left.obj i)
  | true => .right (d.right.obj ⟨i⟩)

/-- The part of a path after the cut. -/
@[expose]
def tail {i j : ULift.{v} (Fin (n + 1))} (hj : d.cut j = true) :
    SimplicialThickening.Path i j ⥤ TopSet j where
  obj P := ⟨{k | k ∈ P.I ∧ d.cut k = true}, ⟨P.right, hj⟩, fun _ hk ↦ P.le_right _ hk.1⟩
  map f := homOfLE fun _ hk ↦ ⟨f.hom.down.down hk.1, hk.2⟩

/-- There are no paths from an element after the cut to an element before the cut. -/
lemma false_of_path {i j : ULift.{v} (Fin (n + 1))} (hi : d.cut i = true) (hj : d.cut j = false)
    {q : SimplexCategoryᵒᵖ} (s : (nerve (SimplicialThickening.Path i j)).obj q) : False := by
  let s' : ComposableArrows (SimplicialThickening.Path i j) q.unop.len := s
  have h := d.cut_mono i j (SimplicialThickening.Path.le (s'.obj 0)) hi
  rw [hj] at h
  exact absurd h (by decide)

/-- The maps of mapping simplicial sets. -/
@[expose]
def map (i j : ULift.{v} (Fin (n + 1))) : ∀ (b b' : Bool) (_ : d.cut i = b) (_ : d.cut j = b'),
    nerve (SimplicialThickening.Path i j) ⟶ (d.obj b i ⟶[SSet] d.obj b' j)
  | false, false, _, _ =>
    { app q := ↾fun s ↦ d.left.map (homOfLE (SimplicialThickening.Path.le
        ((show ComposableArrows (SimplicialThickening.Path i j) q.unop.len from s).obj 0)))
      naturality _ _ _ := rfl }
  | false, true, hi, hj => nerveMap (d.tail hj) ≫ (d.point i hi).app j
  | true, true, _, _ => d.right.map ⟨i⟩ ⟨j⟩
  | true, false, hi, hj =>
    { app _ := ↾fun s ↦ (d.false_of_path hi hj s).elim
      naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun s ↦ (d.false_of_path hi hj s).elim }

lemma map_id (i : ULift.{v} (Fin (n + 1))) (b : Bool) (h : d.cut i = b) :
    eId SSet (⟨i⟩ : SimplicialThickening (ULift.{v} (Fin (n + 1)))) ≫ d.map i i b b h h =
      eId SSet (d.obj b i) := by
  cases b with
  | false =>
    ext q
    exact d.left.map_id i
  | true => exact d.right.map_id ⟨i⟩

private lemma map_comp_aux {i j k : ULift.{v} (Fin (n + 1))} (hi : d.cut i = false)
    (hj : d.cut j = true) (hk : d.cut k = true) (hjk : j ≤ k) {q : SimplexCategoryᵒᵖ}
    (p : ComposableArrows (SimplicialThickening.Path i j) q.unop.len)
    (r : ComposableArrows (SimplicialThickening.Path j k) q.unop.len)
    (z : (nerve (SimplicialThickening.Path i k)).obj q)
    (hz : ∀ t, ((show ComposableArrows (SimplicialThickening.Path i k) q.unop.len from z).obj t).I =
      (p.obj t).I ∪ (r.obj t).I) :
    ((d.point i hi).app k).app q ((nerveMap (d.tail hk)).app q z) =
      ((Θ.obj (d.left.obj i)).act _ _).app q (((d.point i hi).app j).app q
        ((nerveMap (d.tail hj)).app q p), (d.right.map ⟨j⟩ ⟨k⟩).app q r) := by
  let z' : ComposableArrows (SimplicialThickening.Path i k) q.unop.len := z
  let y : (nerve {S : TopSet k // j ∈ S.val}).obj q := z' ⋙
    { obj P := ⟨(d.tail hk).obj ⟨P.I ∪ {j}, Or.inl P.left, Or.inl P.right, fun l hl ↦ hl.elim
          (P.left_le l) fun h ↦ h ▸ (p.obj 0).le, fun l hl ↦ hl.elim (P.le_right l) fun h ↦
            h ▸ hjk⟩, Or.inr rfl, hj⟩
      map f := homOfLE fun _ hl ↦ ⟨hl.1.imp (fun h ↦ f.hom.down.down h) id, hl.2⟩ }
  have hy (t) : (((show ComposableArrows {S : TopSet k // j ∈ S.val} q.unop.len from y).obj
      t).val.val) = {l | l ∈ (p.obj t).I ∪ (r.obj t).I ∧ d.cut l = true} := by
    change {l | l ∈ (z'.obj t).I ∪ {j} ∧ d.cut l = true} = _
    rw [hz t, Set.union_eq_self_of_subset_right
      (Set.singleton_subset_iff.2 (Or.inl (p.obj t).right))]
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app ((d.point i hi).comp j k hjk) q) y
  have h₀ : (nerveMapOrderHom (TopSet.incl j k)).app q y = (nerveMap (d.tail hk)).app q z :=
    nerve.ext_of_isThin (C := TopSet k) (funext fun t ↦ Subtype.ext ((hy t).trans
      (congrArg (fun S : Set _ ↦ {l | l ∈ S ∧ d.cut l = true}) (hz t).symm)))
  have h₁ : (nerveMapOrderHom (TopSet.trunc j k)).app q y = (nerveMap (d.tail hj)).app q p := by
    refine nerve.ext_of_isThin (C := TopSet j) (funext fun t ↦ Subtype.ext ?_)
    refine (congrArg (· ∩ Set.Iic j) (hy t)).trans (Set.ext fun l ↦ ⟨?_, fun hl ↦
      ⟨⟨Or.inl hl.1, hl.2⟩, (p.obj t).le_right _ hl.1⟩⟩)
    rintro ⟨⟨hl | hl, hl'⟩, hlj⟩
    · exact ⟨hl, hl'⟩
    · obtain rfl : l = j := le_antisymm hlj ((r.obj t).left_le _ hl)
      exact ⟨(p.obj t).right, hl'⟩
  have h₂ : (nerveMap (SimplicialCopresheaf.tailPath j k hjk)).app q y = r := by
    refine nerve.ext_of_isThin (C := SimplicialThickening.Path j k)
      (funext fun t ↦ SimplicialThickening.Path.ext ?_)
    refine (congrArg (· ∩ Set.Ici j) (hy t)).trans (Set.ext fun l ↦ ⟨?_, fun hl ↦
      ⟨⟨Or.inr hl, d.cut_mono _ _ ((r.obj t).left_le _ hl) hj⟩, (r.obj t).left_le _ hl⟩⟩)
    rintro ⟨⟨hl | hl, -⟩, hlj⟩
    · obtain rfl : l = j := le_antisymm ((p.obj t).le_right _ hl) hlj
      exact (r.obj t).left
    · exact hl
  refine (congrArg _ h₀.symm).trans (h.trans ?_)
  exact congrArg₂ (fun b c ↦ ((Θ.obj (d.left.obj i)).act _ _).app q
    (((d.point i hi).app j).app q b, (d.right.map ⟨j⟩ ⟨k⟩).app q c)) h₁ h₂

lemma map_comp (i j k : ULift.{v} (Fin (n + 1))) (b b' b'' : Bool) (hi : d.cut i = b)
    (hj : d.cut j = b') (hk : d.cut k = b'') :
    eComp SSet (⟨i⟩ : SimplicialThickening (ULift.{v} (Fin (n + 1)))) ⟨j⟩ ⟨k⟩ ≫
        d.map i k b b'' hi hk =
      (d.map i j b b' hi hj ⊗ₘ d.map j k b' b'' hj hk) ≫ eComp SSet _ _ _ := by
  ext q ⟨p, r⟩
  let p' : ComposableArrows (SimplicialThickening.Path i j) q.unop.len := p
  let r' : ComposableArrows (SimplicialThickening.Path j k) q.unop.len := r
  match b, b', b'' with
  | true, false, _ => exact (d.false_of_path hi hj p).elim
  | _, true, false => exact (d.false_of_path hj hk r).elim
  | false, false, false => exact d.left.map_comp (homOfLE (p'.obj 0).le) (homOfLE (r'.obj 0).le)
  | true, true, true =>
    let w (i) : SimplicialThickening (ULift.{v} (Fin (n + 1))) := ⟨i⟩
    let z : (((w i ⟶[SSet] w j) ⊗ (w j ⟶[SSet] w k)) : SSet.{v}).obj q := (p, r)
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (d.right.map_comp ⟨i⟩ ⟨j⟩ ⟨k⟩) q) z
  | false, true, true =>
    exact d.map_comp_aux hi hj hk (r'.obj 0).le p' r' _ fun _ ↦ rfl
  | false, false, true =>
    have h := congrArg (fun a ↦ (a.app k).app q ((nerveMap (d.tail hk)).app q r))
      (d.point_map i j (homOfLE (p'.obj 0).le) hi hj)
    have h' (t) : {l | l ∈ (p'.obj t).I ∪ (r'.obj t).I ∧ d.cut l = true} =
        {l | l ∈ (r'.obj t).I ∧ d.cut l = true} := by
      refine Set.ext fun l ↦ and_congr_left fun hl ↦ or_iff_right fun hl' ↦ ?_
      have := d.cut_mono _ _ ((p'.obj t).le_right _ hl') hl
      rw [hj] at this
      exact absurd this (by decide)
    let z : (nerve (SimplicialThickening.Path i k)).obj q := (eComp SSet
      (⟨i⟩ : SimplicialThickening (ULift.{v} (Fin (n + 1)))) ⟨j⟩ ⟨k⟩).app q (p, r)
    have h'' : (nerveMap (d.tail hk)).app q z = (nerveMap (d.tail hk)).app q r :=
      nerve.ext_of_isThin (C := TopSet k) (funext fun t ↦ Subtype.ext (h' t))
    exact (congrArg (((d.point i hi).app k).app q) h'').trans h.symm

/-- The simplicial functor to the cograph given by a cut with functors and coherent points. -/
@[expose]
def functor : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin (n + 1))))
    (Cograph Θ) where
  obj i := d.obj (d.cut i.as) i.as
  map i j := d.map i.as j.as _ _ rfl rfl
  map_id i := d.map_id i.as _ rfl
  map_comp i j k := d.map_comp i.as j.as k.as _ _ _ rfl rfl rfl

/-- The restriction along a monotone map `θ`. For the diagram `right` and the coherent points one
may use another monotone map `ψ`, which will be assumed to agree with `θ` after the cut. -/
@[expose, simps]
def restrict {m : ℕ} (θ ψ : ULift.{v} (Fin (m + 1)) →o ULift.{v} (Fin (n + 1))) :
    CutData Θ m where
  cut i := d.cut (θ i)
  cut_mono _ _ h := d.cut_mono _ _ (θ.monotone h)
  left := θ.monotone.functor ⋙ d.left
  right := (SimplicialThickening.functor ψ).comp SSet d.right
  point i hi := (d.point (θ i) hi).restrict ψ
  point_map i j h hi hj :=
    congrArg (fun a ↦ a.restrict ψ) (d.point_map (θ i) (θ j) (θ.monotone.functor.map h) hi hj)

private lemma comp_point_app_eqToHom {i k k' : ULift.{v} (Fin (n + 1))} (hi : d.cut i = false)
    (e : k = k') {A : SSet.{v}} (f : A ⟶ nerve (TopSet k)) (f' : A ⟶ nerve (TopSet k'))
    (hf : ∀ q (x : A.obj q) (t : Fin (q.unop.len + 1)),
      ((show ComposableArrows (TopSet k) q.unop.len from f.app q x).obj t).val =
        ((show ComposableArrows (TopSet k') q.unop.len from f'.app q x).obj t).val) :
    (f ≫ (d.point i hi).app k : A ⟶ (Cograph.left (d.left.obj i) : Cograph Θ) ⟶[SSet]
      .right (d.right.obj ⟨k⟩)) ≫ eqToHom (by rw [e]; rfl) = f' ≫ (d.point i hi).app k' := by
  subst e
  refine (Category.comp_id _).trans (congrArg (· ≫ _) ?_)
  refine NatTrans.ext (funext fun q ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
  exact nerve.ext_of_isThin (C := TopSet k) (funext fun t ↦ Subtype.ext (hf q x t))

private lemma comp_right_map_eqToHom {i i' k k' : ULift.{v} (Fin (n + 1))}
    (e : k = k') (e' : i = i') {A : SSet.{v}} (f : A ⟶ nerve (SimplicialThickening.Path i k))
    (f' : A ⟶ nerve (SimplicialThickening.Path i' k'))
    (hf : ∀ q (x : A.obj q) (t : Fin (q.unop.len + 1)),
      ((show ComposableArrows (SimplicialThickening.Path i k) q.unop.len from f.app q x).obj t).I =
        ((show ComposableArrows (SimplicialThickening.Path i' k') q.unop.len from
          f'.app q x).obj t).I) :
    (f ≫ d.right.map ⟨i⟩ ⟨k⟩ : A ⟶ (Cograph.right (d.right.obj ⟨i⟩) : Cograph Θ) ⟶[SSet]
      .right (d.right.obj ⟨k⟩)) ≫ eqToHom (by rw [e, e']; rfl) = f' ≫ d.right.map ⟨i'⟩ ⟨k'⟩ := by
  subst e e'
  refine (Category.comp_id _).trans (congrArg (· ≫ _) ?_)
  refine NatTrans.ext (funext fun q ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
  exact nerve.ext_of_isThin (C := SimplicialThickening.Path i k)
    (funext fun t ↦ SimplicialThickening.Path.ext (hf q x t))

lemma obj_restrict {m : ℕ} {θ ψ : ULift.{v} (Fin (m + 1)) →o ULift.{v} (Fin (n + 1))}
    (h : ∀ i, d.cut (θ i) = true → ψ i = θ i) (b : Bool) (i : ULift.{v} (Fin (m + 1)))
    (hi : d.cut (θ i) = b) : (d.restrict θ ψ).obj b i = d.obj b (θ i) := by
  cases b with
  | false => rfl
  | true => exact congrArg (fun k ↦ (Cograph.right (d.right.obj ⟨k⟩) : Cograph Θ)) (h i hi)

/-- **Restriction of the simplicial functor to the cograph.** -/
theorem functor_restrict {m : ℕ} {θ ψ : ULift.{v} (Fin (m + 1)) →o ULift.{v} (Fin (n + 1))}
    (h : ∀ i, d.cut (θ i) = true → ψ i = θ i) :
    (d.restrict θ ψ).functor = (SimplicialThickening.functor θ).comp SSet d.functor := by
  refine EnrichedFunctor.ext SSet (fun i ↦ d.obj_restrict h _ i.as rfl) fun i j ↦ ?_
  obtain ⟨i⟩ := i
  obtain ⟨j⟩ := j
  suffices H : ∀ (b b') (hi : d.cut (θ i) = b) (hj : d.cut (θ j) = b'),
      (d.restrict θ ψ).map i j b b' hi hj ≫
        eqToHom (by rw [d.obj_restrict h b i hi, d.obj_restrict h b' j hj]) =
          (SimplicialThickening.functor θ).map ⟨i⟩ ⟨j⟩ ≫ d.map (θ i) (θ j) b b' hi hj by
    exact H _ _ rfl rfl
  intro b b' hi hj
  match b, b' with
  | true, false =>
    ext q s
    exact ((d.restrict θ ψ).false_of_path hi hj s).elim
  | false, false =>
    refine (Category.comp_id _).trans ?_
    ext q s
    rfl
  | false, true =>
    refine d.comp_point_app_eqToHom hi (h j hj) (nerveMap ((d.restrict θ ψ).tail hj) ≫
      nerveMapOrderHom (TopSet.map ψ j)) ((SimplicialThickening.functor θ).map ⟨i⟩ ⟨j⟩ ≫
        nerveMap (d.tail hj)) fun q x t ↦ ?_
    let x' : ComposableArrows (SimplicialThickening.Path i j) q.unop.len := x
    change ψ '' {k | k ∈ (x'.obj t).I ∧ d.cut (θ k) = true} =
      {k | k ∈ θ '' (x'.obj t).I ∧ d.cut k = true}
    ext l
    constructor
    · rintro ⟨k, hk, rfl⟩
      rw [h k hk.2]
      exact ⟨⟨k, hk.1, rfl⟩, hk.2⟩
    · rintro ⟨⟨k, hk, rfl⟩, hk'⟩
      exact ⟨k, ⟨hk, hk'⟩, h k hk'⟩
  | true, true =>
    refine d.comp_right_map_eqToHom (h j hj) (h i hi) ((SimplicialThickening.functor ψ).map ⟨i⟩ ⟨j⟩)
      ((SimplicialThickening.functor θ).map ⟨i⟩ ⟨j⟩) fun q x t ↦ ?_
    let x' : ComposableArrows (SimplicialThickening.Path i j) q.unop.len := x
    exact Set.image_congr fun k hk ↦ h k (d.cut_mono _ _ (θ.monotone ((x'.obj t).left_le _ hk)) hi)

/-- The simplicial functor to the cograph for a cut without elements before the cut. -/
theorem functor_of_cut_eq_true (h : ∀ i, d.cut i = true) :
    d.functor = d.right.comp SSet (inr Θ) := by
  suffices H : ∀ (i : ULift.{v} (Fin (n + 1))) (b) (_ : d.cut i = b),
      d.obj b i = .right (d.right.obj ⟨i⟩) by
    refine EnrichedFunctor.ext SSet (fun i ↦ H _ _ rfl) fun i j ↦ ?_
    suffices H' : ∀ (b b') (hi : d.cut i.as = b) (hj : d.cut j.as = b'),
        d.map i.as j.as b b' hi hj ≫ eqToHom (by rw [H _ b hi, H _ b' hj]; rfl) =
          (d.right.comp SSet (inr Θ)).map i j by
      exact H' _ _ rfl rfl
    intro b b' hi hj
    obtain rfl : b = true := hi.symm.trans (h _)
    obtain rfl : b' = true := hj.symm.trans (h _)
    exact (Category.comp_id _).trans (Category.comp_id _).symm
  intro i b hi
  obtain rfl : b = true := hi.symm.trans (h _)
  rfl

/-- The simplicial functor to the cograph for a cut without elements after the cut. -/
theorem functor_of_cut_eq_false (h : ∀ i, d.cut i = false) :
    d.functor = SimplicialThickening.ofFunctor (d.left ⋙ inl Θ) := by
  suffices H : ∀ (i : ULift.{v} (Fin (n + 1))) (b) (_ : d.cut i = b),
      d.obj b i = .left (d.left.obj i) by
    refine EnrichedFunctor.ext SSet (fun i ↦ H _ _ rfl) fun i j ↦ ?_
    suffices H' : ∀ (b b') (hi : d.cut i.as = b) (hj : d.cut j.as = b'),
        d.map i.as j.as b b' hi hj ≫ eqToHom (by rw [H _ b hi, H _ b' hj]; rfl) =
          (SimplicialThickening.ofFunctor (d.left ⋙ inl Θ)).map i j by
      exact H' _ _ rfl rfl
    intro b b' hi hj
    obtain rfl : b = false := hi.symm.trans (h _)
    obtain rfl : b' = false := hj.symm.trans (h _)
    refine (Category.comp_id _).trans ?_
    ext q s
    rfl
  intro i b hi
  obtain rfl : b = false := hi.symm.trans (h _)
  rfl

/-- Cuts with the same cut and the same functor to `L` are equal if the coherent points, considered
as simplices of `SimplicialCopresheaf.points`, are equal. -/
lemma mk_eq {cut : ULift.{v} (Fin (n + 1)) → Bool} {cut_mono}
    {left : ULift.{v} (Fin (n + 1)) ⥤ L} {right right' : EnrichedFunctor SSet.{v}
      (SimplicialThickening (ULift.{v} (Fin (n + 1)))) D} {point point' point_map point_map'}
    (h : right = right')
    (h' : ∀ i hi, (⟨right, point i hi⟩ : Σ F, (Θ.obj (left.obj i)).CoherentPoint F) =
      ⟨right', point' i hi⟩) :
    (⟨cut, cut_mono, left, right, point, point_map⟩ : CutData Θ n) =
      ⟨cut, cut_mono, left, right', point', point_map'⟩ := by
  subst h
  obtain rfl : point = point' := funext₂ fun i hi ↦ eq_of_heq (Sigma.mk.inj (h' i hi)).2
  rfl

/-- The morphism of the cograph given by a cut of `{0, 1}` with `0` before and `1` after the cut. -/
@[expose]
def arrow (d : CutData Θ 1) (h₀ : d.cut ⟨0⟩ = false) :
    (.left (d.left.obj ⟨0⟩) : Cograph Θ) ⟶ .right (d.right.obj ⟨⟨1⟩⟩) :=
  Cograph.homOfElement (((d.point ⟨0⟩ h₀).app ⟨1⟩).app (op ⦋0⦌)
    (nerveEquiv.symm ⟨{⟨1⟩}, rfl, fun _ hk ↦ hk.le⟩))

/-- The simplicial functor to the cograph for a cut of `{0, 1}` with `0` before and `1` after the
cut is given by a morphism. -/
theorem functor_eq_ofFunctor_mk₁ (d : CutData Θ 1) (h₀ : d.cut ⟨0⟩ = false)
    (h₁ : d.cut ⟨1⟩ = true) :
    d.functor = SimplicialThickening.ofFunctor (Monotone.functor
      (f := (ULift.down : ULift.{v} (Fin 2) → _)) (fun _ _ h ↦ h) ⋙
        ComposableArrows.mk₁ (d.arrow h₀)) := by
  have H (i) (b) (hi : d.cut i = b) : d.obj b i = (Monotone.functor
      (f := (ULift.down : ULift.{v} (Fin 2) → _)) (fun _ _ h ↦ h) ⋙
        ComposableArrows.mk₁ (d.arrow h₀)).obj i := by
    obtain ⟨i⟩ := i
    match i with
    | 0 =>
      obtain rfl : b = false := hi.symm.trans h₀
      rfl
    | 1 =>
      obtain rfl : b = true := hi.symm.trans h₁
      rfl
  refine SimplicialThickening.functor_ext_of_two (fun i ↦ H _ _ rfl) ?_
  suffices h : ∀ (b b') (hi : d.cut ⟨0⟩ = b) (hj : d.cut ⟨1⟩ = b'),
      d.map ⟨0⟩ ⟨1⟩ b b' hi hj ≫ eqToHom (by rw [H _ b hi, H _ b' hj]; rfl) =
        (SimplicialThickening.ofFunctor (Monotone.functor
          (f := (ULift.down : ULift.{v} (Fin 2) → _)) (fun _ _ h ↦ h) ⋙
            ComposableArrows.mk₁ (d.arrow h₀))).map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩ by
    exact h _ _ rfl rfl
  intro b b' hi hj
  obtain rfl : b = false := hi.symm.trans h₀
  obtain rfl : b' = true := hj.symm.trans h₁
  refine (Category.comp_id _).trans ?_
  ext q s
  let s' : ComposableArrows (SimplicialThickening.Path (⟨0⟩ : ULift.{v} (Fin 2)) ⟨1⟩) q.unop.len :=
    s
  let y : (nerve (TopSet (⟨1⟩ : ULift.{v} (Fin 2)))) _⦋0⦌ :=
    nerveEquiv.symm ⟨{⟨1⟩}, rfl, fun _ hk ↦ hk.le⟩
  have h : (nerveMap (d.tail h₁)).app q s = (nerve _).map (SimplexCategory.const q.unop ⦋0⦌ 0).op
      y := by
    refine nerve.ext_of_isThin (C := TopSet (⟨1⟩ : ULift.{v} (Fin 2))) (funext fun t ↦
      Subtype.ext (Set.ext fun k ↦ ?_))
    change (k ∈ (s'.obj t).I ∧ d.cut k = true) ↔ k = ⟨1⟩
    obtain ⟨k⟩ := k
    match k with
    | 0 => simp [h₀]
    | 1 => simpa [h₁] using (s'.obj t).right
  refine (congrArg (((d.point ⟨0⟩ h₀).app ⟨1⟩).app q) h).trans ?_
  refine (NatTrans.naturality_apply ((d.point ⟨0⟩ h₀).app ⟨1⟩) _ y).trans ?_
  rfl

end CutData

end CopresheafDiagram

end CategoryTheory
