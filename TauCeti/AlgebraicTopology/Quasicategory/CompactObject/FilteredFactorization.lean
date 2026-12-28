/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CardinalSmallColimit
public import TauCeti.AlgebraicTopology.Quasicategory.HomotopyCategory
public import TauCeti.AlgebraicTopology.Quasicategory.Limit.InterleavedSequence
public import TauCeti.AlgebraicTopology.SimplicialSet.CardinalFiltered
public import TauCeti.AlgebraicTopology.SimplicialSet.Comma
public import TauCeti.AlgebraicTopology.SimplicialSet.WeaklyContractible
import TauCeti.AlgebraicTopology.Quasicategory.CardinalFiltered.WeaklyContractible
import TauCeti.AlgebraicTopology.Quasicategory.Comma.Edge
import TauCeti.AlgebraicTopology.SimplicialSet.CardinalFiltered.Coslice

/-!
# Improving objects along sequences

Let `Y` be a quasicategory, `P` a class of objects of `Y`, and `T r : Y ⟶ Z r` a small family of
functors with classes `Q r` of objects of `Z r`, all closed under colimits of sequences. Suppose
that every `c` in `P` has a map `c ⟶ c'` in `P` such that `T r c ⟶ T r c'` factors through an
object of `Q r`. Then every `c` in `P` has a map `c ⟶ c'` in `P` such that `T r c'` is in `Q r` for
all `r`: iterate, and take the colimit of the resulting sequence
(`SSet.exists_edge_forall_of_factorization`).

The factorizations are found with filtered diagrams
(`SSet.exists_factorization_of_isCardinalFiltered`). This is the argument which shows that limits of
accessible categories are accessible.

## References

* J. Lurie, *Higher Topos Theory*, Proposition 5.4.6.6.
-/

public section

universe w u

open CategoryTheory Simplicial

namespace SSet

open HomotopyCategory

private lemma homMk_map_comp_homMk_map {X Y : SSet.{u}} [Quasicategory X] (T : X ⟶ Y)
    {x y z : X _⦋0⦌} {e : Edge x y} {f : Edge y z} {g : Edge x z}
    (h : homMk e ≫ homMk f = homMk g) :
    homMk (e.map T) ≫ homMk (f.map T) = homMk (g.map T) :=
  homMk_comp_homMk (((homMk_comp_homMk_eq_iff _ _ _).1 h).some.map T)

/-- Let `p : J ⟶ Y` be a `κ`-filtered diagram and `T : Y ⟶ Z` a functor. Suppose that `c` maps to an
object of the diagram `p`, that `q` maps to an object of the diagram `p ≫ T`, and that the maps from
`T c` to the diagram `p ≫ T` form a weakly contractible simplicial set. Then for every map
`f : T c ⟶ q` there is a map from `c` to an object `c'` of the diagram such that `T c ⟶ T c'`
factors through `f`. -/
theorem exists_factorization_of_isCardinalFiltered {κ : Cardinal.{w}} [Fact κ.IsRegular]
    {J Y Z : SSet.{u}} [Quasicategory Y] [Quasicategory Z] [J.IsCardinalFiltered κ] {p : J ⟶ Y}
    {T : Y ⟶ Z} {c : Y _⦋0⦌} {q : Z _⦋0⦌} (hc : (comma p c).Nonempty)
    (hq : (comma (p ≫ T) q).Nonempty) (hc' : IsWeaklyContractible (comma (p ≫ T) (T.app _ c)))
    (f : Edge (T.app _ c) q) :
    ∃ (j : J _⦋0⦌) (e : Edge c (p.app _ j)) (g : Edge q (T.app _ (p.app _ j))),
      Nonempty (Edge.CompStruct f g (e.map T)) := by
  have := IsCardinalFiltered.of_le J (Fact.out : κ.IsRegular).aleph0_le
  have hV := LeftFibration.isCardinalFiltered_aleph0.{w} (comma.π (p ≫ T) (T.app _ c))
  obtain ⟨j₀, ⟨e₀⟩⟩ := comma.nonempty_iff.1 hc
  obtain ⟨j₁, ⟨g₁⟩⟩ := comma.nonempty_iff.1 hq
  obtain ⟨h₁, hh₁⟩ := homMk_surjective (homMk f ≫ homMk g₁)
  -- The maps from `T c` through `c` and through `q`, as objects of a filtered simplicial set.
  obtain ⟨v₀, rfl, hv₀⟩ := comma.exists_leg_edge_eq (i := p ≫ T) j₀ (e₀.map T)
  obtain ⟨v₁, rfl, hv₁⟩ := comma.exists_leg_edge_eq (i := p ≫ T) j₁ h₁
  replace hv₀ : comma.leg v₀ = e₀.map T := Edge.ext hv₀
  replace hv₁ : comma.leg v₁ = h₁ := Edge.ext hv₁
  obtain ⟨v, hv⟩ := IsCardinalFiltered.exists_edge (κ := Cardinal.aleph0.{w})
    (hasCardinalLT_of_finite (ULift.{u} Bool) _ le_rfl)
    fun b ↦ cond b.down v₀ v₁
  let j := (comma.π (p ≫ T) (T.app _ c)).app _ v
  obtain ⟨m₀, hm₀⟩ := comma.nonempty_edge_iff.1 (hv ⟨true⟩)
  obtain ⟨m₁, hm₁⟩ := comma.nonempty_edge_iff.1 (hv ⟨false⟩)
  obtain ⟨e, he⟩ := homMk_surjective (homMk e₀ ≫ homMk (m₀.map p))
  obtain ⟨g, hg⟩ := homMk_surjective (homMk g₁ ≫ homMk ((m₁.map p).map T))
  refine ⟨j, e, g, (homMk_comp_homMk_eq_iff _ _ _).1 ?_⟩
  replace hm₀ : homMk (e₀.map T) ≫ homMk (m₀.map (p ≫ T)) = homMk (comma.leg v) := hv₀ ▸ hm₀
  replace hm₁ : homMk h₁ ≫ homMk (m₁.map (p ≫ T)) = homMk (comma.leg v) := hv₁ ▸ hm₁
  rw [hg, ← Category.assoc, ← hh₁, ← homMk_map_comp_homMk_map T he.symm]
  exact hm₁.trans hm₀.symm

/-- Let `T r : Y ⟶ Z r` be a family of functors with classes `Q r` of objects of `Z r`, and `P` a
class of objects of `Y`. Suppose that
* families of maps `c ⟶ d r` in `P` have a common extension `c ⟶ c'` in `P`;
* for each `r`, every `c` in `P` has a map `c ⟶ c'` in `P` such that `T r c ⟶ T r c'` factors
  through an object of `Q r`;
* every sequence in `P` has a cocone with vertex in `P` whose images are colimits for all `T r`;
* `Q r` is closed under colimits of sequences.
Then every `c` in `P` has a map `c ⟶ c'` in `P` such that `T r c'` belongs to `Q r` for all `r`. -/
theorem exists_edge_forall_of_factorization {ι : Type*} {Y : SSet.{u}} {Z : ι → SSet.{u}}
    [Quasicategory Y] [∀ r, Quasicategory (Z r)] (T : ∀ r, Y ⟶ Z r) (P : Y _⦋0⦌ → Prop)
    (Q : ∀ r, Z r _⦋0⦌ → Prop)
    (hP : ∀ c, P c → ∀ (d : ι → Y _⦋0⦌) (e : ∀ r, Edge c (d r)), (∀ r, P (d r)) →
      ∃ (c' : Y _⦋0⦌) (e' : Edge c c') (m : ∀ r, Edge (d r) c'), P c' ∧
        ∀ r, homMk (e r) ≫ homMk (m r) = homMk e')
    (hPQ : ∀ r c, P c → ∃ (c' : Y _⦋0⦌) (e : Edge c c') (q : Z r _⦋0⦌) (f : Edge ((T r).app _ c) q)
      (g : Edge q ((T r).app _ c')), P c' ∧ Q r q ∧ Nonempty (Edge.CompStruct f g (e.map (T r))))
    (hPs : ∀ s : infiniteSpine ⟶ Y, (∀ k, P (s.app _ k)) → ∃ a,
      P ((coslice.π s).app _ a) ∧ ∀ r, coslice.IsColimit (s ≫ T r)
        ((coslice.map (𝟙 _) (T r) (Category.id_comp _)).app _ a))
    (hQs : ∀ r (s : infiniteSpine ⟶ Z r), (∀ k, Q r (s.app _ k)) → ∀ a, coslice.IsColimit s a →
      Q r ((coslice.π s).app _ a))
    (c : Y _⦋0⦌) (hc : P c) :
    ∃ c' : Y _⦋0⦌, P c' ∧ Nonempty (Edge c c') ∧ ∀ r, Q r ((T r).app _ c') := by
  -- One step for all `r`.
  have step (c : {c // P c}) : ∃ (c' : {c // P c}) (e : Edge c.val c'.val), ∀ r,
      ∃ (q : Z r _⦋0⦌) (f : Edge ((T r).app _ c.val) q) (g : Edge q ((T r).app _ c'.val)),
        Q r q ∧ Nonempty (Edge.CompStruct f g (e.map (T r))) := by
    choose d e q f g hd hq h using fun r ↦ hPQ r c.val c.property
    obtain ⟨c', e', m, hc', hm⟩ := hP _ c.property d e hd
    refine ⟨⟨c', hc'⟩, e', fun r ↦ ?_⟩
    obtain ⟨g', hg'⟩ := homMk_surjective (homMk (g r) ≫ homMk ((m r).map (T r)))
    refine ⟨q r, f r, g', hq r, (homMk_comp_homMk_eq_iff _ _ _).1 ?_⟩
    rw [hg', ← Category.assoc, (homMk_comp_homMk_eq_iff _ _ _).2 (h r)]
    exact homMk_map_comp_homMk_map (T r) (hm r)
  choose next e q f g hq h using step
  let x (n : ℕ) : {c // P c} := Nat.rec ⟨c, hc⟩ (fun _ ↦ next) n
  let E (n : ℕ) : Edge (x n).val (x (n + 1)).val := e (x n)
  obtain ⟨a, haP, haT⟩ := hPs (infiniteSpine.ofEdges E) fun k ↦ by
    obtain ⟨n, hn⟩ := infiniteSpine.exists_ofEdges_app_eq E k
    rw [hn]
    exact (x n).property
  refine ⟨_, haP, ⟨?_⟩, fun r ↦ ?_⟩
  · exact (coslice.leg a infiniteSpine.initialVertex).ofEq
      (infiniteSpine.ofEdges_app_initialVertex E) rfl
  · have key {s : infiniteSpine ⟶ Z r} (hs : s = infiniteSpine.ofEdges fun n ↦ (E n).map (T r))
        {b : (coslice s) _⦋0⦌} (hb : coslice.IsColimit s b) : Q r ((coslice.π s).app _ b) := by
      subst hs
      obtain ⟨E', b', hb', h'⟩ := infiniteSpine.exists_isColimit_of_factorization
        (fun n ↦ (E n).map (T r)) (fun n ↦ f (x n) r) (fun n ↦ g (x n) r) (fun n ↦ h (x n) r) hb
      rw [← h']
      refine hQs r _ (fun k ↦ ?_) _ hb'
      obtain ⟨n, hn⟩ := infiniteSpine.exists_ofEdges_app_eq E' k
      rw [hn]
      exact hq (x n) r
    have h' := key (infiniteSpine.ofEdges_comp E (T r)) (haT r)
    rwa [← NatTrans.comp_app_apply, coslice.map_π, NatTrans.comp_app_apply] at h'

end SSet

end
