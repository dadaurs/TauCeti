/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Comma
public import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence
import TauCeti.AlgebraicTopology.Quasicategory.Comma.FullyFaithful
import TauCeti.AlgebraicTopology.SimplicialSet.Join.StrictSegal
import TauCeti.AlgebraicTopology.SimplicialSet.StrictSegal
import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.Coproduct

/-!
# Undercategories of a fibre over a strict Segal simplicial set

Let `p : X ⟶ S` be a map to the nerve of a category, or any strict Segal simplicial set, let
`f : A ⟶ X` be a map with values in the fibre over `c`, and let `y` be a vertex of `X`. The comma
simplicial set `A ×_X X_{y/}` is the disjoint union, over the edges `e : p y ⟶ c` of `S`, of the
comma simplicial sets formed in the pullback of `X` along `e : Δ[1] ⟶ S`. This is the decomposition
of the mapping spaces of `X` by the mapping sets of `S`. Hence a map over `X` between two such
simplicial sets `A` induces a weak homotopy equivalence of comma simplicial sets if it does so in
the pullback along each edge `e`.

## Main results

* `SSet.comma.isWeakHomotopyEquivalence_map_of_forall_edge`: the reduction to the pullbacks along
  edges.
-/

public section

universe u

open CategoryTheory Limits Simplicial Opposite

namespace SSet.comma

variable {A A' E X S V W : SSet.{u}}

section cone

variable {i : A ⟶ X} {y : X _⦋0⦌}

/-- The map `Δ[0] ⋆ V ⟶ X` given by a map to a comma simplicial set. -/
private noncomputable def homCone (b : V ⟶ comma i y) : join Δ[0] V ⟶ X :=
  (coslice.homEquiv (b ≫ toCoslice i y)).val

private lemma inl_homCone (b : V ⟶ comma i y) : join.inl _ _ ≫ homCone b = const y :=
  (coslice.homEquiv (b ≫ toCoslice i y)).property

private lemma inr_homCone (b : V ⟶ comma i y) : join.inr _ _ ≫ homCone b = b ≫ π i y ≫ i := by
  rw [homCone, ← coslice.comp_π, Category.assoc, (isPullback i y).w]

private lemma homCone_comp (j : W ⟶ V) (b : V ⟶ comma i y) :
    homCone (j ≫ b) = join.map (𝟙 _) j ≫ homCone b := by
  rw [homCone, homCone, Category.assoc, coslice.homEquiv_comp_coe]

private lemma hom_ext_homCone {b b' : V ⟶ comma i y} (h : b ≫ π i y = b' ≫ π i y)
    (h' : homCone b = homCone b') : b = b' :=
  (isPullback i y).hom_ext h (coslice.hom_ext h')

private lemma exists_homCone_eq (a : V ⟶ A) (k : join Δ[0] V ⟶ X) (h : join.inl _ _ ≫ k = const y)
    (h' : join.inr _ _ ≫ k = a ≫ i) : ∃ b : V ⟶ comma i y, b ≫ π i y = a ∧ homCone b = k := by
  refine ⟨(isPullback i y).lift a (coslice.homEquiv.symm ⟨k, h⟩) ?_, ?_, ?_⟩
  · rw [coslice.comp_π, Equiv.apply_symm_apply, h']
  · exact (isPullback i y).lift_fst _ _ _
  · rw [homCone, (isPullback i y).lift_snd, Equiv.apply_symm_apply]

private lemma homCone_comp_map {i' : A' ⟶ X} (a : A' ⟶ A) (h : a ≫ i = i') (b : V ⟶ comma i' y) :
    homCone (b ≫ map a h) = homCone b := by
  rw [homCone, homCone, Category.assoc, map_toCoslice]

private lemma exists_comparison {j : A ⟶ E} {z : E _⦋0⦌} (g : E ⟶ X) (h : j ≫ g = i)
    (hz : g.app _ z = y) : ∃ t : comma j z ⟶ comma i y, t ≫ π i y = π j z ∧
      ∀ {V : SSet.{u}} (b : V ⟶ comma j z), homCone (b ≫ t) = homCone b ≫ g := by
  subst h hz
  refine ⟨postcomp j g z, postcomp_π _ _ _, fun b ↦ ?_⟩
  rw [homCone, Category.assoc, postcomp_toCoslice, ← Category.assoc,
    coslice.homEquiv_comp_map_id_coe,
    homCone]

end cone

variable {p : X ⟶ S} {c : S _⦋0⦌} {y : X _⦋0⦌}

/-- A projection `Δ[0] ⋆ Δ[n] ⟶ Δ[1]` detects equality of edges. -/
private lemma edge_eq_of_π_comp_eq {s t : S _⦋0⦌} {e e' : Edge s t} {n : ℕ}
    (h : join.π Δ[0] Δ[n] ≫ yonedaEquiv.symm e.edge = join.π _ _ ≫ yonedaEquiv.symm e'.edge) :
    e = e' := by
  have h' := congrArg (join.map (𝟙 Δ[0]) (const (stdSimplex.obj₀Equiv.symm 0) : Δ[0] ⟶ Δ[n]) ≫ ·) h
  simp only [join.map_π_assoc] at h'
  rw [← join.stdSimplexIso_zero_zero_hom, cancel_epi] at h'
  exact Edge.ext (yonedaEquiv.symm.injective h')

section member

variable (e : Edge (p.app _ y) c)

/-- The vertex over `0` of the pullback along `e` given by `y`. -/
private noncomputable def vertexMap : Δ[0] ⟶ pullback p (yonedaEquiv.symm e.edge) :=
  pullback.lift (const y) (const (stdSimplex.obj₀Equiv.symm 0)) (by
    rw [const_comp, const_comp]
    exact congrArg const e.yonedaEquiv_symm_edge_app_zero.symm)

/-- The lift to the pullback along `e` of a map to the fibre over the target of `e`. -/
private noncomputable def liftMap (i : A ⟶ X) (hi : i ≫ p = const c) :
    A ⟶ pullback p (yonedaEquiv.symm e.edge) :=
  pullback.lift i (const (stdSimplex.obj₀Equiv.symm 1)) (by
    rw [hi, const_comp]
    exact congrArg const e.yonedaEquiv_symm_edge_app_one.symm)

private lemma liftMap_fst (i : A ⟶ X) (hi : i ≫ p = const c) :
    liftMap e i hi ≫ pullback.fst _ _ = i :=
  pullback.lift_fst _ _ _

private lemma liftMap_snd (i : A ⟶ X) (hi : i ≫ p = const c) :
    liftMap e i hi ≫ pullback.snd _ _ = const (stdSimplex.obj₀Equiv.symm 1) :=
  pullback.lift_snd _ _ _

private lemma vertexMap_fst : (pullback.fst p _).app _ (yonedaEquiv (vertexMap e)) = y := by
  rw [← yonedaEquiv_comp, vertexMap, pullback.lift_fst, yonedaEquiv_const]

private lemma homCone_comp_snd {i : A ⟶ X} {hi : i ≫ p = const c}
    (b : V ⟶ comma (liftMap e i hi) (yonedaEquiv (vertexMap e))) :
    homCone b ≫ pullback.snd _ _ = join.π _ _ := by
  apply join.hom_ext_stdSimplex
  · rw [reassoc_of% inl_homCone b, const_comp, ← yonedaEquiv_comp, vertexMap, pullback.lift_snd,
      yonedaEquiv_const, join.inl_π]
    rfl
  · rw [reassoc_of% inr_homCone b, liftMap_snd, comp_const, comp_const, join.inr_π]
    rfl

end member

variable [S.IsStrictSegal]

private lemma isDisjointCover {i : A ⟶ X} (hi : i ≫ p = const c)
    (t : ∀ e : Edge (p.app _ y) c,
      comma (liftMap e i hi) (yonedaEquiv (vertexMap e)) ⟶ comma i y)
    (ht : ∀ e, t e ≫ π i y = π _ _)
    (ht' : ∀ e {V : SSet.{u}} (b : V ⟶ comma (liftMap e i hi) (yonedaEquiv (vertexMap e))),
      homCone (b ≫ t e) = homCone b ≫ pullback.fst _ _) : IsDisjointCover t where
  bijective n := by
    induction n using Opposite.rec with | _ n
    induction n using SimplexCategory.rec with | _ n
    have hp (e) {V : SSet.{u}} (b : V ⟶ comma (liftMap e i hi) (yonedaEquiv (vertexMap e))) :
        homCone (b ≫ t e) ≫ p = join.π _ _ ≫ yonedaEquiv.symm e.edge := by
      rw [ht', Category.assoc, pullback.condition, reassoc_of% homCone_comp_snd e b]
    refine ⟨?_, fun x ↦ ?_⟩
    · rintro ⟨e, x⟩ ⟨e', x'⟩ h
      obtain ⟨b, rfl⟩ := yonedaEquiv.surjective x
      obtain ⟨b', rfl⟩ := yonedaEquiv.surjective x'
      have h : (t e).app _ (yonedaEquiv b) = (t e').app _ (yonedaEquiv b') := h
      rw [← yonedaEquiv_comp, ← yonedaEquiv_comp, EmbeddingLike.apply_eq_iff_eq] at h
      obtain rfl : e = e' := edge_eq_of_π_comp_eq ((hp e b).symm.trans (h ▸ hp e' b'))
      refine Sigma.ext rfl (heq_of_eq (congrArg yonedaEquiv (hom_ext_homCone ?_ ?_)))
      · rw [← ht e, reassoc_of% h]
      · apply pullback.hom_ext
        · rw [← ht', ← ht', h]
        · rw [homCone_comp_snd, homCone_comp_snd]
    · obtain ⟨b, rfl⟩ := yonedaEquiv.surjective x
      obtain ⟨e, he⟩ := join.exists_eq_π_comp (g := homCone b ≫ p) (c := p.app _ y) (c' := c)
        (by rw [reassoc_of% inl_homCone b, const_comp])
        (by rw [reassoc_of% inr_homCone b, hi, comp_const, comp_const])
      obtain ⟨b', hb, hb'⟩ :=
        exists_homCone_eq (i := liftMap e i hi) (y := yonedaEquiv (vertexMap e))
        (b ≫ π i y) (pullback.lift (homCone b) (join.π _ _) he)
        (by
          rw [← eq_const_yonedaEquiv, vertexMap]
          apply pullback.hom_ext
          · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, inl_homCone]
          · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, join.inl_π]
            rfl)
        (by
          apply pullback.hom_ext
          · rw [Category.assoc, pullback.lift_fst, Category.assoc, Category.assoc, liftMap_fst,
              inr_homCone]
          · rw [Category.assoc, pullback.lift_snd, Category.assoc, Category.assoc, liftMap_snd,
              join.inr_π, comp_const, comp_const]
            rfl)
      refine ⟨⟨e, yonedaEquiv b'⟩, ?_⟩
      change (t e).app _ (yonedaEquiv b') = _
      rw [← yonedaEquiv_comp]
      refine congrArg yonedaEquiv (hom_ext_homCone ?_ ?_)
      · rw [Category.assoc, ht, hb]
      · rw [ht', hb', pullback.lift_fst]

/-- **Reduction to the pullbacks along edges.** Let `p : X ⟶ S` be a map to a strict Segal
simplicial set, let `i : A ⟶ X` be a map with values in the fibre over `c`, and let `a : A' ⟶ A`.
Then `a` induces a weak homotopy equivalence `A' ×_X X_{y/} ⟶ A ×_X X_{y/}` if, for each edge
`e : p y ⟶ c`, it does so for the lifts of `i` and `y` to the pullback of `X` along `e`. -/
theorem isWeakHomotopyEquivalence_map_of_forall_edge {i : A ⟶ X} {i' : A' ⟶ X} (a : A' ⟶ A)
    (h : a ≫ i = i') (hi : i ≫ p = const c)
    (H : ∀ (e : Edge (p.app _ y) c) (E : SSet.{u}) (g : E ⟶ X) (r : E ⟶ Δ[1]) (j : A ⟶ E)
      (z : E _⦋0⦌), IsPullback g r p (yonedaEquiv.symm e.edge) → j ≫ g = i →
        j ≫ r = const (stdSimplex.obj₀Equiv.symm 1) → g.app _ z = y →
        r.app _ z = stdSimplex.obj₀Equiv.symm 0 →
          IsWeakHomotopyEquivalence (map (i := j) (b := z) a rfl)) :
    IsWeakHomotopyEquivalence (map (b := y) a h) := by
  have hi' : i' ≫ p = const c := by rw [← h, Category.assoc, hi, comp_const]
  have h₁ (e : Edge (p.app _ y) c) : a ≫ liftMap e i hi = liftMap e i' hi' := by
    apply pullback.hom_ext
    · rw [Category.assoc, liftMap_fst, liftMap_fst, h]
    · rw [Category.assoc, liftMap_snd, liftMap_snd, comp_const]
  have h₂ {E : SSet.{u}} {j : A ⟶ E} {j' : A' ⟶ E} (hj : a ≫ j = j') (z : E _⦋0⦌)
      (_ : IsWeakHomotopyEquivalence (map (i := j) (b := z) a rfl)) :
      IsWeakHomotopyEquivalence (map (b := z) a hj) := by
    subst hj
    assumption
  choose t ht ht' using fun e : Edge (p.app _ y) c ↦
    exists_comparison (pullback.fst p (yonedaEquiv.symm e.edge))
      (liftMap_fst e i hi) (vertexMap_fst e)
  choose s hs hs' using fun e : Edge (p.app _ y) c ↦
    exists_comparison (pullback.fst p (yonedaEquiv.symm e.edge))
      (liftMap_fst e i' hi') (vertexMap_fst e)
  refine (isDisjointCover hi t ht ht').isWeakHomotopyEquivalence (isDisjointCover hi' s hs hs')
    (f' := fun e ↦ map a (h₁ e)) (fun e ↦ ?_) fun e ↦ ?_
  · apply hom_ext_homCone
    · rw [Category.assoc, map_π, reassoc_of% hs e, Category.assoc, ht, map_π]
    · rw [homCone_comp_map, ht', ← Category.id_comp (s e), hs', ← Category.id_comp (map a (h₁ e)),
        homCone_comp_map]
  · have := H e _ (pullback.fst p (yonedaEquiv.symm e.edge)) (pullback.snd _ _) (liftMap e i hi)
      (yonedaEquiv (vertexMap e)) (.of_hasPullback _ _) (liftMap_fst e i hi)
      (liftMap_snd e i hi) (vertexMap_fst e)
      (by rw [← yonedaEquiv_comp, vertexMap, pullback.lift_snd, yonedaEquiv_const])
    exact h₂ (h₁ e) _ this

end SSet.comma
