/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Tuple.Coordinate
public import Mathlib.AlgebraicTopology.SimplicialSet.Finite

/-!
# The coordinates of a cone of finite pointed sets

Let `b` be a cone of finite pointed sets over `K` and `x` an element other than the basepoint at the
cone point. The elements over `K` which are sent to `x` form a simplicial set over `K`, which is the
coordinate of `b` at `x` (`SSet.tuple.Coordinate.fiber`). If `K` is finite, so is this simplicial
set (`SSet.tuple.Coordinate.finite_fiber_shape`): a compatible choice of elements over a degenerate
simplex is constant along the degeneracy, so the elements of a family over a finite simplicial set
form a finite simplicial set (`SSet.elements.finite`).

## References

* J. Lurie, *Higher Algebra*, §2.4.3.
-/

@[expose] public section

universe u

open CategoryTheory Opposite Simplicial

namespace SSet

variable {K : SSet.{u}}

namespace elements

variable (b : K ⟶ finPointedOp.{u})

/-- Two vertices of a simplex which are identified by a degeneracy carry the same element. -/
lemma snd_eq_of_map {n m : SimplexCategoryᵒᵖ} (θ : m ⟶ n) (t : K.obj m)
    {x : Fin (n.unop.len + 1) → ℕ} (hx : IsSection (b.app n (K.map θ t)) x)
    {i j : Fin (n.unop.len + 1)} (h : i ≤ j)
    (hij : θ.unop.toOrderHom i = θ.unop.toOrderHom j) : x i = x j := by
  have e : b.app n (K.map θ t) = finPointedOp.map θ (b.app m t) :=
    ConcreteCategory.congr_hom (b.naturality θ) t
  rw [e] at hx
  have key {p q r : Fin (m.unop.len + 1)} (h₁ : p ≤ q) (h₂ : r ≤ q) (hpr : p = r) (a : ℕ) :
      finPointedOp.act (b.app m t) h₁ a = finPointedOp.act (b.app m t) h₂ a := by
    subst hpr
    rfl
  exact (hx h).1.symm.trans ((key (θ.unop.toOrderHom.monotone h) le_rfl hij _).trans
    (hx (le_refl j)).1)

/-- A simplex of the elements of a family over a degenerate simplex is degenerate. -/
lemma mem_degenerate {n : ℕ} (s : (elements b) _⦋n⦌) (hs : s.val.fst ∈ K.degenerate n) :
    s ∈ (elements b).degenerate n := by
  rw [mem_degenerate_iff] at hs ⊢
  obtain ⟨m, hm, f, hf, t, ht⟩ := hs
  have := isSplitEpi_of_epi f
  refine ⟨m, hm, f, hf, (elements b).map (section_ f).op s, ?_⟩
  have hx := s.property
  rw [← ht] at hx
  refine Subtype.ext (Prod.ext ?_ (funext fun i ↦ ?_))
  · change K.map f.op (K.map (section_ f).op s.val.fst) = s.val.fst
    rw [← ht, ← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp,
      Category.assoc, IsSplitEpi.id, Category.comp_id]
  · have h : f.toOrderHom ((section_ f).toOrderHom (f.toOrderHom i)) = f.toOrderHom i :=
      congrArg (fun g ↦ SimplexCategory.Hom.toOrderHom g (f.toOrderHom i)) (IsSplitEpi.id f)
    obtain h' | h' := le_total ((section_ f).toOrderHom (f.toOrderHom i)) i
    · exact snd_eq_of_map b f.op t hx h' h
    · exact (snd_eq_of_map b f.op t hx h' h.symm).symm

/-- The elements of a family of finite pointed sets over a finite simplicial set form a finite
simplicial set. -/
instance finite [K.Finite] : (elements b).Finite := by
  obtain ⟨d, hd⟩ := K.hasDimensionLT_of_finite
  have : (elements b).HasDimensionLT d :=
    ⟨fun n hn ↦ Set.eq_univ_of_forall fun s ↦ mem_degenerate b s
      (K.degenerate_eq_univ_of_hasDimensionLT d n hn ▸ Set.mem_univ _)⟩
  refine finite_of_hasDimensionLT _ d fun n _ ↦ ?_
  have : Finite ((elements b) _⦋n⦌) := by
    let N (s : K _⦋n⦌) (i : Fin (n + 1)) : ℕ :=
      ((show Fin (n + 1) ⥤ TauCeti.FinPointed.{u}ᵒᵖ from b.app _ s).obj i).unop.len + 1
    have hN (s : (elements b) _⦋n⦌) (i : Fin (n + 1)) : s.val.snd i < N s.val.fst i := by
      rw [← (s.property (le_refl i)).1]
      exact TauCeti.FinPointed.Hom.act_lt _ _
    refine Finite.of_injective (β := Σ s : K _⦋n⦌, ∀ i, Fin (N s i))
      (fun s ↦ ⟨s.val.fst, fun i ↦ ⟨s.val.snd i, hN s i⟩⟩) fun ⟨⟨s, x⟩, hs⟩ ⟨⟨t, y⟩, ht⟩ h ↦ ?_
    obtain rfl : s = t := congrArg Sigma.fst h
    refine Subtype.ext (Prod.ext rfl (funext fun i ↦ ?_))
    exact congrArg Fin.val (congrFun (eq_of_heq (Sigma.mk.inj h).2) i)
  infer_instance

end elements

namespace tuple

open finPointedOp

variable {b : join Δ[0] K ⟶ finPointedOp.{u}} {x : ℕ}

variable (b x) in
/-- The elements over the base of a cone of finite pointed sets which are sent to `x`. -/
def fiberElements : (elements (join.inr _ _ ≫ b)).Subcomplex where
  obj n := {s | ∀ i, edgeAct (b.app _ (join.mixed (stdSimplex.obj₀Equiv.symm 0)
    (K.map (SimplexCategory.const ⦋0⦌ n.unop i).op s.val.fst))) (s.val.snd i) = x}
  map {n m} θ s hs i := by
    refine .trans ?_ (hs (θ.unop.toOrderHom i))
    refine congrArg (fun k ↦ edgeAct (b.app _ (join.mixed _ k)) _) ?_
    exact map_const_map θ s.val.fst i

/-- The coordinate of a cone of finite pointed sets at an element `x` other than the basepoint: the
elements over the base which are sent to `x`. -/
noncomputable def Coordinate.fiber (hx : IsElement b x) : Coordinate b x where
  shape := fiberElements b x
  map := (fiberElements b x).ι ≫ SSet.elements.π _
  num v := SSet.elements.num v.val
  compatible :=
    { left := fun e ↦ by
        rw [join.inl_map_assoc, Category.id_comp]
        obtain rfl : e = stdSimplex.edge 0 0 0 le_rfl :=
          stdSimplex.ext _ _ fun j ↦ Subsingleton.elim (α := Fin 1) _ _
        exact hx
      right := fun e ↦ by
        rw [join.inr_map_assoc]
        exact SSet.elements.num_edge e.val
      mixed := fun p l ↦ by
        obtain rfl : p = stdSimplex.obj₀Equiv.symm 0 :=
          stdSimplex.ext _ _ fun j ↦ Subsingleton.elim (α := Fin 1) _ _
        rw [NatTrans.comp_app, ConcreteCategory.comp_apply, join.map_mixed]
        refine .trans ?_ (l.property 0)
        refine congrArg (fun k ↦ edgeAct (b.app _ (join.mixed _ k)) _) ?_
        rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ _) (𝟙 _), op_id]
        exact (ConcreteCategory.congr_hom (K.map_id _) _).symm }
  existsUnique {Z} r z hz hr := by
    let r' : Z ⟶ SSet.elements (join.inr _ _ ≫ b) := SSet.elements.lift r z hz
    have hr' : Subcomplex.range r' ≤ fiberElements b x := by
      rintro n _ ⟨s, rfl⟩ i
      refine .trans ?_ (hr (stdSimplex.obj₀Equiv.symm 0)
        (Z.map (SimplexCategory.const ⦋0⦌ n.unop i).op s))
      refine congrArg (fun k ↦ edgeAct (b.app _ (join.mixed _ k)) _) ?_
      exact (ConcreteCategory.congr_hom (r.naturality _) s).symm
    refine ⟨(Subcomplex.lift r' hr' : Z ⟶ fiberElements b x),
      ⟨rfl, fun v ↦ SSet.elements.num_lift_app r z hz v⟩, fun t ht ↦ ?_⟩
    rw [← cancel_mono (fiberElements b x).ι]
    exact SSet.elements.hom_ext ht.1 fun v ↦
      (ht.2 v).trans (SSet.elements.num_lift_app r z hz v).symm

/-- The coordinates of a cone over a finite simplicial set are finite. -/
instance Coordinate.finite_fiber_shape [K.Finite] (hx : IsElement b x) :
    (Coordinate.fiber hx).shape.Finite :=
  inferInstanceAs (fiberElements b x : SSet).Finite

end tuple

end SSet
