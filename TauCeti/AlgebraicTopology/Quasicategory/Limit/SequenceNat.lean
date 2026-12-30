/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Final
public import TauCeti.AlgebraicTopology.Quasicategory.Limit.ColimitCoconeUniqueness
public import TauCeti.AlgebraicTopology.SimplicialSet.CardinalFiltered
public import TauCeti.AlgebraicTopology.SimplicialSet.InfiniteSpine
public import TauCeti.AlgebraicTopology.SimplicialSet.WeaklyContractible
import TauCeti.AlgebraicTopology.Quasicategory.Comma
import TauCeti.AlgebraicTopology.Quasicategory.Final.Colimit
import TauCeti.AlgebraicTopology.Quasicategory.Limit.SplitCoequalizer
import TauCeti.AlgebraicTopology.Quasicategory.EquivalenceFrom
import TauCeti.AlgebraicTopology.Quasicategory.Limit.InterleavedSequence
import TauCeti.AlgebraicTopology.Quasicategory.Slice
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.InfiniteSpine
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.Join
import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Coslice

/-!
# Sequences and functors on the natural numbers

A sequence of composable edges in a simplicial set `Y` is a map from the infinite spine to `Y`. The
infinite spine is contained in the nerve of the natural numbers. We show that every sequence in a
quasicategory extends to this nerve, and that the inclusion is final. So colimits of sequences are
colimits over the filtered quasicategory `ℕ`.

## Main definitions

* `SSet.infiniteSpine.toNat`: the inclusion of the infinite spine in the nerve of `ℕ`.

## Main results

* `SSet.infiniteSpine.exists_toNat_comp_eq`: sequences in a quasicategory extend to `ℕ`.
* `SSet.infiniteSpine.isFinal_toNat`: the inclusion is final.
* `SSet.IsColimitCocone.comp_of_isFinal`: a functor which preserves the colimit of a diagram
  preserves the colimits of its restrictions along final maps.

## References

* J. Lurie, *Higher Topos Theory*, §4.4.2.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite

universe w u

namespace SSet

namespace infiniteSpine

variable {Y : SSet.{u}}

/-- The inclusion of the last vertex. -/
private noncomputable def last (n : ℕ) : (Δ[0] : SSet.{u}) ⟶ Δ[n] :=
  SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last _))

private lemma rightAnodyneExtensions_const_last (n : ℕ) : rightAnodyneExtensions.{u}
    (last n) := by
  cases n with
  | zero =>
    have : SimplexCategory.const ⦋0⦌ ⦋0⦌ (Fin.last _) = 𝟙 _ := Subsingleton.elim _ _
    rw [last, this]
    exact MorphismProperty.of_isIso _ _
  | succ n => exact rightAnodyneExtensions_last n

/-- A simplex with an edge out of its last vertex extends to a simplex. -/
private lemma exists_stdSimplex_succ [Y.Quasicategory] {n : ℕ} (f : Δ[n] ⟶ Y)
    (e : join (Δ[0] : SSet.{u}) Δ[0] ⟶ Y) (h : join.inl _ _ ≫ e =
      last n ≫ f) :
    ∃ g : join (Δ[n] : SSet.{u}) Δ[0] ⟶ Y, join.inl _ _ ≫ g = f ∧
      join.map (last n) (𝟙 _) ≫ g = e := by
  let w : Δ[0] ⟶ slice (join.inr _ _ ≫ e) := slice.homEquiv.symm ⟨e, rfl⟩
  have sq : CommSq w (last n)
      (slice.π (join.inr _ _ ≫ e)) f := ⟨by
    rw [slice.comp_π, Equiv.apply_symm_apply, h]⟩
  have := (rightAnodyneExtensions_const_last.{u} n).hasLiftingProperty (slice.π (join.inr _ _ ≫ e))
  refine ⟨(slice.homEquiv sq.lift).val, ?_, ?_⟩
  · rw [← slice.comp_π, sq.fac_right]
  · have := congrArg (fun k ↦ (slice.homEquiv k).val) sq.fac_left
    simpa only [slice.homEquiv_comp_coe, w, Equiv.apply_symm_apply] using this

/-- The first `n + 1` natural numbers. -/
private def chain (n : ℕ) : Δ[n] ⟶ nerve (ULift.{u} ℕ) :=
  nerve.homOfVertex (fun v ↦ ULift.up (v 0).val) fun x y e ↦ by
    have h := (stdSimplex.objEquiv e.edge).toOrderHom.monotone (Fin.zero_le 1)
    have hx := e.src_eq
    have hy := e.tgt_eq
    replace hx := congrArg (fun v : Δ[n] _⦋0⦌ ↦ (v 0).val) hx
    replace hy := congrArg (fun v : Δ[n] _⦋0⦌ ↦ (v 0).val) hy
    exact ULift.up_le.2 ((hx.symm.trans_le h).trans_eq hy)

private lemma chain_app_obj (n : ℕ) {m : ℕ} (x : (Δ[n] : SSet.{u}) _⦋m⦌) (i : Fin (m + 1)) :
    (((chain.{u} n).app _ x).obj i).down = (x i).val :=
  congrArg ULift.down (nerve.homOfVertex_app_obj ..)

private lemma nerveEquiv_chain_app (n : ℕ) (v : (Δ[n] : SSet.{u}) _⦋0⦌) :
    (nerveEquiv ((chain.{u} n).app _ v)).down = (v 0).val :=
  congrArg ULift.down (nerve.nerveEquiv_homOfVertex_app ..)

private lemma inl_chain (n : ℕ) :
    join.inl _ _ ≫ (join.stdSimplexIso n 0).hom ≫ chain.{u} (n + 1) = chain n := by
  refine nerve.hom_ext_of_preorder fun x ↦ ULift.down_injective ?_
  rw [nerveEquiv_chain_app, ← Category.assoc, comp_app, ConcreteCategory.comp_apply,
    nerveEquiv_chain_app]
  have h := join.val_yonedaEquiv_comp_inl_comp_stdSimplexIso_hom (n := n) (m := 0)
    (yonedaEquiv.symm x) 0
  rwa [yonedaEquiv_symm_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h

private lemma chain_app_injective (n : ℕ) (m : SimplexCategoryᵒᵖ) :
    Function.Injective ((chain.{u} n).app m) := fun a b h ↦ by
  induction m using Opposite.rec with | op m =>
  induction m using SimplexCategory.rec with | mk m =>
  refine stdSimplex.ext _ _ fun i ↦ Fin.ext ?_
  exact (chain_app_obj n a i).symm.trans
    ((congrArg (fun F ↦ ULift.down (Functor.obj F i)) h).trans (chain_app_obj n b i))

private instance (n : ℕ) : Mono (chain.{u} n) :=
  have := fun m ↦ (mono_iff_injective _).2 (chain_app_injective.{u} n m)
  NatTrans.mono_of_mono_app _

private lemma mem_range_chain {m : ℕ} (x : (nerve (ULift.{u} ℕ)) _⦋m⦌) :
    x ∈ (Subcomplex.range (chain.{u} (x.obj (Fin.last m)).down)).obj _ := by
  let y : Δ[(x.obj (Fin.last m)).down] _⦋m⦌ := stdSimplex.objEquiv.symm (SimplexCategory.mkHom
    ⟨fun i ↦ ⟨(x.obj i).down, Nat.lt_succ_of_le (x.map (homOfLE (Fin.le_last i))).le⟩,
      fun i j hij ↦ (x.map (homOfLE hij)).le⟩)
  exact ⟨y, CategoryTheory.Functor.ext (fun i ↦ ULift.down_injective (chain_app_obj _ y i))
    fun _ _ _ ↦ Subsingleton.elim _ _⟩

private lemma inr_comp_stdSimplexIso_hom (n : ℕ) :
    join.inr Δ[n] Δ[0] ≫ (join.stdSimplexIso n 0).hom = last.{u} (n + 1) := by
  apply yonedaEquiv.injective
  refine stdSimplex.ext _ _ fun t ↦ ?_
  refine (join.yonedaEquiv_inr_comp_stdSimplexIso_hom (n := n) (m := 0) t).trans ?_
  rw [last, stdSimplex.yonedaEquiv_map_apply]
  fin_cases t
  rfl

/-- The infinite spine as the subcomplex of the nerve of the natural numbers generated by the edges
`n ⟶ n + 1`. -/
noncomputable def toNat : infiniteSpine.{u} ⟶ nerve (ULift.{u} ℕ) :=
  desc (fun n ↦ join.map (last n) (𝟙 _) ≫ (join.stdSimplexIso n 0).hom ≫ chain (n + 1)) fun n ↦ by
    rw [join.inr_map_assoc, Category.id_comp, reassoc_of% (inr_comp_stdSimplexIso_hom.{u} n),
      join.inl_map_assoc, inl_chain]

private lemma edge_toNat (n : ℕ) : edge.{u} n ≫ toNat =
    join.map (last n) (𝟙 _) ≫ (join.stdSimplexIso n 0).hom ≫ chain (n + 1) :=
  edge_desc _ _ _

/-- Every sequence in a quasicategory extends to a functor on the natural numbers. -/
theorem exists_toNat_comp_eq [Y.Quasicategory] (D : infiniteSpine.{u} ⟶ Y) :
    ∃ F : nerve (ULift.{u} ℕ) ⟶ Y, toNat ≫ F = D := by
  let S (n : ℕ) := {f : (Δ[n] : SSet.{u}) ⟶ Y // join.inl _ _ ≫ edge n ≫ D = last n ≫ f}
  have H (n : ℕ) (f : S n) : ∃ g : S (n + 1),
      (join.inl _ _ ≫ (join.stdSimplexIso n 0).hom) ≫ g.val = f.val ∧
      join.map (last n) (𝟙 _) ≫ (join.stdSimplexIso n 0).hom ≫ g.val = edge n ≫ D := by
    obtain ⟨g, hg, hg'⟩ := exists_stdSimplex_succ f.val _ f.property
    refine ⟨⟨(join.stdSimplexIso n 0).inv ≫ g, ?_⟩, ?_, ?_⟩
    · rw [← inr_edge_assoc, ← hg', join.inr_map_assoc, Category.id_comp,
        ← inr_comp_stdSimplexIso_hom, Category.assoc, Iso.hom_inv_id_assoc]
    · simpa using hg
    · simpa using hg'
  choose next h₁ h₂ using H
  let f₀ : S 0 := ⟨join.inl _ _ ≫ edge 0 ≫ D, by
    have : last.{u} 0 = 𝟙 _ := stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [this, Category.id_comp]⟩
  let f (n : ℕ) : S n := Nat.rec f₀ next n
  have hf (n : ℕ) : (join.inl _ _ ≫ (join.stdSimplexIso n 0).hom) ≫ (f (n + 1)).val =
    (f n).val := h₁ n (f n)
  let A : ℕ →o (nerve (ULift.{u} ℕ)).Subcomplex := OrderHom.mk
    (fun n ↦ Subcomplex.range (chain n)) <| monotone_nat_of_le_succ fun n ↦ by
      rw [← inl_chain, ← Category.assoc]
      exact Subfunctor.range_comp_le _ _
  have hA : ⨆ n, A n = ⊤ := by
    refine top_unique fun m x _ ↦ ?_
    rw [Subfunctor.iSup_obj, Set.mem_iUnion]
    induction m using Opposite.rec with | op m =>
    induction m using SimplexCategory.rec with | mk m =>
    exact ⟨_, mem_range_chain x⟩
  obtain ⟨F, hF⟩ := Subcomplex.exists_ι_comp_eq_of_iSup_eq_top hA
    (fun n ↦ inv (Subcomplex.toRange (chain n)) ≫ (f n).val) fun n ↦ by
      rw [← cancel_epi (Subcomplex.toRange (chain n)), IsIso.hom_inv_id_assoc, ← hf n,
        ← Category.assoc, ← Category.assoc]
      congr 1
      rw [IsIso.comp_inv_eq, ← cancel_mono (Subcomplex.range (chain (n + 1))).ι, Category.assoc,
        Category.assoc, Subcomplex.toRange_ι, Category.assoc, inl_chain]
      rfl
  have hF' (n : ℕ) : chain n ≫ F = (f n).val := by
    have := congrArg (Subcomplex.toRange (chain n) ≫ ·) (hF n)
    rw [IsIso.hom_inv_id_assoc] at this
    exact this
  refine ⟨F, hom_ext fun n ↦ ?_⟩
  rw [← Category.assoc, edge_toNat, Category.assoc, Category.assoc, hF']
  exact h₂ n (f n)

/-- The sequence without its first `n` edges. -/
private noncomputable def shift (n : ℕ) : infiniteSpine.{u} ⟶ infiniteSpine :=
  desc (fun k ↦ edge (k + n)) fun k ↦ by rw [inr_edge, Nat.add_right_comm]

private lemma rightAnodyneExtensions_shift (n : ℕ) : rightAnodyneExtensions (shift.{u} n) := by
  induction n with
  | zero =>
    have : shift.{u} 0 = 𝟙 _ := hom_ext fun k ↦ by rw [shift, edge_desc, Category.comp_id]; rfl
    rw [this]
    exact MorphismProperty.of_isIso _ _
  | succ n ih =>
    have : shift.{u} (n + 1) = tail ≫ shift n := hom_ext fun k ↦ by
      rw [shift, edge_desc, ← Category.assoc, edge_tail, shift, edge_desc]
      congr 1; omega
    rw [this]
    exact rightAnodyneExtensions.comp_mem _ _ rightAnodyneExtensions_tail ih

private lemma vertex_cases (y : (join (Δ[0] : SSet.{u}) Δ[0]) _⦋0⦌) :
    y = yonedaEquiv (join.inl _ _) ∨ y = yonedaEquiv (join.inr _ _) := by
  have key (z : Δ[1] _⦋0⦌) : z = yonedaEquiv (stdSimplex.δ (1 : Fin 2)) ∨
      z = yonedaEquiv (stdSimplex.δ (0 : Fin 2)) := by
    obtain h | h : z 0 = 0 ∨ z 0 = 1 := by
      generalize z 0 = i
      fin_cases i <;> simp
    · exact .inl (stdSimplex.ext _ _ fun i ↦ by fin_cases i; exact h)
    · exact .inr (stdSimplex.ext _ _ fun i ↦ by fin_cases i; exact h)
  have hy : y = (join.stdSimplexIso 0 0).inv.app _ ((join.stdSimplexIso 0 0).hom.app _ y) := by
    rw [← NatTrans.comp_app_apply, Iso.hom_inv_id]; rfl
  refine (key ((join.stdSimplexIso 0 0).hom.app _ y)).imp (fun h ↦ ?_) fun h ↦ ?_
  · rw [hy, h, ← yonedaEquiv_comp, ← join.inl_comp_stdSimplexIso_zero_zero_hom, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]
  · rw [hy, h, ← yonedaEquiv_comp, ← join.inr_comp_stdSimplexIso_zero_zero_hom, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]

private lemma nerveEquiv_last_chain (n : ℕ) :
    (nerveEquiv (yonedaEquiv (last.{u} n ≫ chain n))).down = n := by
  rw [yonedaEquiv_comp, nerveEquiv_chain_app, last, stdSimplex.yonedaEquiv_map_apply]
  rfl

private lemma le_edge_toNat (n : ℕ) (y : (join (Δ[0] : SSet.{u}) Δ[0]) _⦋0⦌) :
    n ≤ (nerveEquiv ((edge n ≫ toNat).app _ y)).down := by
  obtain rfl | rfl := vertex_cases y
  · rw [← yonedaEquiv_comp, edge_toNat, join.inl_map_assoc, inl_chain, nerveEquiv_last_chain]
  · rw [← yonedaEquiv_comp, edge_toNat, join.inr_map_assoc, Category.id_comp,
      reassoc_of% (inr_comp_stdSimplexIso_hom.{u} n), nerveEquiv_last_chain]
    exact n.le_succ

private lemma le_shift_toNat (n : ℕ) (x : infiniteSpine.{u} _⦋0⦌) :
    n ≤ (nerveEquiv ((shift n ≫ toNat).app _ x)).down := by
  obtain ⟨k, y, rfl⟩ := exists_edge_app_eq x
  rw [← NatTrans.comp_app_apply, ← Category.assoc, shift, edge_desc]
  exact (Nat.le_add_left n k).trans (le_edge_toNat _ y)

/-- The infinite spine is weakly contractible. -/
instance isWeaklyContractible : IsWeaklyContractible infiniteSpine.{u} :=
  have := (leftAnodyneExtensions_le_anodyneExtensions _
    leftAnodyneExtensions_inl_edge_zero.{u}).isWeakHomotopyEquivalence
  (isWeaklyContractible_iff_of_isWeakHomotopyEquivalence (join.inl _ _ ≫ edge 0)).1
    inferInstance

/-- The infinite spine is final in the natural numbers. -/
theorem isFinal_toNat : IsFinal toNat.{u} := by
  refine (isFinal_iff _).2 fun x ↦ ?_
  obtain ⟨⟨n⟩, rfl⟩ := nerveEquiv.symm.surjective x
  let v : (nerve (ULift.{u} ℕ)) _⦋0⦌ := nerveEquiv.symm (ULift.up n)
  let q : Δ[0] ⟶ nerve (ULift.{u} ℕ) := const v
  let T : infiniteSpine.{u} ⟶ nerve (ULift.{u} ℕ) := shift n ≫ toNat
  have hq (x : infiniteSpine.{u} _⦋0⦌) : nerveEquiv (T.app _ x) ∈
      upperBounds (Set.range fun k : Δ[0] _⦋0⦌ ↦ nerveEquiv (q.app _ k)) := by
    rintro _ ⟨k, rfl⟩
    have hk : k = yonedaEquiv (𝟙 _) := yonedaEquiv.symm.injective
      (stdSimplex.isTerminalObj₀.hom_ext _ _)
    beta_reduce
    rw [hk, ← yonedaEquiv_comp, Category.id_comp, yonedaEquiv_const, Equiv.apply_symm_apply]
    exact ULift.up_le.2 (le_shift_toNat n x)
  -- The map `T` lifts to the coslice, uniquely.
  let l : infiniteSpine.{u} ⟶ coslice q :=
    nerve.homOfVertex (fun x ↦ ⟨_, hq x⟩) (fun _ _ e ↦ nerve.le_of_edge T e) ≫
      (nerve.upperBoundsCosliceIso q).hom
  have hl : l ≫ coslice.π q = T := by
    refine nerve.hom_ext_of_preorder fun x ↦ ?_
    have h := nerve.nerveEquiv_upperBoundsCosliceIso_inv_app_coe q (l.app _ x)
    rw [← NatTrans.comp_app_apply, Category.assoc, Iso.hom_inv_id, Category.comp_id,
      nerve.nerveEquiv_homOfVertex_app] at h
    exact h.symm
  have hπ {Z : SSet.{u}} {f g : Z ⟶ coslice q} (h : f ≫ coslice.π q = g ≫ coslice.π q) :
      f = g := by
    rw [← cancel_mono (nerve.upperBoundsCosliceIso q).inv]
    refine nerve.hom_ext_of_preorder fun x ↦ Subtype.ext ?_
    exact (nerve.nerveEquiv_upperBoundsCosliceIso_inv_app_coe q (f.app _ x)).trans
      ((congrArg (fun k ↦ nerveEquiv (k.app _ x)) h).trans
        (nerve.nerveEquiv_upperBoundsCosliceIso_inv_app_coe q (g.app _ x)).symm)
  have hw := comma.isWeakHomotopyEquivalence_map_of_rightAnodyneExtensions
    (rightAnodyneExtensions_shift.{u} n) (i := toNat) (i' := T) rfl v
  have sq := comma.isPullback T v
  let e : comma T v ≅ infiniteSpine.{u} :=
    { hom := comma.π T v
      inv := sq.lift (𝟙 _) l (by rw [Category.id_comp, hl])
      hom_inv_id := by
        refine sq.hom_ext ?_ (hπ ?_)
        · rw [Category.assoc, sq.lift_fst, Category.id_comp, Category.comp_id]
        · have := sq.lift_snd (𝟙 _) l (by rw [Category.id_comp, hl])
          exact (congrArg (comma.π T v ≫ · ≫ coslice.π q) this).trans
            ((congrArg (comma.π T v ≫ ·) hl).trans sq.w)
      inv_hom_id := sq.lift_fst _ _ _ }
  have := IsWeaklyContractible.of_iso e.symm
  exact (isWeaklyContractible_iff_of_isWeakHomotopyEquivalence
    (comma.map (i := toNat) (b := v) (shift n) rfl)).1 this

/-- The nerve of the natural numbers is `κ`-filtered for `κ = ℵ₀`. -/
instance isCardinalFiltered_nerve_nat :
    (nerve (ULift.{u} ℕ)).IsCardinalFiltered Cardinal.aleph0.{w} := by
  refine isCardinalFiltered_nerve_iff.2 fun s hs ↦ ?_
  have : Finite s := (hasCardinalLT_aleph0_iff _).1 hs
  exact (Set.toFinite s).bddAbove

end infiniteSpine

/-- Let `f : K ⟶ L` be a final map of quasicategories and `F : L ⟶ C` a diagram. If `G : C ⟶ D`
preserves the colimit of `F`, then it preserves the colimit of `f ≫ F`. -/
theorem IsColimitCocone.comp_of_isFinal {K L C D : SSet.{u}} [L.Quasicategory] [C.Quasicategory]
    [D.Quasicategory] {f : K ⟶ L} (hf : IsFinal f) {F : L ⟶ C} {φ : join K Δ[0] ⟶ C}
    (hφ : IsColimitCocone φ) (h : join.inl _ _ ≫ φ = f ≫ F) (G : C ⟶ D)
    (H : ∀ ψ : join L Δ[0] ⟶ C, join.inl _ _ ≫ ψ = F → IsColimitCocone ψ →
      IsColimitCocone (ψ ≫ G)) : IsColimitCocone (φ ≫ G) := by
  have hr {E : SSet.{u}} [E.Quasicategory] (ψ : join L Δ[0] ⟶ E) :
      IsColimitCocone (join.map f (𝟙 _) ≫ ψ) ↔ IsColimitCocone ψ := by
    refine (isColimitCocone_iff_of_eq (f := f ≫ join.inl _ _ ≫ ψ)
      (by rw [join.inl_map_assoc])).trans (.trans ?_
        ((coslice.isColimit_map_iff_of_isFinal hf (by rw [Category.comp_id]) _).trans
          (isColimitCocone_iff_of_eq rfl).symm))
    exact coslice.isColimit_iff_of_val_eq (by
      rw [Equiv.apply_symm_apply, coslice.objEquiv_map_app_coe, Equiv.apply_symm_apply,
        Category.comp_id])
  obtain ⟨c, hc⟩ := (coslice.exists_isColimit_iff_of_isFinal hf (p := F) (r := f ≫ F)
    (by simp)).1 ⟨_, (isColimitCocone_iff_of_eq h).1 hφ⟩
  have hψ := (isColimitCocone_iff c).2 hc
  have hψ' := (coslice.objEquiv c).property
  generalize (coslice.objEquiv c).val = ψ at hψ hψ'
  have he := hφ.equivalentFunctors ((hr ψ).2 hψ) (by rw [h, join.inl_map_assoc, hψ'])
  refine (he.comp_right G).isColimitCocone_iff.2 ?_
  rw [Category.assoc, hr]
  exact H ψ hψ' hψ

end SSet
