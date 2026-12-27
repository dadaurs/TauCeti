/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CategoricalEquivalence
public import TauCeti.AlgebraicTopology.Quasicategory.FullSubcategory
public import TauCeti.AlgebraicTopology.SimplicialSet.Comma
public import TauCeti.AlgebraicTopology.SimplicialSet.Join.Cylinder.Basic
import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.FunctorCategory

/-!
# The join cylinder of a functor of quasicategories

The join cylinder `M` of a functor `i : A ⟶ B` of quasicategories is a quasicategory
(`SSet.joinCylinder.quasicategory`). It contains `B` and `A` as the full subcategories over the two
vertices of `Δ[1]`, there are no maps from `A` to `B`, and the maps in `M` from `b` to `a` are the
maps from `b` to `i a` in `B`. More precisely, the comma simplicial set of the inclusion of `A`
under a vertex `b` of `B` is the comma simplicial set `A ×_B B_{b/}`
(`SSet.joinCylinder.commaIso`).

The inclusion of `B` is left adjoint to the projection `M ⟶ B` which restricts to `i` on `A`
(`SSet.joinCylinder.nonempty_adjunction`). So a left adjoint of `i` is obtained from a left
adjoint of the inclusion of `A`.

## References

* J. Lurie, *Higher Topos Theory*, §5.2.2.
* J. Lurie, *Kerodon*, §5.2.3 (relative joins).
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace SSet.joinCylinder

variable {A B X : SSet.{u}} {i : A ⟶ B}

/-- Two maps to the join cylinder agree if they have the same projections to `B` and `Δ[1]` and
agree on the part over the vertex `1`. -/
lemma hom_ext_joinFiber {F G : X ⟶ joinCylinder i} (hπ : F ≫ π i = G ≫ π i)
    (hB : F ≫ toBase i = G ≫ toBase i)
    (h : (joinFiber (F ≫ π i) 1).ι ≫ F = (joinFiber (F ≫ π i) 1).ι ≫ G) : F = G := by
  refine hom_ext (join.hom_ext_joinFiber_one (by simpa using hπ) ?_) hB
  have e : (F ≫ toCone i) ≫ join.π _ _ = F ≫ π i := by rw [Category.assoc, toCone_π]
  rw [e, reassoc_of% h]

/-- Maps to the join cylinder are constructed from a map to `B`, a map to `Δ[1]` and a lift to `A`
over the vertex `1`. -/
lemma exists_hom (q : X ⟶ Δ[1]) (T : X ⟶ B) (a : (joinFiber q 1 : SSet) ⟶ A)
    (h : a ≫ i = (joinFiber q 1).ι ≫ T) :
    ∃ F : X ⟶ joinCylinder i, F ≫ π i = q ∧ F ≫ toBase i = T ∧
      (joinFiber q 1).ι ≫ F = a ≫ inr i := by
  let G : X ⟶ join Δ[0] A := join.homEquiv.symm ⟨q, stdSimplex.isTerminalObj₀.from _, a⟩
  have hG : G ≫ join.π _ _ = q := join.homEquiv_symm_comp_π _
  have hG₁ : (joinFiber q 1).ι ≫ G = a ≫ join.inr _ _ :=
    join.joinFiber_one_ι_comp_homEquiv_symm ⟨q, stdSimplex.isTerminalObj₀.from _, a⟩
  have hq := joinFiber_ι_comp q 1
  refine ⟨homMk G T (join.hom_ext_joinFiber_one (by simp) ?_), by simp [hG], by simp, ?_⟩
  · have e : (G ≫ join.map (𝟙 _) i) ≫ join.π _ _ = q := by simp [hG]
    rw [e, reassoc_of% hG₁, join.inr_map, comp_lift_assoc, hG, hq, join.lift_const_one_ofCylinder,
      reassoc_of% h, Category.assoc]
  · exact hom_ext (by simp [hG₁]) (by simp [h])

/-- A map to the join cylinder defined on a subcomplex containing the part over the vertex `1`
extends when its projections do. -/
lemma exists_extension_of_comp {M : X.Subcomplex} (F : (M : SSet) ⟶ joinCylinder i) (q : X ⟶ Δ[1])
    (hq : M.ι ≫ q = F ≫ π i) (T : X ⟶ B) (hT : M.ι ≫ T = F ≫ toBase i)
    (hM : joinFiber q 1 ≤ M) :
    ∃ F' : X ⟶ joinCylinder i, M.ι ≫ F' = F ∧ F' ≫ π i = q ∧ F' ≫ toBase i = T := by
  obtain ⟨a, ha⟩ := exists_comp_inr_eq (F := Subcomplex.homOfLE hM ≫ F) (by
    rw [Category.assoc, ← hq, Subcomplex.homOfLE_ι_assoc, joinFiber_ι_comp])
  obtain ⟨F', h₁, h₂, h₃⟩ := exists_hom (i := i) q T a (by
    rw [← inr_toBase (i := i), reassoc_of% ha, ← hT, Subcomplex.homOfLE_ι_assoc])
  refine ⟨F', hom_ext_joinFiber (by rw [Category.assoc, h₁, hq])
    (by rw [Category.assoc, h₂, hT]) ?_,
    h₁, h₂⟩
  have e : (M.ι ≫ F') ≫ π i = M.ι ≫ q := by rw [Category.assoc, h₁]
  rw [e]
  let g : (joinFiber (M.ι ≫ q) 1 : SSet) ⟶ (joinFiber q 1 : SSet) :=
    Subcomplex.lift ((joinFiber (M.ι ≫ q) 1).ι ≫ M.ι)
      ((range_le_joinFiber_iff _ q 1).2 (by rw [Category.assoc, joinFiber_ι_comp]))
  have h : g ≫ (joinFiber q 1).ι = (joinFiber (M.ι ≫ q) 1).ι ≫ M.ι := Subcomplex.lift_ι _ _
  have h' : g ≫ Subcomplex.homOfLE hM = (joinFiber (M.ι ≫ q) 1).ι := by
    rw [← cancel_mono M.ι, Category.assoc, Subcomplex.homOfLE_ι, h]
  rw [← reassoc_of% h, h₃, ha, reassoc_of% h']

/-- A map from a standard simplex to `Δ[1]` which sends the vertex `0` to `1` is constant. -/
private lemma eq_const_one {n : ℕ} (q : Δ[n] ⟶ (Δ[1] : SSet.{u})) (hq : yonedaEquiv q 0 = 1) :
    q = const (stdSimplex.const 1 1 _) := by
  have : yonedaEquiv q = stdSimplex.const 1 1 _ := stdSimplex.ext _ _ fun j ↦ by
    have := stdSimplex.monotone_apply (yonedaEquiv q) (Fin.zero_le j)
    simp only [hq] at this
    simpa using Fin.last_le_iff.1 this
  rw [← yonedaEquiv.symm_apply_apply q, this]
  apply yonedaEquiv.injective
  rw [Equiv.apply_symm_apply]
  rfl

/-- The join cylinder of a functor of quasicategories is a quasicategory. -/
instance quasicategory [A.Quasicategory] [B.Quasicategory] : (joinCylinder i).Quasicategory where
  hornFilling' n j F h₀ hn := by
    obtain ⟨q, hq⟩ := Quasicategory.hornFilling h₀ hn (F ≫ π i)
    by_cases h : yonedaEquiv q 0 = 1
    · obtain ⟨a, rfl⟩ := exists_comp_inr_eq (F := F) (by rw [hq, eq_const_one q h, comp_const])
      obtain ⟨a', rfl⟩ := Quasicategory.hornFilling h₀ hn a
      exact ⟨a' ≫ inr i, by rw [Category.assoc]⟩
    · obtain ⟨T, hT⟩ := Quasicategory.hornFilling h₀ hn (F ≫ toBase i)
      obtain ⟨F', hF', -⟩ := exists_extension_of_comp F q hq.symm T hT.symm (fun m x hx ↦ by
        induction m using Opposite.rec with | op m
        induction m using SimplexCategory.rec with | _ m
        refine (mem_horn_iff_notMem_range _ _).2 ⟨0, h₀.ne, fun ⟨k, hk⟩ ↦ h ?_⟩
        rw [← hk]
        exact yonedaEquiv_apply_of_mem_joinFiber hx k)
      exact ⟨F', hF'.symm⟩

/-! ### The inclusion of the target is a left adjoint -/

/-- A map to the join cylinder over the vertex `0` factors through its projection to `B`. -/
lemma toBase_inl_of_comp_π {F : X ⟶ joinCylinder i}
    (hF : F ≫ π i = const (stdSimplex.const 1 0 _)) : F ≫ toBase i ≫ inl i = F := by
  refine hom_ext ?_ (by simp)
  rw [join.eq_from_comp_inl (F := (F ≫ toBase i ≫ inl i) ≫ toCone i) (by simp)]
  exact (join.eq_from_comp_inl (by simpa using hF)).symm

/-- The pointwise minimum of two maps to `Δ[1]`. -/
private noncomputable def minMap : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[1] where
  app m := ↾fun x ↦ stdSimplex.objEquiv.symm (SimplexCategory.mkHom
    ((stdSimplex.asOrderHom x.1) ⊓ (stdSimplex.asOrderHom x.2)))

private lemma minMap_apply {n : ℕ} (x : (Δ[1] ⊗ Δ[1] : SSet.{u}) _⦋n⦌) (j : Fin (n + 1)) :
    (minMap.app _ x : (Δ[1] : SSet.{u}) _⦋n⦌) j = min (x.1 j) (x.2 j) :=
  rfl

private lemma lift_const_zero_left (f : X ⟶ Δ[1]) :
    lift (const (stdSimplex.const 1 0 _)) f ≫ minMap = const (stdSimplex.const 1 0 _) := by
  ext n x
  induction n using Opposite.rec with | op n
  induction n using SimplexCategory.rec with | _ n
  exact stdSimplex.ext _ _ fun j ↦ (minMap_apply _ j).trans (min_eq_left (Fin.zero_le _))

private lemma lift_const_zero_right (f : X ⟶ Δ[1]) :
    lift f (const (stdSimplex.const 1 0 _)) ≫ minMap = const (stdSimplex.const 1 0 _) := by
  ext n x
  induction n using Opposite.rec with | op n
  induction n using SimplexCategory.rec with | _ n
  exact stdSimplex.ext _ _ fun j ↦ (minMap_apply _ j).trans (min_eq_right (Fin.zero_le _))

private lemma lift_const_one_right (f : X ⟶ Δ[1]) :
    lift f (const (stdSimplex.const 1 1 _)) ≫ minMap = f := by
  ext n x
  induction n using Opposite.rec with | op n
  induction n using SimplexCategory.rec with | _ n
  exact stdSimplex.ext _ _ fun j ↦ (minMap_apply _ j).trans (min_eq_left (Fin.le_last _))

private lemma eq_const_one_of_lift_minMap {f g : X ⟶ Δ[1]}
    (h : lift f g ≫ minMap = const (stdSimplex.const 1 1 _)) :
    f = const (stdSimplex.const 1 1 _) := by
  ext n x
  induction n using Opposite.rec with | op n
  induction n using SimplexCategory.rec with | _ n
  refine stdSimplex.ext _ _ fun j ↦ ?_
  have := congrArg (fun k : X ⟶ Δ[1] ↦ (k.app _ x : (Δ[1] : SSet.{u}) _⦋n⦌) j) h
  exact Fin.last_le_iff.1 (this.symm.le.trans ((minMap_apply _ j).le.trans (min_le_left _ _)))

/-- The deformation of the join cylinder to its end `B`: a homotopy from the projection to `B`,
followed by the inclusion, to the identity. It is constant on `B` and after projection to `B`. -/
private lemma exists_counit (i : A ⟶ B) :
    ∃ F : joinCylinder i ⊗ Δ[1] ⟶ joinCylinder i, ι₀ ≫ F = toBase i ≫ inl i ∧ ι₁ ≫ F = 𝟙 _ ∧
      inl i ▷ Δ[1] ≫ F = fst _ _ ≫ inl i ∧ F ≫ toBase i = fst _ _ ≫ toBase i := by
  let q : joinCylinder i ⊗ Δ[1] ⟶ Δ[1] := lift (fst _ _ ≫ π i) (snd _ _) ≫ minMap
  have hq {Y : SSet.{u}} (g : Y ⟶ joinCylinder i ⊗ Δ[1]) :
      g ≫ q = lift ((g ≫ fst _ _) ≫ π i) (g ≫ snd _ _) ≫ minMap := by
    simp only [q, comp_lift_assoc, Category.assoc]
  obtain ⟨a, ha⟩ := exists_comp_inr_eq (F := (joinFiber q 1).ι ≫ fst _ _)
    (eq_const_one_of_lift_minMap ((hq _).symm.trans (joinFiber_ι_comp q 1)))
  obtain ⟨F, h₁, h₂, h₃⟩ := exists_hom (i := i) q (fst _ _ ≫ toBase i) a (by
    rw [← reassoc_of% ha, inr_toBase])
  have hι₀ : (ι₀ : joinCylinder i ⟶ _) ≫ snd _ _ = const (stdSimplex.const 1 0 _) := by simp
  have hι₁ : (ι₁ : joinCylinder i ⟶ _) ≫ snd _ _ = const (stdSimplex.const 1 1 _) := by simp
  refine ⟨F, ?_, ?_, ?_, h₂⟩
  · rw [← toBase_inl_of_comp_π (F := ι₀ ≫ F) (by
      rw [Category.assoc, h₁, hq, hι₀, lift_const_zero_right])]
    simp [reassoc_of% h₂]
  · have hF : (ι₁ ≫ F) ≫ π i = π i := by
      rw [Category.assoc, h₁, hq, hι₁, lift_const_one_right]; simp
    refine hom_ext_joinFiber (by rw [hF, Category.id_comp]) (by simp [h₂]) ?_
    rw [hF, Category.comp_id]
    have h : (joinFiber (π i) 1).ι ≫ ι₁ ≫ q = const (stdSimplex.const 1 1 _) := by
      rw [← h₁, ← Category.assoc ι₁, hF, joinFiber_ι_comp]
    have h' := Subcomplex.lift_ι ((joinFiber (π i) 1).ι ≫ ι₁)
      ((range_le_joinFiber_iff _ q 1).2 (by rw [Category.assoc, h]))
    rw [← reassoc_of% h', h₃, ha, reassoc_of% h']
    simp
  · rw [← toBase_inl_of_comp_π (F := inl i ▷ Δ[1] ≫ F) (by
      rw [Category.assoc, h₁, hq]
      simp only [whiskerRight_fst, Category.assoc, inl_π, comp_const, lift_const_zero_left])]
    simp [reassoc_of% h₂]

/-- The inclusion of `B` in the join cylinder of a functor `i : A ⟶ B` is left adjoint to the
projection to `B`. -/
theorem nonempty_adjunction {A B : QCat.{u}} (i : A.obj ⟶ B.obj) :
    Nonempty (Bicategory.Adjunction
      (ObjectProperty.homMk (inl i) : B ⟶ ⟨joinCylinder i, inferInstance⟩)
      (ObjectProperty.homMk (toBase i))) := by
  obtain ⟨F, h₀, h₁, h₂, h₃⟩ := exists_counit i
  let M : QCat.{u} := ⟨joinCylinder i, inferInstance⟩
  let j : B ⟶ M := ObjectProperty.homMk (inl i)
  let r : M ⟶ B := ObjectProperty.homMk (toBase i)
  have hj : j ≫ r ≫ j = j := by ext1; exact inl_toBase_assoc (inl i)
  have hr : r ≫ j ≫ r = r := by
    ext1
    exact (congrArg (toBase i ≫ ·) inl_toBase).trans (Category.comp_id _)
  let η : Homotopy (𝟙 B.obj) (inl i ≫ toBase i) := .mk' (fst _ _) (by simp) (by simp)
  let ε : Homotopy (toBase i ≫ inl i) (𝟙 (joinCylinder i)) := .mk' F h₀ h₁
  let K : Homotopy (inl i) (inl i) := .mk' (fst _ _ ≫ inl i) (by simp) (by simp)
  let K' : Homotopy (toBase i) (toBase i) := .mk' (fst _ _ ≫ toBase i) (by simp) (by simp)
  refine ⟨.ofHomotopies (F := j) (G := r) η ε ?_ ?_⟩
  · exact (Homotopy.homotopyClass₂_comp_eq_of_h_eq (f := j) (g := j ≫ r ≫ j) hj _ _
      ((Homotopy.precomp_h ε (inl i)).trans h₂) K (Homotopy.postcomp_h η (inl i))).trans
        (Homotopy.homotopyClass₂_eq_id (f := j) K rfl)
  · exact (Homotopy.homotopyClass₂_comp_eq_of_h_eq (f := r) (g := r ≫ j ≫ r) hr _ _
      ((Homotopy.postcomp_h ε (toBase i)).trans h₃) K'
        ((Homotopy.precomp_h η (toBase i)).trans (whiskerRight_fst _ _))).trans
          (Homotopy.homotopyClass₂_eq_id (f := r) K' rfl)

/-! ### Comma simplicial sets of the inclusion of the source -/

variable (i) (b : B _⦋0⦌)

/-- The comma simplicial set of the inclusion of `A` in the join cylinder under a vertex `b` of `B`
is `A ×_B B_{b/}`. -/
noncomputable def commaIso : comma (inr i) ((inl i).app _ b) ≅ comma i b where
  hom := comma.lift (comma.π _ _) (comma.coneMap _ _ ≫ toBase i)
    (by
      rw [comma.inl_coneMap_assoc, const_comp, ← ConcreteCategory.comp_apply, ← NatTrans.comp_app,
        inl_toBase]
      simp)
    (by rw [comma.inr_coneMap_assoc, inr_toBase])
  inv := comma.lift (comma.π _ _) (commaCone i b)
    (by
      rw [← toBase_inl_of_comp_π (F := join.inl _ _ ≫ commaCone i b) (by simp)]
      simp)
    (inr_commaCone i b)
  hom_inv_id := by
    refine comma.hom_ext (by simp) ?_
    rw [join.map_id, Category.id_comp, ← Category.id_comp (𝟙 Δ[0]), join.map_comp_assoc,
      comma.map_lift_coneMap]
    refine hom_ext_of_comp_π (by simp) ?_ (by simp) (by simp)
    have h : (π i).app _ ((inl i).app _ b) = stdSimplex.const 1 0 _ := by
      rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, inl_π]; rfl
    exact join.hom_ext_stdSimplex (by simp [h]) (by simp)
  inv_hom_id := by
    refine comma.hom_ext (by simp) ?_
    rw [join.map_id, Category.id_comp, ← Category.id_comp (𝟙 Δ[0]), join.map_comp_assoc,
      comma.map_lift_coneMap, comma.map_lift_coneMap_assoc, commaCone_toBase]

end SSet.joinCylinder
