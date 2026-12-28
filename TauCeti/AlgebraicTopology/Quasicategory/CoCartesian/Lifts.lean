/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Basic
public import TauCeti.AlgebraicTopology.Quasicategory.FullSubcategory
public import TauCeti.AlgebraicTopology.SimplicialSet.InternalHom.Basic
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Composition
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Equivalence
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Cancellation
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Families
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Uniqueness
import TauCeti.AlgebraicTopology.SimplicialSet.Homotopy.OfEdge
import TauCeti.AlgebraicTopology.SimplicialSet.WeaklyContractible

/-!
# CoCartesian lifts of a diagram

Let `q : E ⟶ B` be a coCartesian fibration and `φ : T ⟶ B` a map. The coCartesian lifts of `φ` are
the maps `T ⟶ E` over `B` that send all edges of `T` to `q`-coCartesian edges. They form a full
subcomplex `SSet.coCartesianLifts q φ` of `Fun_B(T, E)`, which is strictly functorial in `T`.

If `T` contracts to an initial vertex `t`, then evaluation at `t` is a trivial fibration from the
coCartesian lifts of `φ` to the fibre of `q` over `φ t`. For the slices of a category `B` this
gives a strict functor on `B` with values equivalent to the fibres of `q`.

## Main definitions

* `SSet.coCartesianLifts q φ`: the coCartesian lifts.
* `SSet.coCartesianLifts.restrict`: restriction along a map `T' ⟶ T`.
* `SSet.coCartesianLifts.eval`: evaluation at a vertex.

## Main results

* `SSet.coCartesianLifts.rlp_eval`: evaluation at an initial vertex is a trivial fibration.
* `SSet.coCartesianLifts.exists_isEquivalence_eval`: the evaluations at the source and the target of
  an edge of `T` differ by coCartesian transport.

## References

* J. Lurie, *Higher Topos Theory*, Proposition 3.3.3.1 and §3.2.1 (dually).
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite
  Simplicial MorphismProperty

namespace SSet

variable {B E T T' T'' : SSet.{u}} (q : E ⟶ B) (φ : T ⟶ B)

/-- The maps `T ⟶ E` over `φ : T ⟶ B` that send all edges of `T` to `q`-coCartesian edges, as a full
subcomplex of `Fun_B(T, E)`. -/
def coCartesianLifts : (ihomOver q φ : SSet).Subcomplex :=
  (ihomOver q φ : SSet).fullEnhancedSubcategory fun s ↦
    ∀ ⦃x y : T _⦋0⦌⦄ (e : Edge x y), (e.map (ihomOver.obj₀Equiv s).val).IsCoCartesian q

namespace coCartesianLifts

variable {q φ}

lemma range_le_iff {Z : SSet.{u}} (f : Z ⟶ ihomOver q φ) :
    Subcomplex.range f ≤ coCartesianLifts q φ ↔ ∀ (z : Z _⦋0⦌) ⦃x y : T _⦋0⦌⦄ (e : Edge x y),
      (e.map (lift (𝟙 T) (const z) ≫ (ihomOver.homEquiv f).val)).IsCoCartesian q := by
  rw [coCartesianLifts, range_le_fullEnhancedSubcategory_iff]
  exact forall_congr' fun z ↦ by rw [ihomOver.obj₀Equiv_app_coe]

/-- The universal property: maps to the coCartesian lifts of `φ` are families of such lifts. -/
def homEquiv {Z : SSet.{u}} : (Z ⟶ (coCartesianLifts q φ : SSet)) ≃
    {g : T ⊗ Z ⟶ E // g ≫ q = fst T Z ≫ φ ∧ ∀ (z : Z _⦋0⦌) ⦃x y : T _⦋0⦌⦄ (e : Edge x y),
      (e.map (lift (𝟙 T) (const z) ≫ g)).IsCoCartesian q} where
  toFun f := ⟨(ihomOver.homEquiv (f ≫ (coCartesianLifts q φ).ι)).val,
    (ihomOver.homEquiv (f ≫ (coCartesianLifts q φ).ι)).property,
    (range_le_iff _).1 ((Subfunctor.range_comp_le _ _).trans (Subfunctor.range_ι _).le)⟩
  invFun g := Subcomplex.lift (ihomOver.homEquiv.symm ⟨g.val, g.property.1⟩)
    ((range_le_iff _).2 (by rw [Equiv.apply_symm_apply]; exact g.property.2))
  left_inv f := by
    rw [← cancel_mono (coCartesianLifts q φ).ι, Subcomplex.lift_ι]
    exact Equiv.symm_apply_apply _ _
  right_inv g := by
    apply Subtype.ext
    dsimp only
    rw [Subcomplex.lift_ι, Equiv.apply_symm_apply]

lemma homEquiv_apply_coe {Z : SSet.{u}} (f : Z ⟶ (coCartesianLifts q φ : SSet)) :
    (homEquiv f).val = (ihomOver.homEquiv (f ≫ (coCartesianLifts q φ).ι)).val :=
  (rfl)

lemma homEquiv_comp_coe {Z Z' : SSet.{u}} (h : Z' ⟶ Z) (f : Z ⟶ (coCartesianLifts q φ : SSet)) :
    (homEquiv (h ≫ f)).val = T ◁ h ≫ (homEquiv f).val := by
  rw [homEquiv_apply_coe, homEquiv_apply_coe, Category.assoc, ihomOver.homEquiv_comp_coe]

variable (q φ) in
/-- The universal family of coCartesian lifts. -/
def universal : T ⊗ (coCartesianLifts q φ : SSet) ⟶ E :=
  (homEquiv (𝟙 _)).val

lemma homEquiv_coe {Z : SSet.{u}} (f : Z ⟶ (coCartesianLifts q φ : SSet)) :
    (homEquiv f).val = T ◁ f ≫ universal q φ := by
  rw [universal, ← homEquiv_comp_coe, Category.comp_id]

@[reassoc]
lemma universal_comp : universal q φ ≫ q = fst _ _ ≫ φ :=
  (homEquiv (𝟙 _)).property.1

lemma isCoCartesian_universal (s : (coCartesianLifts q φ : SSet) _⦋0⦌) {x y : T _⦋0⦌}
    (e : Edge x y) : (e.map (lift (𝟙 T) (const s) ≫ universal q φ)).IsCoCartesian q :=
  (homEquiv (𝟙 _)).property.2 s e

/-- Maps to the coCartesian lifts are determined by the corresponding families. -/
lemma hom_ext {Z : SSet.{u}} {f g : Z ⟶ (coCartesianLifts q φ : SSet)}
    (h : T ◁ f ≫ universal q φ = T ◁ g ≫ universal q φ) : f = g :=
  homEquiv.injective (Subtype.ext (by rw [homEquiv_coe, homEquiv_coe, h]))

section Restrict

variable {φ' : T' ⟶ B} {φ'' : T'' ⟶ B}

variable (q) in
/-- Restriction of coCartesian lifts along a map `i : T' ⟶ T` over `B`. -/
def restrict (i : T' ⟶ T) (h : i ≫ φ = φ') :
    (coCartesianLifts q φ : SSet) ⟶ coCartesianLifts q φ' :=
  homEquiv.symm ⟨i ▷ _ ≫ universal q φ,
    by rw [Category.assoc, universal_comp, whiskerRight_fst_assoc, h], fun s x y e ↦
      (isCoCartesian_universal s (e.map i)).of_edge_eq (by
        rw [← Edge.map_comp, Edge.map_edge, Edge.map_edge, lift_whiskerRight_assoc,
          comp_lift_assoc, Category.comp_id, Category.id_comp, comp_const])⟩

@[reassoc]
lemma whiskerLeft_restrict_universal (i : T' ⟶ T) (h : i ≫ φ = φ') :
    T' ◁ restrict q i h ≫ universal q φ' = i ▷ _ ≫ universal q φ := by
  rw [← homEquiv_coe, restrict, Equiv.apply_symm_apply]

lemma restrict_id : restrict q (𝟙 T) (Category.id_comp φ) = 𝟙 _ :=
  hom_ext (by rw [whiskerLeft_restrict_universal]; simp)

lemma restrict_comp_restrict (i : T' ⟶ T) (h : i ≫ φ = φ') (j : T'' ⟶ T') (h' : j ≫ φ' = φ'') :
    restrict q i h ≫ restrict q j h' = restrict q (j ≫ i) (by rw [Category.assoc, h, h']) :=
  hom_ext (by
    rw [whiskerLeft_comp, Category.assoc, whiskerLeft_restrict_universal, whisker_exchange_assoc,
      whiskerLeft_restrict_universal, whiskerLeft_restrict_universal, comp_whiskerRight_assoc])

lemma restrict_eq_id (i : T ⟶ T) (h : i ≫ φ = φ) (hi : i = 𝟙 T) : restrict q i h = 𝟙 _ := by
  subst hi
  exact restrict_id

lemma restrict_congr {i j : T' ⟶ T} (hij : i = j) (h : i ≫ φ = φ') (h' : j ≫ φ = φ') :
    restrict q i h = restrict q j h' := by
  subst hij
  rfl

end Restrict

instance [InnerFibration q] : Quasicategory (coCartesianLifts q φ : SSet) :=
  inferInstanceAs (Quasicategory ((ihomOver q φ : SSet).fullEnhancedSubcategory _ : SSet))

variable (q) in
/-- Evaluation of coCartesian lifts at a vertex `t` of `T`, with values in the fibre of `q`. -/
def eval (t : T _⦋0⦌) {b : B _⦋0⦌} (h : φ.app _ t = b) :
    (coCartesianLifts q φ : SSet) ⟶ fiber q b :=
  fiber.lift (lift (const t) (𝟙 _) ≫ universal q φ) q b (by
    rw [Category.assoc, universal_comp, lift_fst_assoc, const_comp, h])

@[reassoc]
lemma eval_ι (t : T _⦋0⦌) {b : B _⦋0⦌} (h : φ.app _ t = b) :
    eval q t h ≫ (fiber q b).ι = lift (const t) (𝟙 _) ≫ universal q φ :=
  fiber.lift_ι _ _ _ _

lemma restrict_comp_eval {φ' : T' ⟶ B} (i : T' ⟶ T) (h : i ≫ φ = φ') (t : T' _⦋0⦌) {b : B _⦋0⦌}
    (ht : φ'.app _ t = b) : restrict q i h ≫ eval q t ht =
      eval q (i.app _ t) (by rw [← NatTrans.comp_app_apply, h, ht]) := by
  have h' : restrict q i h ≫ lift (const t) (𝟙 _) = lift (const t) (𝟙 _) ≫ T' ◁ restrict q i h :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp [comp_const, -const_comp]) (by simp)
  rw [← cancel_mono (fiber q b).ι, Category.assoc, eval_ι, eval_ι, reassoc_of% h',
    whiskerLeft_restrict_universal, lift_whiskerRight_assoc, const_comp]

/-- If the initial map of a homotopy `T × Δ[1] ⟶ E` and the edges at the vertices of `T` are
coCartesian, then so is the final map. -/
private lemma isCoCartesian_map_ι₁ [Quasicategory B] [CoCartesianFibration q] (s : T ⊗ Δ[1] ⟶ E)
    {x y : T _⦋0⦌} (e : Edge x y) (h₀ : (e.map (ι₀ ≫ s)).IsCoCartesian q)
    (h : ∀ x, (Edge.mk' (yonedaEquiv (lift (const x) (𝟙 Δ[1]) ≫ s))).IsCoCartesian q) :
    (e.map (ι₁ ≫ s)).IsCoCartesian q := by
  let v (j : Fin 2) : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm j
  let i : Edge (v 0) (v 1) := Edge.mk (yonedaEquiv (𝟙 Δ[1]))
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, Category.comp_id, stdSimplex.δ_one_eq_const,
      yonedaEquiv_const])
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, Category.comp_id, stdSimplex.δ_zero_eq_const,
      yonedaEquiv_const])
  have hi (z : T _⦋0⦌) : (((Edge.id z).tensor i).map s).IsCoCartesian q :=
    (h z).of_edge_eq (by
      rw [Edge.mk'_edge, yonedaEquiv_comp, Edge.map_edge, Edge.tensor_edge]
      exact congrArg (s.app _) (Prod.ext (const_app_one (W := Δ[1]) z (yonedaEquiv (𝟙 Δ[1]))) rfl))
  have h₁ : (((e.tensor (Edge.id (v 0))).map s)).IsCoCartesian q := h₀.of_edge_eq (by
    rw [Edge.map_edge, Edge.map_edge, Edge.tensor_edge, NatTrans.comp_app_apply]
    rfl)
  have h₂ := h₁.of_compStruct (hi y) (((Edge.CompStruct.compId e).tensor
    (Edge.CompStruct.idComp i)).map s)
  exact ((hi x).right_of_compStruct h₂ (((Edge.CompStruct.idComp e).tensor
    (Edge.CompStruct.compId i)).map s)).of_edge_eq (by
      rw [Edge.map_edge, Edge.map_edge, Edge.tensor_edge, NatTrans.comp_app_apply]
      rfl)

/-- The contraction `c'` of `T × Δ[n]` over `Δ[n]` given by a contraction `c` of `T` restricts to
the union `A` of `T × ∂Δ[n]` and `{t} × Δ[n]`. -/
private lemma exists_contraction {t : T _⦋0⦌} (c : T ⊗ Δ[1] ⟶ T)
    (hc₀ : ι₀ ≫ c = const t) (hc₁ : ι₁ ≫ c = 𝟙 _) (hc : lift (const t) (𝟙 Δ[1]) ≫ c = const t)
    (n : ℕ) : ∃ (c' : (T ⊗ Δ[n]) ⊗ Δ[1] ⟶ T ⊗ Δ[n]) (A : (T ⊗ Δ[n]).Subcomplex)
      (i₁ : T ⊗ (∂Δ[n] : SSet) ⟶ A) (i₂ : Δ[n] ⟶ A) (k : (A : SSet) ⊗ Δ[1] ⟶ A),
      ι₀ ≫ c' = lift (const t) (snd _ _) ∧ ι₁ ≫ c' = 𝟙 _ ∧ i₁ ≫ A.ι = _ ◁ ∂Δ[n].ι ∧
      i₂ ≫ A.ι = lift (const t) (𝟙 _) ∧ k ≫ A.ι = A.ι ▷ _ ≫ c' ∧
      (∀ x : (A : SSet) _⦋0⦌, (∃ y d, lift (const x) (𝟙 Δ[1]) ≫ k =
        lift (lift (const y) (𝟙 Δ[1]) ≫ c) (const d) ≫ i₁) ∨
          lift (const x) (𝟙 Δ[1]) ≫ k = const x) ∧
      (∀ {Z : SSet.{u}} (ga : T ⊗ (∂Δ[n] : SSet) ⟶ Z) (gb : Δ[n] ⟶ Z),
        lift (const t) (𝟙 _) ≫ ga = ∂Δ[n].ι ≫ gb →
          ∃ g : (A : SSet) ⟶ Z, i₁ ≫ g = ga ∧ i₂ ≫ g = gb) ∧
      ∀ {Z : SSet.{u}} (g g' : (A : SSet) ⟶ Z), i₁ ≫ g = i₁ ≫ g' → i₂ ≫ g = i₂ ≫ g' → g = g' := by
  let V : T.Subcomplex := Subcomplex.range (const t : Δ[0] ⟶ T)
  let tV : (V : SSet) _⦋0⦌ := (Subcomplex.toRange (const t : Δ[0] ⟶ T)).app _
    (stdSimplex.obj₀Equiv.symm 0)
  have hV : V.ι = const t := by
    rw [← cancel_epi (Subcomplex.toRange (const t : Δ[0] ⟶ T)), Subcomplex.toRange_ι, comp_const]
  have hVc : V.ι ▷ _ ≫ c = fst _ _ ≫ V.ι := by
    have h : V.ι ▷ Δ[1] = snd _ _ ≫ lift (const t) (𝟙 Δ[1]) := CartesianMonoidalCategory.hom_ext _ _
      (by rw [whiskerRight_fst, hV, Category.assoc, lift_fst, comp_const, comp_const])
      (by rw [whiskerRight_snd, Category.assoc, lift_snd, Category.comp_id])
    rw [h, Category.assoc, hc, hV, comp_const, comp_const]
  let A := Subcomplex.unionProd V ∂Δ[n]
  let c' : (T ⊗ Δ[n]) ⊗ Δ[1] ⟶ T ⊗ Δ[n] :=
    lift (lift (fst _ _ ≫ fst _ _) (snd _ _) ≫ c) (fst _ _ ≫ snd _ _)
  have hA : Subcomplex.range (A.ι ▷ _ ≫ c') ≤ A := by
    rintro m _ ⟨⟨⟨⟨y, d⟩, hx⟩, s⟩, rfl⟩
    refine (Subcomplex.mem_unionProd_iff _ _ _).2
      (((Subcomplex.mem_unionProd_iff _ _ _).1 hx).imp id fun hy ↦ ?_)
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app hVc m)
      ((⟨y, hy⟩, s) : ((V : SSet) ⊗ Δ[1]).obj m)
    have h' : c.app m (y, s) = y := h
    change c.app m (y, s) ∈ V.obj m
    rwa [h']
  let k : (A : SSet) ⊗ Δ[1] ⟶ A := Subcomplex.lift _ hA
  have hk : k ≫ A.ι = A.ι ▷ _ ≫ c' := Subcomplex.lift_ι _ _
  have hc₀' : ι₀ ≫ c' = lift (const t) (snd _ _) :=
    CartesianMonoidalCategory.hom_ext _ _ (by
      have h : ι₀ ≫ lift (fst (T ⊗ Δ[n]) Δ[1] ≫ fst _ _) (snd _ _) = fst _ _ ≫ ι₀ := rfl
      rw [Category.assoc, lift_fst, lift_fst, reassoc_of% h, hc₀, comp_const])
      (by rw [Category.assoc, lift_snd, lift_snd, ι₀_fst_assoc])
  have hc₁' : ι₁ ≫ c' = 𝟙 _ :=
    CartesianMonoidalCategory.hom_ext _ _ (by
      have h : ι₁ ≫ lift (fst (T ⊗ Δ[n]) Δ[1] ≫ fst _ _) (snd _ _) = fst _ _ ≫ ι₁ := rfl
      rw [Category.assoc, lift_fst, reassoc_of% h, hc₁, Category.comp_id, Category.id_comp])
      (by rw [Category.assoc, lift_snd, ι₁_fst_assoc, Category.id_comp])
  have hι₂ : Subcomplex.unionProd.ι₂ V ∂Δ[n] = snd _ _ ≫ lift (const tV) (𝟙 _) ≫
      Subcomplex.unionProd.ι₂ V ∂Δ[n] := by
    rw [← cancel_mono A.ι, Category.assoc, Category.assoc, Subcomplex.unionProd.ι₂_ι]
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, Category.assoc, whiskerRight_fst, lift_fst_assoc, hV, comp_const,
        comp_const, comp_const]
    · rw [Category.assoc, Category.assoc, whiskerRight_snd, lift_snd, Category.comp_id]
  have hc' (x : (A : SSet) _⦋0⦌) (y : T _⦋0⦌) (d : Δ[n] _⦋0⦌) (hx : A.ι.app _ x = (y, d)) :
      lift (const x) (𝟙 Δ[1]) ≫ A.ι ▷ _ ≫ c' = lift (lift (const y) (𝟙 _) ≫ c) (const d) := by
    rw [lift_whiskerRight_assoc, const_comp, hx]
    rfl
  have hVy (y : (V : SSet) _⦋0⦌) : lift (const y.val) (𝟙 Δ[1]) ≫ c = const y.val := by
    have h := congrArg (lift (const y) (𝟙 Δ[1]) ≫ ·) hVc
    rw [lift_whiskerRight_assoc, lift_fst_assoc, const_comp] at h
    exact h
  refine ⟨c', A, Subcomplex.unionProd.ι₁ V ∂Δ[n],
    lift (const tV) (𝟙 _) ≫ Subcomplex.unionProd.ι₂ V ∂Δ[n], k, hc₀', hc₁',
    Subcomplex.unionProd.ι₁_ι _ _, ?_, hk, ?_, fun {Z} ga gb h ↦ ?_, fun {Z} g g' h₁ h₂ ↦ ?_⟩
  · rw [Category.assoc, Subcomplex.unionProd.ι₂_ι, lift_whiskerRight]
    exact congrArg (lift · _) ((congrArg (const tV ≫ ·) hV).trans (comp_const _ _))
  · rintro ⟨⟨y, d⟩, hx⟩
    by_cases hd : d ∈ (∂Δ[n]).obj _
    · refine .inl ⟨y, ⟨d, hd⟩, ?_⟩
      rw [← cancel_mono A.ι, Category.assoc, hk, hc' _ y d rfl, Category.assoc,
        Subcomplex.unionProd.ι₁_ι, lift_whiskerLeft, const_comp]
      rfl
    · have hy : y ∈ V.obj _ := ((Subcomplex.mem_unionProd_iff _ _ _).1 hx).resolve_left hd
      refine .inr ?_
      rw [← cancel_mono A.ι, Category.assoc, hk, hc' _ y d rfl, hVy ⟨y, hy⟩, const_comp]
      rfl
  · have hw : V.ι ▷ _ ≫ ga = _ ◁ ∂Δ[n].ι ≫ snd _ _ ≫ gb := by
      have h' : V.ι ▷ (∂Δ[n] : SSet) = snd _ _ ≫ lift (const t) (𝟙 _) :=
        CartesianMonoidalCategory.hom_ext _ _
          (by rw [whiskerRight_fst, hV, Category.assoc, lift_fst, comp_const, comp_const])
          (by rw [whiskerRight_snd, Category.assoc, lift_snd, Category.comp_id])
      rw [h', Category.assoc, h, whiskerLeft_snd_assoc]
    refine ⟨(Subcomplex.unionProd.isPushout V ∂Δ[n]).desc ga (snd _ _ ≫ gb) hw,
      IsPushout.inl_desc _ _ _ _, ?_⟩
    rw [Category.assoc, IsPushout.inr_desc, lift_snd_assoc, Category.id_comp]
  · refine (Subcomplex.unionProd.isPushout V ∂Δ[n]).hom_ext h₁ ?_
    rw [hι₂, Category.assoc, Category.assoc]
    exact congrArg (snd _ _ ≫ ·) h₂

/-- **CoCartesian lifts of a contractible diagram.** Let `c : T × Δ[1] ⟶ T` be a homotopy from the
constant map at `t` to the identity which is constant on `t`. Then evaluation at `t` is a trivial
fibration from the coCartesian lifts of `φ` to the fibre of `q`. -/
theorem rlp_eval [Quasicategory B] [CoCartesianFibration q] {t : T _⦋0⦌} (c : T ⊗ Δ[1] ⟶ T)
    (hc₀ : ι₀ ≫ c = const t) (hc₁ : ι₁ ≫ c = 𝟙 _) (hc : lift (const t) (𝟙 Δ[1]) ≫ c = const t)
    {b₀ : B _⦋0⦌} (ht : φ.app _ t = b₀) : (monomorphisms SSet.{u}).rlp (eval q t ht) := by
  rw [SSet.rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  refine ⟨fun {a b} sq ↦ ?_⟩
  obtain ⟨c', A, i₁, i₂, k, hc₀', hc₁', hi₁, hi₂, hk, hx, hdesc, hext⟩ :=
    exists_contraction c hc₀ hc₁ hc n
  obtain ⟨g, hg₁, hg₂⟩ := hdesc (T ◁ a ≫ universal q φ) (b ≫ (fiber q b₀).ι) (by
    rw [← sq.w_assoc, eval_ι, lift_whiskerLeft_assoc, comp_lift_assoc, comp_const,
      Category.comp_id, Category.id_comp])
  have hgq : g ≫ q = A.ι ≫ fst _ _ ≫ φ := by
    refine hext _ _ ?_ ?_
    · rw [reassoc_of% hg₁, reassoc_of% hi₁, universal_comp, whiskerLeft_fst_assoc,
        whiskerLeft_fst_assoc]
    · rw [reassoc_of% hg₂, reassoc_of% hi₂, fiber.ι_comp, comp_const, lift_fst_assoc, const_comp,
        ht]
  have hι {X Y Z : SSet.{u}} (f : X ⟶ Y) (g : Y ⊗ Δ[1] ⟶ Z) :
      ι₁ ≫ f ▷ Δ[1] ≫ g = f ≫ ι₁ ≫ g := rfl
  have hι' {X Y Z : SSet.{u}} (f : X ⟶ Y) (g : Y ⊗ Δ[1] ⟶ Z) :
      ι₀ ≫ f ▷ Δ[1] ≫ g = f ≫ ι₀ ≫ g := rfl
  have hk₁ : ι₁ ≫ k = 𝟙 _ := by
    rw [← cancel_mono A.ι, Category.assoc, hk, hι, hc₁', Category.comp_id, Category.id_comp]
  have hk₀ : ι₀ ≫ k = A.ι ≫ snd _ _ ≫ i₂ := by
    rw [← cancel_mono A.ι, Category.assoc, hk, hι', hc₀', Category.assoc, Category.assoc, hi₂,
      comp_lift, comp_lift, comp_lift, comp_const, comp_const, comp_const, Category.comp_id]
  have hcc (x : (A : SSet) _⦋0⦌) :
      (Edge.mk' (yonedaEquiv (lift (const x) (𝟙 Δ[1]) ≫ k ≫ g))).IsCoCartesian q := by
    obtain ⟨y, d, h⟩ | h := hx x
    · refine (isCoCartesian_universal (a.app _ d)
        (Edge.mk' (yonedaEquiv (lift (const y) (𝟙 Δ[1]) ≫ c)))).of_edge_eq ?_
      rw [reassoc_of% h, hg₁, Edge.map_edge, Edge.mk'_edge, Edge.mk'_edge,
        ← yonedaEquiv_comp, lift_whiskerLeft_assoc, const_comp, comp_lift_assoc, Category.comp_id,
        comp_const]
    · refine ((Edge.isEquivalence_id (g.app _ x)).isCoCartesian q).of_edge_eq ?_
      rw [reassoc_of% h, const_comp, Edge.mk'_edge]
      exact (const_app_one (W := Δ[1]) _ (yonedaEquiv (𝟙 Δ[1]))).symm
  obtain ⟨H, hH, hH₀, hHq, hHc⟩ := CoCartesianFibration.exists_lift_homotopy_extension q A.ι
    (snd _ _ ≫ b ≫ (fiber q b₀).ι) (c' ≫ fst _ _ ≫ φ)
    (by rw [reassoc_of% hc₀', lift_fst_assoc, const_comp, ht, Category.assoc, Category.assoc,
      fiber.ι_comp, comp_const, comp_const]) (k ≫ g)
    (by rw [reassoc_of% hk₀, hg₂])
    (by rw [Category.assoc, hgq, reassoc_of% hk]) hcc
  have hAH : A.ι ≫ ι₁ ≫ H = g := by rw [← hι, hH, reassoc_of% hk₁]
  have hHe (d : Δ[n] _⦋0⦌) {x y : T _⦋0⦌} (e : Edge x y) :
      (e.map (lift (𝟙 T) (const d) ≫ ι₁ ≫ H)).IsCoCartesian q := by
    refine isCoCartesian_map_ι₁ (lift (𝟙 T) (const d) ▷ _ ≫ H) e ?_ fun x ↦
      (hHc (x, d)).of_edge_eq (by
        rw [Edge.mk'_edge, Edge.mk'_edge, lift_whiskerRight_assoc, const_comp]
        rfl)
    refine ((Edge.isEquivalence_id (((b ≫ (fiber q b₀).ι).app _ d))).isCoCartesian q).of_edge_eq ?_
    have h : ι₀ ≫ lift (𝟙 T) (const d) ▷ _ ≫ H = const ((b ≫ (fiber q b₀).ι).app _ d) := by
      refine (congrArg (lift (𝟙 T) (const d) ≫ ·) hH₀).trans ?_
      rw [lift_snd_assoc, const_comp]
    rw [h, Edge.map_edge]
    exact (const_app_one _ _).symm
  let l : Δ[n] ⟶ coCartesianLifts q φ := homEquiv.symm ⟨ι₁ ≫ H,
    by rw [Category.assoc, hHq, reassoc_of% hc₁'], fun d _ _ e ↦ hHe d e⟩
  have hl : T ◁ l ≫ universal q φ = ι₁ ≫ H := by
    rw [← homEquiv_coe, Equiv.apply_symm_apply]
  refine ⟨⟨⟨l, ?_, ?_⟩⟩⟩
  · refine hom_ext ?_
    rw [whiskerLeft_comp, Category.assoc, hl, ← hi₁, Category.assoc, hAH, hg₁]
  · rw [← cancel_mono (fiber q b₀).ι, Category.assoc, eval_ι]
    have h : l ≫ lift (const t) (𝟙 _) = lift (const t) (𝟙 _) ≫ T ◁ l :=
      CartesianMonoidalCategory.hom_ext _ _ rfl rfl
    rw [reassoc_of% h, hl, ← hi₂, Category.assoc, hAH, hg₂]

/-- **Evaluations and transport.** Let `e : t ⟶ t'` be an edge of `T` over an edge `e'` of `B`. The
evaluation at `t` followed by a coCartesian transport along `e'` is equivalent to the evaluation at
`t'`. -/
theorem exists_isEquivalence_eval [InnerFibration q] {t t' : T _⦋0⦌} (e : Edge t t') {b b' : B _⦋0⦌}
    {e' : Edge b b'} (he : φ.app _ e.edge = e'.edge) (ht : φ.app _ t = b) (ht' : φ.app _ t' = b')
    (F : CoCartesianTransport q e') :
    ∃ α : Edge ((ihomObj₀Equiv _ _).symm (eval q t ht ≫ F.functor))
      ((ihomObj₀Equiv _ _).symm (eval q t' ht')), α.IsEquivalence := by
  let H : Homotopy (eval q t ht ≫ (fiber q b).ι) ((eval q t ht ≫ F.functor) ≫ (fiber q b').ι) :=
    .mk' (eval q t ht ▷ Δ[1] ≫ F.homotopy)
      (by rw [ι₀_comp_assoc, F.ι₀_homotopy])
      (by rw [ι₁_comp_assoc, F.ι₁_homotopy, Category.assoc])
  let H' : Homotopy (eval q t ht ≫ (fiber q b).ι) (eval q t' ht' ≫ (fiber q b').ι) :=
    .mk' (lift (snd _ _ ≫ yonedaEquiv.symm e.edge) (fst _ _) ≫ universal q φ)
      (by rw [comp_lift_assoc, Edge.ι₀_snd_yonedaEquiv_symm_edge e, ι₀_fst, eval_ι])
      (by rw [comp_lift_assoc, Edge.ι₁_snd_yonedaEquiv_symm_edge e, ι₁_fst, eval_ι])
  refine H.exists_isEquivalence_of_isCoCartesian (e := e') H' ?_ ?_ ?_ ?_
  · simp [H]
  · rw [Homotopy.mk'_h, Category.assoc, universal_comp, lift_fst_assoc, Category.assoc,
      yonedaEquiv_symm_comp, he]
  · intro x
    apply (F.isCoCartesian ((eval q t ht).app _ x)).of_edge_eq
    rw [Edge.mk'_edge, Edge.mk'_edge, Homotopy.mk'_h, lift_whiskerRight_assoc, const_comp]
  · intro x
    refine (isCoCartesian_universal x e).of_edge_eq ?_
    rw [Edge.mk'_edge, Homotopy.mk'_h, Edge.map_edge, comp_lift_assoc, lift_snd_assoc, lift_fst,
      Category.id_comp]
    have h : lift (yonedaEquiv.symm e.edge) (const x) ≫ universal q φ =
        yonedaEquiv.symm e.edge ≫ lift (𝟙 T) (const x) ≫ universal q φ := by
      rw [comp_lift_assoc, Category.comp_id, comp_const]
    rw [h, yonedaEquiv_comp, Equiv.apply_symm_apply]

end coCartesianLifts

end SSet
