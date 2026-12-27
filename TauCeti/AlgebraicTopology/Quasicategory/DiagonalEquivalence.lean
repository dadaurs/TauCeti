/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.WeakCategoricalEquivalence
public import TauCeti.AlgebraicTopology.SimplicialObject.Bisimplicial
import TauCeti.AlgebraicTopology.SimplicialObject.MatchingExtension
import TauCeti.AlgebraicTopology.SimplicialSet.BoundaryColimits
import TauCeti.AlgebraicTopology.SimplicialSet.DiagonalAdjunction

/-!
# Levelwise weak categorical equivalences and the diagonal

A map of bisimplicial sets which is a weak categorical equivalence in each degree induces a weak
categorical equivalence on the diagonals.

For a monomorphism `X ⟶ Y` this is a lifting argument. A map from the diagonal of `Y` to `P` is a
map from `Y` to the simplicial object `m ↦ Fun(Δ[m], P)`, and the matching maps of the latter for
`P = Fun(L, Q) ⟶ Fun(K, Q)` have the right lifting property against monic weak categorical
equivalences. Induction on the degree extends maps from `X` to `Y`.

For a general map `f` we embed the degree `m` part of `X` into the product of that of `Y` with a
simplicial set that is trivially fibrant over the point and depends functorially on `X_m`.
Both this embedding and the canonical section of the projection to `Y` are monomorphisms, so the
special case applies to them.

## Main declarations

* `SSet.weakCategoricalEquivalences.diag_map`: the diagonal of a levelwise weak categorical
  equivalence is a weak categorical equivalence.

## References

* Y. Liu, W. Zheng, *Gluing restricted nerves of ∞-categories*, arXiv:1211.5294, Section 1.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Opposite
  Simplicial

universe u

namespace SSet

namespace weakCategoricalEquivalences

section MatchingLifts

variable {P R : SSet.{u}} {p : P ⟶ R}

/-- If `p` lifts against monic weak categorical equivalences, then so does the map from
`Fun(L, P)` to the pairs of a map `L ⟶ R` and a lift of its restriction to a subcomplex. -/
private lemma exists_lift_ihom
    (hp : ∀ {A B : SSet.{u}} (k : A ⟶ B) [Mono k], weakCategoricalEquivalences k →
      HasLiftingProperty k p)
    {X Y L : SSet.{u}} (i : X ⟶ Y) [Mono i] (hi : weakCategoricalEquivalences i)
    (T : L.Subcomplex) (u : X ⟶ (ihom L).obj P) (v : Y ⟶ (ihom (T : SSet)).obj P)
    (w : Y ⟶ (ihom L).obj R) (huv : u ≫ (pre T.ι).app P = i ≫ v)
    (huw : u ≫ (ihom L).map p = i ≫ w) (hvw : v ≫ (ihom (T : SSet)).map p = w ≫ (pre T.ι).app R) :
    ∃ t : Y ⟶ (ihom L).obj P, i ≫ t = u ∧ t ≫ (pre T.ι).app P = v ∧ t ≫ (ihom L).map p = w := by
  let r := Subcomplex.range i
  let e : X ⟶ (r : SSet) := Subcomplex.toRange i
  have he : e ≫ r.ι = i := Subcomplex.toRange_ι i
  have he' : inv e ≫ i = r.ι := by rw [IsIso.inv_comp_eq, he]
  have po := Subcomplex.unionProd.isPushout T r
  have h : T.ι ▷ (r : SSet) ≫ uncurry (inv e ≫ u) = (T : SSet) ◁ r.ι ≫ uncurry v := by
    rw [← uncurry_pre_app, ← uncurry_natural_left, Category.assoc, huv, ← Category.assoc, he']
  let g : (T.unionProd r : SSet) ⟶ P := po.desc _ _ h
  have sq : CommSq g (T.unionProd r).ι p (uncurry w) := ⟨by
    apply po.hom_ext
    · rw [po.inl_desc_assoc, Subcomplex.unionProd.ι₁_ι_assoc, ← uncurry_natural_right,
        ← uncurry_natural_left, Category.assoc, huw, ← Category.assoc, he']
    · rw [po.inr_desc_assoc, Subcomplex.unionProd.ι₂_ι_assoc, ← uncurry_natural_right, hvw,
        uncurry_pre_app]⟩
  have := hp _ (hi.unionProd_ι T)
  refine ⟨curry sq.lift, ?_, ?_, ?_⟩
  · rw [← he, Category.assoc, ← IsIso.eq_inv_comp, ← curry_natural_left, curry_eq_iff,
      ← Subcomplex.unionProd.ι₁_ι_assoc, sq.fac_left, po.inl_desc]
  · rw [curry_pre_app, curry_eq_iff, ← Subcomplex.unionProd.ι₂_ι_assoc, sq.fac_left, po.inr_desc]
  · rw [← curry_natural_right, sq.fac_right, curry_uncurry]

/-- Compatible families of diagrams on the faces glue to a family of diagrams on the boundary. -/
private lemma exists_boundary {Y : SSet.{u}} {n : ℕ} (b : Fin (n + 2) → (Y ⟶ (ihom Δ[n]).obj P))
    (h : ∀ k : ℕ, k ≤ n → ∀ (s t : ⦋k⦌ ⟶ ⦋n⦌) (j l : Fin (n + 2)),
      s ≫ SimplexCategory.δ j = t ≫ SimplexCategory.δ l →
      b j ≫ (pre (SSet.stdSimplex.map s)).app P = b l ≫ (pre (SSet.stdSimplex.map t)).app P) :
    ∃ v : Y ⟶ (ihom (∂Δ[n + 1] : SSet)).obj P, ∀ j, v ≫ (pre (boundary.ι j)).app P = b j := by
  have hb : boundary.IsCompatible (fun j ↦ ihomSwapEquiv Δ[n] Y P (b j)) := by
    cases n with
    | zero => simp
    | succ n =>
      rw [boundary.isCompatible_iff]
      intro j k hjk
      obtain ⟨j, rfl⟩ := j.eq_castSucc_of_ne_last (Fin.ne_last_of_lt hjk)
      have hh := h n (Nat.le_succ _) _ _ _ _ (SimplexCategory.δ_comp_δ' hjk).symm
      have hh' := congrArg (ihomSwapEquiv _ _ _) hh
      rw [ihomSwapEquiv_comp_pre_app, ihomSwapEquiv_comp_pre_app] at hh'
      rw [Fin.castPred_castSucc]
      exact hh'
  obtain ⟨φ, hφ⟩ := hb.exists_desc
  refine ⟨(ihomSwapEquiv _ _ _).symm φ, fun j ↦ (ihomSwapEquiv _ _ _).injective ?_⟩
  rw [ihomSwapEquiv_comp_pre_app, Equiv.apply_symm_apply, hφ]

/-- Families of diagrams on the boundary agree if they agree on all faces. -/
private lemma boundary_hom_ext {Y : SSet.{u}} {n : ℕ}
    {v v' : Y ⟶ (ihom (∂Δ[n + 1] : SSet)).obj P}
    (h : ∀ j : Fin (n + 2), v ≫ (pre (boundary.ι j)).app P = v' ≫ (pre (boundary.ι j)).app P) :
    v = v' := by
  apply (ihomSwapEquiv _ _ _).injective
  apply boundary.hom_ext
  intro j
  rw [← ihomSwapEquiv_comp_pre_app, ← ihomSwapEquiv_comp_pre_app, h]

private lemma pre_boundary_comp (Q : SSet.{u}) {n : ℕ} (j : Fin (n + 2)) :
    (pre ∂Δ[n + 1].ι).app Q ≫ (pre (boundary.ι j)).app Q = (pre (stdSimplex.δ j)).app Q := by
  rw [← NatTrans.comp_app, ← pre_map, boundary.ι_ι]

/-- If `p` lifts against monic weak categorical equivalences, then the induced map of simplicial
objects of diagrams on simplices has relative matching lifts for weak categorical equivalences. -/
private lemma hasRelativeMatchingLifts_map
    (hp : ∀ {A B : SSet.{u}} (k : A ⟶ B) [Mono k], weakCategoricalEquivalences k →
      HasLiftingProperty k p) :
    SimplicialObject.HasRelativeMatchingLifts weakCategoricalEquivalences
      (simplexDiagrams.map p) where
  zero {X Y} i _ hi u w h := by
    change X ⟶ (ihom Δ[0]).obj P at u
    change Y ⟶ (ihom Δ[0]).obj R at w
    have hu : u ≫ (ihom Δ[0]).map p = i ≫ w := h
    have : Mono ((Δ[0] : SSet.{u}) ◁ i) := (tensorLeft Δ[0]).map_mono i
    have := hp _ (hi.whiskerLeft Δ[0])
    have sq : CommSq (uncurry u) (Δ[0] ◁ i) p (uncurry w) :=
      ⟨by rw [← uncurry_natural_right, hu, uncurry_natural_left]⟩
    refine ⟨curry sq.lift, ?_, ?_⟩
    · exact (curry_natural_left _ _).symm.trans
        ((congrArg curry sq.fac_left).trans (curry_uncurry u))
    · exact (curry_natural_right _ _).symm.trans
        ((congrArg curry sq.fac_right).trans (curry_uncurry w))
  lift {X Y} i _ hi n u b h e w hw hb := by
    change X ⟶ (ihom Δ[n + 1]).obj P at u
    change Y ⟶ (ihom Δ[n + 1]).obj R at w
    change Fin (n + 2) → (Y ⟶ (ihom Δ[n]).obj P) at b
    have e' (j) : i ≫ b j = u ≫ (pre (stdSimplex.δ j)).app P := e j
    have hb' (j) : b j ≫ (ihom Δ[n]).map p = w ≫ (pre (stdSimplex.δ j)).app R := hb j
    obtain ⟨v, hv⟩ := exists_boundary b h
    obtain ⟨t, ht, htv, htw⟩ := exists_lift_ihom hp i hi ∂Δ[n + 1] u v w
      (boundary_hom_ext fun j ↦ by
        rw [Category.assoc, pre_boundary_comp, Category.assoc, hv, e'])
      hw
      (boundary_hom_ext fun j ↦ by
        rw [Category.assoc, Category.assoc, pre_boundary_comp, ← hb', ← hv, Category.assoc,
          NatTrans.naturality])
    refine ⟨t, ht, fun j ↦ ?_, htw⟩
    change t ≫ (pre (stdSimplex.δ j)).app P = b j
    rw [← pre_boundary_comp, ← Category.assoc, htv, hv]

end MatchingLifts

section Coskeletal

/-- An embedding of a simplicial set `K` into one which is trivially fibrant over the point. An
`n`-simplex is a family of simplices of `K` indexed by all maps `[k] ⟶ [n]`, some of which may be
missing, without any compatibility condition. -/
private noncomputable def pointedHull : SSet.{u} ⥤ SSet.{u} where
  obj K :=
    { obj n := ∀ k : ℕ, (⦋k⦌ ⟶ n.unop) → Option (K _⦋k⦌)
      map φ := ↾fun x k a ↦ x k (a ≫ φ.unop) }
  map g := { app n := ↾fun x k a ↦ (x k a).map (g.app _) }
  map_id K := by
    refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
    exact funext fun k ↦ funext fun a ↦ congrFun Option.map_id (x k a)
  map_comp g h := by
    refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
    exact funext fun k ↦ funext fun a ↦ (Option.map_map (h.app _) (g.app _) (x k a)).symm

/-- The embedding of `K` into its hull. -/
private noncomputable def toPointedHull : 𝟭 SSet.{u} ⟶ pointedHull where
  app K :=
    { app n := ↾fun x k a ↦ some (K.map a.op x)
      naturality n m φ := by
        refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
        refine funext fun k ↦ funext fun a ↦ congrArg some ?_
        exact (ConcreteCategory.congr_hom (K.map_comp φ a.op) x).symm }
  naturality K L g := by
    refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
    exact funext fun k ↦ funext fun a ↦ congrArg some (NatTrans.naturality_apply g a.op x).symm

private instance (K : SSet.{u}) : Mono (toPointedHull.app K) := by
  rw [NatTrans.mono_iff_mono_app]
  intro n
  rw [mono_iff_injective]
  intro x y h
  have e : K.map (𝟙 n.unop).op x = K.map (𝟙 n.unop).op y :=
    Option.some.inj (congrFun (congrFun h n.unop.len) (𝟙 _))
  have hn (z : K.obj n) : K.map (𝟙 n.unop).op z = z :=
    ConcreteCategory.congr_hom (K.map_id n) z
  rwa [hn, hn] at e

/-- The point of the hull at which all simplices are missing. -/
private noncomputable def hullPoint : (Functor.const SSet.{u}).obj (𝟙_ SSet.{u}) ⟶ pointedHull where
  app K := { app n := ↾fun _ _ _ ↦ none }

private lemma rlp_monomorphisms_pointedHull (K : SSet.{u}) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (toUnit (pointedHull.obj K)) := by
  intro A B i (_ : Mono i)
  refine ⟨fun {a b} sq ↦ ?_⟩
  -- A simplex of `B` is sent to the family of its restrictions, which are missing outside of `A`.
  classical
  let l (k : ℕ) (z : B _⦋k⦌) : Option (K _⦋k⦌) :=
    if h : ∃ x, i.app _ x = z then a.app _ h.choose k (𝟙 _) else none
  have hl (k : ℕ) (x : A _⦋k⦌) : l k (i.app _ x) = a.app _ x k (𝟙 _) := by
    have h : ∃ x', i.app _ x' = i.app (op ⦋k⦌) x := ⟨x, rfl⟩
    have e : h.choose = x :=
      (mono_iff_injective (i.app (op ⦋k⦌))).mp inferInstance h.choose_spec
    simp only [l, dite_eq_left h, e]
  let L : B ⟶ pointedHull.obj K :=
    { app n := ↾fun y k φ ↦ l k (B.map φ.op y)
      naturality n m φ := by
        refine ConcreteCategory.hom_ext _ _ fun y ↦ ?_
        refine funext fun k ↦ funext fun ψ ↦ congrArg (l k) ?_
        exact (ConcreteCategory.congr_hom (B.map_comp φ ψ.op) y).symm }
  refine ⟨⟨⟨L, ?_, toUnit_unique _ _⟩⟩⟩
  refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
  refine funext fun k ↦ funext fun φ ↦ ?_
  change l k (B.map φ.op (i.app n x)) = a.app n x k φ
  rw [← NatTrans.naturality_apply, hl, NatTrans.naturality_apply]
  exact congrArg (a.app n x k) (Category.id_comp φ)

private lemma toUnit_pointedHull (K : SSet.{u}) :
    weakCategoricalEquivalences (toUnit (pointedHull.obj K)) := by
  have : KanComplex (𝟙_ SSet.{u}) := by infer_instance
  exact of_rlp_monomorphisms (rlp_monomorphisms_pointedHull K)

end Coskeletal

variable {X Y : SimplicialObject SSet.{u}} (f : X ⟶ Y)

private lemma diag_map_of_mono [Mono f] (h : ∀ a, weakCategoricalEquivalences (f.app a)) :
    weakCategoricalEquivalences ((SimplicialObject.diag _).map f) := by
  refine of_hasLiftingProperty_pre fun {K L} j _ Q _ ↦ ⟨fun {a b} sq ↦ ?_⟩
  have hp := hasRelativeMatchingLifts_map (p := (pre j).app Q)
    fun k _ hk ↦ hk.hasLiftingProperty_pre j Q
  obtain ⟨t, ht, ht'⟩ := hp.exists_extension f h (simplexDiagrams.ofDiag a)
    (simplexDiagrams.ofDiag b) (by
      rw [← simplexDiagrams.ofDiag_comp, sq.w, simplexDiagrams.comp_ofDiag])
  refine ⟨⟨⟨simplexDiagrams.toDiag t, ?_, ?_⟩⟩⟩
  · rw [simplexDiagrams.diag_map_comp_toDiag, ht, simplexDiagrams.toDiag_ofDiag]
  · rw [← simplexDiagrams.toDiag_comp, ht', simplexDiagrams.toDiag_ofDiag]

/-- The product of each degree of `Y` with the hull of the same degree of `X`. -/
private noncomputable def prodHull (X Y : SimplicialObject SSet.{u}) :
    SimplicialObject SSet.{u} where
  obj a := Y.obj a ⊗ pointedHull.obj (X.obj a)
  map φ := Y.map φ ⊗ₘ pointedHull.map (X.map φ)

private noncomputable def prodHullFst (X Y : SimplicialObject SSet.{u}) : prodHull X Y ⟶ Y where
  app _ := fst _ _
  naturality _ _ _ := tensorHom_fst _ _

private noncomputable def prodHullPoint (X Y : SimplicialObject SSet.{u}) : Y ⟶ prodHull X Y where
  app a := lift (𝟙 _) (toUnit _ ≫ hullPoint.app (X.obj a))
  naturality a b φ := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [prodHull]
    · have h := hullPoint.naturality (X.map φ)
      simp only [prodHull, Category.assoc, lift_snd, tensorHom_snd, lift_snd_assoc]
      rw [← h]
      simp

private noncomputable def prodHullLift : X ⟶ prodHull X Y where
  app a := lift (f.app a) (toPointedHull.app (X.obj a))
  naturality a b φ := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [prodHull]
    · simpa [prodHull] using toPointedHull.naturality (X.map φ)

private lemma prodHullFst_app (a : SimplexCategoryᵒᵖ) :
    weakCategoricalEquivalences ((prodHullFst X Y).app a) := by
  have h : (prodHullFst X Y).app a = Y.obj a ◁ toUnit (pointedHull.obj (X.obj a)) ≫ (ρ_ _).hom := by
    rw [rightUnitor_hom, whiskerLeft_fst]
    rfl
  rw [h]
  exact weakCategoricalEquivalences.comp_mem _ _ ((toUnit_pointedHull _).whiskerLeft _)
    (of_isIso _)

/-- **Levelwise weak categorical equivalences induce weak categorical equivalences on diagonals.**
Let `f : X ⟶ Y` be a map of bisimplicial sets such that `X_m ⟶ Y_m` is a weak categorical
equivalence for every `m`. Then the induced map of diagonals is a weak categorical equivalence. -/
public theorem diag_map (h : ∀ a, weakCategoricalEquivalences (f.app a)) :
    weakCategoricalEquivalences ((SimplicialObject.diag _).map f) := by
  -- The section of the projection of the product to `Y`.
  have hs : prodHullPoint X Y ≫ prodHullFst X Y = 𝟙 Y :=
    NatTrans.ext (funext fun a ↦ lift_fst _ _)
  have hf : prodHullLift f ≫ prodHullFst X Y = f :=
    NatTrans.ext (funext fun a ↦ lift_fst _ _)
  have : Mono (prodHullPoint X Y) := mono_of_mono_fac hs
  have hp : weakCategoricalEquivalences ((SimplicialObject.diag _).map (prodHullFst X Y)) := by
    refine weakCategoricalEquivalences.of_precomp
      ((SimplicialObject.diag _).map (prodHullPoint X Y)) _ (diag_map_of_mono _ fun a ↦ ?_) ?_
    · refine weakCategoricalEquivalences.of_postcomp _ _ (prodHullFst_app (X := X) a) ?_
      rw [← NatTrans.comp_app, hs]
      exact weakCategoricalEquivalences.id_mem _
    · rw [← Functor.map_comp, hs, CategoryTheory.Functor.map_id]
      exact weakCategoricalEquivalences.id_mem _
  have : ∀ a, Mono ((prodHullLift f).app a) := fun a ↦
    have : Mono ((prodHullLift f).app a ≫ snd _ _) := by
      rw [show (prodHullLift f).app a ≫ snd _ _ = toPointedHull.app (X.obj a) from lift_snd _ _]
      infer_instance
    mono_of_mono _ (snd _ _)
  have : Mono (prodHullLift f) := NatTrans.mono_of_mono_app _
  rw [← hf, Functor.map_comp]
  refine weakCategoricalEquivalences.comp_mem _ _ (diag_map_of_mono _ fun a ↦ ?_) hp
  refine weakCategoricalEquivalences.of_postcomp _ _ (prodHullFst_app a) ?_
  rw [← NatTrans.comp_app, hf]
  exact h a

end weakCategoricalEquivalences

end SSet
