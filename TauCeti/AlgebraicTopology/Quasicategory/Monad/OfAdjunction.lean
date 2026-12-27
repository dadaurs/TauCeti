/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.FunctorCategory
public import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.TerminalAdjunct
public import TauCeti.AlgebraicTopology.Quasicategory.Monad.Composition
public import TauCeti.AlgebraicTopology.Quasicategory.Monad.FreeAlgebra
public import TauCeti.AlgebraicTopology.Quasicategory.Slice.IdVertex
import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.Op

/-!
# Coherent monads from terminal arrows to a functor

Let `G : D ⟶ C` be a functor of quasicategories. The endofunctors `U` of `C` together with a natural
transformation `G ≫ U ⟶ G` form a quasicategory, the comma quasicategory `SSet.leftComma` of the
precomposition functor `U ↦ G ≫ U` over `G`. If `z` is a terminal object of it, then the underlying
endofunctor of `z` is an endomorphism object of `G`, and it carries a homotopy coherent monad `T`
that acts on `G`. Hence `G` factors strictly through a functor `K : D ⟶ T.algebras`. This is
`SSet.exists_coherentMonad`. If `G` has a left adjoint `F`, then a terminal object exists and its
underlying endofunctor is `F ≫ G`; see `TauCeti.AlgebraicTopology.Quasicategory.Monad.Comparison`.

The proof applies the extension theorem `SSet.MonadShape.exists_hom` for maps out of the nerve of
the category of finite ordinals to a simplicial monoid of pairs: an endofunctor `U` of `C` with a
lift of `V ↦ V ≫ U` to an endofunctor of the slice of `Fun(D, C)` over `G`. Such a pair amounts to
an object `U` with a natural transformation `G ≫ U ⟶ G`, so that the monoid has a terminal vertex.

## Main definitions and results

* `SSet.CoherentMonad.algebras.ofEquivariant`: the functor to the algebras over `T` given by an
  equivariant family of functors.
* `SSet.exists_coherentMonad`: the coherent monad of a terminal arrow to `G`, and the lift of `G` to
  its algebras.

## References

* J. Lurie, *Higher Algebra*, §4.7.1 and §4.7.3, for endomorphism objects.
* E. Riehl and D. Verity, *Homotopy coherent adjunctions and the formal theory of monads*,
  Adv. Math. 286 (2016), 802–888.
* The Golden Library (`formal-math-library/quantum-topology`), `Canon/Lemmas/InfinityCat/Monadicity`
  (Apache 2.0), obtains the monad of an adjunction from a terminal object in the same way, for
  algebra objects of a monoidal quasicategory.
-/

public section

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory Limits
  MonoidalClosed

namespace SSet

variable {C D : SSet.{u}} (G : D ⟶ C)

/-- The simplicial set of functors `D ⟶ C` with a natural transformation to `G`. -/
private noncomputable abbrev functorsOver : SSet.{u} :=
  slice (const ((ihomObj₀Equiv D C).symm G) : Δ[0] ⟶ (ihom D).obj C)

/-- The forgetful functor from the functors over `G` to all functors. -/
private noncomputable abbrev functorsOverπ : functorsOver G ⟶ (ihom D).obj C := slice.π _

/-- The endofunctors of the simplicial set of functors over `G`. -/
private noncomputable abbrev endOver : SSet.{u} :=
  (ihom (functorsOver G)).obj (functorsOver G)

/-- An endofunctor `U` of `C` sends a functor `V : D ⟶ C` over `G` to `V ≫ U`. -/
private noncomputable def postcompπ :
    (ihom C).obj C ⟶ (ihom (functorsOver G)).obj ((ihom D).obj C) :=
  curry (lift (snd _ _) (fst _ _ ≫ functorsOverπ G) ≫ ihomComp D C C)

private lemma ihomEval_postcompπ {Δ : SimplexCategoryᵒᵖ} (x : ((ihom C).obj C).obj Δ)
    (s : (functorsOver G).obj Δ) : ihomEval s ((postcompπ G).app Δ x) =
      (ihomComp D C C).app Δ (x, (functorsOverπ G).app Δ s) :=
  ihomEval_curry _ _ _

/-- The simplicial monoid of pairs of an endofunctor `U` of `C` and a lift of `V ↦ V ≫ U` to an
endofunctor of the simplicial set of functors over `G`. -/
private noncomputable def endPairs :
    ((ihom C).obj C ⊗ endOver G).Subcomplex where
  obj Δ := {p | ∀ ⦃Δ' : SimplexCategoryᵒᵖ⦄ (α : Δ ⟶ Δ') (s : (functorsOver G).obj Δ'),
    (functorsOverπ G).app Δ' (ihomEval s ((endOver G).map α p.2)) =
      (ihomComp D C C).app Δ' (((ihom C).obj C).map α p.1, (functorsOverπ G).app Δ' s)}
  map {Δ Δ'} β p hp Δ'' α s := by
    have := hp (β ≫ α) s
    rw [Functor.map_comp, Functor.map_comp, ConcreteCategory.comp_apply,
      ConcreteCategory.comp_apply] at this
    exact this

variable {G}

private noncomputable def endPairs.fst : (endPairs G : SSet) ⟶ (ihom C).obj C :=
  (endPairs G).ι ≫ CartesianMonoidalCategory.fst _ _

private noncomputable def endPairs.snd :
    (endPairs G : SSet) ⟶ endOver G :=
  (endPairs G).ι ≫ CartesianMonoidalCategory.snd _ _

private lemma endPairs.snd_comp : endPairs.snd (G := G) ≫ (ihom _).map (functorsOverπ G) =
    endPairs.fst ≫ postcompπ G := by
  refine hom_ext_app fun Δ p ↦ ihomEval_ext fun Δ' α s ↦ ?_
  have := p.property α s
  rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply]
  change ihomEval s (((ihom _).map (functorsOverπ G)).app Δ' _) =
    ihomEval s ((postcompπ G).app Δ' _)
  rw [ihomEval_ihom_map, ihomEval_postcompπ]
  exact this

private lemma endPairs.exists_lift {K : SSet.{u}} (u : K ⟶ (ihom C).obj C)
    (v : K ⟶ endOver G)
    (h : v ≫ (ihom _).map (functorsOverπ G) = u ≫ postcompπ G) :
    ∃ l : K ⟶ endPairs G, l ≫ endPairs.fst = u ∧ l ≫ endPairs.snd = v := by
  have hr : Subcomplex.range (lift u v) ≤ endPairs G := by
    rintro Δ _ ⟨k, rfl⟩ Δ' α s
    have := congrArg (fun f ↦ ihomEval s (f.app Δ' (K.map α k))) h
    change ihomEval s (((ihom _).map (functorsOverπ G)).app Δ' (v.app Δ' _)) =
      ihomEval s ((postcompπ G).app Δ' (u.app Δ' _)) at this
    rw [ihomEval_ihom_map, ihomEval_postcompπ, NatTrans.naturality_apply,
      NatTrans.naturality_apply] at this
    exact this
  refine ⟨Subcomplex.lift (lift u v) hr, ?_, ?_⟩
  · rw [endPairs.fst, Subcomplex.lift_ι_assoc, lift_fst]
  · rw [endPairs.snd, Subcomplex.lift_ι_assoc, lift_snd]

private lemma endPairs.hom_ext {K : SSet.{u}} {f g : K ⟶ endPairs G}
    (h₁ : f ≫ endPairs.fst = g ≫ endPairs.fst) (h₂ : f ≫ endPairs.snd = g ≫ endPairs.snd) :
    f = g := by
  rw [← cancel_mono (endPairs G).ι]
  ext1
  · simpa only [endPairs.fst, Category.assoc] using h₁
  · simpa only [endPairs.snd, Category.assoc] using h₂

private noncomputable instance (Δ : SimplexCategoryᵒᵖ) : Monoid ((endPairs G : SSet).obj Δ) where
  one := ⟨(ihomId C Δ, ihomId _ Δ), fun Δ' α s ↦ by
    rw [map_ihomId, map_ihomId, ihomEval_ihomId, ihomComp_ihomId_left]⟩
  mul p q := ⟨((ihomComp C C C).app Δ (p.val.1, q.val.1),
      (ihomComp _ _ _).app Δ (p.val.2, q.val.2)), fun Δ' α s ↦ by
    rw [map_ihomComp, map_ihomComp, ihomEval_ihomComp, p.property, q.property, ihomComp_assoc]⟩
  one_mul p := Subtype.ext (Prod.ext (ihomComp_ihomId_left _) (ihomComp_ihomId_left _))
  mul_one p := Subtype.ext (Prod.ext (ihomComp_ihomId_right _) (ihomComp_ihomId_right _))
  mul_assoc p q r := Subtype.ext (Prod.ext (ihomComp_assoc _ _ _) (ihomComp_assoc _ _ _))

private instance : IsSimplicialMonoid (endPairs G : SSet) where
  map_one α := Subtype.ext (Prod.ext (map_ihomId α) (map_ihomId α))
  map_mul α _ _ := Subtype.ext (Prod.ext (map_ihomComp α _ _) (map_ihomComp α _ _))

variable (G) in
/-- The functor `G` with its identity transformation. -/
private noncomputable abbrev idOver : (functorsOver G) _⦋0⦌ :=
  slice.idVertex ((ihomObj₀Equiv D C).symm G)

private lemma postcompπ_evalAt : postcompπ G ≫ evalAt (idOver G) _ = (pre G).app C := by
  refine hom_ext_app fun Δ x ↦ ihomEval_ext fun Δ' α d ↦ ?_
  have hα : (functorsOverπ G).app Δ' ((functorsOver G).map ((Δ'.unop.const ⦋0⦌ 0).op) (idOver G)) =
      ((ihom D).obj C).map (Δ'.unop.const ⦋0⦌ 0).op ((ihomObj₀Equiv D C).symm G) := by
    rw [NatTrans.naturality_apply, slice.π_app_idVertex]
  rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply]
  change ihomEval d ((evalAt (idOver G) _).app Δ' ((postcompπ G).app Δ' _)) = _
  rw [ihomEval_const_vertex, const_app_eq_map _ (Δ'.unop.const ⦋0⦌ 0).op, ihomEval_postcompπ,
    ihomEval_ihomComp, hα, ihomEval_map_ihomObj₀Equiv_symm, ihomEval_pre]

variable (G) in
private lemma leg_idOver_edge (k : Δ[0] _⦋0⦌) :
    (slice.leg (idOver G) k).edge = (Edge.id ((ihomObj₀Equiv D C).symm G)).edge := by
  rw [slice.leg_edge, slice.objEquiv_idVertex_coe, comp_const, comp_const, Edge.id_edge,
    σ_zero_eq_yonedaEquiv_const]

private lemma isFamily_uncurry_ihomSwapEquiv {T : CoherentMonad C}
    {q : nerve AlgebraShape.{u} ⟶ (ihom D).obj C} (hq : (T.cotensor D).IsEquivariant q) :
    CoherentMonad.algebras.IsFamily T (uncurry (ihomSwapEquiv _ _ _ q)) := fun Δ a w d ↦ by
  rw [← ihomEval_app, ← ihomEval_app, ihomEval_ihomSwapEquiv, ihomEval_ihomSwapEquiv, hq,
    CoherentMonad.ihomEval_cotensor_smul]

/-- The family of algebras given by an equivariant map from the nerve of `SSet.AlgebraShape` to
`Fun(D, C)`. -/
noncomputable def CoherentMonad.algebras.ofEquivariant {T : CoherentMonad C}
    (q : nerve AlgebraShape.{u} ⟶ (ihom D).obj C) (hq : (T.cotensor D).IsEquivariant q) :
    D ⟶ T.algebras :=
  ofFamily (uncurry (ihomSwapEquiv _ _ _ q)) (isFamily_uncurry_ihomSwapEquiv hq)

@[simp]
lemma CoherentMonad.algebras.eval_ofEquivariant {T : CoherentMonad C}
    (q : nerve AlgebraShape.{u} ⟶ (ihom D).obj C) (hq : (T.cotensor D).IsEquivariant q)
    {Δ : SimplexCategoryᵒᵖ} (w : (nerve AlgebraShape.{u}).obj Δ) (d : D.obj Δ) :
    eval.app Δ (w, (ofEquivariant q hq).app Δ d) = ihomEval d (q.app Δ w) := by
  rw [ofEquivariant, eval_ofFamily, ← ihomEval_app, ihomEval_ihomSwapEquiv]

variable [C.Quasicategory]

/-- Families of pairs of endomorphisms are constructed by prescribing the endofunctor of `C` and
the value at the identity transformation of `G`. -/
private lemma endPairs.exists_extension {K L : SSet.{u}} (i : K ⟶ L) [Mono i] (τ : K ⟶ endPairs G)
    (u : L ⟶ (ihom C).obj C) (s : L ⟶ functorsOver G) (h : u ≫ (pre G).app C = s ≫ functorsOverπ G)
    (hu : i ≫ u = τ ≫ endPairs.fst) (hs : i ≫ s = τ ≫ endPairs.snd ≫ evalAt (idOver G) _) :
    ∃ l : L ⟶ endPairs G, i ≫ l = τ ∧ l ≫ endPairs.fst = u ∧
      l ≫ endPairs.snd ≫ evalAt (idOver G) _ = s := by
  obtain ⟨v, hv, hv', hv''⟩ := exists_lift_evalAt (functorsOverπ G) (idOver G)
    (slice.isTerminalVertex_idVertex _).rightAnodyneExtensions_const i (τ ≫ endPairs.snd)
    (u ≫ postcompπ G) s (by rw [reassoc_of% hu, Category.assoc, endPairs.snd_comp])
    (by rw [hs, Category.assoc]) (by rw [Category.assoc, postcompπ_evalAt, h])
  obtain ⟨l, hl, hl'⟩ := endPairs.exists_lift u v hv'
  exact ⟨l, endPairs.hom_ext (by rw [Category.assoc, hl, hu]) (by rw [Category.assoc, hl', hv]),
    hl, by rw [reassoc_of% hl', hv'']⟩

/-- A terminal pair `(U, V)` of an endofunctor `U` of `C` and a natural transformation from `G ≫ U`
to `G` underlies a coherent monad acting on the functors over `G`. -/
private lemma exists_monads {z : (leftComma ((pre G).app C) ((ihomObj₀Equiv D C).symm G)) _⦋0⦌}
    (hz : (leftComma ((pre G).app C) ((ihomObj₀Equiv D C).symm G)).IsTerminalVertex z) :
    ∃ (T : CoherentMonad C) (T' : CoherentMonad (functorsOver G)),
      (∀ ⦃Δ⦄ (a : (nerve MonadShape.{u}).obj Δ) (s : (functorsOver G).obj Δ),
        (functorsOverπ G).app Δ (T'.smul a s) =
          (T.cotensor D).smul a ((functorsOverπ G).app Δ s)) ∧
      T.endofunctor = ihomObj₀Equiv C C ((leftComma.π _ _).app _ z) ∧
      T'.smul (MonadShape.vertex 1) (idOver G) = (leftComma.toSlice _ _).app _ z := by
  have hv {v w : (leftComma ((pre G).app C) ((ihomObj₀Equiv D C).symm G)) _⦋0⦌}
      (h : (leftComma.π _ _).app _ v = (leftComma.π _ _).app _ w)
      (h' : (leftComma.toSlice _ _).app _ v = (leftComma.toSlice _ _).app _ w) : v = w :=
    yonedaEquiv.symm.injective ((leftComma.isPullback _ _).hom_ext
      (by rw [yonedaEquiv_symm_comp, h, yonedaEquiv_symm_comp])
      (by rw [yonedaEquiv_symm_comp, h', yonedaEquiv_symm_comp]))
  have sq := leftComma.isPullback ((pre G).app C) ((ihomObj₀Equiv D C).symm G)
  obtain ⟨e, -, he, he'⟩ := endPairs.exists_extension (G := G) (initial.to (Δ[0] : SSet.{u})) (initial.to _)
    (yonedaEquiv.symm z ≫ leftComma.π _ _) (yonedaEquiv.symm z ≫ leftComma.toSlice _ _)
    (by rw [Category.assoc, Category.assoc, sq.w]) (initial.hom_ext _ _) (initial.hom_ext _ _)
  have he₁ : endPairs.fst.app _ (yonedaEquiv e) = (leftComma.π _ _).app _ z := by
    rw [← yonedaEquiv_comp, he, yonedaEquiv_comp, Equiv.apply_symm_apply]
  have he₂ : (evalAt (idOver G) _).app _ (endPairs.snd.app _ (yonedaEquiv e)) =
      (leftComma.toSlice _ _).app _ z := by
    rw [← yonedaEquiv_comp, ← yonedaEquiv_comp, Category.assoc, he', yonedaEquiv_comp,
      Equiv.apply_symm_apply]
  obtain ⟨F, h₁, h₂, hF⟩ := MonadShape.exists_hom (P := (endPairs G : SSet)) (yonedaEquiv e)
    fun n τ hτ ↦ by
      have hw : (τ ≫ endPairs.fst) ≫ (pre G).app C =
          (τ ≫ endPairs.snd ≫ evalAt (idOver G) _) ≫ functorsOverπ G := by
        rw [Category.assoc, Category.assoc, Category.assoc, ← ihom_map_evalAt,
          reassoc_of% endPairs.snd_comp, postcompπ_evalAt]
      let τ' := sq.lift _ _ hw
      have hτ₁ : τ' ≫ leftComma.π _ _ = τ ≫ endPairs.fst := sq.lift_fst _ _ _
      have hτ₂ : τ' ≫ leftComma.toSlice _ _ = τ ≫ endPairs.snd ≫ evalAt (idOver G) _ :=
        sq.lift_snd _ _ _
      obtain ⟨σ, hσ⟩ := (isTerminalVertex_iff_last_vertex _).1 hz τ' (hv
        ((ConcreteCategory.congr_hom (NatTrans.congr_app hτ₁ _) _).trans
          ((congrArg (endPairs.fst.app _) hτ).trans he₁))
        ((ConcreteCategory.congr_hom (NatTrans.congr_app hτ₂ _) _).trans
          ((congrArg (fun x ↦ (evalAt (idOver G) _).app _ (endPairs.snd.app _ x)) hτ).trans he₂)))
      obtain ⟨l, hl, -, -⟩ := endPairs.exists_extension ∂Δ[n + 1].ι τ (σ ≫ leftComma.π _ _)
        (σ ≫ leftComma.toSlice _ _) (by rw [Category.assoc, Category.assoc, sq.w])
        (by rw [← Category.assoc, ← hσ, sq.lift_fst]) (by rw [← Category.assoc, ← hσ, hτ₂])
      exact ⟨l, hl⟩
  have hu (Δ) : (F ≫ endPairs.fst).app Δ 1 = ihomId C Δ := congrArg (endPairs.fst.app Δ) (h₁ Δ)
  have hu' (Δ a b) : (F ≫ endPairs.fst).app Δ (a * b) = (ihomComp C C C).app Δ
      ((F ≫ endPairs.fst).app Δ a, (F ≫ endPairs.fst).app Δ b) :=
    congrArg (endPairs.fst.app Δ) (h₂ Δ a b)
  have hv₁ (Δ) : (F ≫ endPairs.snd).app Δ 1 = ihomId _ Δ := congrArg (endPairs.snd.app Δ) (h₁ Δ)
  have hv₂ (Δ a b) : (F ≫ endPairs.snd).app Δ (a * b) = (ihomComp _ _ _).app Δ
      ((F ≫ endPairs.snd).app Δ a, (F ≫ endPairs.snd).app Δ b) :=
    congrArg (endPairs.snd.app Δ) (h₂ Δ a b)
  refine ⟨.ofHom _ hu hu', .ofHom _ hv₁ hv₂, fun Δ a s ↦ ?_, ?_, ?_⟩
  · rw [CoherentMonad.ofHom_smul, CoherentMonad.ofHom_cotensor_smul]
    have := (F.app Δ a).property (𝟙 Δ) s
    rw [Functor.map_id_apply, Functor.map_id_apply] at this
    exact this
  · rw [CoherentMonad.endofunctor, CoherentMonad.ofHom_pow]
    exact congrArg (ihomObj₀Equiv C C) ((congrArg (endPairs.fst.app _) hF).trans he₁)
  · rw [CoherentMonad.ofHom_smul]
    refine .trans ?_ ((congrArg (fun x ↦ (evalAt (idOver G) _).app _ (endPairs.snd.app _ x))
      hF).trans he₂)
    rw [ihomEval_const_vertex, const_app_eq_map _ (𝟙 _), Functor.map_id_apply]
    rfl

/-- **Construction of a coherent monad and a comparison functor.** Let `G : D ⟶ C` be a functor and
let `(U, V)` be a terminal pair of an endofunctor `U` of `C` and a natural transformation `V` from
`G ≫ U` to `G`. Then `U` underlies a coherent monad `T` and `G` lifts to a functor from `D` to the
algebras over `T`, such that the action of `T` on the algebra of an object `d` is given by `V`. -/
theorem exists_coherentMonad
    {z : (leftComma ((pre G).app C) ((ihomObj₀Equiv D C).symm G)) _⦋0⦌}
    (hz : (leftComma ((pre G).app C) ((ihomObj₀Equiv D C).symm G)).IsTerminalVertex z) :
    ∃ (T : CoherentMonad C) (K : D ⟶ T.algebras),
      T.endofunctor = ihomObj₀Equiv C C ((leftComma.π _ _).app _ z) ∧ K ≫ T.forget = G ∧
      ∃ a : ((ihom D).obj C).Edge (((pre G).app C).app _ ((leftComma.π _ _).app _ z))
          ((ihomObj₀Equiv D C).symm G),
        HomotopyCategory.homMk a = HomotopyCategory.homMk (leftComma.leg z) ∧
        ∀ d : D _⦋1⦌, CoherentMonad.algebras.eval.app _ (AlgebraShape.counitEdge.val, K.app _ d) =
          ihomEval d a.edge := by
  obtain ⟨T, T', hT, hT₁, hT'⟩ := exists_monads hz
  obtain ⟨F, hF, hF₀⟩ := AlgebraShape.exists_equivariant T' (idOver G) fun n τ hτ ↦ by
    obtain ⟨σ, hσ⟩ := (isTerminalVertex_iff_last_vertex _).1
      (slice.isTerminalVertex_idVertex ((ihomObj₀Equiv D C).symm G)) τ hτ
    exact ⟨σ, hσ.symm⟩
  let q := F ≫ functorsOverπ G
  have hq : (T.cotensor D).IsEquivariant q := fun Δ a w ↦
    (congrArg ((functorsOverπ G).app Δ) (hF a w)).trans (hT a _)
  refine ⟨T, CoherentMonad.algebras.ofEquivariant q hq, hT₁, ?_, ?_⟩
  · refine hom_ext_app fun Δ d ↦ ?_
    have α : op ⦋0⦌ ⟶ Δ := (Δ.unop.const ⦋0⦌ 0).op
    change T.forget.app Δ ((CoherentMonad.algebras.ofEquivariant q hq).app Δ d) = _
    rw [CoherentMonad.algebras.forget_app, CoherentMonad.algebras.eval_ofEquivariant,
      ← AlgebraShape.map_vertex_zero α, NatTrans.naturality_apply]
    refine .trans (congrArg (fun x ↦ ihomEval d (((ihom D).obj C).map α x)) ?_)
      (ihomEval_map_ihomObj₀Equiv_symm G α d)
    exact (congrArg ((functorsOverπ G).app _) hF₀).trans (slice.π_app_idVertex _)
  · have h₀ : (nerve AlgebraShape.{u}).δ 0 AlgebraShape.counitEdge.val = AlgebraShape.vertex 0 :=
      (congrArg Subtype.val AlgebraShape.δ_zero_counitEdge).trans
        (ComposableArrows.ext₀ (AlgebraShape.ext rfl))
    have h₁ : (nerve AlgebraShape.{u}).δ 1 AlgebraShape.counitEdge.val =
        MonadShape.vertex 1 • AlgebraShape.vertex 0 :=
      (congrArg Subtype.val AlgebraShape.δ_one_counitEdge).trans
        (ComposableArrows.ext₀ (AlgebraShape.ext rfl))
    let e : (functorsOver G).Edge ((leftComma.toSlice _ _).app _ z) (idOver G) :=
      ((Edge.mk AlgebraShape.counitEdge.val h₁ h₀).map F).ofEq
        ((hF _ _).trans ((congrArg _ hF₀).trans hT')) hF₀
    let a : ((ihom D).obj C).Edge (((pre G).app C).app _ ((leftComma.π _ _).app _ z))
        ((ihomObj₀Equiv D C).symm G) :=
      (e.map (functorsOverπ G)).ofEq (ConcreteCategory.congr_hom
        (NatTrans.congr_app (leftComma.isPullback _ _).w.symm _) z) (slice.π_app_idVertex _)
    refine ⟨a, ?_, fun d ↦ CoherentMonad.algebras.eval_ofEquivariant _ _ _ _⟩
    have k : Δ[0] _⦋0⦌ := yonedaEquiv (𝟙 _)
    have := HomotopyCategory.homMk_comp_homMk_eq_of_edge_eq
      (e := e.map (functorsOverπ G)) (e' := a) (f' := Edge.id _)
      (g' := leftComma.leg z) rfl (leg_idOver_edge G k) (leftComma.leg_toSlice_edge z k)
      (HomotopyCategory.homMk_comp_homMk (slice.legCompStruct e k))
    rw [HomotopyCategory.homMk_id] at this
    exact (Category.comp_id _).symm.trans this

end SSet
