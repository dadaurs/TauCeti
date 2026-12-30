/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Monad.Free
public import TauCeti.AlgebraicTopology.SimplicialSet.WeaklyContractible
public import TauCeti.AlgebraicTopology.SimplicialSet.InternalHom.Basic
public import TauCeti.CategoryTheory.Monoidal.Closed.Swap

/-!
# Algebras over a coherent monad

Let `T` be a homotopy coherent monad on a simplicial set `X`, that is, a strict action on `X` of
the nerve of the category `SSet.MonadShape` of finite ordinals. Following Riehl and Verity,
*Homotopy coherent adjunctions and the formal theory of monads*, §6, the simplicial set of
algebras over `T` is the simplicial set of equivariant maps to `X` from the nerve of the category
`SSet.AlgebraShape` of finite ordinals with a top element. The value of an algebra at the ordinal
`c` with a top element is `T^c x`, where `x`, the value at `0`, is the underlying object, and the
map `1 ⟶ 0` gives the structure map `T x ⟶ x`.

Since the nerve of `SSet.AlgebraShape` is levelwise a free module on simplices with last vertex
`0`, extending a map `A ⟶ T.algebras` along a monomorphism `A ⟶ B` amounts to extending the
underlying map `A ⟶ X` to `B` and then to solving lifting problems in `X` for the products of
`∂Δ[n + 1] ⟶ Δ[n + 1]` with `A ⟶ B`. This is `SSet.CoherentMonad.algebras.exists_extension`, from
which all the properties of `T.algebras` will be deduced.

## Main definitions and results

* `SSet.CoherentMonad.cotensor T B`: the coherent monad on `Fun(B, X)` induced by `T`.
* `SSet.CoherentMonad.algebras T`: the simplicial set of algebras, and
  `SSet.CoherentMonad.algebras.homEquiv`, its universal property.
* `SSet.CoherentMonad.forget T`: the forgetful map `T.algebras ⟶ X`.
* `SSet.CoherentMonad.pow T c`: the endofunctor `T^c`.
* `SSet.CoherentMonad.algebras.exists_extension`: the extension theorem.
-/

public section

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory Limits
  MonoidalClosed

namespace SSet

lemma map_app_prod {K Y Z : SSet.{u}} (f : K ⊗ Y ⟶ Z) {Δ Δ' : SimplexCategoryᵒᵖ} (α : Δ ⟶ Δ')
    (k : K.obj Δ) (y : Y.obj Δ) :
    Z.map α (f.app Δ (k, y)) = f.app Δ' (K.map α k, Y.map α y) :=
  (NatTrans.naturality_apply f α ((k, y) : (K ⊗ Y).obj Δ)).symm

lemma hom_ext_app {X Y : SSet.{u}} {f g : X ⟶ Y}
    (h : ∀ (Δ : SimplexCategoryᵒᵖ) (x : X.obj Δ), f.app Δ x = g.app Δ x) : f = g := by
  ext Δ x
  exact h Δ x

lemma const_app_eq_map {X Y : SSet.{u}} (x : X _⦋0⦌) {Δ : SimplexCategoryᵒᵖ} (α : op ⦋0⦌ ⟶ Δ)
    (y : Y.obj Δ) : (const x : Y ⟶ X).app Δ y = X.map α x := by
  obtain rfl : α = (Δ.unop.const ⦋0⦌ 0).op := Quiver.Hom.unop_inj (Subsingleton.elim _ _)
  rfl

section Evaluation

variable {B X : SSet.{u}}

/-- The value of a simplex of `Fun(B, X)` at a simplex of `B` of the same dimension. -/
@[expose]
def ihomEval {Δ : SimplexCategoryᵒᵖ} (b : B.obj Δ) (x : ((ihom B).obj X).obj Δ) : X.obj Δ :=
  ((ihom.ev B).app X).app Δ (b, x)

lemma ihomEval_app {K : SSet.{u}} (φ : K ⟶ (ihom B).obj X) {Δ : SimplexCategoryᵒᵖ} (b : B.obj Δ)
    (k : K.obj Δ) : ihomEval b (φ.app Δ k) = (uncurry φ).app Δ (b, k) := by
  rw [uncurry_eq]
  rfl

@[simp]
lemma ihomEval_curry {K : SSet.{u}} (g : B ⊗ K ⟶ X) {Δ : SimplexCategoryᵒᵖ} (b : B.obj Δ)
    (k : K.obj Δ) : ihomEval b ((curry g).app Δ k) = g.app Δ (b, k) := by
  rw [ihomEval_app, uncurry_curry]

lemma map_ihomEval {Δ Δ' : SimplexCategoryᵒᵖ} (α : Δ ⟶ Δ') (b : B.obj Δ)
    (x : ((ihom B).obj X).obj Δ) :
    X.map α (ihomEval b x) = ihomEval (B.map α b) (((ihom B).obj X).map α x) :=
  map_app_prod _ α b x

/-- Simplices of `Fun(B, X)` are determined by the values of their images under simplicial
operators. -/
lemma ihomEval_ext {Δ : SimplexCategoryᵒᵖ} {x y : ((ihom B).obj X).obj Δ}
    (h : ∀ ⦃Δ' : SimplexCategoryᵒᵖ⦄ (α : Δ ⟶ Δ') (b : B.obj Δ'),
      ihomEval b (((ihom B).obj X).map α x) = ihomEval b (((ihom B).obj X).map α y)) : x = y := by
  obtain ⟨Δ⟩ := Δ
  apply yonedaEquiv.symm.injective
  apply uncurry_injective
  ext Δ' ⟨b, s⟩
  have hs (z : ((ihom B).obj X).obj (op Δ)) : (yonedaEquiv.symm z).app Δ' s =
      ((ihom B).obj X).map (stdSimplex.objEquiv s).op z := rfl
  have := h (stdSimplex.objEquiv s).op b
  rw [← hs x, ← hs y, ihomEval_app, ihomEval_app] at this
  exact this

@[simp]
lemma ihomEval_pre {A : SSet.{u}} (i : A ⟶ B) {Δ : SimplexCategoryᵒᵖ} (a : A.obj Δ)
    (x : ((ihom B).obj X).obj Δ) :
    ihomEval a (((pre i).app X).app Δ x) = ihomEval (i.app Δ a) x := by
  have h : uncurry ((pre i).app X) = i ▷ _ ≫ (ihom.ev B).app X := by
    rw [← Category.id_comp ((pre i).app X), uncurry_pre_app, uncurry_id_eq_ev]
  rw [ihomEval_app, h]
  rfl

@[simp]
lemma ihomEval_ihomSwapEquiv {S : SSet.{u}} (τ : S ⟶ (ihom B).obj X) {Δ : SimplexCategoryᵒᵖ}
    (s : S.obj Δ) (b : B.obj Δ) :
    ihomEval s ((ihomSwapEquiv B S X τ).app Δ b) = ihomEval b (τ.app Δ s) := by
  rw [ihomSwapEquiv_apply, ihomEval_curry, ihomEval_app]
  rfl

lemma ihomEval_const_vertex (x₀ : B _⦋0⦌) {Δ : SimplexCategoryᵒᵖ} (x : ((ihom B).obj X).obj Δ) :
    (evalAt x₀ X).app Δ x = ihomEval ((const x₀ : (ihom B).obj X ⟶ B).app Δ x) x := by
  rw [evalAt_eq]
  rfl

end Evaluation

namespace CoherentMonad

variable {X : SSet.{u}} (T : CoherentMonad X) (B : SSet.{u})

/-- The action underlying `SSet.CoherentMonad.cotensor`. -/
private noncomputable def cotensorAct :
    nerve MonadShape.{u} ⊗ (ihom B).obj X ⟶ (ihom B).obj X :=
  curry (lift (snd _ _ ≫ fst _ _) (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ (ihom.ev B).app X) ≫ T.act)

private lemma ihomEval_cotensorAct {Δ : SimplexCategoryᵒᵖ} (a : (nerve MonadShape.{u}).obj Δ)
    (x : ((ihom B).obj X).obj Δ) (b : B.obj Δ) :
    ihomEval b ((T.cotensorAct B).app Δ (a, x)) = T.smul a (ihomEval b x) :=
  (ihomEval_curry _ _ _).trans (T.act_app _ _)

private lemma map_cotensorAct {Δ Δ' : SimplexCategoryᵒᵖ} (α : Δ ⟶ Δ')
    (a : (nerve MonadShape.{u}).obj Δ) (x : ((ihom B).obj X).obj Δ) :
    ((ihom B).obj X).map α
        ((T.cotensorAct B).app Δ ((a, x) : (nerve MonadShape.{u} ⊗ (ihom B).obj X).obj Δ)) =
      (T.cotensorAct B).app Δ' (((nerve MonadShape.{u}).map α a, ((ihom B).obj X).map α x) :
        (nerve MonadShape.{u} ⊗ (ihom B).obj X).obj Δ') :=
  map_app_prod _ α a x

/-- The coherent monad on `Fun(B, X)` induced by a coherent monad on `X`. -/
noncomputable def cotensor : CoherentMonad ((ihom B).obj X) where
  act := T.cotensorAct B
  one_act {Δ} x := ihomEval_ext fun Δ' α b ↦ by
    rw [map_cotensorAct, ihomEval_cotensorAct, MonadShape.nerve_map_one, T.one_smul]
  mul_act {Δ} a a' x := ihomEval_ext fun Δ' α b ↦ by
    rw [map_cotensorAct, ihomEval_cotensorAct, MonadShape.nerve_map_mul, T.mul_smul,
      map_cotensorAct, map_cotensorAct, ihomEval_cotensorAct, ihomEval_cotensorAct]

/-- The induced monad on `Fun(B, X)` acts pointwise. -/
@[simp]
lemma ihomEval_cotensor_smul {Δ : SimplexCategoryᵒᵖ} (a : (nerve MonadShape.{u}).obj Δ)
    (x : ((ihom B).obj X).obj Δ) (b : B.obj Δ) :
    ihomEval b ((T.cotensor B).smul a x) = T.smul a (ihomEval b x) :=
  T.ihomEval_cotensorAct B a x b

lemma pre_app_cotensor_smul {A B : SSet.{u}} (i : A ⟶ B) {Δ : SimplexCategoryᵒᵖ}
    (a : (nerve MonadShape.{u}).obj Δ) (x : ((ihom B).obj X).obj Δ) :
    ((pre i).app X).app Δ ((T.cotensor B).smul a x) =
      (T.cotensor A).smul a (((pre i).app X).app Δ x) :=
  ihomEval_ext fun Δ' α b ↦ by
    rw [← NatTrans.naturality_apply, map_smul, map_smul, ihomEval_pre, ihomEval_cotensor_smul,
      ihomEval_cotensor_smul, ← NatTrans.naturality_apply, ihomEval_pre]

/-- The endofunctor `T^c` of `X` given by a coherent monad `T`. -/
noncomputable def pow (c : ℕ) : X ⟶ X :=
  lift (const (MonadShape.vertex c)) (𝟙 X) ≫ T.act

lemma pow_def (c : ℕ) : T.pow c = lift (const (MonadShape.vertex c)) (𝟙 X) ≫ T.act := (rfl)

lemma pow_app (c : ℕ) {Δ : SimplexCategoryᵒᵖ} (x : X.obj Δ) :
    (T.pow c).app Δ x =
      T.smul ((const (MonadShape.vertex c) : X ⟶ nerve MonadShape.{u}).app Δ x) x :=
  T.act_app _ _

lemma pow_app_eq (c : ℕ) {Δ : SimplexCategoryᵒᵖ} (α : op ⦋0⦌ ⟶ Δ) (x : X.obj Δ) :
    (T.pow c).app Δ x = T.smul ((nerve MonadShape.{u}).map α (MonadShape.vertex c)) x := by
  rw [pow_app, const_app_eq_map _ α]

lemma pow_app_vertex (c : ℕ) (x : X _⦋0⦌) :
    (T.pow c).app _ x = T.smul (MonadShape.vertex c) x := by
  rw [T.pow_app_eq c (𝟙 _), Functor.map_id_apply]

@[simp]
lemma pow_zero : T.pow 0 = 𝟙 X := by
  ext Δ x
  exact (T.pow_app 0 x).trans (T.one_smul x)

lemma pow_add (c d : ℕ) : T.pow (c + d) = T.pow d ≫ T.pow c := by
  ext Δ x
  have α : op ⦋0⦌ ⟶ Δ := (Δ.unop.const ⦋0⦌ 0).op
  refine (T.pow_app_eq _ α x).trans (.trans ?_ (T.pow_app_eq c α _).symm)
  refine .trans ?_ (congrArg _ (T.pow_app_eq d α x).symm)
  rw [← T.mul_smul, ← MonadShape.nerve_map_mul, MonadShape.vertex_add]

/-- The underlying endofunctor of a coherent monad. -/
noncomputable abbrev endofunctor : X ⟶ X := T.pow 1

/-- On objects, the powers of the monad are the iterates of the endofunctor. -/
lemma pow_app_eq_iterate (c : ℕ) (x : X _⦋0⦌) :
    (T.pow c).app _ x = (T.endofunctor.app (op ⦋0⦌))^[c] x := by
  induction c generalizing x with
  | zero => rw [pow_zero]; rfl
  | succ c ih =>
    rw [pow_add, Function.iterate_succ_apply, ← ih]
    rfl

lemma cotensor_smul_vertex (c : ℕ) (v : B ⟶ X) :
    (T.cotensor B).smul (MonadShape.vertex c) ((ihomObj₀Equiv B X).symm v) =
      (ihomObj₀Equiv B X).symm (v ≫ T.pow c) := by
  have h₀ (w : B ⟶ X) {Δ' : SimplexCategoryᵒᵖ} (α : op ⦋0⦌ ⟶ Δ') (b : B.obj Δ') :
      ihomEval b (((ihom B).obj X).map α ((ihomObj₀Equiv B X).symm w)) =
        w.app Δ' b := by
    rw [← const_app_eq_map _ α b, const_ihomObj₀Equiv_symm, ihomEval_curry]
    rfl
  refine ihomEval_ext fun Δ' α b ↦ ?_
  rw [map_smul, ihomEval_cotensor_smul, h₀, h₀]
  exact (T.pow_app_eq c α _).symm

/-- The simplicial set of algebras over a coherent monad `T` on `X`: the equivariant maps to `X`
from the nerve of the category of finite ordinals with a top element. -/
noncomputable def algebras : ((ihom (nerve AlgebraShape.{u})).obj X).Subcomplex where
  obj Δ := {x | ∀ ⦃Δ' : SimplexCategoryᵒᵖ⦄ (α : Δ ⟶ Δ') (a : (nerve MonadShape.{u}).obj Δ')
    (w : (nerve AlgebraShape.{u}).obj Δ'),
      ihomEval (a • w) (((ihom (nerve AlgebraShape.{u})).obj X).map α x) =
        T.smul a (ihomEval w (((ihom (nerve AlgebraShape.{u})).obj X).map α x))}
  map {Δ Δ'} β x hx Δ'' α a w := by
    have := hx (β ≫ α) a w
    rwa [Functor.map_comp, ConcreteCategory.comp_apply] at this

namespace algebras

variable {T}

variable (T) in
/-- A map `nerve AlgebraShape ⊗ K ⟶ X` is a family of algebras if it is equivariant. -/
@[expose]
def IsFamily {K : SSet.{u}} (g : nerve AlgebraShape.{u} ⊗ K ⟶ X) : Prop :=
  ∀ ⦃Δ : SimplexCategoryᵒᵖ⦄ (a : (nerve MonadShape.{u}).obj Δ)
    (w : (nerve AlgebraShape.{u}).obj Δ) (k : K.obj Δ),
      g.app Δ (a • w, k) = T.smul a (g.app Δ (w, k))

lemma range_le_iff {K : SSet.{u}}
    (φ : K ⟶ (ihom (nerve AlgebraShape.{u})).obj X) :
    Subcomplex.range φ ≤ T.algebras ↔ IsFamily T (uncurry φ) := by
  refine ⟨fun h Δ a w k ↦ ?_, ?_⟩
  · have := h Δ ⟨k, rfl⟩ (𝟙 _) a w
    rw [Functor.map_id_apply, ihomEval_app, ihomEval_app] at this
    exact this
  · rintro h Δ _ ⟨k, rfl⟩ Δ' α a w
    rw [← NatTrans.naturality_apply, ihomEval_app, ihomEval_app]
    exact h a w _

/-- **The universal property of the simplicial set of algebras**: maps `K ⟶ T.algebras` are
equivariant maps `nerve AlgebraShape ⊗ K ⟶ X`. -/
noncomputable def homEquiv {K : SSet.{u}} :
    (K ⟶ T.algebras) ≃ {g : nerve AlgebraShape.{u} ⊗ K ⟶ X // IsFamily T g} where
  toFun φ := ⟨uncurry (φ ≫ T.algebras.ι), (range_le_iff _).1
    (by rintro _ _ ⟨k, rfl⟩; exact (φ.app _ k).property)⟩
  invFun g := Subcomplex.lift (curry g.val)
    ((range_le_iff _).2 (by rw [uncurry_curry]; exact g.property))
  left_inv φ := (cancel_mono T.algebras.ι).1 (by simp)
  right_inv g := Subtype.ext (by simp)

lemma homEquiv_apply_coe {K : SSet.{u}} (φ : K ⟶ T.algebras) :
    (homEquiv φ).val = uncurry (φ ≫ T.algebras.ι) := (rfl)

@[reassoc (attr := simp)]
lemma homEquiv_symm_ι {K : SSet.{u}}
    (g : {g : nerve AlgebraShape.{u} ⊗ K ⟶ X // IsFamily T g}) :
    homEquiv.symm g ≫ T.algebras.ι = curry g.val := (rfl)

lemma homEquiv_comp_coe {K L : SSet.{u}} (h : L ⟶ K) (φ : K ⟶ T.algebras) :
    (homEquiv (h ≫ φ)).val = _ ◁ h ≫ (homEquiv φ).val := by
  rw [homEquiv_apply_coe, homEquiv_apply_coe, Category.assoc, uncurry_natural_left]

lemma hom_ext {K : SSet.{u}} {φ ψ : K ⟶ T.algebras}
    (h : (homEquiv φ).val = (homEquiv ψ).val) : φ = ψ :=
  homEquiv.injective (Subtype.ext h)

end algebras

/-- The forgetful map from algebras to their underlying objects. -/
noncomputable def forget : (T.algebras : SSet) ⟶ X :=
  T.algebras.ι ≫ evalAt (AlgebraShape.vertex 0) X

lemma forget_def : T.forget = T.algebras.ι ≫ evalAt (AlgebraShape.vertex 0) X := (rfl)

variable {T} in
lemma algebras.comp_forget {K : SSet.{u}} (φ : K ⟶ T.algebras) :
    φ ≫ T.forget = lift (const (AlgebraShape.vertex 0)) (𝟙 K) ≫ (homEquiv φ).val := by
  rw [forget_def, homEquiv_apply_coe, ← Category.assoc, ← curry_evalAt, curry_uncurry]

variable {T} in
/-- **Extension of families of algebras.** Let `i : A ⟶ B` be a map, `u : A ⟶ T.algebras` a family
of algebras parametrized by `A`, and `v : B ⟶ X` an extension of the family of underlying objects
to `B`. Then `u` extends to a family of algebras parametrized by `B` with underlying objects `v`
if one can solve the lifting problems
```
  A ⟶ Fun(Δ[n + 1], X)
  ↓          ↓
  B ⟶ Fun(∂Δ[n + 1], X)
```
where the values of the bottom map at the vertices of `∂Δ[n + 1]` are of the form `T^c v`, and
the value at the last vertex is `v`. -/
theorem algebras.exists_extension {A B : SSet.{u}} (i : A ⟶ B) (u : A ⟶ T.algebras) (v : B ⟶ X)
    (h : i ≫ v = u ≫ T.forget)
    (H : ∀ (n : ℕ) (a : A ⟶ (ihom Δ[n + 1]).obj X)
      (b : B ⟶ (ihom (∂Δ[n + 1] : SSet)).obj X),
      a ≫ (pre ∂Δ[n + 1].ι).app X = i ≫ b →
      (∀ j, ∃ c, b ≫ evalAt (boundary.vertex n j) X = v ≫ T.pow c) →
      b ≫ evalAt (boundary.vertex n (Fin.last _)) X = v →
      ∃ l : B ⟶ (ihom Δ[n + 1]).obj X,
        i ≫ l = a ∧ l ≫ (pre ∂Δ[n + 1].ι).app X = b) :
    ∃ w : B ⟶ T.algebras, i ≫ w = u ∧ w ≫ T.forget = v := by
  let q := ihomSwapEquiv _ _ _ (u ≫ T.algebras.ι)
  have hq : (T.cotensor A).IsEquivariant q := fun Δ a w ↦ ihomEval_ext fun Δ' α k ↦ by
    have (w : (nerve AlgebraShape.{u}).obj Δ') :
        ihomEval k (q.app Δ' w) = (homEquiv u).val.app Δ' (w, k) := by
      rw [homEquiv_apply_coe, ← ihomEval_app]
      exact ihomEval_ihomSwapEquiv _ _ _
    rw [← NatTrans.naturality_apply, map_smul, ihomEval_cotensor_smul, ← NatTrans.naturality_apply,
      this, this, AlgebraShape.nerve_map_smul]
    exact (homEquiv u).property _ _ _
  obtain ⟨F, hFq, hF, hF'⟩ := AlgebraShape.exists_equivariant_lift (T.cotensor B) (T.cotensor A)
    ((pre i).app X) (fun Δ a z ↦ T.pre_app_cotensor_smul i a z) q hq ((ihomObj₀Equiv B X).symm v)
    (by
      apply (ihomObj₀Equiv A X).injective
      rw [pre_app_app_ihomObj₀Equiv_symm, Equiv.apply_symm_apply, h, comp_forget,
        homEquiv_apply_coe]
      rw [ihomObj₀Equiv_app]
      simp only [q, ihomSwapEquiv_apply, uncurry_curry]
      rfl)
    fun n τ b hb hτ hτ' ↦ by
      obtain ⟨l, hl, hl'⟩ := H n (ihomSwapEquiv _ _ _ b) (ihomSwapEquiv _ _ _ τ)
        (by rw [← ihomSwapEquiv_comp, hb, ihomSwapEquiv_comp_pre_app])
        (fun j ↦ by
          obtain ⟨c, hc⟩ := hτ j
          refine ⟨c, ?_⟩
          rw [ihomSwapEquiv_evalAt, hc, cotensor_smul_vertex, Equiv.apply_symm_apply])
        (by rw [ihomSwapEquiv_evalAt, hτ', Equiv.apply_symm_apply])
      refine ⟨ihomSwapEquiv _ _ _ l, comp_ihomSwapEquiv_eq_of_comp_pre _ hl', ?_⟩
      rw [← ihomSwapEquiv_comp, hl, ← ihomSwapEquiv_symm, Equiv.symm_apply_apply]
  -- The equivariant map to `Fun(B, X)` corresponds to a family of algebras.
  let g : nerve AlgebraShape.{u} ⊗ B ⟶ X := uncurry (ihomSwapEquiv _ _ _ F)
  have hg {Δ : SimplexCategoryᵒᵖ} (w : (nerve AlgebraShape.{u}).obj Δ) (b : B.obj Δ) :
      g.app Δ (w, b) = ihomEval b (F.app Δ w) := by
    simp only [g, ihomSwapEquiv_apply, uncurry_curry]
    exact (ihomEval_app F b w).symm
  have hg' : IsFamily T g := fun Δ a w b ↦ by
    rw [hg, hg, hF, ihomEval_cotensor_smul]
  refine ⟨homEquiv.symm ⟨g, hg'⟩, hom_ext ?_, ?_⟩
  · rw [homEquiv_comp_coe, Equiv.apply_symm_apply]
    ext Δ ⟨w, a⟩
    refine (hg w (i.app Δ a)).trans ?_
    rw [← ihomEval_pre, ← ConcreteCategory.comp_apply, ← NatTrans.comp_app, hFq,
      homEquiv_apply_coe]
    exact (ihomEval_ihomSwapEquiv _ _ _).trans (ihomEval_app _ _ _)
  · rw [comp_forget, Equiv.apply_symm_apply]
    have : v = ihomObj₀Equiv B X (F.app _ (AlgebraShape.vertex 0)) := by
      rw [hF', Equiv.apply_symm_apply]
    rw [this, ihomObj₀Equiv_app]
    simp only [g, ihomSwapEquiv_apply, uncurry_curry]
    rfl

end CoherentMonad

end SSet
