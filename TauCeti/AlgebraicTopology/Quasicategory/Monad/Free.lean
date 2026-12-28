/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
public import TauCeti.AlgebraicTopology.Quasicategory.Monad.Shape
public import TauCeti.AlgebraicTopology.SimplicialSet.FreeExtension

/-!
# Coherent monads, and maps out of free simplicial monoids and modules

The ordinal sum makes the nerve of `SSet.MonadShape` a simplicial monoid. Following Riehl and
Verity, *Homotopy coherent adjunctions and the formal theory of monads*, a homotopy coherent monad
on a simplicial set `X` is a strict action of this simplicial monoid on `X`. Equivalently, it is a
homomorphism of simplicial monoids from the nerve of the category of finite ordinals to the
simplicial monoid of endomorphisms of `X`; the vertex `1` is sent to the underlying endofunctor of
the monad, and the unit and the multiplication are the images of the maps `0 ⟶ 1` and `2 ⟶ 1`.

The nerve of `SSet.MonadShape` is levelwise a free monoid, on the simplices with last vertex `1`,
and the nerve of `SSet.AlgebraShape` is levelwise a free module, on the simplices with last vertex
`0`. All the atoms have the *same* last vertex. Therefore

* a simplicial monoid `P` with a terminal vertex `e` receives a homomorphism from the nerve of
  `SSet.MonadShape` that sends `1` to `e` (`SSet.MonadShape.exists_hom`);
* similarly for equivariant maps out of the nerve of `SSet.AlgebraShape`
  (`SSet.AlgebraShape.exists_equivariant`).

This makes precise that an endomorphism object, being terminal, is a monad. The idea to construct
the monad of an adjunction from a terminal object is taken from the Golden Library
(`formal-math-library/quantum-topology`, `Canon/Lemmas/InfinityCat/Monadicity`, Apache 2.0),
which works with algebra objects of a monoidal quasicategory instead of coherent monads.

## Main definitions and results

* `SSet.CoherentMonad X`: homotopy coherent monads on `X`.
* `SSet.CoherentMonad.IsEquivariant`: equivariant maps from the nerve of `SSet.AlgebraShape`.
* `SSet.AlgebraShape.exists_equivariant_lift`: the construction of equivariant maps, relative to an
  equivariant map `p : Z ⟶ Z'`.
* `SSet.MonadShape.exists_hom`: the construction of homomorphisms of simplicial monoids.
-/

public section

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory Limits

namespace SSet

/-- The last object of `Fin (n + 1)` is terminal. -/
private def isTerminalLast (n : ℕ) : IsTerminal (Fin.last n) :=
  IsTerminal.ofUniqueHom (fun j ↦ homOfLE (Fin.le_last j)) fun _ _ ↦ Subsingleton.elim _ _

/-- The simplices of the nerve of `SSet.MonadShape` form a monoid under the ordinal sum. -/
instance (Δ : SimplexCategoryᵒᵖ) : Monoid ((nerve MonadShape.{u}).obj Δ) where
  mul := MonadShape.sum
  one := MonadShape.zero _
  mul_assoc := MonadShape.sum_assoc
  one_mul := MonadShape.zero_sum
  mul_one := MonadShape.sum_zero

/-- The simplices of the nerve of `SSet.MonadShape` act on those of the nerve of
`SSet.AlgebraShape` by the ordinal sum. -/
instance (Δ : SimplexCategoryᵒᵖ) :
    MulAction ((nerve MonadShape.{u}).obj Δ) ((nerve AlgebraShape.{u}).obj Δ) where
  smul := AlgebraShape.act
  one_smul := AlgebraShape.zero_act
  mul_smul F F' G := (AlgebraShape.act_act F F' G).symm

namespace MonadShape

@[simp]
lemma nerve_map_one {Δ Δ' : SimplexCategoryᵒᵖ} (α : Δ ⟶ Δ') :
    (nerve MonadShape.{u}).map α 1 = 1 := rfl

@[simp]
lemma nerve_map_mul {Δ Δ' : SimplexCategoryᵒᵖ} (α : Δ ⟶ Δ') (x y : (nerve MonadShape.{u}).obj Δ) :
    (nerve MonadShape.{u}).map α (x * y) =
      (nerve MonadShape.{u}).map α x * (nerve MonadShape.{u}).map α y := rfl

/-- The vertex of the nerve given by the ordinal with `c` elements. -/
@[expose]
def vertex (c : ℕ) : (nerve MonadShape.{u}) _⦋0⦌ := nerveEquiv.symm ⟨c⟩

private lemma map_id_fn {J : Type*} [Category* J] (F : J ⥤ MonadShape.{u}) (j : J) (x : ℕ) :
    (F.map (𝟙 j)).fn x = x := by
  rw [CategoryTheory.Functor.map_id, id_fn]

lemma vertex_zero : vertex.{u} 0 = 1 :=
  functor_ext (fun _ ↦ rfl) fun i j f x ↦ by
    obtain rfl := Subsingleton.elim (α := Fin 1) i j
    obtain rfl := Subsingleton.elim f (𝟙 _)
    exact (map_id_fn _ i x).trans (map_id_fn _ i x).symm

lemma vertex_add (c d : ℕ) : vertex.{u} (c + d) = vertex c * vertex d :=
  functor_ext (fun _ ↦ rfl) fun i j f x ↦ by
    obtain rfl := Subsingleton.elim (α := Fin 1) i j
    obtain rfl := Subsingleton.elim f (𝟙 _)
    exact (map_id_fn _ i x).trans (map_id_fn _ i x).symm

end MonadShape

namespace AlgebraShape

@[simp]
lemma nerve_map_smul {Δ Δ' : SimplexCategoryᵒᵖ} (α : Δ ⟶ Δ') (x : (nerve MonadShape.{u}).obj Δ)
    (y : (nerve AlgebraShape.{u}).obj Δ) :
    (nerve AlgebraShape.{u}).map α (x • y) =
      (nerve MonadShape.{u}).map α x • (nerve AlgebraShape.{u}).map α y := rfl

/-- The vertex of the nerve given by the ordinal with `c` elements and a top element. -/
@[expose]
def vertex (c : ℕ) : (nerve AlgebraShape.{u}) _⦋0⦌ := nerveEquiv.symm ⟨c⟩

end AlgebraShape

/-- A homotopy coherent monad on a simplicial set `X`, in the sense of Riehl and Verity: a strict
action on `X` of the nerve of the category of finite ordinals, which is a simplicial monoid under
the ordinal sum. -/
structure CoherentMonad (X : SSet.{u}) where
  /-- The action. -/
  act : nerve MonadShape.{u} ⊗ X ⟶ X
  one_act {Δ : SimplexCategoryᵒᵖ} (x : X.obj Δ) : act.app Δ (1, x) = x
  mul_act {Δ : SimplexCategoryᵒᵖ} (a b : (nerve MonadShape.{u}).obj Δ) (x : X.obj Δ) :
    act.app Δ (a * b, x) = act.app Δ (a, act.app Δ (b, x))

namespace CoherentMonad

variable {X Z Z' : SSet.{u}}

/-- The action of a coherent monad on simplices. -/
@[expose]
def smul (T : CoherentMonad X) {Δ : SimplexCategoryᵒᵖ} (a : (nerve MonadShape.{u}).obj Δ)
    (x : X.obj Δ) : X.obj Δ := T.act.app Δ (a, x)

variable (T : CoherentMonad X)

lemma act_app {Δ : SimplexCategoryᵒᵖ} (a : (nerve MonadShape.{u}).obj Δ) (x : X.obj Δ) :
    T.act.app Δ (a, x) = T.smul a x := (rfl)

@[simp]
lemma one_smul {Δ : SimplexCategoryᵒᵖ} (x : X.obj Δ) : T.smul 1 x = x := T.one_act x

lemma mul_smul {Δ : SimplexCategoryᵒᵖ} (a b : (nerve MonadShape.{u}).obj Δ) (x : X.obj Δ) :
    T.smul (a * b) x = T.smul a (T.smul b x) := T.mul_act a b x

lemma map_smul {Δ Δ' : SimplexCategoryᵒᵖ} (α : Δ ⟶ Δ') (a : (nerve MonadShape.{u}).obj Δ)
    (x : X.obj Δ) :
    X.map α (T.smul a x) = T.smul ((nerve MonadShape.{u}).map α a) (X.map α x) :=
  (NatTrans.naturality_apply T.act α ((a, x) : (nerve MonadShape.{u} ⊗ X).obj Δ)).symm

variable (X) in
/-- The unique coherent monad on the terminal simplicial set. -/
def terminal : CoherentMonad (𝟙_ SSet.{u}) where
  act := toUnit _
  one_act _ := rfl
  mul_act _ _ _ := rfl

/-- A map from the nerve of `SSet.AlgebraShape` is equivariant if it commutes with the actions of
the nerve of `SSet.MonadShape`. -/
@[expose]
def IsEquivariant (φ : nerve AlgebraShape.{u} ⟶ X) : Prop :=
  ∀ ⦃Δ : SimplexCategoryᵒᵖ⦄ (a : (nerve MonadShape.{u}).obj Δ)
    (w : (nerve AlgebraShape.{u}).obj Δ), φ.app Δ (a • w) = T.smul a (φ.app Δ w)

end CoherentMonad

namespace AlgebraShape

variable {X Z Z' : SSet.{u}}

/-- The atoms of the nerve of `SSet.AlgebraShape`: the simplices with last vertex `0`. -/
private def IsAtom ⦃n : ℕ⦄ (w : (nerve AlgebraShape.{u}) _⦋n⦌) : Prop :=
  (Functor.obj (C := Fin (n + 1)) w (Fin.last n)).card = 0

private lemma exists_smul_eq {n : ℕ} (w : (nerve AlgebraShape.{u}) _⦋n⦌) :
    ∃ (a : (nerve MonadShape.{u}) _⦋n⦌) (b : (nerve AlgebraShape.{u}) _⦋n⦌),
      a • b = w ∧ IsAtom b := by
  obtain ⟨F, H, h, hF⟩ := exists_act_eq (J := Fin (n + 1)) w (isTerminalLast n) le_rfl
  refine ⟨F, H, h, ?_⟩
  have := congrArg card (Functor.congr_obj h (Fin.last n))
  rw [act_obj_card, hF] at this
  exact Nat.add_eq_left.1 this

private lemma eq_and_eq_of_smul_eq {n : ℕ} {a a' : (nerve MonadShape.{u}) _⦋n⦌}
    {b b' : (nerve AlgebraShape.{u}) _⦋n⦌} (h : a • b = a' • b') (hb : IsAtom b)
    (hb' : IsAtom b') : a = a' ∧ b = b' := by
  refine eq_and_eq_of_act_eq (J := Fin (n + 1)) (isTerminalLast n) h ?_
  have := congrArg card (Functor.congr_obj h (Fin.last n))
  rw [IsAtom] at hb hb'
  change (Functor.obj (C := Fin (n + 1)) a _).card + (Functor.obj (C := Fin (n + 1)) b _).card =
    (Functor.obj (C := Fin (n + 1)) a' _).card + (Functor.obj (C := Fin (n + 1)) b' _).card at this
  rwa [hb, hb', add_zero, add_zero] at this

/-- The nerve of `SSet.AlgebraShape` is levelwise a free module. -/
private noncomputable def freeExtension (T : CoherentMonad Z) :
    FreeExtension (nerve AlgebraShape.{u}) Z where
  atom := IsAtom
  IsHom n f := ∀ (a : (nerve MonadShape.{u}) _⦋n⦌) w, f (a • w) = T.smul a (f w)
  exists_isHom {n} f₀ := by
    choose a b hab hb using exists_smul_eq.{u} (n := n)
    refine ⟨fun w ↦ T.smul (a w) (f₀ (b w) (hb w)), fun x w ↦ ?_, fun w hw ↦ ?_⟩
    · obtain ⟨h₁, h₂⟩ := eq_and_eq_of_smul_eq (a := a (x • w)) (a' := x * a w)
        (by rw [hab, SemigroupAction.mul_smul, hab]) (hb _) (hb w)
      simp only [h₁, T.mul_smul, h₂]
    · obtain ⟨h₁, h₂⟩ := eq_and_eq_of_smul_eq (a := a w) (a' := 1)
        (by rw [hab, _root_.one_smul]) (hb _) hw
      simp only [h₁, T.one_smul, h₂]
  naturality {m n} α f g hf hg h y := by
    obtain ⟨a, b, rfl, hb⟩ := exists_smul_eq y
    rw [hf, T.map_smul, nerve_map_smul, hg, h b hb]
  atom_map {m n} α _ a ha := by
    have h : α.toOrderHom (Fin.last m) = Fin.last n := by
      obtain ⟨i, hi⟩ := SimplexCategory.epi_iff_surjective.1 ‹_› (Fin.last n)
      exact top_le_iff.1 (hi.symm.le.trans (α.toOrderHom.monotone (Fin.le_last i)))
    change (Functor.obj (C := Fin (n + 1)) a (α.toOrderHom (Fin.last m))).card = 0
    rw [h]
    exact ha

/-- **Construction of equivariant maps.** Let `p : Z ⟶ Z'` be an equivariant map of simplicial
sets with coherent monads. An equivariant map `q` from the nerve of `SSet.AlgebraShape` to `Z'`
lifts to `Z`, with a prescribed value `z` at the vertex `0`, provided that maps `∂Δ[n + 1] ⟶ Z`
with last vertex `z`, whose other vertices are obtained from `z` by applying the monad, extend to
`Δ[n + 1]` over `Z'`. -/
theorem exists_equivariant_lift (T : CoherentMonad Z) (T' : CoherentMonad Z') (p : Z ⟶ Z')
    (hp : ∀ ⦃Δ⦄ (a : (nerve MonadShape.{u}).obj Δ) (z : Z.obj Δ),
      p.app Δ (T.smul a z) = T'.smul a (p.app Δ z))
    (q : nerve AlgebraShape.{u} ⟶ Z') (hq : T'.IsEquivariant q) (z : Z _⦋0⦌)
    (hz : p.app _ z = q.app _ (vertex 0))
    (H : ∀ (n : ℕ) (τ : (∂Δ[n + 1] : SSet) ⟶ Z) (b : Δ[n + 1] ⟶ Z'),
      ∂Δ[n + 1].ι ≫ b = τ ≫ p →
      (∀ i, ∃ c, τ.app _ (boundary.vertex n i) = T.smul (MonadShape.vertex c) z) →
      τ.app _ (boundary.vertex n (Fin.last _)) = z →
      ∃ σ : Δ[n + 1] ⟶ Z, ∂Δ[n + 1].ι ≫ σ = τ ∧ σ ≫ p = b) :
    ∃ F : nerve AlgebraShape.{u} ⟶ Z, F ≫ p = q ∧ T.IsEquivariant F ∧
      F.app _ (vertex 0) = z := by
  have hv (w : (nerve AlgebraShape.{u}) _⦋0⦌) : ∃ c, w = MonadShape.vertex c • vertex 0 := by
    obtain ⟨a, b, rfl, hb⟩ := exists_smul_eq w
    refine ⟨(Functor.obj (C := Fin 1) a 0).card, ?_⟩
    congr 1
    · exact ComposableArrows.ext₀ rfl
    · exact ComposableArrows.ext₀ (AlgebraShape.ext hb)
  obtain ⟨F, hF, hF', hF''⟩ := (freeExtension T).exists_lift p q
    (fun w z' ↦ ∀ c, w = MonadShape.vertex c • vertex 0 → z' = T.smul (MonadShape.vertex c) z)
    (fun n f hf h y ↦ by
      obtain ⟨a, b, rfl, hb⟩ := exists_smul_eq y
      rw [hf, hp, h b hb, ← hq])
    (fun f hf h y c hy ↦ by
      subst hy
      rw [hf, h (vertex 0) rfl 0 (_root_.one_smul _ _).symm]
      congr 1
      exact T.one_smul z)
    (fun a ha ↦ ⟨z, by rw [hz]; congr 1; exact ComposableArrows.ext₀ (AlgebraShape.ext ha.symm),
      fun c hc ↦ by
        have := (eq_and_eq_of_smul_eq (a := 1) (a' := MonadShape.vertex c) (b := a)
          (b' := vertex 0) (by rw [_root_.one_smul, hc]) ha (show _ = 0 from rfl)).1
        rw [← this, T.one_smul]⟩)
    (fun n a ha _ τ h h' ↦ by
      refine H n τ _ h (fun i ↦ ?_) ?_
      · obtain ⟨c, hc⟩ :=
          hv ((nerve AlgebraShape.{u}).map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ i).op a)
        exact ⟨c, h' i c hc⟩
      · refine (h' (Fin.last _) 0 (.trans ?_ (_root_.one_smul _ _).symm)).trans (T.one_smul z)
        exact ComposableArrows.ext₀ (AlgebraShape.ext ha))
  exact ⟨F, hF, fun ⟨Δ⟩ a w ↦ hF' Δ.len a w, by
    rw [hF'' _ 0 (_root_.one_smul _ _).symm]; exact T.one_smul z⟩

/-- **Construction of equivariant maps**: the case without a base. -/
theorem exists_equivariant (T : CoherentMonad Z) (z : Z _⦋0⦌)
    (H : ∀ (n : ℕ) (τ : (∂Δ[n + 1] : SSet) ⟶ Z),
      τ.app _ (boundary.vertex n (Fin.last _)) = z → ∃ σ : Δ[n + 1] ⟶ Z, ∂Δ[n + 1].ι ≫ σ = τ) :
    ∃ F : nerve AlgebraShape.{u} ⟶ Z, T.IsEquivariant F ∧ F.app _ (vertex 0) = z := by
  obtain ⟨F, -, hF⟩ := exists_equivariant_lift T .terminal (toUnit _) (fun _ _ _ ↦ rfl)
    (toUnit _) (fun _ _ _ ↦ rfl) z rfl fun n τ b _ _ h ↦ by
      obtain ⟨σ, hσ⟩ := H n τ h
      exact ⟨σ, hσ, toUnit_unique _ _⟩
  exact ⟨F, hF⟩

end AlgebraShape

/-- A simplicial set with levelwise monoid structures is a simplicial monoid if the simplicial
operators are homomorphisms. -/
class IsSimplicialMonoid (P : SSet.{u}) [∀ Δ, Monoid (P.obj Δ)] : Prop where
  map_one {Δ Δ' : SimplexCategoryᵒᵖ} (α : Δ ⟶ Δ') : P.map α 1 = 1
  map_mul {Δ Δ' : SimplexCategoryᵒᵖ} (α : Δ ⟶ Δ') (x y : P.obj Δ) :
    P.map α (x * y) = P.map α x * P.map α y

namespace MonadShape

variable {P : SSet.{u}} [∀ Δ, Monoid (P.obj Δ)]

/-- The number of elements of the last vertex of a simplex. -/
private def lastCard {n : ℕ} (x : (nerve MonadShape.{u}) _⦋n⦌) : ℕ :=
  (Functor.obj (C := Fin (n + 1)) x (Fin.last n)).card

private lemma lastCard_mul {n : ℕ} (x y : (nerve MonadShape.{u}) _⦋n⦌) :
    lastCard (x * y) = lastCard x + lastCard y := rfl

private lemma eq_one_of_lastCard {n : ℕ} {x : (nerve MonadShape.{u}) _⦋n⦌} (h : lastCard x = 0) :
    x = 1 :=
  eq_zero_of_card_eq_zero (J := Fin (n + 1)) (isTerminalLast n) h

private lemma exists_mul_eq {n : ℕ} (x : (nerve MonadShape.{u}) _⦋n⦌) (h : lastCard x ≠ 0) :
    ∃ a b : (nerve MonadShape.{u}) _⦋n⦌, a * b = x ∧ lastCard a = 1 :=
  exists_sum_eq (J := Fin (n + 1)) x (isTerminalLast n) (Nat.pos_of_ne_zero h)

private lemma eq_and_eq_of_mul_eq {n : ℕ} {a a' b b' : (nerve MonadShape.{u}) _⦋n⦌}
    (h : a * b = a' * b') (ha : lastCard a = lastCard a') : a = a' ∧ b = b' :=
  eq_and_eq_of_sum_eq (J := Fin (n + 1)) (isTerminalLast n) h ha

private lemma exists_isHom {n : ℕ}
    (f₀ : ∀ a : (nerve MonadShape.{u}) _⦋n⦌, lastCard a = 1 → P _⦋n⦌) :
    ∃ f : (nerve MonadShape.{u}) _⦋n⦌ → P _⦋n⦌, (f 1 = 1 ∧ ∀ x y, f (x * y) = f x * f y) ∧
      ∀ a ha, f a = f₀ a ha := by
  classical
  choose a b hab ha using exists_mul_eq.{u} (n := n)
  let F (k : ℕ) : (nerve MonadShape.{u}) _⦋n⦌ → P _⦋n⦌ :=
    k.rec (fun _ ↦ 1) fun _ V x ↦ if h : lastCard x ≠ 0 then f₀ (a x h) (ha x h) * V (b x h) else 1
  -- The recursion formula for a product with an atom.
  have key (c x : (nerve MonadShape.{u}) _⦋n⦌) (hc : lastCard c = 1) :
      F (lastCard (c * x)) (c * x) = f₀ c hc * F (lastCard x) x := by
    have h : lastCard (c * x) ≠ 0 := by rw [lastCard_mul]; lia
    obtain ⟨h₁, h₂⟩ := eq_and_eq_of_mul_eq (hab _ h) ((ha _ h).trans hc.symm)
    rw [lastCard_mul, hc, add_comm 1]
    change (if h : _ then _ else _) = _
    rw [dite_eq_left h]
    simp only [h₁, h₂]
    rfl
  have hF : F (lastCard (1 : (nerve MonadShape.{u}) _⦋n⦌)) 1 = 1 := rfl
  refine ⟨fun x ↦ F (lastCard x) x, ⟨hF, fun x y ↦ ?_⟩, fun c hc ↦ ?_⟩ <;> beta_reduce
  · induction hx : lastCard x generalizing x with
    | zero =>
      obtain rfl := eq_one_of_lastCard hx
      rw [_root_.one_mul]
      exact (_root_.one_mul _).symm
    | succ k ih =>
      obtain ⟨c, x, rfl, hc⟩ := exists_mul_eq x (by lia)
      rw [lastCard_mul, hc] at hx
      have hx' : lastCard x = k := by lia
      have h₁ := key c x hc
      rw [lastCard_mul, hc, add_comm, hx'] at h₁
      rw [mul_assoc, key c _ hc, h₁, mul_assoc, ih x hx']
  · have := key c 1 hc
    rwa [mul_one, hF, mul_one] at this

/-- The nerve of `SSet.MonadShape` is levelwise a free monoid. -/
private noncomputable def freeExtension [IsSimplicialMonoid P] :
    FreeExtension (nerve MonadShape.{u}) P where
  atom n x := lastCard x = 1
  IsHom n f := f 1 = 1 ∧ ∀ x y, f (x * y) = f x * f y
  exists_isHom := exists_isHom
  naturality {m n} α f g hf hg h y := by
    induction hy : lastCard y generalizing y with
    | zero =>
      obtain rfl := eq_one_of_lastCard hy
      rw [hf.1, nerve_map_one, hg.1, IsSimplicialMonoid.map_one]
    | succ k ih =>
      obtain ⟨c, y, rfl, hc⟩ := exists_mul_eq y (by lia)
      rw [lastCard_mul, hc] at hy
      rw [hf.2, nerve_map_mul, hg.2, IsSimplicialMonoid.map_mul, h c hc, ih y (by lia)]
  atom_map {m n} α _ a ha := by
    have h : α.toOrderHom (Fin.last m) = Fin.last n := by
      obtain ⟨i, hi⟩ := SimplexCategory.epi_iff_surjective.1 ‹_› (Fin.last n)
      exact top_le_iff.1 (hi.symm.le.trans (α.toOrderHom.monotone (Fin.le_last i)))
    change (Functor.obj (C := Fin (n + 1)) a (α.toOrderHom (Fin.last m))).card = 1
    rw [h]
    exact ha

/-- **Construction of homomorphisms from the nerve of the category of finite ordinals.** Let `P` be
a simplicial monoid and let `e` be a vertex of `P` such that every map `∂Δ[n + 1] ⟶ P` with last
vertex `e` extends to `Δ[n + 1]`, for example a terminal vertex. Then there is a homomorphism of
simplicial monoids from the nerve of `SSet.MonadShape` to `P` which sends the ordinal `1` to
`e`. -/
theorem exists_hom [IsSimplicialMonoid P] (e : P _⦋0⦌)
    (H : ∀ (n : ℕ) (τ : (∂Δ[n + 1] : SSet) ⟶ P),
      τ.app _ (boundary.vertex n (Fin.last _)) = e → ∃ σ : Δ[n + 1] ⟶ P, ∂Δ[n + 1].ι ≫ σ = τ) :
    ∃ F : nerve MonadShape.{u} ⟶ P, (∀ Δ, F.app Δ 1 = 1) ∧
      (∀ Δ x y, F.app Δ (x * y) = F.app Δ x * F.app Δ y) ∧ F.app _ (vertex 1) = e := by
  obtain ⟨F, -, hF, hF'⟩ := (freeExtension (P := P)).exists_lift (toUnit _) (toUnit _)
    (fun w z ↦ w = vertex 1 → z = e) (fun _ _ _ _ _ ↦ rfl) (fun f _ h y hy ↦ h y (by
      subst hy; rfl) hy) (fun a _ ↦ ⟨e, rfl, fun _ ↦ rfl⟩)
    (fun n a ha _ τ _ h' ↦ by
      obtain ⟨σ, hσ⟩ := H n τ (h' (Fin.last _) (ComposableArrows.ext₀ (MonadShape.ext ha)))
      exact ⟨σ, hσ, toUnit_unique _ _⟩)
  exact ⟨F, fun Δ ↦ (hF Δ.unop.len).1, fun Δ ↦ (hF Δ.unop.len).2, hF' _ rfl⟩

end MonadShape

end SSet
