/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.InitialVertex
public import TauCeti.AlgebraicTopology.SimplexCategory.PushTo
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
import TauCeti.AlgebraicTopology.SimplicialSet.Factorization
import TauCeti.AlgebraicTopology.SimplicialSet.TrivialFibration

/-!
# Coherent choices of initial vertices

Let `E : I ⥤ L` be a functor of ordinary categories, let `B` be a simplicial set, and let
`P : Lᵒᵖ ⥤ SSet` be a functor with a natural map from `P` to the constant functor `B`. Suppose that
every `P (E i)` has an initial vertex. We construct a map `s : N(I) ⟶ B` and maps
`t l : N(l / E) ⟶ P l` over `s`, naturally in `l`, which send the identity of `E i` to an initial
vertex of `P (E i)`.

An `n`-simplex of the auxiliary simplicial set `coneSpace E p` is a chain `c : [n] ⥤ I` with an
`n`-simplex `d` of `B` and, for each `a ≤ n`, a simplex of `P (E (c a))` over the restriction of `d`
to the vertices from `a` on, compatibly for varying `a`, whose vertices at `a` are initial. The
projection from `coneSpace E p` to `N(I)` is a trivial Kan fibration: a map on the boundary of a
simplex extends to the simplex by the extension property of the initial vertex in `P (E (c 0))`,
and the other simplices are determined by the boundary. The pair `(s, t)` is given by a section.

For the simplicial nerve `B` of a simplicial category and the simplicial sets `P l` of the coherent
points of a diagram of weakly corepresentable copresheaves, this constructs a homotopy coherent
diagram which corepresents the given one.

## Main results

* `SSet.exists_section_of_exists_isInitialVertex`

## References

* J. Lurie, *Higher Topos Theory*, Proposition 2.4.4.9 and §4.2.4.
-/

public section

open CategoryTheory Opposite Simplicial

universe w v u

namespace SSet

open SimplexCategory

variable {L : Type u} [Category.{v} L] {I : Type w} [SmallCategory I] (E : I ⥤ L)
  {B : SSet.{w}} {P : Lᵒᵖ ⥤ SSet.{w}} (p : P ⟶ (Functor.const _).obj B)

/-- The simplices of `coneSpace E p`. -/
structure ConeSimplex (n : SimplexCategoryᵒᵖ) where
  /-- The chain in `I`. -/
  base : ComposableArrows I n.unop.len
  /-- The simplex of `B`. -/
  diag : B.obj n
  /-- The simplices of the values of `P`. -/
  pt (a : Fin (n.unop.len + 1)) : (P.obj (op (E.obj (base.obj a)))).obj n
  pt_π (a : Fin (n.unop.len + 1)) : (p.app _).app n (pt a) = B.map (pushTo a).op diag
  pt_map (a b : Fin (n.unop.len + 1)) (h : a ≤ b) : (P.obj _).map (pushTo b).op (pt a) =
    (P.map (E.map (base.map (homOfLE h))).op).app n (pt b)
  pt_init (a : Fin (n.unop.len + 1)) : (P.obj _).IsInitialVertex
    ((P.obj _).map (SimplexCategory.const ⦋0⦌ n.unop a).op (pt a))

namespace ConeSimplex

variable {E p} {n m : SimplexCategoryᵒᵖ}

lemma ext_of_heq {y y' : ConeSimplex E p n} (h : y.base = y'.base) (h' : y.diag = y'.diag)
    (h'' : ∀ a, HEq (y.pt a) (y'.pt a)) : y = y' := by
  obtain ⟨b, d, q, _, _, _⟩ := y
  obtain ⟨b', d', q', _, _, _⟩ := y'
  obtain rfl : b = b' := h
  obtain rfl : d = d' := h'
  obtain rfl : q = q' := funext fun a ↦ eq_of_heq (h'' a)
  rfl

lemma heq_app_eqToHom {l l' : L} (h : l = l') (x : (P.obj (op l')).obj n) :
    HEq ((P.map (eqToHom h).op).app n x) x := by
  subst h
  simp

lemma isInitialVertex_app_eqToHom {l l' : L} (h : l = l') {x : (P.obj (op l')) _⦋0⦌}
    (hx : (P.obj (op l')).IsInitialVertex x) :
    (P.obj (op l)).IsInitialVertex ((P.map (eqToHom h).op).app _ x) := by
  subst h
  simpa using hx

lemma app_naturality {l l' : L} (f : l ⟶ l') (θ : n ⟶ m) (x : (P.obj (op l')).obj n) :
    (P.map f.op).app m ((P.obj (op l')).map θ x) = (P.obj (op l)).map θ ((P.map f.op).app n x) :=
  NatTrans.naturality_apply (P.map f.op) θ x

/-- The restriction of a simplex. -/
@[expose, simps]
def map (θ : n ⟶ m) (y : ConeSimplex E p n) : ConeSimplex E p m where
  base := (nerve I).map θ y.base
  diag := B.map θ y.diag
  pt a := (P.obj _).map θ (y.pt (θ.unop.toOrderHom a))
  pt_π a := by
    refine (NatTrans.naturality_apply (p.app _) θ _).trans ?_
    refine (congrArg (B.map θ) (y.pt_π _)).trans ?_
    refine (B.map_comp_apply _ _ _).symm.trans (.trans ?_ (B.map_comp_apply _ _ _))
    refine congrArg (fun φ : n ⟶ m ↦ B.map φ y.diag) (Quiver.Hom.unop_inj ?_)
    ext i
    exact congrArg Fin.val (θ.unop.toOrderHom.monotone.map_max (a := a) (b := i)).symm
  pt_map a b h := by
    have h' : θ.unop.toOrderHom a ≤ θ.unop.toOrderHom b := θ.unop.toOrderHom.monotone h
    refine .trans ?_ (app_naturality (E.map (y.base.map (homOfLE h'))) θ _).symm
    refine .trans ?_ (congrArg ((P.obj _).map θ) (y.pt_map _ _ h'))
    refine ((P.obj _).map_comp_apply _ _ _).symm.trans (.trans ?_ ((P.obj _).map_comp_apply _ _ _))
    refine congrArg (fun φ : n ⟶ m ↦ (P.obj _).map φ (y.pt _)) (Quiver.Hom.unop_inj ?_)
    ext i
    exact congrArg Fin.val (θ.unop.toOrderHom.monotone.map_max (a := b) (b := i))
  pt_init a := by
    refine Eq.mp (congrArg _ ?_) (y.pt_init (θ.unop.toOrderHom a))
    refine .trans ?_ ((P.obj _).map_comp_apply _ _ _)
    refine congrArg (fun φ : n ⟶ op ⦋0⦌ ↦ (P.obj _).map φ (y.pt _)) (Quiver.Hom.unop_inj ?_)
    ext i
    rfl

lemma map_comp_app {l l' l'' : L} (f : l ⟶ l') (g : l' ⟶ l'') (x : (P.obj (op l'')).obj n) :
    (P.map f.op).app n ((P.map g.op).app n x) = (P.map (f ≫ g).op).app n x :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app (P.map_comp g.op f.op) n) x).symm

/-- The restriction of the simplex at the vertex `0` in terms of the simplex at any vertex below all
vertices of `θ`. -/
lemma map_app_pt_zero (θ : n ⟶ m) {l : L} (y : ConeSimplex E p n) (f : l ⟶ E.obj (y.base.obj 0))
    (a : Fin (n.unop.len + 1)) (ha : ∀ i, a ≤ θ.unop.toOrderHom i) :
    (P.obj (op l)).map θ ((P.map f.op).app n (y.pt 0)) =
      (P.map (f ≫ E.map (y.base.map (homOfLE (Fin.zero_le a)))).op).app m
        ((P.obj _).map θ (y.pt a)) := by
  refine (app_naturality _ θ _).symm.trans ?_
  have hθ : (pushTo a).op ≫ θ = θ := Quiver.Hom.unop_inj (by
    ext i
    exact congrArg Fin.val (max_eq_right (ha i)))
  have h₁ : (P.obj _).map θ (y.pt 0) = (P.obj _).map θ ((P.obj _).map (pushTo a).op (y.pt 0)) :=
    (congrArg (fun φ : n ⟶ m ↦ (P.obj _).map φ (y.pt 0)) hθ.symm).trans
      ((P.obj _).map_comp_apply _ _ _)
  rw [h₁, y.pt_map 0 a (Fin.zero_le a), ← app_naturality, map_comp_app]

lemma app_app_map {l l' : L} (f : l ⟶ l') (x : (P.obj (op l')).obj n) :
    (p.app (op l)).app n ((P.map f.op).app n x) = (p.app (op l')).app n x :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (p.naturality f.op) n) x

lemma app_pt_zero (y : ConeSimplex E p n) : (p.app _).app n (y.pt 0) = y.diag := by
  have h₀ : (pushTo (n := n.unop) 0).op = 𝟙 n := Quiver.Hom.unop_inj (by
    ext i
    exact congrArg Fin.val (max_eq_right (Fin.zero_le i)))
  refine (y.pt_π 0).trans ?_
  rw [h₀]
  exact B.map_id_apply _ _

lemma isInitialVertex_pt_zero (y : ConeSimplex E p (op ⦋0⦌)) :
    (P.obj _).IsInitialVertex (y.pt 0) := by
  refine Eq.mp (congrArg _ ?_) (y.pt_init 0)
  refine .trans ?_ ((P.obj _).map_id_apply _ _)
  exact congrArg (fun φ : op ⦋0⦌ ⟶ op ⦋0⦌ ↦ (P.obj _).map φ (y.pt 0))
    (Quiver.Hom.unop_inj (Subsingleton.elim _ _))

end ConeSimplex

/-- The simplicial set of chains in `I` with compatible simplices of the values of `P` whose
vertices are initial. -/
@[expose]
def coneSpace (E : I ⥤ L) {P : Lᵒᵖ ⥤ SSet.{w}} (p : P ⟶ (Functor.const _).obj B) : SSet.{w} where
  obj n := ConeSimplex E p n
  map θ := ↾fun y ↦ y.map θ
  map_id n := ConcreteCategory.hom_ext _ _ fun y ↦
    ConeSimplex.ext_of_heq (y := y.map (𝟙 n)) (y' := y) rfl (B.map_id_apply _ _) fun _ ↦
      heq_of_eq ((P.obj _).map_id_apply _ _)
  map_comp θ θ' := ConcreteCategory.hom_ext _ _ fun y ↦
    ConeSimplex.ext_of_heq (y := y.map (θ ≫ θ')) (y' := (y.map θ).map θ') rfl
      (B.map_comp_apply _ _ _) fun _ ↦ heq_of_eq ((P.obj _).map_comp_apply _ _ _)

/-- The projection to the nerve of `I`. -/
@[expose]
def coneSpace.π : coneSpace E p ⟶ nerve I where
  app n := ↾fun y ↦ (show ConeSimplex E p n from y).base

namespace coneSpace

variable {E p}

section extension

variable {m : ℕ} (c : ComposableArrows I (m + 1)) {k k' : SimplexCategoryᵒᵖ}

/-- The map of the simplex category given by a simplex of `Δ[n]`. -/
private def simplexHom (τ : (Δ[m + 1] : SSet.{w}).obj k) : op ⦋m + 1⦌ ⟶ k :=
  (stdSimplex.objEquiv τ).op

/-- The simplex of the value of `P` at the vertex `a` given by a simplex over a restriction of the
chain to vertices after `a`. -/
private def point (a : Fin (m + 2)) (τ : op ⦋m + 1⦌ ⟶ k) (ha : ∀ i, a ≤ τ.unop.toOrderHom i)
    (y : ConeSimplex E p k) (hy : y.base = (nerve I).map τ c) :
    (P.obj (op (E.obj (c.obj a)))).obj k :=
  (P.map (E.map (c.map (homOfLE (ha 0)) ≫
    eqToHom (congrArg (fun F : ComposableArrows I _ ↦ F.obj 0) hy).symm)).op).app k (y.pt 0)

private lemma map_comp_eqToHom {c' : ComposableArrows I k.unop.len} {τ : op ⦋m + 1⦌ ⟶ k}
    (h : c' = (nerve I).map τ c) {a : Fin (m + 2)} (ha : ∀ i, a ≤ τ.unop.toOrderHom i)
    (j : Fin (k.unop.len + 1)) :
    (c.map (homOfLE (ha 0)) ≫ eqToHom (congrArg (fun F : ComposableArrows I _ ↦ F.obj 0) h).symm) ≫
        c'.map (homOfLE (Fin.zero_le j)) =
      c.map (homOfLE (ha j)) ≫
        eqToHom (congrArg (fun F : ComposableArrows I _ ↦ F.obj j) h).symm := by
  subst h
  change (c.map (homOfLE (ha 0)) ≫ 𝟙 _) ≫ c.map (homOfLE (τ.unop.toOrderHom.monotone
    (Fin.zero_le j))) = c.map (homOfLE (ha j)) ≫ 𝟙 _
  rw [Category.comp_id, Category.comp_id, ← c.map_comp]
  rfl

private lemma map_point {a : Fin (m + 2)} {τ : op ⦋m + 1⦌ ⟶ k} (ha : ∀ i, a ≤ τ.unop.toOrderHom i)
    {y : ConeSimplex E p k} (hy : y.base = (nerve I).map τ c) (θ : k ⟶ k')
    {y' : ConeSimplex E p k'} (h : y' = y.map θ) (ha' hy') :
    (P.obj _).map θ (point c a τ ha y hy) = point c a (τ ≫ θ) ha' y' hy' := by
  subst h
  refine (y.map_app_pt_zero θ _ (θ.unop.toOrderHom 0) fun i ↦
    θ.unop.toOrderHom.monotone (Fin.zero_le i)).trans ?_
  rw [← E.map_comp, map_comp_eqToHom c hy ha]
  rfl

private lemma point_eq {a : Fin (m + 2)} {τ : op ⦋m + 1⦌ ⟶ k} (ha : ∀ i, a ≤ τ.unop.toOrderHom i)
    {y : ConeSimplex E p k} (hy : y.base = (nerve I).map τ c) (h : a = τ.unop.toOrderHom 0) :
    ∃ q : E.obj (c.obj a) = E.obj (y.base.obj 0),
      point c a τ ha y hy = (P.map (eqToHom q).op).app k (y.pt 0) := by
  have key (j : Fin (m + 2)) (h₁ : a ≤ j) (h₂ : a = j) :
      c.map (homOfLE h₁) = eqToHom (congrArg c.obj h₂) := by
    subst h₂
    exact c.map_id _
  have key' (f : c.obj a ⟶ y.base.obj 0) (q : c.obj a = y.base.obj 0) (hf : f = eqToHom q) :
      ∃ q : E.obj (c.obj a) = E.obj (y.base.obj 0),
        (P.map (E.map f).op).app k (y.pt 0) = (P.map (eqToHom q).op).app k (y.pt 0) := by
    subst hf
    exact ⟨congrArg E.obj q, by rw [eqToHom_map]⟩
  exact key' _ ((congrArg c.obj h).trans
    (congrArg (fun F : ComposableArrows I _ ↦ F.obj 0) hy).symm)
      ((congrArg (· ≫ eqToHom _) (key _ (ha 0) h)).trans (eqToHom_trans _ _))

private lemma heq_map_pushTo_pt (y : ConeSimplex E p k) {a a' : Fin (k.unop.len + 1)}
    (h : a' = a) : HEq ((P.obj _).map (pushTo a).op (y.pt a')) (y.pt a) := by
  subst h
  refine heq_of_eq ((y.pt_map a' a' le_rfl).trans ?_)
  rw [show homOfLE (le_refl a') = 𝟙 a' from rfl, y.base.map_id, E.map_id, op_id, P.map_id]
  rfl

variable (b : (∂Δ[m + 1] : SSet.{w}) ⟶ coneSpace E p)

/-- The values of a map on the boundary. -/
private def bdSimplex (τ : (∂Δ[m + 1] : SSet.{w}).obj k) : ConeSimplex E p k :=
  b.app k τ

private lemma bdSimplex_map (θ : k ⟶ k') (τ : (∂Δ[m + 1] : SSet.{w}).obj k) :
    bdSimplex b ((∂Δ[m + 1] : SSet.{w}).map θ τ) = (bdSimplex b τ).map θ :=
  NatTrans.naturality_apply b θ τ

section

/-- The map on the boundary lies over the chain `c`. -/
private def IsOver : Prop :=
  ∀ (k : SimplexCategoryᵒᵖ) (τ : (∂Δ[m + 1] : SSet.{w}).obj k),
    (bdSimplex b τ).base = (nerve I).map (simplexHom τ.val) c

variable {c b}

/-- The simplex of the value of `P` at the vertex `a` given by a map on the boundary. -/
private def bdPoint (hb : IsOver c b) (a : Fin (m + 2))
    (τ : (∂Δ[m + 1] : SSet.{w}).obj k)
    (ha : ∀ i, a ≤ (simplexHom τ.val).unop.toOrderHom i) : (P.obj (op (E.obj (c.obj a)))).obj k :=
  point c a (simplexHom τ.val) ha (bdSimplex b τ) (hb _ τ)

private lemma map_bdPoint (hb : IsOver c b) {a : Fin (m + 2)}
    {τ : (∂Δ[m + 1] : SSet.{w}).obj k}
    (ha : ∀ i, a ≤ (simplexHom τ.val).unop.toOrderHom i) (θ : k ⟶ k')
    {τ' : (∂Δ[m + 1] : SSet.{w}).obj k'} (h : τ' = (∂Δ[m + 1] : SSet.{w}).map θ τ) (ha') :
    (P.obj _).map θ (bdPoint hb a τ ha) = bdPoint hb a τ' ha' := by
  subst h
  exact map_point c ha (hb _ τ) θ (bdSimplex_map b θ τ) _
    (hb _ ((∂Δ[m + 1] : SSet.{w}).map θ τ))

/-- The simplex of the boundary given by the vertices after `a + 1`. -/
private def tail (a : Fin (m + 1)) : (∂Δ[m + 1] : SSet.{w}).obj (op ⦋m + 1⦌) :=
  ⟨stdSimplex.objEquiv.symm (pushTo a.succ), fun h ↦ by
    obtain ⟨j, hj⟩ := h 0
    have h₁ : a.succ ≤ 0 := (le_max_left a.succ j).trans hj.le
    exact absurd h₁ (Fin.succ_pos a).not_ge⟩

private lemma le_tail (a : Fin (m + 1)) (i) :
    a.succ ≤ (simplexHom (tail.{w} a).val).unop.toOrderHom i :=
  le_max_left _ _

/-- The simplex at the vertex `0` on the boundary. -/
private def bdMap (hb : IsOver c b) : (∂Δ[m + 1] : SSet.{w}) ⟶ P.obj (op (E.obj (c.obj 0))) where
  app _ := ↾fun τ ↦ bdPoint hb 0 τ fun _ ↦ Fin.zero_le _
  naturality _ _ θ := ConcreteCategory.hom_ext _ _ fun τ ↦
    (map_bdPoint hb (a := 0) (τ := τ) (fun _ ↦ Fin.zero_le _) θ rfl fun _ ↦ Fin.zero_le _).symm

/-- The vertices of the boundary. -/
private def bdVertex (a : Fin (m + 2)) : (∂Δ[m + 1] : SSet.{w}) _⦋0⦌ :=
  ⟨stdSimplex.objEquiv.symm (SimplexCategory.const _ _ a), fun h ↦ by
    obtain ⟨i, hi⟩ := h 0
    exact Fin.zero_ne_one (hi.symm.trans (h 1).choose_spec)⟩

private lemma isInitialVertex_bdPoint (hb : IsOver c b) (a : Fin (m + 2)) (ha) :
    (P.obj _).IsInitialVertex (bdPoint hb a (bdVertex a) ha) := by
  obtain ⟨q, hq⟩ := point_eq c ha (hb _ (bdVertex a)) rfl
  rw [bdPoint, hq]
  exact ConeSimplex.isInitialVertex_app_eqToHom q (bdSimplex b (bdVertex a)).isInitialVertex_pt_zero

/-- The simplices at the vertices of the extension: at the vertex `0` a given simplex `g`, and at
the other vertices the restrictions of the simplices on the boundary. -/
private def extPt (hb : IsOver c b) (g : (P.obj (op (E.obj (c.obj 0)))).obj (op ⦋m + 1⦌)) :
    ∀ a : Fin (m + 2), (P.obj (op (E.obj (c.obj a)))).obj (op ⦋m + 1⦌) :=
  Fin.cases g fun a ↦ bdPoint hb a.succ (tail a) (le_tail.{w} a)

variable {g : (P.obj (op (E.obj (c.obj 0)))).obj (op ⦋m + 1⦌)}

private lemma map_extPt (hb : IsOver c b)
    (hg : ∀ (k : SimplexCategoryᵒᵖ) (τ : (∂Δ[m + 1] : SSet.{w}).obj k),
      (P.obj _).map (simplexHom τ.val) g = bdPoint hb 0 τ fun _ ↦ Fin.zero_le _)
    (a : Fin (m + 2)) (τ : (∂Δ[m + 1] : SSet.{w}).obj k)
    (ha : ∀ i, a ≤ (simplexHom τ.val).unop.toOrderHom i) :
    (P.obj _).map (simplexHom τ.val) (extPt hb g a) = bdPoint hb a τ ha := by
  induction a using Fin.cases with
  | zero => exact hg _ _
  | succ a =>
    refine map_bdPoint hb (le_tail a) _ (Subtype.ext (stdSimplex.objEquiv.injective ?_)) ha
    ext i
    exact congrArg Fin.val (max_eq_right (ha i)).symm

private lemma app_bdPoint (hb : IsOver c b) (a : Fin (m + 2)) (τ : (∂Δ[m + 1] : SSet.{w}).obj k)
    (ha : ∀ i, a ≤ (simplexHom τ.val).unop.toOrderHom i) :
    (p.app _).app k (bdPoint hb a τ ha) = (bdSimplex b τ).diag := by
  rw [bdPoint, point]
  generalize E.map (c.map (homOfLE (ha 0)) ≫ _) = f
  exact (ConeSimplex.app_app_map f ((bdSimplex b τ).pt 0)).trans (bdSimplex b τ).app_pt_zero

private lemma pushTo_zero_op : (pushTo (n := ⦋m + 1⦌) 0).op = 𝟙 _ :=
  Quiver.Hom.unop_inj (by
    ext i
    exact congrArg Fin.val (max_eq_right (Fin.zero_le i)))

private lemma app_bdPoint_comp (hb : IsOver c b) {a a' : Fin (m + 2)} (h : a ≤ a')
    (τ : (∂Δ[m + 1] : SSet.{w}).obj k)
    (ha : ∀ i, a' ≤ (simplexHom τ.val).unop.toOrderHom i) :
    (P.map (E.map (c.map (homOfLE h))).op).app k (bdPoint hb a' τ ha) =
      bdPoint hb a τ fun i ↦ h.trans (ha i) := by
  refine (ConeSimplex.map_comp_app _ _ _).trans ?_
  rw [← E.map_comp, ← Category.assoc, ← c.map_comp]
  rfl

/-- The extension of a simplex from its boundary. -/
private def extend (hb : IsOver c b)
    (hg : ∀ (k : SimplexCategoryᵒᵖ) (τ : (∂Δ[m + 1] : SSet.{w}).obj k),
      (P.obj _).map (simplexHom τ.val) g = bdPoint hb 0 τ fun _ ↦ Fin.zero_le _) :
    ConeSimplex E p (op ⦋m + 1⦌) where
  base := c
  diag := (p.app _).app _ g
  pt := extPt hb g
  pt_π a := by
    induction a using Fin.cases with
    | zero =>
      refine Eq.symm ((congrArg (fun φ ↦ B.map φ ((p.app _).app _ g)) pushTo_zero_op).trans ?_)
      exact B.map_id_apply _ _
    | succ a =>
      refine (app_bdPoint hb a.succ (tail a) (le_tail.{w} a)).trans (.symm ?_)
      refine (NatTrans.naturality_apply (p.app _) (pushTo a.succ).op g).symm.trans ?_
      exact (congrArg _ (hg _ (tail a))).trans (app_bdPoint hb 0 (tail a) fun _ ↦ Fin.zero_le _)
  pt_map a a' h := by
    induction a' using Fin.cases with
    | zero =>
      obtain rfl : a = 0 := le_antisymm h (Fin.zero_le _)
      refine ((congrArg (fun φ ↦ (P.obj _).map φ g) pushTo_zero_op).trans
        ((P.obj _).map_id_apply _ _)).trans ?_
      rw [show homOfLE h = 𝟙 0 from rfl, c.map_id, E.map_id, op_id, P.map_id]
      rfl
    | succ a' =>
      exact (map_extPt hb hg a (tail a') fun i ↦ h.trans (le_tail.{w} a' i)).trans
        (app_bdPoint_comp hb h (tail a') (le_tail.{w} a')).symm
  pt_init a := by
    refine Eq.mp (congrArg _ ?_) (isInitialVertex_bdPoint hb a fun _ ↦ le_rfl)
    exact (map_extPt hb hg a (bdVertex a) _).symm

private lemma extend_map (hb : IsOver c b)
    (hg : ∀ (k : SimplexCategoryᵒᵖ) (τ : (∂Δ[m + 1] : SSet.{w}).obj k),
      (P.obj _).map (simplexHom τ.val) g = bdPoint hb 0 τ fun _ ↦ Fin.zero_le _)
    (τ : (∂Δ[m + 1] : SSet.{w}).obj k) :
    (extend hb hg).map (simplexHom τ.val) = bdSimplex b τ := by
  refine ConeSimplex.ext_of_heq (hb _ τ).symm ?_ fun a ↦ ?_
  · refine (NatTrans.naturality_apply (p.app _) (simplexHom τ.val) g).symm.trans ?_
    exact (congrArg _ (hg _ τ)).trans (app_bdPoint hb 0 τ fun _ ↦ Fin.zero_le _)
  · let i := (simplexHom τ.val).unop.toOrderHom a
    let τ' : (∂Δ[m + 1] : SSet.{w}).obj k := (∂Δ[m + 1] : SSet.{w}).map (pushTo a).op τ
    have hi : ∀ j, i ≤ (simplexHom τ'.val).unop.toOrderHom j := fun j ↦
      (simplexHom τ.val).unop.toOrderHom.monotone (le_max_left a j)
    have h₀ : (pushTo i).op ≫ simplexHom τ.val = simplexHom τ'.val := Quiver.Hom.unop_inj (by
      ext j
      exact congrArg Fin.val ((simplexHom τ.val).unop.toOrderHom.monotone.map_max).symm)
    have h₁ : (P.obj _).map (pushTo i).op (extPt hb g i) = extPt hb g i :=
      eq_of_heq (heq_map_pushTo_pt (extend hb hg) rfl)
    have h₂ : (P.obj _).map (simplexHom τ.val) (extPt hb g i) = bdPoint hb i τ' hi := by
      refine .trans ?_ (map_extPt hb hg i τ' hi)
      refine (congrArg ((P.obj _).map (simplexHom τ.val)) h₁.symm).trans ?_
      refine ((P.obj _).map_comp_apply _ _ _).symm.trans ?_
      exact congrArg (fun φ ↦ (P.obj _).map φ (extPt hb g i)) h₀
    have h₃ : (0 : Fin (k.unop.len + 1)) ≤ a := Fin.zero_le a
    obtain ⟨q, hq⟩ := point_eq c hi (hb _ τ')
      (congrArg (simplexHom τ.val).unop.toOrderHom (max_eq_left h₃).symm)
    have h₄ : bdSimplex b τ' = (bdSimplex b τ).map (pushTo a).op := bdSimplex_map b _ τ
    refine (heq_of_eq (h₂.trans hq)).trans ((ConeSimplex.heq_app_eqToHom _ _).trans ?_)
    rw [h₄]
    exact heq_map_pushTo_pt (bdSimplex b τ) (max_eq_left h₃)

end

end extension

/-- The value of a map out of `Δ[n]` in terms of its simplex. -/
private lemma app_eq_map {X : SSet.{w}} {n : ℕ} (f : Δ[n] ⟶ X) {k : SimplexCategoryᵒᵖ}
    (τ : (Δ[n] : SSet.{w}).obj k) :
    f.app k τ = X.map (stdSimplex.objEquiv τ).op (yonedaEquiv f) := by
  obtain ⟨x, rfl⟩ := yonedaEquiv.symm.surjective f
  rw [Equiv.apply_symm_apply]
  rfl

private lemma hasLiftingProperty_zero
    (h : ∀ i, ∃ x : (P.obj (op (E.obj i))) _⦋0⦌, (P.obj _).IsInitialVertex x) :
    HasLiftingProperty ∂Δ[0].ι (coneSpace.π E p) := by
  refine ⟨fun {t c'} sq ↦ ?_⟩
  let c : ComposableArrows I 0 := yonedaEquiv c'
  choose x hx using fun a ↦ h (c.obj a)
  have hid (φ : (op ⦋0⦌ : SimplexCategoryᵒᵖ) ⟶ op ⦋0⦌) : φ = 𝟙 _ :=
    Quiver.Hom.unop_inj (Subsingleton.elim _ _)
  let y : ConeSimplex E p (op ⦋0⦌) :=
    { base := c
      diag := (p.app _).app _ (x 0)
      pt := x
      pt_π a := by
        obtain rfl : a = 0 := Subsingleton.elim (α := Fin 1) _ _
        refine .trans ?_ (congrArg (fun φ ↦ B.map φ ((p.app _).app _ (x 0))) (hid _)).symm
        exact (B.map_id_apply _ _).symm
      pt_map a a' ha := by
        obtain rfl : a = 0 := Subsingleton.elim (α := Fin 1) _ _
        obtain rfl : a' = 0 := Subsingleton.elim (α := Fin 1) _ _
        refine ((congrArg (fun φ ↦ (P.obj _).map φ (x 0)) (hid _)).trans
          ((P.obj _).map_id_apply _ _)).trans ?_
        rw [show homOfLE ha = 𝟙 0 from rfl, c.map_id, E.map_id, op_id, P.map_id]
        rfl
      pt_init a := by
        refine Eq.mp (congrArg _ ?_) (hx a)
        exact ((congrArg (fun φ ↦ (P.obj _).map φ (x a)) (hid _)).trans
          ((P.obj _).map_id_apply _ _)).symm }
  refine ⟨⟨⟨(yonedaEquiv.symm (show (coneSpace E p) _⦋0⦌ from y) : Δ[0] ⟶ _), ?_, ?_⟩⟩⟩
  · refine NatTrans.ext (funext fun k ↦ ConcreteCategory.hom_ext _ _ fun τ ↦ ?_)
    exact (τ.property fun i ↦ ⟨0, Subsingleton.elim (α := Fin 1) _ _⟩).elim
  · exact yonedaEquiv.injective rfl

private lemma hasLiftingProperty_succ (m : ℕ) :
    HasLiftingProperty ∂Δ[m + 1].ι (coneSpace.π E p) := by
  refine ⟨fun {b c'} sq ↦ ?_⟩
  let c : ComposableArrows I (m + 1) := yonedaEquiv c'
  have hb : IsOver c b := fun k τ ↦ by
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app sq.w k) τ
    exact h.trans (app_eq_map c' τ.val)
  have hv : boundary.vertex m 0 = bdVertex.{w} 0 := Subtype.ext (boundary.vertex_val m 0)
  obtain ⟨σ, hσ⟩ := (isInitialVertex_iff _).1 (isInitialVertex_bdPoint hb 0 fun _ ↦ Fin.zero_le _)
    (bdMap hb) (congrArg ((bdMap hb).app _) hv)
  have hg (k : SimplexCategoryᵒᵖ) (τ : (∂Δ[m + 1] : SSet.{w}).obj k) :
      (P.obj _).map (simplexHom τ.val) (yonedaEquiv σ) = bdPoint hb 0 τ fun _ ↦ Fin.zero_le _ :=
    (app_eq_map σ τ.val).symm.trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app hσ k) τ).symm
  refine ⟨⟨⟨(yonedaEquiv.symm (show (coneSpace E p) _⦋m + 1⦌ from extend hb hg) : Δ[m + 1] ⟶ _),
    ?_, ?_⟩⟩⟩
  · refine NatTrans.ext (funext fun k ↦ ConcreteCategory.hom_ext _ _ fun τ ↦ ?_)
    exact extend_map hb hg τ
  · exact yonedaEquiv.injective rfl

/-- **The projection of `coneSpace E p` is a trivial Kan fibration.** -/
theorem rlp_π (h : ∀ i, ∃ x : (P.obj (op (E.obj i))) _⦋0⦌, (P.obj _).IsInitialVertex x) :
    (MorphismProperty.monomorphisms SSet.{w}).rlp (coneSpace.π E p) := by
  have h₁ : modelCategoryQuillen.I.rlp (coneSpace.π E p) := by
    rintro _ _ _ ⟨n⟩
    cases n with
    | zero => exact hasLiftingProperty_zero h
    | succ m => exact hasLiftingProperty_succ m
  rw [← modelCategoryQuillen.llp_rlp_I]
  exact fun _ _ _ hf ↦ hf _ h₁

end coneSpace

section StructuredArrow

variable {L : Type u} [Category.{v} L] {I : Type (max u v)} [SmallCategory I] {E : I ⥤ L}
  {B : SSet.{max u v}} {P : Lᵒᵖ ⥤ SSet.{max u v}} {p : P ⟶ (Functor.const _).obj B}

namespace ConeSimplex

variable {n m : SimplexCategoryᵒᵖ}

/-- The morphism from `l` to the vertex `a` of a chain given by a lift of the chain to the category
of arrows `l ⟶ E i`. -/
private def leg {l : L} (c : ComposableArrows I n.unop.len)
    (κ : (nerve (StructuredArrow l E)).obj n)
    (h : (nerveMap (StructuredArrow.proj l E)).app n κ = c) (a : Fin (n.unop.len + 1)) :
    l ⟶ E.obj (c.obj a) :=
  ((show ComposableArrows (StructuredArrow l E) _ from κ).obj a).hom ≫
    E.map (eqToHom (congrArg (fun F : ComposableArrows I _ ↦ F.obj a) h))

private lemma leg_comp {l : L} (c : ComposableArrows I n.unop.len)
    (κ : (nerve (StructuredArrow l E)).obj n)
    (h : (nerveMap (StructuredArrow.proj l E)).app n κ = c) {a b : Fin (n.unop.len + 1)}
    (hab : a ≤ b) : leg c κ h a ≫ E.map (c.map (homOfLE hab)) = leg c κ h b := by
  subst h
  let κ' : ComposableArrows (StructuredArrow l E) n.unop.len := κ
  have h₁ := StructuredArrow.w (κ'.map (homOfLE hab))
  change ((κ'.obj a).hom ≫ E.map (𝟙 _)) ≫ E.map (κ'.map (homOfLE hab)).right =
    (κ'.obj b).hom ≫ E.map (𝟙 _)
  rw [E.map_id, E.map_id, Category.comp_id, Category.comp_id, h₁]

private lemma comp_leg {l l' : L} (f : l ⟶ l') (c : ComposableArrows I n.unop.len)
    (κ : (nerve (StructuredArrow l' E)).obj n)
    (h : (nerveMap (StructuredArrow.proj l' E)).app n κ = c) (a : Fin (n.unop.len + 1)) :
    f ≫ leg c κ h a = leg c ((nerveMap (StructuredArrow.map f)).app n κ) h a :=
  (Category.assoc _ _ _).symm

/-- The simplex of `P l` given by a lift of the base to the category of arrows `l ⟶ E i`. -/
private def pull {l : L} (y : ConeSimplex E p n) (κ : (nerve (StructuredArrow l E)).obj n)
    (h : (nerveMap (StructuredArrow.proj l E)).app n κ = y.base) : (P.obj (op l)).obj n :=
  (P.map (leg y.base κ h 0).op).app n (y.pt 0)

/-- The value of the lift at any vertex below all vertices of `θ`. -/
private lemma map_pull_eq (θ : n ⟶ m) {l : L} (y : ConeSimplex E p n)
    (κ : (nerve (StructuredArrow l E)).obj n)
    (h : (nerveMap (StructuredArrow.proj l E)).app n κ = y.base) (a : Fin (n.unop.len + 1))
    (ha : ∀ i, a ≤ θ.unop.toOrderHom i) : (P.obj (op l)).map θ (y.pull κ h) =
      (P.map (leg y.base κ h a).op).app m ((P.obj _).map θ (y.pt a)) := by
  refine (y.map_app_pt_zero θ _ a ha).trans ?_
  rw [leg_comp y.base κ h (Fin.zero_le a)]

private lemma pull_map (θ : n ⟶ m) {l : L} (y : ConeSimplex E p n)
    (κ : (nerve (StructuredArrow l E)).obj n)
    (h : (nerveMap (StructuredArrow.proj l E)).app n κ = y.base)
    (h' : (nerveMap (StructuredArrow.proj l E)).app m ((nerve _).map θ κ) = (y.map θ).base) :
    (y.map θ).pull ((nerve _).map θ κ) h' = (P.obj (op l)).map θ (y.pull κ h) :=
  (y.map_pull_eq θ κ h (θ.unop.toOrderHom 0) fun _ ↦
    θ.unop.toOrderHom.monotone (Fin.zero_le _)).symm

private lemma map_pull {l l' : L} (f : l ⟶ l') (y : ConeSimplex E p n)
    (κ : (nerve (StructuredArrow l' E)).obj n)
    (h : (nerveMap (StructuredArrow.proj l' E)).app n κ = y.base) :
    (P.map f.op).app n (y.pull κ h) = y.pull ((nerveMap (StructuredArrow.map f)).app n κ) h := by
  rw [pull, map_comp_app, comp_leg]
  rfl

private lemma app_pull {l : L} (y : ConeSimplex E p n)
    (κ : (nerve (StructuredArrow l E)).obj n)
    (h : (nerveMap (StructuredArrow.proj l E)).app n κ = y.base) :
    (p.app (op l)).app n (y.pull κ h) = y.diag := by
  rw [pull]
  generalize leg y.base κ h 0 = f
  exact (app_app_map f (y.pt 0)).trans y.app_pt_zero

private lemma pull_congr {l : L} {y y' : ConeSimplex E p n} (hy : y = y')
    {κ κ' : (nerve (StructuredArrow l E)).obj n} (hκ : κ = κ')
    (h : (nerveMap (StructuredArrow.proj l E)).app n κ = y.base)
    (h' : (nerveMap (StructuredArrow.proj l E)).app n κ' = y'.base) :
    y.pull κ h = y'.pull κ' h' := by
  subst hy hκ
  rfl

private lemma isInitialVertex_pull (y : ConeSimplex E p (op ⦋0⦌)) (i : I)
    (h : (nerveMap (StructuredArrow.proj (E.obj i) E)).app (op ⦋0⦌)
      (nerveEquiv.symm (StructuredArrow.mk (𝟙 (E.obj i)))) = y.base) :
    (P.obj _).IsInitialVertex (y.pull _ h) := by
  have h₁ (q : i = y.base.obj 0) : 𝟙 (E.obj i) ≫ E.map (eqToHom q) =
      eqToHom (congrArg E.obj q) := by
    rw [Category.id_comp, eqToHom_map]
  have h₂ := isInitialVertex_app_eqToHom (congrArg E.obj
    (congrArg (fun F : ComposableArrows I 0 ↦ F.obj 0) h)) y.isInitialVertex_pt_zero
  exact Eq.mp (congrArg (fun f : E.obj i ⟶ _ ↦
    (P.obj _).IsInitialVertex ((P.map f.op).app _ (y.pt 0))) (h₁ _).symm) h₂

end ConeSimplex

/-- **Coherent choices of initial vertices.** Let `E : I ⥤ L` be a functor, and let `P` be a
contravariant functor from `L` to simplicial sets over `B` such that every `P (E i)` has an initial
vertex. There are a map `s : N(I) ⟶ B` and maps `t l : N(l / E) ⟶ P l` over `s`, natural in `l`,
such that `t (E i)` sends the identity of `E i` to an initial vertex. -/
theorem exists_section_of_exists_isInitialVertex
    (h : ∀ i, ∃ x : (P.obj (op (E.obj i))) _⦋0⦌, (P.obj _).IsInitialVertex x) :
    ∃ (s : nerve I ⟶ B) (t : ∀ l, nerve (StructuredArrow l E) ⟶ P.obj (op l)),
      (∀ l, t l ≫ p.app (op l) = nerveMap (StructuredArrow.proj l E) ≫ s) ∧
      (∀ ⦃l l' : L⦄ (f : l ⟶ l'),
        nerveMap (StructuredArrow.map f) ≫ t l = t l' ≫ P.map f.op) ∧
      ∀ i, (P.obj _).IsInitialVertex
        ((t (E.obj i)).app _ (nerveEquiv.symm (StructuredArrow.mk (𝟙 (E.obj i))))) := by
  have : IsSplitEpi (coneSpace.π E p) := isSplitEpi_of_rlp_monomorphisms (coneSpace.rlp_π h)
  let q : nerve I ⟶ coneSpace E p := section_ (coneSpace.π E p)
  have hq : q ≫ coneSpace.π E p = 𝟙 _ := IsSplitEpi.id _
  let y {n} (c : (nerve I).obj n) : ConeSimplex E p n := q.app n c
  have hy {n} (c : (nerve I).obj n) : c = (y c).base := by
    have h' := ConcreteCategory.congr_hom (NatTrans.congr_app hq n) c
    exact h'.symm
  have hy' {n m} (θ : n ⟶ m) (c : (nerve I).obj n) : y ((nerve I).map θ c) = (y c).map θ :=
    NatTrans.naturality_apply q θ c
  let s : nerve I ⟶ B :=
    { app n := ↾fun c ↦ (y c).diag
      naturality n m θ := ConcreteCategory.hom_ext _ _ fun c ↦
        congrArg ConeSimplex.diag (hy' θ c) }
  let t (l : L) : nerve (StructuredArrow l E) ⟶ P.obj (op l) :=
    { app n := ↾fun κ ↦ (y ((nerveMap (StructuredArrow.proj l E)).app n κ)).pull κ (hy _)
      naturality n m θ := ConcreteCategory.hom_ext _ _ fun κ ↦ by
        let c := (nerveMap (StructuredArrow.proj l E)).app n κ
        exact (ConeSimplex.pull_congr (hy' θ c) rfl _ (congrArg ((nerve I).map θ) (hy c))).trans
          (ConeSimplex.pull_map θ (y c) κ (hy c) _) }
  refine ⟨s, t, fun l ↦ ?_, fun l l' f ↦ ?_, fun i ↦ ?_⟩
  · exact NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun κ ↦
      ConeSimplex.app_pull _ _ _)
  · exact NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun κ ↦
      (ConeSimplex.map_pull f _ κ _).symm)
  · let κ : (nerve (StructuredArrow (E.obj i) E)) _⦋0⦌ :=
      nerveEquiv.symm (StructuredArrow.mk (𝟙 (E.obj i)))
    let c : (nerve I) _⦋0⦌ := (nerveMap (StructuredArrow.proj (E.obj i) E)).app _ κ
    exact ConeSimplex.isInitialVertex_pull (y c) i (hy c)

end StructuredArrow

end SSet
