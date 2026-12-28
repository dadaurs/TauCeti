/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.MonoidAlgebra
public import TauCeti.AlgebraicTopology.Quasicategory.InfinityOperad.Evaluation

/-!
# Diagrams of commutative algebras from one homotopy commutative monoid

Let `M` be a functor from finite pointed sets to quasicategories, and let `q i : M⟨1⟩ ⟶ A i` be
functors to quasicategories, for the objects `i` of a category `J`. Suppose that for every morphism
`i ⟶ j` of `J`, the operations of `M` followed by `q j` are induced by functors of several variables
on `A i` which preserve certain colimits in each variable. For an identity, this says that the
operations of `M` induce multilinear operations on `A i`; for the other morphisms, it is a relation
between `A i` and `A j`. In the main example `q j` is the composite of `q i` with a functor
`A i ⟶ A j` which preserves these colimits.

The functors on `M⟨n⟩` which are multilinear over `q j` are then multilinear over `q i`. So these
functors form a contravariant diagram of copresheaves indexed by the product of the category of
finite pointed sets with `J`. If restriction along `M⟨n⟩ ⟶ (A i) ^ n` is an equivalence on
multilinear functors, the copresheaves are corepresented by the sequences `(A i, …, A i)`, and we
obtain a functor from `J` to the quasicategory of commutative algebras which takes `i` to `A i`.

## Main definitions

* `SSet.IsMultilinearAlong K q q'`: the operations of `M`, followed by `q'`, are multilinear over
  `q`.
* `SSet.IsMultilinearAlong.diagram`: the diagram of copresheaves.

## Main results

* `SSet.IsMultilinearAlong.exists_section`: the functor to the simplicial nerve of the category of
  multilinear functors.
* `SSet.IsMultilinearAlong.exists_commAlgebras`: the functor to the quasicategory of commutative
  algebras.

## References

* J. Lurie, *Higher Algebra*, §2.1.3, §2.4.2 and §4.8.1.
-/

public section

universe w' u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite Simplicial
  SimplicialCategory SimplicialNerve TauCeti

namespace SSet

open MultilinearOperators HomotopyCategory IsMultilinearMonoid

attribute [local instance] uliftCategory

section

variable {ι : Type w'} (K : ι → SSet.{u}) {M : FinPointed.{u} ⥤ SSet.{u}} {A A' : SSet.{u}}
  (q : M.obj (.mk 1) ⟶ A) (q' : M.obj (.mk 1) ⟶ A')

/-- Every component of `M⟨m⟩ ⟶ M⟨n⟩ ⟶ A' ^ n` is a functor of the corresponding components of
`M⟨m⟩ ⟶ A ^ m` that preserves colimits of the shapes `K` in each variable. -/
@[expose]
def IsMultilinearAlong : Prop :=
  ∀ ⦃m n : FinPointed.{u}⦄ (β : m ⟶ n) (j : Fin n.len),
    IsMultilinearOver K (fiberProjections q β j) (M.map β ≫ M.map (FinPointed.ρ j) ≫ q')

variable {K q q'}

lemma IsMultilinearMonoid.isMultilinearAlong (hM : IsMultilinearMonoid K q) :
    IsMultilinearAlong K q q :=
  hM

lemma IsMultilinearAlong.isMultilinearMonoid (hM : IsMultilinearAlong K q q) :
    IsMultilinearMonoid K q :=
  hM

/-- If the operations of `M` are multilinear on `A`, and `L : A ⟶ A'` preserves colimits of the
shapes `K`, then the operations of `M` are multilinear along `q` and `q ≫ L`. -/
lemma IsMultilinearMonoid.isMultilinearAlong_comp (hM : IsMultilinearMonoid K q) {L : A ⟶ A'}
    (hL : PreservesColimitsOfShapes K L) : IsMultilinearAlong K q (q ≫ L) := by
  intro m n β j
  obtain ⟨g, hg, h⟩ := hM β j
  exact ⟨g ≫ L, hg.comp hL, nonempty_iso_mk_comp h L⟩

/-- Restriction along a map of finite pointed sets takes functors which are multilinear over `q'` to
functors which are multilinear over `q`. -/
@[expose]
def IsMultilinearAlong.restrict (hM : IsMultilinearAlong K q q') [A'.Quasicategory]
    {P : SSet.{u} → Prop} {m n : FinPointed.{u}} (β : m ⟶ n) (Y : MultilinearOperators K P) :
    values K q' P n Y ⟶ values K q P m Y where
  app k := ↾fun x ↦ ⟨β ≫ x.1, fun l ↦ ⟨((pre (M.map β)).app _).app k (x.2 l).val,
    pre_app_mem_multilinearOver (q' := fiberProjections q (β ≫ x.1) l) (overIncl β x.1 l)
      (bijective_overIncl β x.1 l) (M.map β) (fun j ↦ hM β j.val) (x.2 l).property⟩⟩
  naturality k k' f := by
    ext x
    refine Sigma.ext rfl (heq_of_eq (funext fun l ↦ Subtype.ext ?_))
    let φ := (pre (M.map β)).app (Y.fam l)
    have h := NatTrans.naturality_apply φ f (x.2 l).val
    exact h

end

namespace IsMultilinearAlong

variable {ι : Type w'} {K : ι → SSet.{u}} {M : FinPointed.{u} ⥤ SSet.{u}}
  {J : Type (u + 1)} [Category.{u} J] {A : J → SSet.{u}} [∀ i, (A i).Quasicategory]
  {q : ∀ i, M.obj (.mk 1) ⟶ A i} (P : SSet.{u} → Prop) [IsColimitClass K P]
  (hM : ∀ ⦃i j : J⦄ (_ : i ⟶ j), IsMultilinearAlong K (q i) (q j))

/-- The diagram of copresheaves. -/
@[expose]
def diagram : CopresheafDiagram (ULift.{u + 1} FinPointed.{u} × J) (MultilinearOperators K P) where
  obj n := copresheaf K (q n.2) P n.1.down
  map β :=
    { app Y := (hM β.2).restrict β.1 Y
      naturality Y Z := by
        ext k x
        refine values_ext fun l ↦ ?_
        exact pre_app_familyComp_app _ _ _ _ _ }
  map_id n Y := by
    ext k x
    refine values_ext fun l ↦ ?_
    refine Functor.functorHom_ext fun c a ↦ ?_
    ext z
    refine (pre_app_app_app _ _ _ _).trans (congrArg (Functor.HomObj.app (x.2 l).val c a) ?_)
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (M.map_id n.1.down) c) z
  map_comp f g Y := by
    ext k x
    refine values_ext fun l ↦ ?_
    refine Functor.functorHom_ext fun c a ↦ ?_
    ext z
    refine (pre_app_app_app _ _ _ _).trans (Eq.trans ?_
      ((pre_app_app_app _ _ _ _).trans (pre_app_app_app _ _ _ _)).symm)
    refine congrArg (Functor.HomObj.app (x.2 l).val c a) ?_
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (M.map_comp (X := _) f.1 g.1) c) z

variable {P}

/-- The map given by the projections is that of the diagram of a single monoid. -/
private lemma corepMap_projections_eq (hA : ∀ i, P (A i)) (n : ULift.{u + 1} FinPointed.{u} × J)
    (Y : MultilinearOperators K P) :
    CopresheafDiagram.Cograph.corepMap (diagram P hM) (l := n)
      (projections K (q n.2) (hA n.2) n.1.down) Y =
    CopresheafDiagram.Cograph.corepMap (IsMultilinearMonoid.diagram P
      (hM (𝟙 n.2)).isMultilinearMonoid) (l := n.1)
      (projections K (q n.2) (hA n.2) n.1.down) Y := by
  ext k x
  exact (CopresheafDiagram.Cograph.corepMap_app_apply _ _ _).trans
    (CopresheafDiagram.Cograph.corepMap_app_apply (Θ := IsMultilinearMonoid.diagram P
      (hM (𝟙 n.2)).isMultilinearMonoid) (l := n.1) (projections K (q n.2) (hA n.2) n.1.down)
        Y x).symm

variable (q) in
/-- A morphism `g : (A i, …, A i) ⟶ (A j, …, A j)` represents the operations of `M` over `β` if its
components, restricted along `q i`, are equivalent to those of `M β` followed by `q j`. -/
@[expose]
def Represents (hA : ∀ i, P (A i)) {m n : FinPointed.{u}} (i j : J) (β : m ⟶ n)
    (g : constantSequence K (hA i) m ⟶ constantSequence K (hA j) n) : Prop :=
  g.1 = β ∧ ∀ l, Nonempty
    (mk ((ihomObj₀Equiv _ _).symm (piObj.lift (fiberProjections (q i) g.1 l) ≫ functor g l)) ≅
      mk ((ihomObj₀Equiv _ _).symm (M.map β ≫ M.map (FinPointed.ρ l) ≫ q j)))

omit [∀ i, (A i).Quasicategory] [IsColimitClass K P] in
/-- Edges between elements over the same map are given by edges between their components. -/
private lemma nonempty_edge_values {A : SSet.{u}} {q : M.obj (.mk 1) ⟶ A} {n : FinPointed.{u}}
    {Y : MultilinearOperators K P} {α : n ⟶ Y.idx}
    {f g : ∀ l, (component K q P n Y α l : SSet) _⦋0⦌} (h : ∀ l, Nonempty (Edge (f l) (g l))) :
    Nonempty (Edge (X := values K q P n Y) ⟨α, f⟩ ⟨α, g⟩) := by
  let e l := (h l).some
  exact ⟨.mk ⟨α, fun l ↦ (e l).edge⟩ (values_ext fun l ↦ congrArg Subtype.val (e l).src_eq)
    (values_ext fun l ↦ congrArg Subtype.val (e l).tgt_eq)⟩

private lemma nonempty_edge_of_represents {hA : ∀ i, P (A i)}
    {m n : ULift.{u + 1} FinPointed.{u} × J} {β : m ⟶ n}
    {g : constantSequence K (hA m.2) m.1.down ⟶ constantSequence K (hA n.2) n.1.down}
    (hg : Represents q hA m.2 n.2 β.1 g) : Nonempty (Edge
      ((CopresheafDiagram.Cograph.corepMap (diagram P hM) (l := m)
        (projections K (q m.2) (hA m.2) m.1.down) _).app _ (homEquiv' _ _ g))
      ((((diagram P hM).map β).app _).app _ (projections K (q n.2) (hA n.2) n.1.down))) := by
  obtain ⟨hβ, h⟩ := hg
  obtain ⟨β₁, β₂⟩ := β
  obtain rfl : g.1 = β₁ := hβ
  have h₁ : (CopresheafDiagram.Cograph.corepMap (diagram P hM) (l := m)
      (projections K (q m.2) (hA m.2) m.1.down) _).app _ (homEquiv' _ _ g) =
        (⟨g.1, fun l ↦ (toMultilinearOver K _ (fiberProjections (q m.2) g.1 l)).app _ (g.2 l)⟩ :
          (values K (q m.2) P m.1.down (constantSequence K (hA n.2) n.1.down)) _⦋0⦌) := by
    rw [corepMap_projections_eq, corepMap_projections, MultilinearOperators.homEquiv'_apply]
    rfl
  obtain ⟨w, hw, hw'⟩ : ∃ w : ∀ l, (component K (q m.2) P m.1.down
      (constantSequence K (hA n.2) n.1.down) g.1 l : SSet) _⦋0⦌,
      (((diagram P hM).map (l := m) (l' := n) (g.1, β₂)).app _).app _
        (projections K (q n.2) (hA n.2) n.1.down) = (⟨g.1, w⟩ :
          (values K (q m.2) P m.1.down (constantSequence K (hA n.2) n.1.down)) _⦋0⦌) ∧
      ∀ l, (w l).val =
        (ihomObj₀Equiv _ _).symm (M.map g.1 ≫ M.map (FinPointed.ρ l) ≫ q n.2) :=
    ⟨fun l ↦ (((hM β₂).restrict g.1 _).app _ (projections K (q n.2) (hA n.2) n.1.down)).2 l, rfl,
      fun _ ↦ pre_app_app_ihomObj₀Equiv_symm _ _⟩
  rw [h₁, hw]
  refine nonempty_edge_values (Y := constantSequence K (hA n.2) n.1.down) fun l ↦ ?_
  have : ((ihom (M.obj m.1.down)).obj (A n.2)).Quasicategory := inferInstance
  have : ((ihom (M.obj (constantSequence K (hA m.2) m.1.down).idx)).obj
    ((constantSequence K (hA n.2) n.1.down).fam l)).Quasicategory := this
  obtain ⟨e, he⟩ := nonempty_iso_mk_iff.1 (h l)
  exact nonempty_edge_inf_core (e.ofEq
    ((Equiv.symm_apply_eq _).2 (ihomObj₀Equiv_pre_app _ _).symm) (hw' l).symm)
    ((Edge.isEquivalence_ofEq_iff _ _).2 he)

/-- **Diagrams of homotopy commutative monoids as families of sections.** Let `I` be a category with
a functor `E` to `J`. There are a functor `s` from the nerve of the product of the category of
finite pointed sets with `I` to the simplicial nerve of the category of multilinear functors, over
the projection to the finite pointed sets, and equivalences from the sequences
`(A (E i), …, A (E i))` to its values. Under these equivalences, the values of `s` on morphisms are
given by the operations of `M`. -/
theorem exists_section (hM : ∀ ⦃i j : J⦄ (_ : i ⟶ j), IsMultilinearAlong K (q i) (q j))
    (hA : ∀ i, P (A i))
    (hq : ∀ i ⦃m n : FinPointed.{u}⦄ (α : n ⟶ m) (l : Fin m.len) ⦃D : SSet.{u}⦄, P D →
      IsWeakHomotopyEquivalence (toMultilinearOver K D (fiberProjections (q i) α l)))
    {I : Type (u + 1)} [SmallCategory I] (E : I ⥤ J) :
    ∃ (s : nerve (FinPointed.{u + 1} × I) ⟶ SimplicialNerve (MultilinearOperators K P))
      (e : ∀ x : FinPointed.{u + 1} × I, Edge
        ((vertexEquiv _).symm (constantSequence K (hA (E.obj x.2)) (.mk x.1.len)))
          (s.app _ (nerveEquiv.symm x))),
      s ≫ projection (toFinPointed K P) = nerveMap (CategoryTheory.Prod.fst FinPointed.{u + 1} I) ∧ (∀ x, (e x).IsEquivalence) ∧
      (∀ x, ((e x).map (projection (toFinPointed K P))).edge =
        (nerve.edgeMk (𝟙 (FinPointed.mk.{u + 1} x.1.len))).edge) ∧
      ∀ ⦃x y : FinPointed.{u + 1} × I⦄ (f : x ⟶ y)
        (g : constantSequence K (hA (E.obj x.2)) (.mk x.1.len) ⟶
          constantSequence K (hA (E.obj y.2)) (.mk y.1.len)),
        Represents q hA (E.obj x.2) (E.obj y.2) (.mk f.1.toFun f.1.map_zero) g →
        homMk (e x) ≫ homMk ((nerve.edgeMk f).map s) = homMk (edgeMk g) ≫ homMk (e y) := by
  have key := CopresheafDiagram.Cograph.exists_diagram_of_isWeakHomotopyEquivalence
    (Θ := diagram P hM) (πL := CategoryTheory.Prod.fst _ _ ⋙ liftFinPointed) (πD := toFinPointed K P)
    (deg := fun n Y x ↦ degree x) (a := fun n ↦ constantSequence K (hA n.2) n.1.down)
    (r := fun n ↦ projections K (q n.2) (hA n.2) n.1.down) ?_ ?_
    ?_ ?_ ?_ ?_ (lowerFinPointed.prod E)
  · obtain ⟨s, e, hs, he, hu, h⟩ := key
    refine ⟨s, e, hs, he, fun n ↦ ?_, fun m n β g hg ↦ h β g
      (nonempty_edge_of_represents hM (β := (lowerFinPointed.prod E).map β) hg)⟩
    obtain ⟨u, hu, hu'⟩ := hu n
    obtain rfl : u = 𝟙 (FinPointed.mk.{u + 1} n.1.len) := (Category.id_comp u).symm.trans hu
    exact hu'
  · intro n Y
    have (l : Fin Y.idx.len) : (Y.fam l).Quasicategory := IsColimitClass.quasicategory K (Y.prop l)
    have (α : n.1.down ⟶ Y.idx) (l) : KanComplex (component K (q n.2) P n.1.down Y α l) :=
      inferInstance
    exact sigmaObj.kanComplex
  · intro n Y
    rw [corepMap_projections_eq]
    exact isWeakHomotopyEquivalence_corepMap _ (hA n.2) n.1.down (fun _ α ↦ hq n.2 α) Y
  · intro m n f d x
    rfl
  · intro n d d' x g
    rfl
  · intro n d x
    rfl
  · intro n
    exact inferInstanceAs (IsIso (𝟙 (FinPointed.mk.{u + 1} n.1.down.len)))

omit [∀ i, (A i).Quasicategory] in
private lemma homMk_comp_ofEq {X : SSet.{u}} [X.Quasicategory] {x x' y y' z z' : X _⦋0⦌}
    {a : Edge x y} {c : Edge y z} {g : Edge x x'} {b : Edge x' z} {c' : Edge y' z'}
    (h : homMk a ≫ homMk c = homMk g ≫ homMk b) (hy : y = y') (hz : z = z')
    (hc : c'.edge = c.edge) :
    homMk (a.ofEq rfl hy) ≫ homMk c' = homMk g ≫ homMk (b.ofEq rfl hz) := by
  subst hy hz
  obtain rfl : c' = c := Edge.ext hc
  exact h

/-- **Diagrams of commutative algebras.** Let `I` be a category with a functor `E` to `J`. There is
a functor `F` from the nerve of `I` to the quasicategory of commutative algebras in the `∞`-operad
of multilinear functors, with equivalences `e i n` from the sequence `(A (E i), …, A (E i))` to
`(F i)⟨n⟩` over the identity of `⟨n⟩`. Under these equivalences, the operations of the algebra
`F i` are given by those of `M`, and the map of algebras `F f`, for a morphism `f : i ⟶ j`, is given
at `⟨n⟩` by each family of functors `A (E i) ⟶ A (E j)` which are compatible with `q`. -/
theorem exists_commAlgebras (hM : ∀ ⦃i j : J⦄ (_ : i ⟶ j), IsMultilinearAlong K (q i) (q j))
    (hA : ∀ i, P (A i))
    (hq : ∀ i ⦃m n : FinPointed.{u}⦄ (α : n ⟶ m) (l : Fin m.len) ⦃D : SSet.{u}⦄, P D →
      IsWeakHomotopyEquivalence (toMultilinearOver K D (fiberProjections (q i) α l)))
    {I : Type (u + 1)} [SmallCategory I] (E : I ⥤ J) :
    ∃ (F : nerve I ⟶ InfinityOperad.commAlgebras (projection (toFinPointed K P)))
      (e : ∀ (i : I) (n : FinPointed.{u + 1}), Edge
        ((vertexEquiv _).symm (constantSequence K (hA (E.obj i)) (.mk n.len)))
        ((ihomOver.obj₀Equiv (F.app (op ⦋0⦌) (nerveEquiv.symm i)).val).val.app (op ⦋0⦌)
          (nerveEquiv.symm n))),
      (∀ i n, (e i n).IsEquivalence) ∧
      (∀ i n, ((e i n).map (projection (toFinPointed K P))).edge =
        (nerve.edgeMk (𝟙 (FinPointed.mk.{u + 1} n.len))).edge) ∧
      (∀ (i : I) ⦃m n : FinPointed.{u + 1}⦄ (β : m ⟶ n)
        (g : constantSequence K (hA (E.obj i)) (.mk m.len) ⟶
          constantSequence K (hA (E.obj i)) (.mk n.len)),
        Represents q hA (E.obj i) (E.obj i) (.mk β.toFun β.map_zero) g →
        homMk (e i m) ≫ homMk ((nerve.edgeMk β).map
          (ihomOver.obj₀Equiv (F.app (op ⦋0⦌) (nerveEquiv.symm i)).val).val) =
            homMk (edgeMk g) ≫ homMk (e i n)) ∧
      ∀ ⦃i j : I⦄ (f : i ⟶ j) (n : FinPointed.{u + 1})
        (g : constantSequence K (hA (E.obj i)) (.mk n.len) ⟶
          constantSequence K (hA (E.obj j)) (.mk n.len)),
        Represents q hA (E.obj i) (E.obj j) (𝟙 _) g →
        homMk (e i n) ≫ homMk ((((nerve.edgeMk f).map F).map
          (InfinityOperad.commAlgebras.eval _ n)).ofEq
            (InfinityOperad.commAlgebras.eval_app _ _) (InfinityOperad.commAlgebras.eval_app _ _)) =
              homMk (edgeMk g) ≫ homMk (e j n) := by
  have := quasicategory_of_innerFibration (projection (toFinPointed K P))
  obtain ⟨s, e, hs, he, hu, h⟩ := exists_section hM hA hq E
  obtain ⟨F, hF, hF₁, hF₂⟩ := InfinityOperad.commAlgebras.exists_family s hs fun i m n β hβ ↦ by
    obtain ⟨g, hg, hg'⟩ := exists_represents_of_isInert (K := K) (q := q (E.obj i)) (hA (E.obj i))
      (β := .mk (m := .mk m.len) (n := .mk n.len) β.toFun β.map_zero)
      ((FinPointed.Hom.isInert_iff _).2 ((FinPointed.Hom.isInert_iff β).1 hβ))
    exact isCoCartesian_of_homMk_comp_eq (he (m, i)) (he (n, i)) hg'
      (h (x := (m, i)) (y := (n, i)) (β, 𝟙 i) g hg)
  refine ⟨F, fun i n ↦ (e (n, i)).ofEq rfl (hF i n).symm,
    fun i n ↦ (Edge.isEquivalence_ofEq_iff _ _).2 (he (n, i)), fun i n ↦ hu (n, i),
    fun i m n β g hg ↦ ?_, fun i j f n g hg ↦ ?_⟩
  · exact homMk_comp_ofEq (h (x := (m, i)) (y := (n, i)) (β, 𝟙 i) g hg) (hF i m).symm
      (hF i n).symm (hF₁ i β)
  · exact homMk_comp_ofEq (h (x := (n, i)) (y := (n, j)) (𝟙 n, f) g hg) (hF i n).symm
      (hF j n).symm (hF₂ f n)

end IsMultilinearAlong

end SSet

end
