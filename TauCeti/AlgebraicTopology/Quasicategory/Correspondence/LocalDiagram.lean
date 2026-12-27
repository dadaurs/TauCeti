/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.Base

/-!
# Diagrams of spans with one invertible leg

Let `B` be a category. The spans `x ⟵ w ⟶ y` in `Bᵒᵖ` whose second leg is invertible, that is, the
correspondences for the class of isomorphisms, form a simplicial set `SSet.corr.localDiagram B`.
Such a span is a morphism `x ⟶ y` of `B` together with an object `w` isomorphic to `y`. We prove that the
projection `SSet.corr.localDiagram.chain : localDiagram B ⟶ N(B)` is a trivial fibration
(`SSet.corr.localDiagram.rlp_monomorphisms_chain`).

A simplex over a chain `τ` is given by the values at the intervals `[i, j]` together with
isomorphisms with `τ j`, which are identities if `i = j` (`SSet.corr.Marking`). So a simplex is determined by its
chain and its edges (`SSet.corr.localDiagram.ext_of_edges`), and the edges can be prescribed
arbitrarily, provided that degenerate edges are sent to identities
(`SSet.corr.localDiagram.exists_of_edges`).
-/

@[expose] public section

universe u

open CategoryTheory Simplicial Opposite

namespace SSet.corr

variable {B : Type u} [SmallCategory B] {n m : SimplexCategory}

/-- The upper endpoint of an interval. -/
abbrev Index.top (I : Index.{u} n) : Fin (n.len + 1) := (OrderDual.ofDual I.down).snd

/-- The inclusion of the upper endpoint in an interval. -/
abbrev toTop (I : Index.{u} n) : I ⟶ interval I.top I.top le_rfl :=
  homOfLE ⟨(OrderDual.ofDual I.down).fst_le_snd, le_rfl⟩

/-- The functor on the poset of intervals which sends `[i, j]` to the value of `τ` at `j`. -/
def ofChain (τ : Fin (n.len + 1) ⥤ B) : Index.{u} n ⥤ Bᵒᵖ where
  obj I := op (τ.obj I.top)
  map f := (τ.map (homOfLE (leOfHom f).2)).op
  map_id _ := congrArg Quiver.Hom.op (τ.map_id _)
  map_comp f g := congrArg Quiver.Hom.op
    (τ.map_comp (homOfLE (leOfHom g).2) (homOfLE (leOfHom f).2))

/-- A value together with a comparison with the value of the chain `τ` at the upper endpoint. -/
abbrev Marking (τ : Fin (n.len + 1) ⥤ B) (I : Index.{u} n) :=
  Σ X : Bᵒᵖ, op (τ.obj I.top) ≅ X

/-- The interval diagram given by a chain and a marking. -/
abbrev ofMarking (τ : Fin (n.len + 1) ⥤ B) (M : ∀ I, Marking.{u} τ I) : Index.{u} n ⥤ Bᵒᵖ :=
  (ofChain τ).copyObj (fun I ↦ (M I).1) fun I ↦ (M I).2

lemma IsLocal.isIso_toTop {G : Index.{u} n ⥤ Bᵒᵖ} (hG : IsLocal G) (I : Index.{u} n) :
    IsIso (G.map (toTop I)) :=
  hG _ _ (OrderDual.ofDual I.down).fst_le_snd

/-- The marking of an interval diagram whose chain is `τ`. -/
noncomputable def marking {G : Index.{u} n ⥤ Bᵒᵖ} (hG : IsLocal G) {τ : Fin (n.len + 1) ⥤ B}
    (h : diagonal G hG = τ) (I : Index.{u} n) : Marking τ I :=
  haveI := hG.isIso_toTop I
  ⟨G.obj I, eqToIso (congrArg (fun τ' : Fin (n.len + 1) ⥤ B ↦ op (τ'.obj I.top)) h.symm) ≪≫
    (asIso (G.map (toTop I))).symm⟩

private lemma inv_comp_eq {A : Type*} [Category* A] {X Y Z P Q : A} {m : X ⟶ P} {m' : Y ⟶ Q}
    {f : X ⟶ Y} {c : X ⟶ Z} {p : Z ⟶ P} {q : Z ⟶ Q} [IsIso m] [IsIso m'] [hp : IsIso p]
    (hm : m = c ≫ p) (hf : f ≫ m' = c ≫ q) :
    (Iso.refl P ≪≫ (asIso m).symm).inv ≫ (inv p ≫ q) ≫ (Iso.refl Q ≪≫ (asIso m').symm).hom =
      f := by
  subst hm
  simp [← reassoc_of% hf]

lemma ofMarking_marking {G : Index.{u} n ⥤ Bᵒᵖ} (hG : IsLocal G) {τ : Fin (n.len + 1) ⥤ B}
    (h : diagonal G hG = τ) : ofMarking τ (marking hG h) = G := by
  subst h
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) fun I J f ↦ ?_
  have := hG.isIso_toTop I
  have := hG.isIso_toTop J
  have := hG J.top I.top (leOfHom f).2
  refine Eq.trans (inv_comp_eq (f := G.map f) (m := G.map (toTop I)) (m' := G.map (toTop J))
    (c := G.map (incl (OrderDual.ofDual I.down).fst_le_snd (leOfHom f).2
      ((leOfHom f).1.trans (OrderDual.ofDual J.down).fst_le_snd) le_rfl))
    (p := G.map (incl (leOfHom f).2 le_rfl (leOfHom f).2 le_rfl))
    (q := G.map (incl (leOfHom f).2 le_rfl le_rfl (leOfHom f).2)) (hp := this) ?_ ?_) ?_
  · exact G.map_comp (incl (OrderDual.ofDual I.down).fst_le_snd (leOfHom f).2 _ le_rfl)
      (incl (leOfHom f).2 le_rfl (leOfHom f).2 le_rfl)
  · refine (G.map_comp f (toTop J)).symm.trans ?_
    exact G.map_comp (incl (OrderDual.ofDual I.down).fst_le_snd (leOfHom f).2 _ le_rfl)
      (incl (leOfHom f).2 le_rfl le_rfl (leOfHom f).2)
  · exact ((Category.id_comp _).trans (Category.comp_id (G.map f))).symm

lemma marking_interval_self {G : Index.{u} n ⥤ Bᵒᵖ} (hG : IsLocal G) {τ : Fin (n.len + 1) ⥤ B}
    (h : diagonal G hG = τ) (j : Fin (n.len + 1)) :
    marking hG h (interval j j le_rfl) = ⟨op (τ.obj j), Iso.refl _⟩ := by
  subst h
  refine Sigma.ext rfl (heq_of_eq (Iso.ext ?_))
  have : IsIso (G.map (𝟙 (interval.{u} j j le_rfl))) := by rw [G.map_id]; infer_instance
  change 𝟙 _ ≫ inv (G.map (𝟙 (interval.{u} j j le_rfl))) = 𝟙 _
  simp

variable (τ : Fin (n.len + 1) ⥤ B) (M : ∀ I : Index.{u} n, Marking τ I)

private lemma isIso_aux {A : Type*} [Category* A] {X Y Z : A} (a : X ≅ Y) (b : X ≅ Z) (f : X ⟶ X)
    (hf : f = 𝟙 X) : IsIso (a.inv ≫ f ≫ b.hom) := by
  subst hf
  infer_instance

private lemma heq_aux {V W : B} (a : Σ X : Bᵒᵖ, op V ≅ X) (ha : a = ⟨op V, Iso.refl _⟩)
    (b : Σ X : Bᵒᵖ, op W ≅ X) (hb : b = ⟨op W, Iso.refl _⟩) (c : Σ X : Bᵒᵖ, op V ≅ X)
    (g : op V ⟶ op V) (hg : g = 𝟙 _) (f : W ⟶ V) [i : IsIso (c.2.inv ≫ g ≫ a.2.hom)] :
    HEq (inv (c.2.inv ≫ g ≫ a.2.hom) ≫ c.2.inv ≫ f.op ≫ b.2.hom).unop f := by
  subst ha hb hg
  refine heq_of_eq (Quiver.Hom.op_inj ?_)
  simp

private lemma iso_aux {V : B} (a : Σ X : Bᵒᵖ, op V ≅ X) (ha : a = ⟨op V, Iso.refl _⟩)
    (c : Σ X : Bᵒᵖ, op V ≅ X) (g : op V ⟶ op V) (hg : g = 𝟙 _) (h : op V = a.1)
    [i : IsIso (c.2.inv ≫ g ≫ a.2.hom)] :
    eqToIso h ≪≫ (asIso (c.2.inv ≫ g ≫ a.2.hom)).symm = c.2 := by
  subst ha hg
  ext
  simp

lemma ofChain_map_incl {i j : Fin (n.len + 1)} (h : i ≤ j) :
    (ofChain τ).map (incl.{u} h le_rfl h le_rfl) = 𝟙 _ :=
  congrArg Quiver.Hom.op (τ.map_id j)

lemma isLocal_ofMarking : IsLocal (ofMarking τ M) := by
  intro i j h
  exact isIso_aux _ _ _ (ofChain_map_incl τ h)

variable {τ M}

lemma diagonal_ofMarking (hM : ∀ j, M (interval j j le_rfl) = ⟨op (τ.obj j), Iso.refl _⟩) :
    diagonal (ofMarking τ M) (isLocal_ofMarking τ M) = τ := by
  refine CategoryTheory.Functor.hext (fun j ↦ congrArg (fun a ↦ a.1.unop) (hM j)) fun j k f ↦ ?_
  have := isLocal_ofMarking τ M j k (leOfHom f)
  exact heq_aux _ (hM k) _ (hM j) (M (interval j k (leOfHom f))) _
    (ofChain_map_incl τ (leOfHom f)) (τ.map f) (i := this)

lemma marking_ofMarking (hM : ∀ j, M (interval j j le_rfl) = ⟨op (τ.obj j), Iso.refl _⟩) :
    marking (isLocal_ofMarking τ M) (diagonal_ofMarking hM) = M := by
  funext I
  have := (isLocal_ofMarking τ M).isIso_toTop I
  exact Sigma.ext rfl (heq_of_eq (iso_aux _ (hM I.top) (M I) _
    (ofChain_map_incl τ (OrderDual.ofDual I.down).fst_le_snd) _ (i := this)))

lemma eq_of_marking_eq {G G' : Index.{u} n ⥤ Bᵒᵖ} (hG : IsLocal G) (hG' : IsLocal G')
    (h : diagonal G hG = τ) (h' : diagonal G' hG' = τ) (hm : marking hG h = marking hG' h') :
    G = G' := by
  rw [← ofMarking_marking hG h, hm, ofMarking_marking]

variable (τ) in
/-- The interval diagram sending `[i, j]` to the value of `τ` at `j`, as given by a marking. -/
abbrev constMarking (I : Index.{u} n) : Marking τ I := ⟨op (τ.obj I.top), Iso.refl _⟩

variable (B) in
/-- The simplicial set of diagrams of spans in `Bᵒᵖ` indexed by the intervals of finite ordinals
whose legs towards the upper endpoint are invertible. -/
def localDiagram : SSet.{u} where
  obj n := {G : Index.{u} n.unop ⥤ Bᵒᵖ // IsLocal G}
  map θ := ↾fun G ↦ ⟨indexMap θ.unop ⋙ G.val, G.property.comp_indexMap _⟩
  map_id _ := rfl
  map_comp _ _ := rfl

namespace localDiagram

variable (B) in
/-- The chain of morphisms of `B` given by a diagram of spans with one invertible leg. -/
noncomputable def chain : localDiagram.{u} B ⟶ nerve B where
  app _ := ↾fun G ↦ diagonal G.val G.property
  naturality _ _ θ := ConcreteCategory.hom_ext _ _ fun G ↦
    diagonal_comp_indexMap G.val G.property θ.unop

variable (B) in
/-- The diagram of spans whose second legs are identities given by a chain of morphisms. -/
noncomputable def ofNerve : nerve B ⟶ localDiagram.{u} B where
  app n := ↾fun τ : ComposableArrows B n.unop.len ↦
    ⟨ofMarking τ (constMarking τ), isLocal_ofMarking _ _⟩
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ ↦ Subtype.ext rfl

@[reassoc (attr := simp)]
lemma ofNerve_chain : ofNerve.{u} B ≫ chain B = 𝟙 _ :=
  NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦
    diagonal_ofMarking fun _ ↦ rfl)

lemma ofNerve_chain_app_zero (G : (localDiagram.{u} B) _⦋0⦌) :
    (ofNerve B).app _ ((chain B).app _ G) = G := by
  refine Subtype.ext (eq_of_marking_eq (τ := (chain B).app _ G) (isLocal_ofMarking _ _) G.property
    (diagonal_ofMarking fun _ ↦ rfl) rfl (funext fun I ↦ ?_))
  have : Subsingleton (Index.{u} ⦋0⦌) := by
    change Subsingleton (ULift.{u} (NonemptyInterval (Fin 1))ᵒᵈ)
    infer_instance
  obtain rfl : I = interval 0 0 le_rfl := Subsingleton.elim _ _
  exact (marking_interval_self _ _ 0).trans (marking_interval_self _ _ 0).symm

private lemma marking_congr {g g' : (localDiagram.{u} B) _⦋1⦌} (hg : g = g')
    {τ : Fin (⦋1⦌.len + 1) ⥤ B} (h : diagonal g.val g.property = τ)
    (h' : diagonal g'.val g'.property = τ) :
    marking g.property h = marking g'.property h' := by
  subst hg
  rfl

lemma ext_of_edges {k : ℕ} {G G' : (localDiagram.{u} B) _⦋k⦌}
    (h : (chain B).app _ G = (chain B).app _ G')
    (he : ∀ (i j : Fin (k + 1)) (h : i ≤ j),
      (localDiagram B).map (SimplexCategory.mkOfLe i j h).op G =
        (localDiagram B).map (SimplexCategory.mkOfLe i j h).op G') : G = G' := by
  refine Subtype.ext (eq_of_marking_eq (τ := (chain B).app _ G) G.property G'.property rfl h.symm
    (funext fun I ↦ ?_))
  let i : Fin (k + 1) := (OrderDual.ofDual I.down).fst
  have hi : i ≤ I.top := (OrderDual.ofDual I.down).fst_le_snd
  exact congrFun (marking_congr (he i I.top hi) rfl
    (congrArg (fun τ : Fin (k + 1) ⥤ B ↦
      (SimplexCategory.mkOfLe i I.top hi).toOrderHom.monotone.functor ⋙ τ) h.symm))
      (interval 0 1 (by decide))

theorem exists_of_edges {k : ℕ} (τ : (nerve B) _⦋k⦌)
    (c : ∀ i j : Fin (k + 1), i ≤ j → (localDiagram.{u} B) _⦋1⦌)
    (hc : ∀ i j h, (chain B).app _ (c i j h) =
      (nerve B).map (SimplexCategory.mkOfLe i j h).op τ)
    (hc' : ∀ j, c j j le_rfl =
      (ofNerve B).app _ ((nerve B).map (SimplexCategory.mkOfLe j j le_rfl).op τ)) :
    ∃ G : (localDiagram.{u} B) _⦋k⦌, (chain B).app _ G = τ ∧
      ∀ i j h, (localDiagram B).map (SimplexCategory.mkOfLe i j h).op G = c i j h := by
  let M (I : Index.{u} ⦋k⦌) : Marking τ I :=
    marking (c _ _ (OrderDual.ofDual I.down).fst_le_snd).property (hc _ _ _)
      (interval 0 1 (by decide))
  have hM (j : Fin (k + 1)) : M (interval j j le_rfl) = ⟨op (τ.obj j), Iso.refl _⟩ :=
    (congrFun (marking_congr (hc' j) (hc _ _ _) (diagonal_ofMarking fun _ ↦ rfl)) _).trans
      (congrFun (marking_ofMarking fun _ ↦ rfl) (interval 0 1 (by decide)))
  refine ⟨⟨ofMarking τ M, isLocal_ofMarking _ _⟩, diagonal_ofMarking hM, fun i j h ↦ ?_⟩
  refine Subtype.ext (eq_of_marking_eq (isLocal_ofMarking τ M |>.comp_indexMap _) (c i j h).property
    (congrArg (fun τ : Fin (k + 1) ⥤ B ↦
      (SimplexCategory.mkOfLe i j h).toOrderHom.monotone.functor ⋙ τ) (diagonal_ofMarking hM))
    (hc i j h) (funext fun I ↦ ?_))
  obtain ⟨⟨⟨a, b⟩, hab⟩⟩ := I
  fin_cases a <;> fin_cases b
  · exact (marking_interval_self _ _ 0).trans (marking_interval_self _ _ 0).symm
  · exact congrFun (marking_ofMarking hM) (interval i j h)
  · exact absurd hab (by decide)
  · exact (marking_interval_self _ _ 1).trans (marking_interval_self _ _ 1).symm

private lemma mkOfLe_self {k : ℕ} (j : Fin (k + 1)) :
    SimplexCategory.mkOfLe j j le_rfl = SimplexCategory.σ 0 ≫ SimplexCategory.const ⦋0⦌ ⦋k⦌ j :=
  SimplexCategory.Hom.ext_one_left _ _ rfl rfl

private lemma map_mkOfLe_self {X : SSet.{u}} {k : ℕ} (j : Fin (k + 1)) (x : X _⦋k⦌) :
    X.map (SimplexCategory.mkOfLe j j le_rfl).op x =
      X.σ 0 (X.map (SimplexCategory.const ⦋0⦌ ⦋k⦌ j).op x) := by
  rw [mkOfLe_self, op_comp, X.map_comp]
  rfl

private lemma map_mkOfLe_comp {X : SSet.{u}} {k l : ℕ} (θ : ⦋k⦌ ⟶ ⦋l⦌) (i j : Fin (k + 1))
    (h : i ≤ j) (x : X _⦋l⦌) :
    X.map (SimplexCategory.mkOfLe i j h).op (X.map θ.op x) =
      X.map (SimplexCategory.mkOfLe (θ.toOrderHom i) (θ.toOrderHom j)
        (θ.toOrderHom.monotone h)).op x := by
  rw [← ConcreteCategory.comp_apply, ← X.map_comp, ← op_comp]
  exact congrArg (fun φ : ⦋1⦌ ⟶ ⦋l⦌ ↦ X.map φ.op x) (SimplexCategory.Hom.ext_one_left _ _ rfl rfl)

/-- The projection from diagrams of spans with one invertible leg to chains of morphisms is a
trivial fibration: a simplex is given by its chain of morphisms and by its edges, which can be prescribed
independently. -/
theorem rlp_monomorphisms_chain :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (chain.{u} B) := by
  classical
  intro X Y i hi
  have hinj (n) : Function.Injective (i.app n) :=
    (mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app _).1 hi n)
  refine ⟨fun {f g} sq ↦ ?_⟩
  have hsq (n) (x : X.obj n) : (chain B).app n (f.app n x) = g.app n (i.app n x) :=
    ConcreteCategory.congr_hom (congr_app sq.w n) x
  -- The edges are prescribed on `X`; elsewhere we take spans whose second leg is an identity.
  let c (y : Y _⦋1⦌) : (localDiagram.{u} B) _⦋1⦌ :=
    if h : ∃ x, i.app _ x = y then f.app _ h.choose else (ofNerve B).app _ (g.app _ y)
  have hcX (x : X _⦋1⦌) : c (i.app _ x) = f.app _ x := by
    have h : ∃ x', i.app _ x' = i.app _ x := ⟨x, rfl⟩
    rw [show c (i.app _ x) = f.app _ h.choose from dite_eq_left h, hinj _ h.choose_spec]
  have hchain (G : (nerve B) _⦋1⦌) : (chain B).app _ ((ofNerve.{u} B).app _ G) = G :=
    ConcreteCategory.congr_hom (congr_app ofNerve_chain _) G
  have hc (y : Y _⦋1⦌) : (chain B).app _ (c y) = g.app _ y := by
    by_cases h : ∃ x, i.app _ x = y
    · obtain ⟨x, rfl⟩ := h
      rw [hcX, hsq]
    · rw [show c y = _ from dite_eq_right h, hchain]
  have hc' (y : Y _⦋0⦌) : c (Y.σ 0 y) = (ofNerve B).app _ (g.app _ (Y.σ 0 y)) := by
    by_cases h : ∃ x, i.app _ x = Y.σ 0 y
    · obtain ⟨x, hx⟩ := h
      have hx' : x = X.σ 0 (X.δ 1 x) := by
        apply hinj
        rw [σ_naturality_apply, δ_naturality_apply, hx]
        exact congrArg (Y.σ 0) (δ_comp_σ_succ_apply (0 : Fin 1) y).symm
      rw [← hx, hcX, ← hsq, hx', σ_naturality_apply, σ_naturality_apply, σ_naturality_apply,
        ofNerve_chain_app_zero]
    · exact dite_eq_right h
  have H {k : ℕ} (y : Y _⦋k⦌) := exists_of_edges (g.app _ y)
    (fun i j h ↦ c (Y.map (SimplexCategory.mkOfLe i j h).op y))
    (fun i j h ↦ (hc _).trans (g.naturality_apply _ y))
    (fun j ↦ by
      rw [map_mkOfLe_self, hc', ← map_mkOfLe_self]
      exact congrArg _ (g.naturality_apply _ y))
  choose l hl hl' using @H
  let L : Y ⟶ localDiagram B :=
    { app n := ↾fun y ↦ l (k := n.unop.len) y
      naturality := by
        rintro ⟨⟨k⟩⟩ ⟨⟨m⟩⟩ θ
        refine ConcreteCategory.hom_ext _ _ fun y ↦ ext_of_edges ?_ fun i j h ↦ ?_
        · refine (hl _).trans ((g.naturality_apply _ y).trans ?_)
          refine Eq.trans ?_ ((chain B).naturality_apply θ (l y)).symm
          exact congrArg _ (hl y).symm
        · refine (hl' _ i j h).trans ?_
          refine Eq.trans ?_ (map_mkOfLe_comp θ.unop i j h (l y)).symm
          rw [hl']
          exact congrArg c (map_mkOfLe_comp θ.unop i j h y) }
  refine ⟨⟨⟨L, ?_, ?_⟩⟩⟩
  · refine NatTrans.ext (funext fun ⟨⟨k⟩⟩ ↦ ConcreteCategory.hom_ext _ _ fun x ↦
      ext_of_edges ?_ fun a b h ↦ ?_)
    · exact (hl _).trans (hsq _ x).symm
    · refine (hl' _ a b h).trans ?_
      refine Eq.trans ?_ (f.naturality_apply _ x)
      rw [← hcX]
      exact congrArg c (i.naturality_apply _ x).symm
  · exact NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun y ↦ hl y)

end localDiagram

end SSet.corr
