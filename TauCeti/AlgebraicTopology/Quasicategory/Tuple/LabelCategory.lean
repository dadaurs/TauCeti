/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Tuple.Diagonal
public import TauCeti.AlgebraicTopology.Quasicategory.Tuple.LabelledSquare

/-!
# The category of tuples of labels

Let `P` be a preorder. The tuples of elements of `P`, that is, finite pointed sets with a label in
`P` for every element, form a category `SSet.tuple.Labels P`: a map from `(p_i)` to `(q_j)` is a map
`α` of the indexing sets in the opposite direction with `p_{α j} ≤ q_j` whenever `α j` is not the
basepoint. A diagram `g : N(P) ⟶ C` induces a functor `SSet.tuple.Labels.toTuple g` from the nerve
of this category to the tuples of objects of `C`. So the commutative triangles of tuples whose
entries are objects and maps of the diagram can be verified in an ordinary category.

A map `α` of finite pointed sets and two families of labels on its source and target give a square
of tuples (`SSet.tuple.Labels.square`), and we give a criterion for it to be a pullback square
(`SSet.tuple.Labels.isPullbackSquare_square`).
-/

@[expose] public section

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory TauCeti

namespace SSet.tuple

open finPointedOp

/-- A tuple of labels in `P`. -/
structure Labels (P : Type u) where
  /-- The indexing set. -/
  base : FinPointed.{u}
  /-- The labels. The value matters only at the elements of `base` other than the basepoint. -/
  label : ℕ → P

/-- A labelled family of tuples all of whose entries have the same label is a family of constant
tuples. -/
lemma labelled_eq_diagonal {C K : SSet.{u}} {P : Type u} [Preorder P] (g : nerve P ⟶ C)
    {b : K ⟶ finPointedOp.{u}} {w : K _⦋0⦌ → ℕ → P} (h : IsLabelling b w) (U : K ⟶ nerve P)
    (hU : ∀ v a, w v a = nerveEquiv (U.app _ v)) :
    labelled g h = lift (U ≫ g) b ≫ diagonal C := by
  have : h.map = elements.π b ≫ U := nerve.hom_ext_of_preorder fun v ↦ by
    rw [h.nerveEquiv_map_app, hU]
    rfl
  rw [labelled, this, diagonal, comp_mk]
  rfl

namespace Labels

variable {P : Type u} [Preorder P]

/-- A map of tuples of labels. -/
@[ext]
structure Hom (A B : Labels.{u} P) where
  /-- The map of the indexing sets, in the opposite direction. -/
  base : B.base ⟶ A.base
  /-- The labels increase. -/
  le : ∀ a, base.act a ≠ 0 → A.label (base.act a) ≤ B.label a

instance : Category.{u} (Labels.{u} P) where
  Hom := Hom
  id A := ⟨𝟙 _, fun a h ↦ by
    rw [FinPointed.act_id_of_lt (FinPointed.act_id_ne_zero_iff.1 h).2]⟩
  comp f g := ⟨g.base ≫ f.base, fun a h ↦ by
    rw [FinPointed.act_comp] at h ⊢
    exact (f.le _ h).trans (g.le _ fun h' ↦ h (by rw [h', FinPointed.Hom.act_zero]))⟩
  id_comp f := Hom.ext (Category.comp_id f.base)
  comp_id f := Hom.ext (Category.id_comp f.base)
  assoc f g h := Hom.ext (Category.assoc h.base g.base f.base).symm

@[ext]
lemma hom_ext {A B : Labels P} {f g : A ⟶ B} (h : f.base = g.base) : f = g := Hom.ext h

@[simp] lemma id_base (A : Labels P) : Hom.base (𝟙 A) = 𝟙 _ := rfl

@[simp] lemma comp_base {A B D : Labels P} (f : A ⟶ B) (g : B ⟶ D) :
    (f ≫ g).base = g.base ≫ f.base := rfl

variable (P) in
/-- The functor which forgets the labels. -/
def forget : Labels P ⥤ FinPointed.{u}ᵒᵖ where
  obj A := op A.base
  map f := f.base.op

variable (P) in
lemma isLabelling : IsLabelling (nerveMap.{u, u} (forget P))
    fun v a ↦ (nerveEquiv v).label a :=
  fun e a _ h ↦ Hom.le (e.map (homOfLE (Fin.zero_le 1))) a h

variable {C : SSet.{u}} (g : nerve P ⟶ C)

/-- The functor from the tuples of labels to the tuples of objects of `C` given by a diagram. -/
def toTuple : nerve (Labels P) ⟶ tuple C := labelled g (isLabelling P)

/-- The map of tuples given by a map of tuples of labels. -/
def edge {A B : Labels P} (f : A ⟶ B) :
    (tuple C).Edge ((toTuple g).app _ (nerveEquiv.symm A))
      ((toTuple g).app _ (nerveEquiv.symm B)) :=
  (nerve.edgeMk f).map (toTuple g)

lemma edge_edge {A B : Labels P} (f : A ⟶ B) : (edge g f).edge =
    yonedaEquiv (yonedaEquiv.symm (nerve.edgeMk f).edge ≫ toTuple g) := by
  rw [yonedaEquiv_comp, Equiv.apply_symm_apply]
  rfl

/-- A composition of tuples of labels gives a commutative triangle. -/
lemma nonempty_compStruct {A B D : Labels P} (f : A ⟶ B) (f' : B ⟶ D) (h : A ⟶ D)
    (hh : f ≫ f' = h) : Nonempty (Edge.CompStruct (edge g f) (edge g f') (edge g h)) :=
  ((nerve.nonempty_compStruct_iff f f' h).2 hh).map fun c ↦ c.map (toTuple g)

/-- A map between tuples with constant labels gives a map of constant tuples. -/
lemma edge_edge_of_const {A B : Labels P} (f : A ⟶ B) {p q : P} (hpq : p ≤ q)
    (hA : ∀ a, A.label a = p) (hB : ∀ a, B.label a = q) :
    (edge g f).edge = (diagonal C).app _
      (g.app _ (nerve.leEdge hpq).edge, (nerve.edgeMk f.base.op).edge) := by
  rw [edge_edge, toTuple, comp_labelled,
    labelled_eq_diagonal g _ (yonedaEquiv.symm (nerve.leEdge hpq).edge) (fun v a ↦ ?_),
    yonedaEquiv_comp]
  · refine congrArg ((diagonal C).app _) (Prod.ext ?_ ?_)
    · change yonedaEquiv (yonedaEquiv.symm _ ≫ g) = _
      rw [yonedaEquiv_comp, Equiv.apply_symm_apply]
    · change yonedaEquiv (yonedaEquiv.symm _ ≫ nerveMap (forget P)) = _
      rw [yonedaEquiv_comp, Equiv.apply_symm_apply]
      exact ComposableArrows.ext₁ rfl rfl rfl
  · obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
    fin_cases i
    · exact hA a
    · exact hB a

/-- A tuple with constant labels gives a constant tuple. -/
lemma toTuple_app_of_const {A : Labels P} {p : P} (hA : ∀ a, A.label a = p) :
    (toTuple g).app (op ⦋0⦌) (nerveEquiv.symm A) =
      (diagonalAt C (ComposableArrows.mk₀ (op A.base))).app _
        (g.app (op ⦋0⦌) (nerveEquiv.symm p)) := by
  have h := edge_edge_of_const g (𝟙 A) (le_refl p) hA hA
  refine (edge g (𝟙 A)).src_eq.symm.trans ((congrArg ((tuple C).δ 1) h).trans
    ((δ_naturality_apply (diagonal C) 1 _).symm.trans (.trans ?_ (diagonalAt_app_zero _ _).symm)))
  refine congrArg ((diagonal C).app _) (Prod.ext ?_ (nerve.edgeMk (𝟙 (op A.base))).src_eq)
  exact (δ_naturality_apply g 1 _).symm.trans (congrArg (g.app _) (nerve.leEdge le_rfl).src_eq)

/-- The components of a map between tuples of labels are equivalences if it preserves labels. -/
lemma isEquivalence_component_edge {A B : Labels P} (f : A ⟶ B)
    (hf : ∀ a, f.base.act a ≠ 0 → A.label (f.base.act a) = B.label a) (a : ℕ) (h) :
    (Edge.mk' (component (edge g f).edge a h)).IsEquivalence :=
  isEquivalence_component_labelled g (isLabelling P) (nerve.edgeMk f).edge (fun a _ h ↦ hf a h) h

lemma proj_toTuple_app (A : Labels P) :
    (proj C).app (op ⦋0⦌) ((toTuple g).app (op ⦋0⦌) (nerveEquiv.symm A)) =
      nerveEquiv.symm (op A.base) :=
  (proj_app_labelled_app (n := op ⦋0⦌) g (isLabelling P) _).trans (ComposableArrows.ext₀ rfl)

/-- A map of tuples of labels lies over its map of indexing sets. -/
lemma proj_app_edge {A B : Labels P} (f : A ⟶ B) :
    (proj C).app _ (edge g f).edge = (nerve.edgeMk f.base.op).edge :=
  (proj_app_labelled_app g (isLabelling P) (nerve.edgeMk f).edge).trans
    (ComposableArrows.ext₁ rfl rfl rfl)

lemma edge_id (A : Labels P) : edge g (𝟙 A) = Edge.id _ := by
  rw [edge, nerve.edgeMk_id]
  exact Edge.map_id _ _

/-! ### Squares -/

section square

variable {m n : FinPointed.{u}} (α : n ⟶ m) (s t : Fin 2 → ℕ → P)

/-- The labels in a square with the indexing sets `m` and `n` and the labels `s` and `t`. -/
def squareLabel (v : (Δ[1] ⊗ Δ[1] : SSet.{u}) _⦋0⦌) : ℕ → P :=
  if v.2 0 = 0 then s (v.1 0) else t (v.1 0)

variable {α s t}

lemma isLabelling_squareLabel (hs : ∀ a, s 0 a ≤ s 1 a) (ht : ∀ a, t 0 a ≤ t 1 a)
    (hα : ∀ i a, α.act a ≠ 0 → s i (α.act a) ≤ t i a) :
    IsLabelling (snd _ _ ≫ yonedaEquiv.symm (nerve.edgeMk α.op).edge) (squareLabel.{u} s t) := by
  have hs' {i j : Fin 2} (hij : i ≤ j) (a : ℕ) : s i a ≤ s j a := by
    fin_cases i <;> fin_cases j <;> first | exact le_rfl | exact hs a | exact absurd hij (by decide)
  have ht' {i j : Fin 2} (hij : i ≤ j) (a : ℕ) : t i a ≤ t j a := by
    fin_cases i <;> fin_cases j <;> first | exact le_rfl | exact ht a | exact absurd hij (by decide)
  have hid (k : FinPointed.{u}) {a : ℕ} (h : FinPointed.Hom.act (𝟙 k) a ≠ 0) :
      FinPointed.Hom.act (𝟙 k) a = a :=
    FinPointed.act_id_of_lt (FinPointed.act_id_ne_zero_iff.1 h).2
  have key {i j k l : Fin 2} (hij : i ≤ j) (hkl : k ≤ l) {a : ℕ}
      (h : act (n := op ⦋1⦌) (nerve.edgeMk α.op).edge hkl a ≠ 0) :
      (if k = 0 then s i else t i) (act (n := op ⦋1⦌) (nerve.edgeMk α.op).edge hkl a) ≤
        (if l = 0 then s j else t j) a := by
    fin_cases k <;> fin_cases l
    · have h' : FinPointed.Hom.act (𝟙 m) a ≠ 0 := h
      change s i (FinPointed.Hom.act (𝟙 m) a) ≤ s j a
      exact (hid _ h').symm ▸ hs' hij a
    · exact (hα i a h).trans (ht' hij a)
    · exact absurd hkl (by decide)
    · have h' : FinPointed.Hom.act (𝟙 n) a ≠ 0 := h
      change t i (FinPointed.Hom.act (𝟙 n) a) ≤ t j a
      exact (hid _ h').symm ▸ ht' hij a
  exact fun e a _ h ↦ key (stdSimplex.monotone_apply e.1 (Fin.zero_le 1))
    (stdSimplex.monotone_apply e.2 (Fin.zero_le 1)) h

omit [Preorder P] in
variable (s t) in
lemma squareLabel_vertex_zero (i : Fin 2) :
    squareLabel.{u} s t (square.vertex (𝟙 _) i 0) = s i := by
  rw [square.vertex_def]
  fin_cases i <;> rfl

omit [Preorder P] in
variable (s t) in
lemma squareLabel_vertex_one (i : Fin 2) :
    squareLabel.{u} s t (square.vertex (𝟙 _) i 1) = t i := by
  rw [square.vertex_def]
  fin_cases i <;> rfl

/-- Two tuples of labels on `m` and two on `n`, together with a map of the indexing sets which
increases the labels, give a square of tuples. The first direction is the one in which the indexing
set is constant. -/
def square (g : nerve P ⟶ C) (hs : ∀ a, s 0 a ≤ s 1 a) (ht : ∀ a, t 0 a ≤ t 1 a)
    (hα : ∀ i a, α.act a ≠ 0 → s i (α.act a) ≤ t i a) : Δ[1] ⊗ Δ[1] ⟶ tuple C :=
  labelled g (isLabelling_squareLabel hs ht hα)

/-- The map of tuples of labels which increases the labels and is the identity on the indexing
sets. -/
def homOfLE {s t : ℕ → P} (h : ∀ a, s a ≤ t a) : (⟨m, s⟩ : Labels P) ⟶ ⟨m, t⟩ where
  base := 𝟙 _
  le a h' := (FinPointed.act_id_of_lt (FinPointed.act_id_ne_zero_iff.1 h').2).symm ▸ h a

/-- If the diagram takes values in `E`, then a map of tuples of labels which is the identity on the
indexing sets gives a map of tuples in the class defined by `E`. -/
lemma edge_homOfLE_mem_edges {E : Set (C _⦋1⦌)}
    (hg : ∀ {x y : P} (hxy : x ≤ y), g.app _ (nerve.leEdge hxy).edge ∈ E) {s t : ℕ → P}
    (h : ∀ a, s a ≤ t a) : (edge g (homOfLE (m := m) h)).edge ∈ edges E := by
  refine labelled_app_mem_edges g (isLabelling P) (nerve.edgeMk (homOfLE (m := m) h)).edge ?_ hg
  refine (Edge.isEquivalence_iff_of_edge_eq (e := Edge.id (nerveEquiv.symm (op m))) ?_).1
    (Edge.isEquivalence_id _)
  rw [← nerve.edgeMk_id]
  exact ComposableArrows.ext₁ rfl rfl rfl

variable (hs : ∀ a, s 0 a ≤ s 1 a) (ht : ∀ a, t 0 a ≤ t 1 a)
    (hα : ∀ i a, α.act a ≠ 0 → s i (α.act a) ≤ t i a)

/-- A labelled family over an edge agrees with the map given by a map of tuples of labels if the
labels and the map of indexing sets do. -/
lemma app_eq_edge {K : SSet.{u}} {b : K ⟶ finPointedOp.{u}} {w : K _⦋0⦌ → ℕ → P}
    (h : IsLabelling b w) (e : Δ[1] ⟶ K) {A B : Labels P} (f : A ⟶ B)
    (hb : b.app _ (yonedaEquiv e) = (nerve.edgeMk f.base.op).edge)
    (h₀ : ∀ a, w (K.δ 1 (yonedaEquiv e)) a = A.label a)
    (h₁ : ∀ a, w (K.δ 0 (yonedaEquiv e)) a = B.label a) :
    (labelled g h).app _ (yonedaEquiv e) = (edge g f).edge := by
  rw [edge_edge, ← yonedaEquiv_comp, toTuple, comp_labelled, comp_labelled]
  have hb' : e ≫ b = yonedaEquiv.symm (nerve.edgeMk f).edge ≫ nerveMap.{u, u} (forget P) := by
    apply yonedaEquiv.injective
    rw [yonedaEquiv_comp, hb, yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact ComposableArrows.ext₁ rfl rfl rfl
  have hw : (fun v ↦ w (e.app _ v)) = fun v a ↦
      (nerveEquiv ((yonedaEquiv.symm (nerve.edgeMk f).edge).app _ v)).label a := by
    have hv (i : Fin 2) : e.app _ (stdSimplex.obj₀Equiv.symm i) = K.δ i.rev (yonedaEquiv e) := by
      rw [← stdSimplex.yonedaEquiv_δ_comp, yonedaEquiv_comp]
      refine congrArg (e.app _) (stdSimplex.obj₀Equiv.injective ?_)
      fin_cases i <;> rfl
    funext v a
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
    rw [hv]
    fin_cases i
    · exact h₀ a
    · exact h₁ a
  congr 1
  exact labelled_congr g _ _ hb' hw

@[simp]
lemma edgeFst_square_zero :
    (square.edgeFst (square g hs ht hα) 0).edge = (edge g (homOfLE (m := m) hs)).edge := by
  rw [square.edgeFst_edge, yonedaEquiv_comp]
  exact app_eq_edge g _ _ _ (ComposableArrows.ext₁ rfl rfl rfl) (fun _ ↦ rfl) fun _ ↦ rfl

@[simp]
lemma edgeFst_square_one :
    (square.edgeFst (square g hs ht hα) 1).edge = (edge g (homOfLE (m := n) ht)).edge := by
  rw [square.edgeFst_edge, yonedaEquiv_comp]
  exact app_eq_edge g _ _ _ (ComposableArrows.ext₁ rfl rfl rfl) (fun _ ↦ rfl) fun _ ↦ rfl

@[simp]
lemma edgeSnd_square (i : Fin 2) :
    (square.edgeSnd (square g hs ht hα) i).edge =
      (edge g (A := ⟨m, s i⟩) (B := ⟨n, t i⟩) ⟨α, hα i⟩).edge := by
  rw [square.edgeSnd_edge, yonedaEquiv_comp]
  exact app_eq_edge g _ _ _ (ComposableArrows.ext₁ rfl rfl rfl) (fun _ ↦ rfl) fun _ ↦ rfl

/-- **A criterion for pullback squares of tuples of labels.** The square is a pullback square if the
map `α` of indexing sets does not identify elements, unless they go to the basepoint, preserves the
labels, and the labels of the elements which are not hit do not change in the first direction. -/
theorem isPullbackSquare_square [Quasicategory C] {E : Set (C _⦋1⦌)} (hE : IsGeometricSetup C E)
    (hg : ∀ {x y : P} (hxy : x ≤ y), g.app _ (nerve.leEdge hxy).edge ∈ E)
    (hw : ∀ i a, α.act a ≠ 0 → s i (α.act a) = t i a)
    (hinj : ∀ a a', a < n.len + 1 → a' < n.len + 1 → α.act a = α.act a' → α.act a ≠ 0 → a = a')
    (hmiss : ∀ a, a < m.len + 1 → a ≠ 0 → (∃ a', α.act a' = a) ∨ s 0 a = s 1 a) :
    IsPullbackSquare (square g hs ht hα) := by
  have hv (k : FinPointed.{u}) {a : ℕ} (h : FinPointed.Hom.act (𝟙 k) a = a) : a < k.len + 1 := by
    by_cases h₀ : a = 0
    · subst h₀
      exact Nat.succ_pos _
    · exact (FinPointed.act_id_ne_zero_iff.1 (h.symm ▸ h₀)).2
  have he : yonedaEquiv (yonedaEquiv.symm (nerve.edgeMk α.op).edge) = (nerve.edgeMk α.op).edge :=
    Equiv.apply_symm_apply _ _
  refine isPullbackSquare_labelled hE g hg _ ?_ ?_ ?_
  · rw [he]
    intro i a _ h
    rw [squareLabel_vertex_zero, squareLabel_vertex_one]
    exact hw i a h
  · rw [he]
    exact fun a a' ha ha' ↦ hinj a a' (hv n ha) (hv n ha')
  · rw [he, squareLabel_vertex_zero, squareLabel_vertex_zero]
    exact fun a ha ha₀ ↦ hmiss a (hv m ha) ha₀

end square

end Labels

end SSet.tuple
