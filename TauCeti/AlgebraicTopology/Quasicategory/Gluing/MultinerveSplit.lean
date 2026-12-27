/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Gluing.Multinerve
public import TauCeti.AlgebraicTopology.Quasicategory.Gluing.ProductDiagram
import TauCeti.AlgebraicTopology.Quasicategory.Limit.EquivalenceSquare
import TauCeti.AlgebraicTopology.Quasicategory.Limit.Pasting

/-!
# Splitting off directions of a cartesian multigrid

A diagram in `C` on the multi-indices in the directions `Option κ` is a chain of diagrams on the
multi-indices in the directions `κ`. It is a cartesian multigrid if and only if the members of the
chain are cartesian multigrids and the transformations between them are cartesian with components in
the first class. Similarly, a diagram on the multi-indices in the directions `Option (Option κ)` is a
grid of diagrams, and it is a cartesian multigrid if and only if the members of the grid are
cartesian multigrids, the transformations in the two directions of the grid are cartesian with
components in the first two classes, and the squares of the grid are pullback squares.

## Main declarations

* `SSet.splitIso`, `SSet.splitIso₂`: splitting off one or two coordinates of a multi-index.
* `SSet.isCartesianMultigrid_iff_sliceDiagram`: the characterization for one direction.
* `SSet.isCartesianMultigrid_iff_sliceDiagram₂`: the characterization for two directions.
-/

@[expose] public section

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  CategoryTheory.nerve TauCeti

namespace SSet

variable {C : SSet.{u}} {κ : Type u} {L : Set κ} {n : ℕ}

variable (L n) in
/-- Split off the coordinate in the new direction. -/
def splitIso : MultiIndex L n × ULift.{u} (Fin (n + 1)) ≃o MultiIndex (some '' L) n where
  toFun p i := i.elim p.2.down p.1
  invFun x := (fun k ↦ x (some k), ⟨x none⟩)
  left_inv _ := rfl
  right_inv x := funext fun i ↦ by cases i <;> rfl
  map_rel_iff' {p q} := by
    constructor
    · refine fun h ↦ ⟨fun k ↦ ⟨fun hk ↦ (h (some k)).1 (by simpa using hk),
        fun hk ↦ (h (some k)).2 (by simpa using hk)⟩, (h none).1 (by simp)⟩
    · rintro ⟨h, h'⟩ (_ | k)
      · exact ⟨fun _ ↦ h', fun h ↦ by simp at h⟩
      · exact ⟨fun hk ↦ (h k).1 (by simpa using hk), fun hk ↦ (h k).2 (by simpa using hk)⟩

variable (L n) in
/-- Split off the coordinates in the two new directions. -/
def splitIso₂ : MultiIndex L n × ULift.{u} (Fin (n + 1) × Fin (n + 1)) ≃o
    MultiIndex (some '' (some '' L)) n where
  toFun p i := i.elim p.2.down.1 fun j ↦ j.elim p.2.down.2 p.1
  invFun x := (fun k ↦ x (some (some k)), ⟨x none, x (some none)⟩)
  left_inv _ := rfl
  right_inv x := funext fun i ↦ by rcases i with _ | _ | _ <;> rfl
  map_rel_iff' {p q} := by
    constructor
    · refine fun h ↦ ⟨fun k ↦ ⟨fun hk ↦ (h (some (some k))).1 (by simpa using hk),
        fun hk ↦ (h (some (some k))).2 (by simpa using hk)⟩,
        (h none).1 (by simp), (h (some none)).1 (by simp)⟩
    · rintro ⟨h, h', h''⟩ (_ | _ | k)
      · exact ⟨fun _ ↦ h', fun h ↦ by simp at h⟩
      · exact ⟨fun _ ↦ h'', fun h ↦ by simp at h⟩
      · exact ⟨fun hk ↦ (h k).1 (by simpa using hk), fun hk ↦ (h k).2 (by simpa using hk)⟩

section Step

variable [Quasicategory C] {K : SSet.{u}}

/-- Naturality squares can be pasted. -/
lemma IsPullbackSquare.naturalitySquare_of_compStruct {α : ((ihom K).obj C) _⦋1⦌} {x y z : K _⦋0⦌}
    {f : K.Edge x y} {g : K.Edge y z} {h : K.Edge x z} (s : Edge.CompStruct f g h)
    (hf : IsPullbackSquare (naturalitySquare f.edge α))
    (hg : IsPullbackSquare (naturalitySquare g.edge α)) :
    IsPullbackSquare (naturalitySquare h.edge α) := by
  have hface (i : Fin 3) : rectangle.face i ≫ (yonedaEquiv.symm s.simplex ⊗ₘ yonedaEquiv.symm α) ≫
      (ihom.ev K).app C = naturalitySquare (K.δ i s.simplex) α := by
    rw [rectangle.face_def, tensorHom_comp_tensorHom_assoc, Category.id_comp, naturalitySquare,
      stdSimplex.δ_comp_yonedaEquiv_symm]
  have key := rectangle.isPullbackSquare_paste_horiz_iff (C := C)
    ((yonedaEquiv.symm s.simplex ⊗ₘ yonedaEquiv.symm α) ≫ (ihom.ev K).app C)
    (by rw [hface, s.d₀]; exact hg)
  rw [hface, hface, s.d₂, s.d₁] at key
  exact key.1 hf

/-- A transformation between diagrams on multi-indices is cartesian if its naturality squares in
each direction are pullback squares. -/
lemma mem_cartesianEdges_of_step [Finite κ] {E : Set (C _⦋1⦌)}
    {α : ((ihom (nerve (MultiIndex L n))).obj C) _⦋1⦌}
    (h : ∀ x : MultiIndex L n, (evalAt (vert x) C).app _ α ∈ E)
    (h' : ∀ (k : κ) (x y : MultiIndex L n) (hxy : x ≤ y), (∀ j ≠ k, x j = y j) →
      IsPullbackSquare (naturalitySquare (leEdge hxy).edge α)) :
    α ∈ cartesianEdges (nerve (MultiIndex L n)) E := by
  refine ⟨fun x ↦ ?_, fun k ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective x
    exact h x
  · obtain ⟨hk, e⟩ := edge_eq_leEdge (Edge.mk' k) rfl rfl
    rw [show k = _ from e]
    refine MultiIndex.le_induction (R := fun x y hxy ↦
      IsPullbackSquare (naturalitySquare (leEdge hxy).edge α)) (fun x y z hxy hyz h₁ h₂ ↦ ?_)
      (fun x ↦ ?_) h' hk
    · obtain ⟨s⟩ := (nerve.nonempty_compStruct_iff (homOfLE hxy) (homOfLE hyz)
        (homOfLE (hxy.trans hyz))).2 rfl
      exact h₁.naturalitySquare_of_compStruct s h₂
    · have hx : (leEdge (le_refl x)).edge = (Edge.id (vert x)).edge :=
        edge_eq_of_eq _ _ rfl rfl
      have hb (b : Fin 2) : (square.edgeFst (naturalitySquare (leEdge (le_refl x)).edge α)
          b).IsEquivalence := by
        refine (Edge.isEquivalence_iff_of_edge_eq ?_).2 (((Edge.isEquivalence_id (vert x))).map
          (ihomObj₀Equiv _ C (((ihom (nerve (MultiIndex L n))).obj C).δ b.rev α)))
        rw [edgeFst_naturalitySquare, hx, Edge.map_edge]
      exact (square.isPullbackSquare_iff_isEquivalence_edgeFst (hb 1)).2 (hb 0)

end Step

variable [Quasicategory C] [Finite κ] {E₀ E₁ E₂ : Set (C _⦋1⦌)} {E : κ → Set (C _⦋1⦌)}

variable (F : nerve (MultiIndex (some '' L) n) ⟶ C)

/-- **Splitting off one direction.** A diagram on the multi-indices in the directions `Option κ` is
a cartesian multigrid if and only if the members of the corresponding chain of diagrams are
cartesian multigrids, and the transformations between them are cartesian with components in the
first class. -/
lemma isCartesianMultigrid_iff_sliceDiagram :
    IsCartesianMultigrid (fun i ↦ i.elim E₀ E) F ↔
      (∀ w, IsCartesianMultigrid E (ihomObj₀Equiv _ C
        ((sliceDiagram (OrderHom.ofClass (splitIso L n)) F).app _ (vert w)))) ∧
      ∀ ⦃w w' : ULift.{u} (Fin (n + 1))⦄ (h : w ≤ w'),
        (sliceDiagram (OrderHom.ofClass (splitIso L n)) F).app _ (leEdge h).edge ∈
          cartesianEdges _ E₀ := by
  have eq {w w' : ULift.{u} (Fin (n + 1))} {k : κ} {x y : MultiIndex L n} (hw : w = w')
      (h : ∀ j ≠ k, x j = y j) : ∀ j ≠ some k,
      splitIso L n (x, w) j = splitIso L n (y, w') j := by
    rintro (_ | j) hj
    exacts [congrArg ULift.down hw, h j fun h' ↦ hj (congrArg some h')]
  have eq' {w w' : ULift.{u} (Fin (n + 1))} (x : MultiIndex L n) : ∀ j ≠ none,
      splitIso L n (x, w) j = splitIso L n (x, w') j := by
    rintro (_ | j) hj
    exacts [absurd rfl hj, rfl]
  constructor
  · refine fun hF ↦ ⟨fun w ↦ ⟨fun k x y h hxy ↦ ?_, fun i j hij t x y z htx hty hxz hyz h₁ h₂ h₃ h₄
      ↦ ?_⟩, fun w w' h ↦ mem_cartesianEdges_of_step (fun x ↦ ?_) fun k x y hxy h' ↦ ?_⟩
    · rw [ihomObj₀Equiv_sliceDiagram_app_leEdge]
      exact hF.mem (some k) _ (eq rfl hxy)
    · rw [square_comp_ihomObj₀Equiv_sliceDiagram]
      exact hF.isPullbackSquare (i := some i) (j := some j) (by simpa using hij) _ _ _ _
        (eq rfl h₁) (eq rfl h₂) (eq rfl h₃) (eq rfl h₄)
    · rw [evalAt_sliceDiagram_app]
      exact hF.mem none _ (eq' x)
    · rw [naturalitySquare_sliceDiagram_app]
      exact hF.isPullbackSquare (i := some k) (j := none) nofun _ _ _ _ (eq rfl h') (eq' x) (eq' y)
        (eq rfl h')
  · rintro ⟨hG, hG'⟩
    have pb {k : κ} {t x y z : MultiIndex (some '' L) n} (htx : t ≤ x) (hty : t ≤ y)
        (hxz : x ≤ z) (hyz : y ≤ z) (h₁ : ∀ l ≠ some k, t l = x l) (h₂ : ∀ l ≠ none, t l = y l)
        (h₃ : ∀ l ≠ none, x l = z l) (h₄ : ∀ l ≠ some k, y l = z l) :
        IsPullbackSquare (square htx hty hxz hyz ≫ F) := by
      obtain ⟨⟨t, w⟩, rfl⟩ := (splitIso L n).surjective t
      obtain ⟨⟨x, w'⟩, rfl⟩ := (splitIso L n).surjective x
      obtain ⟨⟨y, v⟩, rfl⟩ := (splitIso L n).surjective y
      obtain ⟨⟨z, v'⟩, rfl⟩ := (splitIso L n).surjective z
      obtain rfl : t = y := funext fun l ↦ h₂ (some l) nofun
      obtain rfl : x = z := funext fun l ↦ h₃ (some l) nofun
      obtain rfl : w = w' := ULift.ext (h₁ none nofun)
      obtain rfl : v = v' := ULift.ext (h₄ none nofun)
      have := (hG' ((splitIso L n).le_iff_le.1 hty).2).2
        (leEdge ((splitIso L n).le_iff_le.1 htx).1).edge
      rwa [naturalitySquare_sliceDiagram_app] at this
    refine ⟨fun i x y h hxy ↦ ?_, fun i j hij t x y z htx hty hxz hyz h₁ h₂ h₃ h₄ ↦ ?_⟩
    · obtain ⟨⟨x, w⟩, rfl⟩ := (splitIso L n).surjective x
      obtain ⟨⟨y, w'⟩, rfl⟩ := (splitIso L n).surjective y
      obtain _ | k := i
      · obtain rfl : x = y := funext fun l ↦ hxy (some l) nofun
        have := (hG' ((splitIso L n).le_iff_le.1 h).2).1 (vert x)
        rwa [evalAt_sliceDiagram_app] at this
      · obtain rfl : w = w' := ULift.ext (hxy none nofun)
        have h' : x ≤ y := ((splitIso L n).le_iff_le.1 h).1
        have := (hG w).mem k h' fun j hj ↦ hxy (some j) (by simpa using hj)
        rwa [ihomObj₀Equiv_sliceDiagram_app_leEdge] at this
    · obtain _ | i := i
      · obtain _ | j := j
        · exact absurd rfl hij
        · rw [← square.isPullbackSquare_flip_iff, ← Category.assoc, braiding_square]
          exact pb hty htx hyz hxz h₂ h₁ h₄ h₃
      · obtain _ | j := j
        · exact pb htx hty hxz hyz h₁ h₂ h₃ h₄
        · obtain ⟨⟨t, w⟩, rfl⟩ := (splitIso L n).surjective t
          obtain ⟨⟨x, w'⟩, rfl⟩ := (splitIso L n).surjective x
          obtain ⟨⟨y, v⟩, rfl⟩ := (splitIso L n).surjective y
          obtain ⟨⟨z, v'⟩, rfl⟩ := (splitIso L n).surjective z
          obtain rfl : w = w' := ULift.ext (h₁ none nofun)
          obtain rfl : w = v := ULift.ext (h₂ none nofun)
          obtain rfl : w = v' := ULift.ext (h₃ none nofun)
          have := (hG w).isPullbackSquare (i := i) (j := j) (fun h ↦ hij (congrArg some h))
            ((splitIso L n).le_iff_le.1 htx).1 ((splitIso L n).le_iff_le.1 hty).1
            ((splitIso L n).le_iff_le.1 hxz).1 ((splitIso L n).le_iff_le.1 hyz).1
            (fun j hj ↦ h₁ (some j) (by simpa using hj))
            (fun j hj ↦ h₂ (some j) (by simpa using hj))
            (fun j hj ↦ h₃ (some j) (by simpa using hj))
            (fun j hj ↦ h₄ (some j) (by simpa using hj))
          rwa [square_comp_ihomObj₀Equiv_sliceDiagram] at this

/-- **Splitting off two directions.** A diagram on the multi-indices in the directions
`Option (Option κ)` is a cartesian multigrid if and only if the members of the corresponding grid of
diagrams are cartesian multigrids, the transformations in the two directions of the grid are
cartesian with components in the first two classes, and the squares of the grid are pullback
squares. -/
lemma isCartesianMultigrid_iff_sliceDiagram₂ (hC : IsGeometricSetup C Set.univ)
    (F : nerve (MultiIndex (some '' (some '' L)) n) ⟶ C) :
    IsCartesianMultigrid (fun i ↦ i.elim E₁ fun j ↦ j.elim E₂ E) F ↔
      (∀ w, IsCartesianMultigrid E (ihomObj₀Equiv _ C
        ((sliceDiagram (OrderHom.ofClass (splitIso₂ L n)) F).app _ (vert w)))) ∧
      (∀ ⦃w w' : ULift.{u} (Fin (n + 1) × Fin (n + 1))⦄ (h : w ≤ w'), w.down.2 = w'.down.2 →
        (sliceDiagram (OrderHom.ofClass (splitIso₂ L n)) F).app _ (leEdge h).edge ∈
          cartesianEdges _ E₁) ∧
      (∀ ⦃w w' : ULift.{u} (Fin (n + 1) × Fin (n + 1))⦄ (h : w ≤ w'), w.down.1 = w'.down.1 →
        (sliceDiagram (OrderHom.ofClass (splitIso₂ L n)) F).app _ (leEdge h).edge ∈
          cartesianEdges _ E₂) ∧
      ∀ ⦃t x y z : ULift.{u} (Fin (n + 1) × Fin (n + 1))⦄ (htx : t ≤ x) (hty : t ≤ y) (hxz : x ≤ z)
        (hyz : y ≤ z), t.down.2 = x.down.2 → t.down.1 = y.down.1 → x.down.1 = z.down.1 →
        y.down.2 = z.down.2 → IsPullbackSquare (square htx hty hxz hyz ≫
          sliceDiagram (OrderHom.ofClass (splitIso₂ L n)) F) := by
  have eq {w w' : ULift.{u} (Fin (n + 1) × Fin (n + 1))} {k : κ} {x y : MultiIndex L n}
      (hw : w = w') (h : ∀ j ≠ k, x j = y j) : ∀ j ≠ some (some k),
      splitIso₂ L n (x, w) j = splitIso₂ L n (y, w') j := by
    subst hw
    rintro (_ | _ | j) hj
    exacts [rfl, rfl, h j fun h' ↦ hj (congrArg (some ∘ some) h')]
  have eq₁ {w w' : ULift.{u} (Fin (n + 1) × Fin (n + 1))} (h : w.down.2 = w'.down.2)
      (x : MultiIndex L n) : ∀ j ≠ none, splitIso₂ L n (x, w) j = splitIso₂ L n (x, w') j := by
    rintro (_ | _ | j) hj
    exacts [absurd rfl hj, h, rfl]
  have eq₂ {w w' : ULift.{u} (Fin (n + 1) × Fin (n + 1))} (h : w.down.1 = w'.down.1)
      (x : MultiIndex L n) :
      ∀ j ≠ some none, splitIso₂ L n (x, w) j = splitIso₂ L n (x, w') j := by
    rintro (_ | _ | j) hj
    exacts [h, absurd rfl hj, rfl]
  constructor
  · refine fun hF ↦ ⟨fun w ↦ ⟨fun k x y h hxy ↦ ?_, fun i j hij t x y z htx hty hxz hyz h₁ h₂ h₃ h₄
      ↦ ?_⟩, fun w w' h e ↦ mem_cartesianEdges_of_step (fun x ↦ ?_) fun k x y hxy h' ↦ ?_,
      fun w w' h e ↦ mem_cartesianEdges_of_step (fun x ↦ ?_) fun k x y hxy h' ↦ ?_,
      fun t x y z htx hty hxz hyz h₁ h₂ h₃ h₄ ↦ ?_⟩
    · rw [ihomObj₀Equiv_sliceDiagram_app_leEdge]
      exact hF.mem (some (some k)) _ (eq rfl hxy)
    · rw [square_comp_ihomObj₀Equiv_sliceDiagram]
      exact hF.isPullbackSquare (i := some (some i)) (j := some (some j)) (by simpa using hij)
        _ _ _ _ (eq rfl h₁) (eq rfl h₂) (eq rfl h₃) (eq rfl h₄)
    · rw [evalAt_sliceDiagram_app]
      exact hF.mem none _ (eq₁ e x)
    · rw [naturalitySquare_sliceDiagram_app]
      exact hF.isPullbackSquare (i := some (some k)) (j := none) nofun _ _ _ _ (eq rfl h') (eq₁ e x)
        (eq₁ e y) (eq rfl h')
    · rw [evalAt_sliceDiagram_app]
      exact hF.mem (some none) _ (eq₂ e x)
    · rw [naturalitySquare_sliceDiagram_app]
      exact hF.isPullbackSquare (i := some (some k)) (j := some none) (by simp) _ _ _ _ (eq rfl h')
        (eq₂ e x) (eq₂ e y) (eq rfl h')
    · refine (isPullbackSquare_iff_forall_evalAt hC).2 fun a ↦ ?_
      obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective a
      rw [Category.assoc, square_comp_sliceDiagram_evalAt]
      exact hF.isPullbackSquare (i := none) (j := some none) nofun _ _ _ _ (eq₁ h₁ a) (eq₂ h₂ a)
        (eq₂ h₃ a) (eq₁ h₄ a)
  · rintro ⟨hG, hG₁, hG₂, hG₁₂⟩
    -- The squares in one of the first two directions and in another one.
    have pb {k : κ} {i : Option (Option κ)} (hi : ∀ l, some (some l) ≠ i)
        (hG' : ∀ ⦃w w' : ULift.{u} (Fin (n + 1) × Fin (n + 1))⦄ (h : w ≤ w'),
          (∀ x j, j ≠ i → splitIso₂ L n (x, w) j = splitIso₂ L n (x, w') j) →
          ∀ k, IsPullbackSquare (naturalitySquare k
            ((sliceDiagram (OrderHom.ofClass (splitIso₂ L n)) F).app _ (leEdge h).edge)))
        ⦃t x y z : MultiIndex (some '' (some '' L)) n⦄ (htx : t ≤ x) (hty : t ≤ y)
        (hxz : x ≤ z) (hyz : y ≤ z) (h₁ : ∀ l ≠ some (some k), t l = x l) (h₂ : ∀ l ≠ i, t l = y l)
        (h₃ : ∀ l ≠ i, x l = z l) (h₄ : ∀ l ≠ some (some k), y l = z l) :
        IsPullbackSquare (square htx hty hxz hyz ≫ F) := by
      obtain ⟨⟨t, w⟩, rfl⟩ := (splitIso₂ L n).surjective t
      obtain ⟨⟨x, w'⟩, rfl⟩ := (splitIso₂ L n).surjective x
      obtain ⟨⟨y, v⟩, rfl⟩ := (splitIso₂ L n).surjective y
      obtain ⟨⟨z, v'⟩, rfl⟩ := (splitIso₂ L n).surjective z
      obtain rfl : t = y := funext fun l ↦ h₂ (some (some l)) (hi l)
      obtain rfl : x = z := funext fun l ↦ h₃ (some (some l)) (hi l)
      obtain rfl : w = w' := ULift.ext (Prod.ext (h₁ none nofun) (h₁ (some none) (by simp)))
      obtain rfl : v = v' := ULift.ext (Prod.ext (h₄ none nofun) (h₄ (some none) (by simp)))
      have := hG' ((splitIso₂ L n).le_iff_le.1 hty).2 (fun x j hj ↦ by
          have := h₂ j hj
          obtain _ | _ | l := j
          exacts [this, this, rfl])
        (leEdge ((splitIso₂ L n).le_iff_le.1 htx).1).edge
      rwa [naturalitySquare_sliceDiagram_app] at this
    have pb₁ {k : κ} := pb (k := k) (i := none) nofun fun w w' h e ↦
      (hG₁ h (e (fun _ ↦ 0) (some none) nofun)).2
    have pb₂ {k : κ} := pb (k := k) (i := some none) (by simp) fun w w' h e ↦
      (hG₂ h (e (fun _ ↦ 0) none nofun)).2
    have pb₁₂ ⦃t x y z : MultiIndex (some '' (some '' L)) n⦄ (htx : t ≤ x) (hty : t ≤ y)
        (hxz : x ≤ z) (hyz : y ≤ z) (h₁ : ∀ l ≠ none, t l = x l) (h₂ : ∀ l ≠ some none, t l = y l)
        (h₃ : ∀ l ≠ some none, x l = z l) (h₄ : ∀ l ≠ none, y l = z l) :
        IsPullbackSquare (square htx hty hxz hyz ≫ F) := by
      obtain ⟨⟨t, w⟩, rfl⟩ := (splitIso₂ L n).surjective t
      obtain ⟨⟨x, w'⟩, rfl⟩ := (splitIso₂ L n).surjective x
      obtain ⟨⟨y, v⟩, rfl⟩ := (splitIso₂ L n).surjective y
      obtain ⟨⟨z, v'⟩, rfl⟩ := (splitIso₂ L n).surjective z
      obtain rfl : t = x := funext fun l ↦ h₁ (some (some l)) nofun
      obtain rfl : t = y := funext fun l ↦ h₂ (some (some l)) (by simp)
      obtain rfl : t = z := funext fun l ↦ h₃ (some (some l)) (by simp)
      have := (isPullbackSquare_iff_forall_evalAt hC).1 (hG₁₂ ((splitIso₂ L n).le_iff_le.1 htx).2
        ((splitIso₂ L n).le_iff_le.1 hty).2 ((splitIso₂ L n).le_iff_le.1 hxz).2
        ((splitIso₂ L n).le_iff_le.1 hyz).2 (h₁ (some none) nofun) (h₂ none nofun) (h₃ none nofun)
        (h₄ (some none) nofun)) (vert t)
      rwa [Category.assoc, square_comp_sliceDiagram_evalAt] at this
    refine ⟨fun i x y h hxy ↦ ?_, fun i j hij t x y z htx hty hxz hyz h₁ h₂ h₃ h₄ ↦ ?_⟩
    · obtain ⟨⟨x, w⟩, rfl⟩ := (splitIso₂ L n).surjective x
      obtain ⟨⟨y, w'⟩, rfl⟩ := (splitIso₂ L n).surjective y
      obtain _ | _ | k := i
      · obtain rfl : x = y := funext fun l ↦ hxy (some (some l)) nofun
        have := (hG₁ ((splitIso₂ L n).le_iff_le.1 h).2 (hxy (some none) nofun)).1 (vert x)
        rwa [evalAt_sliceDiagram_app] at this
      · obtain rfl : x = y := funext fun l ↦ hxy (some (some l)) (by simp)
        have := (hG₂ ((splitIso₂ L n).le_iff_le.1 h).2 (hxy none nofun)).1 (vert x)
        rwa [evalAt_sliceDiagram_app] at this
      · obtain rfl : w = w' := ULift.ext (Prod.ext (hxy none nofun) (hxy (some none) (by simp)))
        have := (hG w).mem k ((splitIso₂ L n).le_iff_le.1 h).1
          fun j hj ↦ hxy (some (some j)) (by simpa using hj)
        rwa [ihomObj₀Equiv_sliceDiagram_app_leEdge] at this
    · have flip (H : IsPullbackSquare (square hty htx hyz hxz ≫ F)) :
          IsPullbackSquare (square htx hty hxz hyz ≫ F) := by
        rwa [← square.isPullbackSquare_flip_iff, ← Category.assoc, braiding_square]
      obtain _ | _ | i := i <;> obtain _ | _ | j := j
      · exact absurd rfl hij
      · exact pb₁₂ htx hty hxz hyz h₁ h₂ h₃ h₄
      · exact flip (pb₁ hty htx hyz hxz h₂ h₁ h₄ h₃)
      · exact flip (pb₁₂ hty htx hyz hxz h₂ h₁ h₄ h₃)
      · exact absurd rfl hij
      · exact flip (pb₂ hty htx hyz hxz h₂ h₁ h₄ h₃)
      · exact pb₁ htx hty hxz hyz h₁ h₂ h₃ h₄
      · exact pb₂ htx hty hxz hyz h₁ h₂ h₃ h₄
      · obtain ⟨⟨t, w⟩, rfl⟩ := (splitIso₂ L n).surjective t
        obtain ⟨⟨x, w'⟩, rfl⟩ := (splitIso₂ L n).surjective x
        obtain ⟨⟨y, v⟩, rfl⟩ := (splitIso₂ L n).surjective y
        obtain ⟨⟨z, v'⟩, rfl⟩ := (splitIso₂ L n).surjective z
        obtain rfl : w = w' := ULift.ext (Prod.ext (h₁ none nofun) (h₁ (some none) (by simp)))
        obtain rfl : w = v := ULift.ext (Prod.ext (h₂ none nofun) (h₂ (some none) (by simp)))
        obtain rfl : w = v' := ULift.ext (Prod.ext (h₃ none nofun) (h₃ (some none) (by simp)))
        have := (hG w).isPullbackSquare (i := i) (j := j) (fun h ↦ hij (congrArg (some ∘ some) h))
          ((splitIso₂ L n).le_iff_le.1 htx).1 ((splitIso₂ L n).le_iff_le.1 hty).1
          ((splitIso₂ L n).le_iff_le.1 hxz).1 ((splitIso₂ L n).le_iff_le.1 hyz).1
          (fun j hj ↦ h₁ (some (some j)) (by simpa using hj))
          (fun j hj ↦ h₂ (some (some j)) (by simpa using hj))
          (fun j hj ↦ h₃ (some (some j)) (by simpa using hj))
          (fun j hj ↦ h₄ (some (some j)) (by simpa using hj))
        rwa [square_comp_ihomObj₀Equiv_sliceDiagram] at this

end SSet
