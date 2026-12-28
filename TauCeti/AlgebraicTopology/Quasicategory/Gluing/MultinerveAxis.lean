/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Gluing.Multinerve
public import TauCeti.AlgebraicTopology.Quasicategory.GeometricSetup
import TauCeti.AlgebraicTopology.Quasicategory.Limit.EquivalenceSquare

/-!
# Edges of the cartesian multinerve in one direction

An edge `e` of a quasicategory `C` which lies in the class `E i` defines an edge of the cartesian
multinerve: the multigrid of size one which is `e` in the direction `i` and constant in all other
directions. If the direction `i` is reversed, the source of this edge is the target of `e`.

## Main definitions

* `SSet.cartesianMultinerve.vertex`: the constant multigrid of size zero at an object of `C`.
* `SSet.cartesianMultinerve.axisEdge`: the multigrid of size one given by an edge in a direction
  which is not reversed.
* `SSet.cartesianMultinerve.reversedAxisEdge`: the same for a reversed direction.
-/

@[expose] public section

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory CategoryTheory.nerve
  TauCeti Opposite

namespace SSet

variable {C : SSet.{u}} {ι : Type u} {L : Set ι} {n : ℕ}

private lemma square_eq_snd_comp {Q : Type u} [Preorder Q] {a b : Q} (h : a ≤ b) :
    square le_rfl h h le_rfl = snd Δ[1] Δ[1] ≫ yonedaEquiv.symm (leEdge h).edge := by
  refine (eq_square _ _ _ _ ?_ ?_ ?_ ?_).symm <;>
  · rw [square.vertex_comp, square.vertex_def]
    rfl

/-- A diagram on the multi-indices which only depends on the coordinate `i` and which sends all
edges into `E i` is a cartesian multigrid. -/
lemma isCartesianMultigrid_of_forall_eq [Quasicategory C] {E : ι → Set (C _⦋1⦌)}
    (hE : ∀ i, IsBaseChangeStable (E i)) (i : ι) {Q : Type u} [Preorder Q]
    (f : MultiIndex L n →o Q) (hf : ∀ x y, x i = y i → f x = f y) (G : nerve Q ⟶ C)
    (hG : ∀ s, G.app _ s ∈ E i) :
    IsCartesianMultigrid E (nerveMap f.monotone.functor ≫ G) := by
  have hsq {a b c d : Q} (hda : d = a) (hdb : d ≤ b) (hac : a ≤ c) (hbc : b = c) :
      IsPullbackSquare (square hda.le hdb hac hbc.le ≫ G) := by
    subst hda hbc
    rw [square_eq_snd_comp, Category.assoc]
    exact square.isPullbackSquare_snd_comp _
  refine ⟨fun j x y h hxy ↦ ?_, fun j k hjk w x y z hwx hwy hxz hyz h₁ h₂ h₃ h₄ ↦ ?_⟩
  · by_cases hj : j = i
    · subst hj
      exact hG _
    · have hfxy := hf x y (hxy i (Ne.symm hj))
      have : ((leEdge h).map (nerveMap f.monotone.functor ≫ G)).IsEquivalence := by
        rw [Edge.map_comp]
        refine Edge.IsEquivalence.map ?_ G
        refine (Edge.isEquivalence_iff_of_edge_eq ?_).1
          (Edge.isEquivalence_id (nerveEquiv.symm (f x)))
        exact edge_eq_of_eq _ _ rfl (congrArg nerveEquiv.symm hfxy)
      exact (hE j).mem_of_isEquivalence _ this
  · rw [← Category.assoc, square_comp_nerveMap f.monotone]
    by_cases hj : j = i
    · subst hj
      rw [isPullbackSquare_square_comm]
      exact hsq (hf _ _ (h₂ j hjk)) _ _ (hf _ _ (h₃ j hjk))
    · exact hsq (hf _ _ (h₁ i (Ne.symm hj))) _ _ (hf _ _ (h₄ i (Ne.symm hj)))

/-- The coordinate in the direction `i`, as a simplex of the multi-indices. -/
def multiIndexCoordinate {i : ι} (hi : i ∉ L) (n : ℕ) : nerve (MultiIndex L n) ⟶ Δ[n] :=
  nerveMap (Monotone.functor (f := fun x : MultiIndex L n ↦ ULift.up.{u} (x i))
    fun _ _ h ↦ (h i).1 hi) ≫ (stdSimplex.isoNerve n).inv

/-- The coordinate in the reversed direction `i`, with reversed numbering. -/
def multiIndexReversedCoordinate {i : ι} (hi : i ∈ L) (n : ℕ) :
    nerve (MultiIndex L n) ⟶ Δ[n] :=
  nerveMap (Monotone.functor (f := fun x : MultiIndex L n ↦ ULift.up.{u} (x i).rev)
    fun _ _ h ↦ Fin.rev_le_rev.mpr ((h i).2 hi)) ≫ (stdSimplex.isoNerve n).inv

namespace cartesianMultinerve

variable [Quasicategory C] {E : ι → Set (C _⦋1⦌)} (hE : ∀ i, IsBaseChangeStable (E i))

omit [Quasicategory C] in
private lemma app_yonedaEquiv_symm_mem {E : Set (C _⦋1⦌)} (hE : IsBaseChangeStable E)
    {e : C _⦋1⦌} (he : e ∈ E) (s : (Δ[1] : SSet.{u}) _⦋1⦌) :
    (yonedaEquiv.symm e).app _ s ∈ E := by
  obtain ⟨θ, rfl⟩ := stdSimplex.objEquiv.symm.surjective s
  have hθ : (yonedaEquiv.symm e).app _ (stdSimplex.objEquiv.symm θ) = C.map θ.op e :=
    yonedaEquiv_symm_app_objEquiv_symm ..
  rw [hθ]
  have h01 := θ.toOrderHom.monotone (Fin.zero_le 1)
  by_cases h : θ.toOrderHom 0 = θ.toOrderHom 1
  · have : θ = SimplexCategory.σ 0 ≫ SimplexCategory.const ⦋0⦌ ⦋1⦌ (θ.toOrderHom 0) :=
      SimplexCategory.Hom.ext_one_left _ _ rfl h.symm
    rw [this, op_comp, C.map_comp_apply]
    exact hE.mem_of_isEquivalence _ (Edge.isEquivalence_id _)
  · have : θ = 𝟙 _ := by
      refine SimplexCategory.Hom.ext_one_left _ _ ?_ ?_ <;>
      · change _ = (_ : Fin 2)
        generalize θ.toOrderHom 0 = a at *
        generalize θ.toOrderHom 1 = b at *
        fin_cases a <;> fin_cases b <;> simp_all
    rw [this, op_id, C.map_id_apply]
    exact he

/-- The constant multigrid of size zero at an object. -/
def vertex (i : ι) (x : C _⦋0⦌) : (cartesianMultinerve C E L) _⦋0⦌ :=
  ⟨const x, by
    have := isCartesianMultigrid_of_forall_eq (L := L) (n := 0) hE i
      (Q := PUnit.{u + 1}) ⟨fun _ ↦ ⟨⟩, fun _ _ _ ↦ le_rfl⟩ (fun _ _ _ ↦ rfl) (const x)
      fun _ ↦ Set.mem_of_eq_of_mem (σ_zero_eq_yonedaEquiv_const x).symm
        ((hE i).mem_of_isEquivalence _ (Edge.isEquivalence_id x))
    rwa [comp_const] at this⟩

/-- The multigrid of size one given by an edge in the direction `i`. -/
def axisEdge {i : ι} (hi : i ∉ L) {e : C _⦋1⦌} (he : e ∈ E i) :
    (cartesianMultinerve C E L) _⦋1⦌ :=
  ⟨multiIndexCoordinate hi 1 ≫ yonedaEquiv.symm e, by
    rw [multiIndexCoordinate, Category.assoc]
    exact isCartesianMultigrid_of_forall_eq hE i ⟨_, fun _ _ h ↦ (h i).1 hi⟩
      (fun _ _ h ↦ congrArg ULift.up h) _ fun _ ↦ app_yonedaEquiv_symm_mem (hE i) he _⟩

/-- The multigrid of size one given by an edge in the reversed direction `i`. -/
def reversedAxisEdge {i : ι} (hi : i ∈ L) {e : C _⦋1⦌} (he : e ∈ E i) :
    (cartesianMultinerve C E L) _⦋1⦌ :=
  ⟨multiIndexReversedCoordinate hi 1 ≫ yonedaEquiv.symm e, by
    rw [multiIndexReversedCoordinate, Category.assoc]
    exact isCartesianMultigrid_of_forall_eq hE i ⟨_, fun _ _ h ↦ Fin.rev_le_rev.mpr ((h i).2 hi)⟩
      (fun _ _ h ↦ congrArg (ULift.up ∘ Fin.rev) h) _
        fun _ ↦ app_yonedaEquiv_symm_mem (hE i) he _⟩

omit [Quasicategory C] in
private lemma comp_yonedaEquiv_symm_zero {A : SSet.{u}} (f : A ⟶ Δ[0]) (x : C _⦋0⦌) :
    f ≫ yonedaEquiv.symm x = const x := by
  rw [show f = const (yonedaEquiv (𝟙 _)) from stdSimplex.isTerminalObj₀.hom_ext _ _, const_comp]
  exact congrArg const (yonedaEquiv.apply_symm_apply x)

/-- The endpoints of the edge given by an edge in the direction `i`. -/
lemma δ_axisEdge {i : ι} (hi : i ∉ L) {e : C _⦋1⦌} (he : e ∈ E i) (j : ι) (a : Fin 2) :
    (cartesianMultinerve C E L).δ a (axisEdge hE hi he) = vertex hE j (C.δ a e) := by
  refine Subtype.ext ?_
  change (multiIndexCoordinate hi 0 ≫ stdSimplex.δ a) ≫ yonedaEquiv.symm e = const _
  rw [Category.assoc, stdSimplex.δ_comp_yonedaEquiv_symm, comp_yonedaEquiv_symm_zero]

/-- The endpoints of the edge given by an edge in the reversed direction `i`. -/
lemma δ_reversedAxisEdge {i : ι} (hi : i ∈ L) {e : C _⦋1⦌} (he : e ∈ E i) (j : ι) (a : Fin 2) :
    (cartesianMultinerve C E L).δ a (reversedAxisEdge hE hi he) =
      vertex hE j (C.δ a.rev e) := by
  refine Subtype.ext ?_
  have : multiIndexMap L (SimplexCategory.δ a).toOrderHom ≫ multiIndexReversedCoordinate hi 1 =
      multiIndexReversedCoordinate hi 0 ≫ stdSimplex.δ a.rev := by
    refine NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
    refine stdSimplex.objEquiv.injective ?_
    ext k : 3
    change ((SimplexCategory.δ a).toOrderHom (x.obj k i)).rev =
      (SimplexCategory.δ a.rev).toOrderHom (x.obj k i).rev
    generalize x.obj k i = b
    change Fin 1 at b
    fin_cases a <;> fin_cases b <;> rfl
  change multiIndexMap L (SimplexCategory.δ a).toOrderHom ≫
    multiIndexReversedCoordinate hi 1 ≫ yonedaEquiv.symm e = const _
  rw [← Category.assoc, this, Category.assoc, stdSimplex.δ_comp_yonedaEquiv_symm,
    comp_yonedaEquiv_symm_zero]

end cartesianMultinerve

end SSet
