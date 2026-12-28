/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Basic
public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Basic
public import TauCeti.AlgebraicTopology.Quasicategory.HomotopyCategory.TwoMorphism
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.HornFilling
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.PushforwardComposition
import TauCeti.AlgebraicTopology.Quasicategory.HomotopyCategory.Homotopy
import TauCeti.AlgebraicTopology.SimplicialSet.Homotopy.Op

/-!
# Factorization of natural transformations through families of coCartesian edges

Let `π : E ⟶ Δ[1]` be a map from a quasicategory, let `f`, `g` and `k` be functors from `Z` to the
fibres of `π` over `0`, `1` and `1`, and let `H : f ⟶ g` be a natural transformation with
`π`-coCartesian components. Then composition with `H` is a bijection from the natural
transformations `g ⟶ k` to the natural transformations `f ⟶ k`, up to homotopy. The dual statement
holds for transformations with Cartesian components.

## Main results

* `SSet.Homotopy.exists_homMk_comp_eq`, `SSet.Homotopy.homMk_eq_of_comp_eq`: existence and
  uniqueness of factorizations through a transformation with coCartesian components.
* `SSet.Homotopy.exists_homMk_comp_eq_of_isCartesian`,
  `SSet.Homotopy.homMk_eq_of_comp_eq_of_isCartesian`: the dual statements.
* `SSet.Homotopy.exists_postcomp_eq`, `SSet.Homotopy.homMk_eq_of_postcomp`: natural transformations
  between functors to a fibre of `π` can be computed in `E`.

## References

* J. Lurie, *Higher Topos Theory*, Propositions 2.4.4.2 and 3.1.2.1, and §5.2.2.
-/

public section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite

namespace SSet

variable {Z E : SSet.{u}}

/-- The inclusion of `Z` in `Z ⊗ Δ[n]` at a vertex. -/
private noncomputable def vertexι (Z : SSet.{u}) (n : ℕ) (i : Fin (n + 1)) : Z ⟶ Z ⊗ Δ[n] :=
  lift (𝟙 Z) (const (stdSimplex.obj₀Equiv.symm i))

private lemma vertexι_whiskerLeft {m n : ℕ} (θ : (Δ[m] : SSet.{u}) ⟶ Δ[n]) (i : Fin (m + 1))
    (j : Fin (n + 1))
    (h : θ.app _ (stdSimplex.obj₀Equiv.symm i) = stdSimplex.obj₀Equiv.symm j) :
    vertexι Z m i ≫ Z ◁ θ = vertexι Z n j := by
  rw [vertexι, lift_whiskerLeft, const_comp, h, vertexι]

/-- A family of simplices of `Δ[1]` is constant if its vertices are. -/
private lemma eq_snd_comp {n : ℕ} {T : Z ⊗ Δ[n] ⟶ (Δ[1] : SSet.{u})} {β : (Δ[n] : SSet.{u}) ⟶ Δ[1]}
    (h : ∀ i, vertexι Z n i ≫ T = const (β.app _ (stdSimplex.obj₀Equiv.symm i))) :
    T = snd _ _ ≫ β := by
  refine stdSimplex.hom_ext_of_app_zero fun ⟨z, j⟩ ↦ ?_
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective j
  refine .trans ?_ ((congrArg (fun t ↦ t.app _ z) (h i)).trans ?_)
  · exact congrArg (T.app _) (lift_id_const_app_zero _ z).symm
  · simp only [const_app, SimplexCategory.const_eq_id, op_id, Functor.map_id_apply]
    rfl

private lemma vertexι_zero : vertexι Z 1 0 = ι₀ := rfl

private lemma vertexι_one : vertexι Z 1 1 = ι₁ := rfl

/-- The vertices of a family of `2`-simplices with given faces. -/
private lemma vertexι_comp_of_faces {f g k : Z ⟶ E} (H : Homotopy f g) (J : Homotopy g k)
    {T : Z ⊗ Δ[2] ⟶ E} (h₂ : Z ◁ stdSimplex.δ 2 ≫ T = H.h) (h₀ : Z ◁ stdSimplex.δ 0 ≫ T = J.h)
    (i : Fin 3) : vertexι Z 2 i ≫ T = ![f, g, k] i := by
  match i with
  | 0 => rw [← vertexι_whiskerLeft (stdSimplex.δ 2) 0 0 (by decide), Category.assoc, h₂,
      vertexι_zero, H.h₀]; rfl
  | 1 => rw [← vertexι_whiskerLeft (stdSimplex.δ 2) 1 1 (by decide), Category.assoc, h₂,
      vertexι_one, H.h₁]; rfl
  | 2 => rw [← vertexι_whiskerLeft (stdSimplex.δ 0) 1 2 (by decide), Category.assoc, h₀,
      vertexι_one, J.h₁]; rfl

variable {π : E ⟶ Δ[1]} {f g k : Z ⟶ E}

/-- A homotopy between families over the two vertices of `Δ[1]` lies over the projection. -/
private lemma homotopy_comp (hf : f ≫ π = const (stdSimplex.obj₀Equiv.symm 0))
    (hg : g ≫ π = const (stdSimplex.obj₀Equiv.symm 1)) (H : Homotopy f g) :
    H.h ≫ π = snd _ _ := by
  refine (eq_snd_comp (β := 𝟙 _) fun i ↦ ?_).trans (Category.comp_id _)
  fin_cases i
  · exact (congrArg (· ≫ π) H.h₀).trans hf
  · exact (congrArg (· ≫ π) H.h₁).trans hg

/-- The `2`-simplex of `Δ[1]` with vertices `0`, `1` and `1`. -/
private lemma triangle_comp (hf : f ≫ π = const (stdSimplex.obj₀Equiv.symm 0))
    (hg : g ≫ π = const (stdSimplex.obj₀Equiv.symm 1))
    (hk : k ≫ π = const (stdSimplex.obj₀Equiv.symm 1)) (H : Homotopy f g) (J : Homotopy g k)
    {T : Z ⊗ Δ[2] ⟶ E} (h₂ : Z ◁ stdSimplex.δ 2 ≫ T = H.h)
    (h₀ : Z ◁ stdSimplex.δ 0 ≫ T = J.h) : T ≫ π = snd _ _ ≫ stdSimplex.σ 1 := by
  refine eq_snd_comp fun i ↦ ?_
  rw [← Category.assoc, vertexι_comp_of_faces H J h₂ h₀]
  fin_cases i
  · exact hf.trans (congrArg const (by decide))
  · exact hg.trans (congrArg const (by decide))
  · exact hk.trans (congrArg const (by decide))

/-- The projection of a triangle of families with vertices over `0`, `1` and `1`. -/
private lemma map_app_compStruct_simplex (hf : f ≫ π = const (stdSimplex.obj₀Equiv.symm 0))
    (hg : g ≫ π = const (stdSimplex.obj₀Equiv.symm 1))
    (hk : k ≫ π = const (stdSimplex.obj₀Equiv.symm 1))
    {a : ((ihom Z).obj E).Edge ((ihomObj₀Equiv _ _).symm f) ((ihomObj₀Equiv _ _).symm g)}
    {b : ((ihom Z).obj E).Edge ((ihomObj₀Equiv _ _).symm g) ((ihomObj₀Equiv _ _).symm k)}
    {d : ((ihom Z).obj E).Edge ((ihomObj₀Equiv _ _).symm f) ((ihomObj₀Equiv _ _).symm k)}
    (c : Edge.CompStruct a b d) :
    ((ihom Z).map π).app _ c.simplex =
      (ihomObjEquiv Z _).symm (snd _ _ ≫ stdSimplex.σ 1) := by
  apply (ihomObjEquiv Z _).injective
  rw [ihomObjEquiv_ihom_map_app, Equiv.apply_symm_apply]
  have hh {x y : Z ⟶ E}
      (m : ((ihom Z).obj E).Edge ((ihomObj₀Equiv _ _).symm x) ((ihomObj₀Equiv _ _).symm y)) :
      ihomObjEquiv Z E m.edge = (ihomEdgeEquiv x y m).h := by
    obtain ⟨M, rfl⟩ := (ihomEdgeEquiv x y).symm.surjective m
    rw [Equiv.apply_symm_apply, ihomEdgeEquiv_symm_apply_edge, ← ihomObjEquiv_symm_apply,
      Equiv.apply_symm_apply]
  exact triangle_comp hf hg hk (ihomEdgeEquiv f g a) (ihomEdgeEquiv g k b)
    (by rw [← ihomObjEquiv_δ, c.d₂, hh]) (by rw [← ihomObjEquiv_δ, c.d₀, hh])

/-- The faces of a family of simplices given by a simplex of the parameter space. -/
private lemma ihomObjEquiv_symm_δ {n : ℕ} (β : (Δ[n + 1] : SSet.{u}) ⟶ E) (i : Fin (n + 2)) :
    ((ihom Z).obj E).δ i ((ihomObjEquiv Z E).symm (snd _ _ ≫ β)) =
      (ihomObjEquiv Z E).symm (snd _ _ ≫ stdSimplex.δ i ≫ β) := by
  apply (ihomObjEquiv Z E).injective
  rw [ihomObjEquiv_δ, Equiv.apply_symm_apply, Equiv.apply_symm_apply, whiskerLeft_snd_assoc]

variable [Quasicategory E]

namespace Homotopy

/-- **Factorization through a family of coCartesian edges.** -/
theorem exists_homMk_comp_eq (hf : f ≫ π = const (stdSimplex.obj₀Equiv.symm 0))
    (hg : g ≫ π = const (stdSimplex.obj₀Equiv.symm 1))
    (hk : k ≫ π = const (stdSimplex.obj₀Equiv.symm 1)) (H : Homotopy f g)
    (hc : ∀ z, (H.component z).IsCoCartesian π) (N : Homotopy f k) :
    ∃ J : Homotopy g k, HomotopyCategory.homMk ((ihomEdgeEquiv f g).symm H) ≫
      HomotopyCategory.homMk ((ihomEdgeEquiv g k).symm J) =
        HomotopyCategory.homMk ((ihomEdgeEquiv f k).symm N) := by
  obtain ⟨T, h₂, h₁, -⟩ := H.exists_lift_stdSimplex_two_of_isCoCartesian (p := π) N
    (stdSimplex.σ 1)
    ((homotopy_comp hf hg H).trans (by
      rw [show stdSimplex.δ 2 ≫ stdSimplex.σ 1 = 𝟙 (Δ[1] : SSet.{u}) from
        stdSimplex.δ_comp_σ_succ (i := 1), Category.comp_id]))
    ((homotopy_comp hf hk N).trans (by
      rw [show stdSimplex.δ 1 ≫ stdSimplex.σ 1 = 𝟙 (Δ[1] : SSet.{u}) from
        stdSimplex.δ_comp_σ_self (i := 1), Category.comp_id]))
    fun z ↦ (hc z).of_edge_eq (H.component_edge z)
  let J : Homotopy g k := .mk' (Z ◁ stdSimplex.δ 0 ≫ T)
    (by
      rw [← vertexι_zero, ← Category.assoc, vertexι_whiskerLeft _ 0 1 (by decide),
        ← vertexι_whiskerLeft (stdSimplex.δ 2) 1 1 (by decide), Category.assoc, h₂,
        vertexι_one, H.h₁])
    (by
      rw [← vertexι_one, ← Category.assoc, vertexι_whiskerLeft _ 1 2 (by decide),
        ← vertexι_whiskerLeft (stdSimplex.δ 1) 1 2 (by decide), Category.assoc, h₁,
        vertexι_one, N.h₁])
  exact ⟨J, (homMk_comp_eq_iff H J N).2 ⟨T, h₂, rfl, h₁⟩⟩

/-- Horns of families of simplices whose initial edges are coCartesian can be filled. -/
private lemma exists_lift_ihom_horn_zero (H : Homotopy f g)
    (hc : ∀ z, (H.component z).IsCoCartesian π) {n : ℕ} (β : (Δ[n + 2] : SSet.{u}) ⟶ Δ[1])
    (σ₀ : (Λ[n + 2, 0] : SSet) ⟶ (ihom Z).obj E)
    (h₀ : σ₀.app _ (horn.edge (n + 2) 0 0 1 (Fin.zero_le _) (by simp)) =
      ((ihomEdgeEquiv f g).symm H).edge)
    (hσ : σ₀ ≫ (ihom Z).map π = Λ[n + 2, 0].ι ≫ yonedaEquiv.symm
      ((ihomObjEquiv Z _).symm (snd _ _ ≫ β))) :
    ∃ σ : Δ[n + 2] ⟶ (ihom Z).obj E, Λ[n + 2, 0].ι ≫ σ = σ₀ ∧
      σ ≫ (ihom Z).map π = yonedaEquiv.symm ((ihomObjEquiv Z _).symm (snd _ _ ≫ β)) := by
  have hβ : yonedaEquiv.symm ((ihomObjEquiv Z _).symm (snd _ _ ≫ β)) =
      MonoidalClosed.curry (snd _ _ ≫ β) := by
    rw [ihomObjEquiv_symm_apply, Equiv.symm_apply_apply]
  rw [hβ] at hσ ⊢
  obtain ⟨l, hl, hlp⟩ := exists_lift_tensor_horn_zero π β (MonoidalClosed.uncurry σ₀)
    (by rw [← uncurry_natural_right, hσ, uncurry_natural_left, uncurry_curry,
      whiskerLeft_snd_assoc]) fun z ↦ by
      refine (hc z).of_edge_eq ?_
      let ε : Δ[1] ⟶ (Λ[n + 2, 0] : SSet) :=
        yonedaEquiv.symm (horn.edge (n + 2) 0 0 1 (Fin.zero_le _) (by simp))
      have hε : Z ◁ ε ≫ MonoidalClosed.uncurry σ₀ = H.h := by
        rw [← uncurry_natural_left, yonedaEquiv_symm_comp, h₀, ihomEdgeEquiv_symm_apply_edge,
          Equiv.symm_apply_apply, uncurry_curry]
      rw [component_edge, Edge.mk'_edge, ← hε, lift_whiskerLeft_assoc, Category.id_comp,
        yonedaEquiv_comp]
      refine congrArg ((MonoidalClosed.uncurry σ₀).app _) (Prod.ext ?_ ?_)
      · exact (yonedaEquiv_const_one z).trans (Edge.id_edge z)
      · exact (congrArg yonedaEquiv (lift_snd (const z) ε)).trans (yonedaEquiv.apply_symm_apply _)
  refine ⟨MonoidalClosed.curry l, ?_, ?_⟩
  · rw [← curry_natural_left, hl, curry_uncurry]
  · rw [← curry_natural_right, hlp]

/-- **Uniqueness of the factorization through a family of coCartesian edges.** -/
theorem homMk_eq_of_comp_eq (hf : f ≫ π = const (stdSimplex.obj₀Equiv.symm 0))
    (hg : g ≫ π = const (stdSimplex.obj₀Equiv.symm 1))
    (hk : k ≫ π = const (stdSimplex.obj₀Equiv.symm 1)) (H : Homotopy f g)
    (hc : ∀ z, (H.component z).IsCoCartesian π) {J J' : Homotopy g k}
    (h : HomotopyCategory.homMk ((ihomEdgeEquiv f g).symm H) ≫
      HomotopyCategory.homMk ((ihomEdgeEquiv g k).symm J) =
        HomotopyCategory.homMk ((ihomEdgeEquiv f g).symm H) ≫
          HomotopyCategory.homMk ((ihomEdgeEquiv g k).symm J')) :
    HomotopyCategory.homMk ((ihomEdgeEquiv g k).symm J) =
      HomotopyCategory.homMk ((ihomEdgeEquiv g k).symm J') := by
  obtain ⟨e, he⟩ := HomotopyCategory.homMk_surjective
    (HomotopyCategory.homMk ((ihomEdgeEquiv f g).symm H) ≫
      HomotopyCategory.homMk ((ihomEdgeEquiv g k).symm J))
  obtain ⟨c⟩ := (HomotopyCategory.homMk_comp_homMk_eq_iff _ _ _).1 he.symm
  obtain ⟨c'⟩ := (HomotopyCategory.homMk_comp_homMk_eq_iff _ _ _).1 (h.symm.trans he.symm)
  let β : (Δ[3] : SSet.{u}) ⟶ Δ[1] := stdSimplex.σ 1 ≫ stdSimplex.σ 1
  let τ := (ihomObjEquiv Z _).symm (snd Z _ ≫ β)
  have hτ {i : Fin 4} (h : stdSimplex.δ i ≫ β = stdSimplex.σ 1) : ((ihom Z).obj Δ[1]).δ i τ =
      (ihomObjEquiv Z _).symm (snd _ _ ≫ stdSimplex.σ 1) := by
    rw [ihomObjEquiv_symm_δ, h]
  obtain ⟨d, -⟩ := Edge.exists_compStruct_of_exists_lift_horn_three_zero ((ihom Z).map π) τ
    c (Edge.CompStruct.compId e) c'
    ((hτ (by decide)).trans (map_app_compStruct_simplex hf hk hk _).symm)
    ((hτ (by decide)).trans (map_app_compStruct_simplex hf hg hk _).symm)
    ((hτ (by decide)).trans (map_app_compStruct_simplex hf hg hk _).symm)
    fun σ₀ h₀ hσ ↦ exists_lift_ihom_horn_zero H hc _ σ₀ h₀ hσ
  refine .trans ?_ ((HomotopyCategory.homMk_comp_homMk_eq_iff _ _ _).2 ⟨d⟩)
  rw [HomotopyCategory.homMk_id, Category.comp_id]

/-! ### Cartesian edges -/

/-- Composition of natural transformations is reversed on passing to opposites. -/
private lemma homMk_op_comp_iff {f g k : Z ⟶ E}
    (H : Homotopy f g) (J : Homotopy g k) (N : Homotopy f k) :
    HomotopyCategory.homMk ((ihomEdgeEquiv _ _).symm J.op) ≫
      HomotopyCategory.homMk ((ihomEdgeEquiv _ _).symm H.op) =
        HomotopyCategory.homMk ((ihomEdgeEquiv _ _).symm N.op) ↔
    HomotopyCategory.homMk ((ihomEdgeEquiv f g).symm H) ≫
      HomotopyCategory.homMk ((ihomEdgeEquiv g k).symm J) =
        HomotopyCategory.homMk ((ihomEdgeEquiv f k).symm N) := by
  rw [homMk_comp_eq_iff, homMk_comp_eq_iff]
  exact ⟨exists_triangle_of_op H J N, exists_triangle_op H J N⟩

/-- Homotopies define the same natural transformation if their opposites do. -/
private lemma homMk_eq_of_op {f g : Z ⟶ E} {J J' : Homotopy f g}
    (h : HomotopyCategory.homMk ((ihomEdgeEquiv _ _).symm J.op) =
      HomotopyCategory.homMk ((ihomEdgeEquiv _ _).symm J'.op)) :
    HomotopyCategory.homMk ((ihomEdgeEquiv f g).symm J) =
      HomotopyCategory.homMk ((ihomEdgeEquiv f g).symm J') := by
  let I := ihomEdgeEquiv f f (Edge.id _)
  have hI : HomotopyCategory.homMk ((ihomEdgeEquiv f f).symm I) = 𝟙 _ := by
    rw [Equiv.symm_apply_apply, HomotopyCategory.homMk_id]
  have h₁ := (homMk_op_comp_iff I J J).2 (by rw [hI, Category.id_comp])
  have h₂ := (homMk_op_comp_iff I J J').1 (h₁.trans h)
  rwa [hI, Category.id_comp] at h₂

variable {l : Z ⟶ E}

omit [Quasicategory E] in
private lemma op_comp_opIso {f : Z ⟶ E} {i : Fin 2}
    (hf : f ≫ π = const (stdSimplex.obj₀Equiv.symm i)) :
    opFunctor.map f ≫ opFunctor.map π ≫ (stdSimplex.opIso ⦋1⦌).hom =
      const (stdSimplex.obj₀Equiv.symm i.rev) := by
  rw [← Functor.map_comp_assoc, hf]
  exact stdSimplex.opFunctor_map_const_comp_opIso_hom i

omit [Quasicategory E] in
private lemma isCoCartesian_component_op {f g : Z ⟶ E} (H : Homotopy f g)
    (hc : ∀ z, (H.component z).IsCartesian π) (z : Z.op _⦋0⦌) :
    (H.op.component z).IsCoCartesian (opFunctor.map π ≫ (stdSimplex.opIso ⦋1⦌).hom) := by
  refine .comp ?_ (Edge.isCoCartesian_of_isIso _ _)
  rw [component_op]
  exact ((Edge.isCartesian_iff_isCoCartesian_opEquiv _ _).1 (hc _)).of_edge_eq
    ((Edge.opEquiv_edge _).trans (Edge.op_edge _).symm)

/-- **Factorization through a family of Cartesian edges.** Let `H : f ⟶ g` be a natural
transformation from a functor `f` with values in the fibre over `0` to a functor `g` with values in
the fibre over `1`, with Cartesian components. Then every natural transformation to `g` from a
functor `l` with values in the fibre over `0` factors through `H`. -/
theorem exists_homMk_comp_eq_of_isCartesian (hf : f ≫ π = const (stdSimplex.obj₀Equiv.symm 0))
    (hg : g ≫ π = const (stdSimplex.obj₀Equiv.symm 1))
    (hl : l ≫ π = const (stdSimplex.obj₀Equiv.symm 0)) (H : Homotopy f g)
    (hc : ∀ z, (H.component z).IsCartesian π) (N : Homotopy l g) :
    ∃ J : Homotopy l f, HomotopyCategory.homMk ((ihomEdgeEquiv l f).symm J) ≫
      HomotopyCategory.homMk ((ihomEdgeEquiv f g).symm H) =
        HomotopyCategory.homMk ((ihomEdgeEquiv l g).symm N) := by
  obtain ⟨J, hJ⟩ := exists_homMk_comp_eq (op_comp_opIso hg) (op_comp_opIso hf) (op_comp_opIso hl)
    H.op (isCoCartesian_component_op H hc) N.op
  obtain ⟨J, rfl⟩ := op_surjective J
  exact ⟨J, (homMk_op_comp_iff J H N).1 hJ⟩

/-- **Uniqueness of the factorization through a family of Cartesian edges.** The natural
transformation in `SSet.Homotopy.exists_homMk_comp_eq_of_isCartesian` is unique. -/
theorem homMk_eq_of_comp_eq_of_isCartesian
    (hf : f ≫ π = const (stdSimplex.obj₀Equiv.symm 0))
    (hg : g ≫ π = const (stdSimplex.obj₀Equiv.symm 1))
    (hl : l ≫ π = const (stdSimplex.obj₀Equiv.symm 0)) (H : Homotopy f g)
    (hc : ∀ z, (H.component z).IsCartesian π) {J J' : Homotopy l f}
    (h : HomotopyCategory.homMk ((ihomEdgeEquiv l f).symm J) ≫
      HomotopyCategory.homMk ((ihomEdgeEquiv f g).symm H) =
        HomotopyCategory.homMk ((ihomEdgeEquiv l f).symm J') ≫
          HomotopyCategory.homMk ((ihomEdgeEquiv f g).symm H)) :
    HomotopyCategory.homMk ((ihomEdgeEquiv l f).symm J) =
      HomotopyCategory.homMk ((ihomEdgeEquiv l f).symm J') := by
  obtain ⟨e, he⟩ := HomotopyCategory.homMk_surjective
    (HomotopyCategory.homMk ((ihomEdgeEquiv l f).symm J) ≫
      HomotopyCategory.homMk ((ihomEdgeEquiv f g).symm H))
  obtain ⟨N, rfl⟩ := (ihomEdgeEquiv l g).symm.surjective e
  exact homMk_eq_of_op (homMk_eq_of_comp_eq (op_comp_opIso hg) (op_comp_opIso hf)
    (op_comp_opIso hl) H.op (isCoCartesian_component_op H hc)
    (((homMk_op_comp_iff J H N).2 he.symm).trans
      ((homMk_op_comp_iff J' H N).2 (h.symm.trans he.symm)).symm))

/-! ### Homotopies in a fibre -/

variable {F : SSet.{u}} {i : F ⟶ E} {v : Fin 2} {f' g' : Z ⟶ F}

omit [Quasicategory E] in
/-- A homotopy in `E` between functors with values in the fibre `F` over a vertex is a homotopy
in `F`. -/
theorem exists_postcomp_eq (hi : i ≫ π = const (stdSimplex.obj₀Equiv.symm v))
    (hl : ∀ {W : SSet.{u}} (T : W ⟶ E), T ≫ π = const (stdSimplex.obj₀Equiv.symm v) →
      ∃ T' : W ⟶ F, T' ≫ i = T) [Mono i]
    (N : Homotopy (f' ≫ i) (g' ≫ i)) : ∃ J : Homotopy f' g', J.postcomp i = N := by
  have hN : N.h ≫ π = const (stdSimplex.obj₀Equiv.symm v) := by
    refine (eq_snd_comp (β := const (stdSimplex.obj₀Equiv.symm v)) fun j ↦ ?_).trans (by simp)
    fin_cases j
    · refine (N.h₀_assoc π).trans ?_
      rw [Category.assoc, hi]
      simp [const_app, SimplexCategory.const_eq_id]
    · refine (N.h₁_assoc π).trans ?_
      rw [Category.assoc, hi]
      simp [const_app, SimplexCategory.const_eq_id]
  obtain ⟨h, hh⟩ := hl N.h hN
  refine ⟨.mk' h ?_ ?_, ?_⟩
  · rw [← cancel_mono i, Category.assoc, hh, N.h₀]
  · rw [← cancel_mono i, Category.assoc, hh, N.h₁]
  · apply RelativeMorphism.Homotopy.ext
    rw [postcomp_h, mk'_h, hh]

/-- Homotopies in the fibre `F` over a vertex which define the same natural transformation of
functors to `E` define the same natural transformation of functors to `F`. -/
theorem homMk_eq_of_postcomp [Quasicategory F]
    (hi : i ≫ π = const (stdSimplex.obj₀Equiv.symm v))
    (hl : ∀ {W : SSet.{u}} (T : W ⟶ E), T ≫ π = const (stdSimplex.obj₀Equiv.symm v) →
      ∃ T' : W ⟶ F, T' ≫ i = T) [Mono i] {J J' : Homotopy f' g'}
    (h : HomotopyCategory.homMk ((ihomEdgeEquiv _ _).symm (J.postcomp i)) =
      HomotopyCategory.homMk ((ihomEdgeEquiv _ _).symm (J'.postcomp i))) :
    HomotopyCategory.homMk ((ihomEdgeEquiv f' g').symm J) =
      HomotopyCategory.homMk ((ihomEdgeEquiv f' g').symm J') := by
  let I := ihomEdgeEquiv f' f' (Edge.id _)
  have hI : HomotopyCategory.homMk ((ihomEdgeEquiv f' f').symm I) = 𝟙 _ := by
    rw [Equiv.symm_apply_apply, HomotopyCategory.homMk_id]
  have hI' : HomotopyCategory.homMk ((ihomEdgeEquiv _ _).symm (I.postcomp i)) = 𝟙 _ := by
    have : I.postcomp i = ihomEdgeEquiv (f' ≫ i) (f' ≫ i) (Edge.id _) := by
      apply RelativeMorphism.Homotopy.ext
      rw [postcomp_h, ihomEdgeEquiv_id_h, ihomEdgeEquiv_id_h, Category.assoc]
    rw [this, Equiv.symm_apply_apply, HomotopyCategory.homMk_id]
  obtain ⟨T, h₂, h₀, h₁⟩ := (homMk_comp_eq_iff (I.postcomp i) (J.postcomp i) (J'.postcomp i)).1
    (by rw [hI', Category.id_comp, h])
  have hT : T ≫ π = const (stdSimplex.obj₀Equiv.symm v) := by
    refine (eq_snd_comp (β := const (stdSimplex.obj₀Equiv.symm v)) fun j ↦ ?_).trans (by simp)
    rw [← Category.assoc, vertexι_comp_of_faces _ _ h₂ h₀]
    fin_cases j <;> refine (Category.assoc _ _ _).trans ?_ <;>
      simp [hi, const_app, SimplexCategory.const_eq_id]
  obtain ⟨T', rfl⟩ := hl T hT
  have := (homMk_comp_eq_iff I J J').2 ⟨T', by rw [← cancel_mono i, Category.assoc, h₂, postcomp_h],
    by rw [← cancel_mono i, Category.assoc, h₀, postcomp_h],
    by rw [← cancel_mono i, Category.assoc, h₁, postcomp_h]⟩
  rwa [hI, Category.id_comp] at this

end Homotopy

end SSet
