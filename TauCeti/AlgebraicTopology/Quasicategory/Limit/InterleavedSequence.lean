/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.Limit.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.InfiniteSpine
import TauCeti.AlgebraicTopology.Quasicategory.InnerFibration
import TauCeti.AlgebraicTopology.Quasicategory.InitialVertex
import TauCeti.AlgebraicTopology.Quasicategory.Slice
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.Faces
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.Join
import TauCeti.AlgebraicTopology.SimplicialSet.Join.StdSimplex

/-!
# Colimits of interleaved sequences

Let `x₀ ⟶ x₁ ⟶ x₂ ⟶ ⋯` be a sequence in a quasicategory `X`, given by a map from the infinite
spine, such that the `n`-th edge is a composite `xₙ ⟶ qₙ ⟶ xₙ₊₁`. Then the sequence has the same
colimits as the sequence `q₀ ⟶ q₁ ⟶ ⋯` with edges composites `qₙ ⟶ xₙ₊₁ ⟶ qₙ₊₁`, since both have
the colimits of the interleaved sequence `x₀ ⟶ q₀ ⟶ x₁ ⟶ q₁ ⟶ ⋯`. In particular a class of objects
of `X` which is closed under colimits of sequences contains the colimit of `(xₙ)` if it contains
all `qₙ` (`SSet.infiniteSpine.exists_isColimit_of_factorization`).

## References

* J. Lurie, *Higher Topos Theory*, §4.1.1.
-/

public section

universe u

open CategoryTheory Limits MorphismProperty Opposite Simplicial

namespace SSet

namespace coslice

variable {K L X : SSet.{u}} [Quasicategory X]

/-- Restriction along a right anodyne map does not change the vertices of colimit cocones. -/
lemma exists_isColimit_π_iff_of_rightAnodyneExtensions {j : K ⟶ L}
    (hj : rightAnodyneExtensions j) {q : L ⟶ X} {p : K ⟶ X} (h : j ≫ q = p) (x : X _⦋0⦌) :
    (∃ c, IsColimit p c ∧ (π p).app _ c = x) ↔ ∃ c, IsColimit q c ∧ (π q).app _ c = x := by
  subst h
  have hr := rlp_map_of_rightAnodyneExtensions q hj
  have hπ (c : (coslice q) _⦋0⦌) : (π (j ≫ q)).app _
      ((map j (𝟙 X) (by rw [Category.comp_id])).app _ c) = (π q).app _ c := by
    rw [← NatTrans.comp_app_apply, map_π, Category.comp_id]
  constructor
  · rintro ⟨c, hc, rfl⟩
    have := isSplitEpi_of_rlp_monomorphisms hr
    obtain ⟨c, rfl⟩ := surjective_of_epi
      ((map j (𝟙 X) (by rw [Category.comp_id]) : coslice q ⟶ coslice (j ≫ q)).app (op ⦋0⦌)) c
    exact ⟨c, (isColimit_iff _).2 ((isInitialVertex_app_iff_of_rlp_monomorphisms hr c).1
      ((isColimit_iff _).1 hc)), (hπ c).symm⟩
  · rintro ⟨c, hc, rfl⟩
    exact ⟨_, (isColimit_iff _).2 ((isInitialVertex_app_iff_of_rlp_monomorphisms hr c).2
      ((isColimit_iff _).1 hc)), hπ c⟩

end coslice

namespace infiniteSpine

/-- The edge `Δ[0] ⋆ Δ[0]` as a face of the triangle. -/
private noncomputable def face (i : Fin 3) : join (Δ[0] : SSet.{u}) Δ[0] ⟶ Δ[2] :=
  (join.coneIso 0).hom ≫ stdSimplex.δ i

private lemma inl_coneIso_hom : join.inl (Δ[0] : SSet.{u}) Δ[0] ≫
    (join.coneIso 0).hom = stdSimplex.δ (1 : Fin 2) := by
  rw [join.inl_comp_coneIso_hom, CosimplicialObject.δ, SimplexCategory.δ_one_eq_const]

private lemma inr_coneIso_hom : join.inr (Δ[0] : SSet.{u}) Δ[0] ≫
    (join.coneIso 0).hom = stdSimplex.δ (0 : Fin 2) := join.inr_comp_coneIso_hom

private lemma inl_face_two : join.inl _ _ ≫ face.{u} 2 = join.inl _ _ ≫ face 1 := by
  rw [face, face, ← Category.assoc, ← Category.assoc, inl_coneIso_hom]
  exact (stdSimplex.{u}.δ_comp_δ_self (i := (1 : Fin 2))).symm

private lemma inr_face_two : join.inr _ _ ≫ face.{u} 2 = join.inl _ _ ≫ face 0 := by
  rw [face, face, ← Category.assoc, ← Category.assoc, inl_coneIso_hom, inr_coneIso_hom]
  exact stdSimplex.{u}.δ_comp_δ (i := (0 : Fin 2)) (j := (1 : Fin 2)) (by decide)

private lemma inr_face_zero : join.inr _ _ ≫ face.{u} 0 = join.inr _ _ ≫ face 1 := by
  rw [face, face, ← Category.assoc, ← Category.assoc, inr_coneIso_hom]
  exact stdSimplex.{u}.δ_comp_δ_self (i := (0 : Fin 2))

/-- An inner fibration lifts a triangle with two given edges. -/
private lemma exists_lift_triangle {E B : SSet.{u}} (p : E ⟶ B) [InnerFibration p]
    (f g : join (Δ[0] : SSet.{u}) Δ[0] ⟶ E) (hfg : join.inr _ _ ≫ f = join.inl _ _ ≫ g)
    (t : Δ[2] ⟶ B) (hf : f ≫ p = face 2 ≫ t) (hg : g ≫ p = face 0 ≫ t) :
    ∃ s : Δ[2] ⟶ E, s ≫ p = t ∧ face 2 ≫ s = f ∧ face 0 ≫ s = g := by
  let ε := join.coneIso.{u} 0
  obtain ⟨σ₀, hσ₂, hσ₀⟩ := horn₂₁.isPushout.exists_desc (ε.inv ≫ f) (ε.inv ≫ g) (by
    rw [← inr_coneIso_hom, ← inl_coneIso_hom]
    simpa [ε] using hfg)
  have hf' : (ε.inv ≫ f) ≫ p = stdSimplex.δ 2 ≫ t := by simp [ε, hf, face]
  have hg' : (ε.inv ≫ g) ≫ p = stdSimplex.δ 0 ≫ t := by simp [ε, hg, face]
  have sq : CommSq σ₀ Λ[2, 1].ι p t := ⟨by
    apply horn₂₁.isPushout.hom_ext
    · rw [reassoc_of% hσ₂, horn.ι_ι_assoc, ← hf', Category.assoc]
    · rw [reassoc_of% hσ₀, horn.ι_ι_assoc, ← hg', Category.assoc]⟩
  have := mem_innerFibrations p _
    (horn_ι_mem_innerHornInclusions (n := 2) (i := 1) (by decide) (by decide))
  refine ⟨sq.lift, sq.fac_right, ?_, ?_⟩
  · rw [face, ← horn.ι_ι 1 2 (by decide), Category.assoc, Category.assoc, sq.fac_left, hσ₂]
    simp [ε]
  · rw [face, ← horn.ι_ι 1 0 (by decide), Category.assoc, Category.assoc, sq.fac_left, hσ₀]
    simp [ε]

variable {X : SSet.{u}}

private lemma hom_ext_of_parity {f g : infiniteSpine.{u} ⟶ X}
    (h : ∀ n, edge (2 * n) ≫ f = edge (2 * n) ≫ g)
    (h' : ∀ n, edge (2 * n + 1) ≫ f = edge (2 * n + 1) ≫ g) : f = g :=
  hom_ext fun n ↦ by
    obtain ⟨m, rfl | rfl⟩ := n.even_or_odd'
    exacts [h m, h' m]

/-- The interleaved sequence of a sequence of triangles, each starting where the previous one
ends. -/
private lemma exists_interleaved (t : ℕ → (Δ[2] ⟶ X))
    (ht : ∀ n, join.inr _ _ ≫ face 1 ≫ t n = join.inl _ _ ≫ face 1 ≫ t (n + 1)) :
    ∃ z : infiniteSpine.{u} ⟶ X, (∀ n, edge (2 * n) ≫ z = face 2 ≫ t n) ∧
      ∀ n, edge (2 * n + 1) ≫ z = face 0 ≫ t n := by
  let f (n : ℕ) : join (Δ[0] : SSet.{u}) Δ[0] ⟶ X :=
    if n % 2 = 0 then face 2 ≫ t (n / 2) else face 0 ≫ t (n / 2)
  have h₀ (n : ℕ) : f (2 * n) = face 2 ≫ t n := by simp [f]
  have h₁ (n : ℕ) : f (2 * n + 1) = face 0 ≫ t n := by
    have : (2 * n + 1) / 2 = n := by omega
    simp [f, this]
  refine ⟨desc f fun n ↦ ?_, fun n ↦ by rw [edge_desc, h₀], fun n ↦ by rw [edge_desc, h₁]⟩
  obtain ⟨m, rfl | rfl⟩ := n.even_or_odd'
  · rw [h₀, h₁, ← Category.assoc, inr_face_two, Category.assoc]
  · rw [h₁, show 2 * m + 1 + 1 = 2 * (m + 1) by omega, h₀, ← Category.assoc, inr_face_zero,
      Category.assoc, ht, ← Category.assoc, ← inl_face_two, Category.assoc]

/-- The infinite spine with a triangle attached to each edge. -/
private noncomputable def triangles : SSet.{u} :=
  pushout (Sigma.desc edge.{u}) (Limits.Sigma.map fun _ : ℕ ↦ face.{u} 1)

/-- The long edges of the triangles. -/
private noncomputable def long : infiniteSpine.{u} ⟶ triangles := pushout.inl _ _

/-- The attached triangles. -/
private noncomputable def triangle (n : ℕ) : (Δ[2] : SSet.{u}) ⟶ triangles :=
  Sigma.ι (fun _ : ℕ ↦ (Δ[2] : SSet.{u})) n ≫ pushout.inr _ _

private lemma edge_long (n : ℕ) : edge n ≫ long.{u} = face 1 ≫ triangle n := by
  have h := Sigma.ι (fun _ : ℕ ↦ join (Δ[0] : SSet.{u}) Δ[0]) n ≫=
    pushout.condition (f := Sigma.desc edge.{u}) (g := Limits.Sigma.map fun _ : ℕ ↦ face.{u} 1)
  have h' : edge n ≫ pushout.inl (Sigma.desc edge.{u}) (Limits.Sigma.map fun _ : ℕ ↦ face.{u} 1) =
      face 1 ≫ Sigma.ι (fun _ : ℕ ↦ (Δ[2] : SSet.{u})) n ≫ pushout.inr _ _ := by
    simpa using h
  exact h'

private lemma triangles_hom_ext {f g : triangles.{u} ⟶ X} (h : long ≫ f = long ≫ g)
    (h' : ∀ n, triangle n ≫ f = triangle n ≫ g) : f = g :=
  pushout.hom_ext h (Sigma.hom_ext _ _ fun n ↦
    (Category.assoc _ _ _).symm.trans ((h' n).trans (Category.assoc _ _ _)))

private lemma exists_desc_triangles (a : infiniteSpine.{u} ⟶ X) (t : ℕ → (Δ[2] ⟶ X))
    (h : ∀ n, edge n ≫ a = face 1 ≫ t n) :
    ∃ f : triangles.{u} ⟶ X, long ≫ f = a ∧ ∀ n, triangle n ≫ f = t n :=
  ⟨pushout.desc a (Sigma.desc t) (Sigma.hom_ext _ _ fun n ↦ by simpa using h n),
    pushout.inl_desc _ _ _, fun n ↦ (Category.assoc _ _ _).trans
      ((congrArg _ (pushout.inr_desc _ _ _)).trans (Sigma.ι_comp_desc _ _))⟩

private lemma rightAnodyneExtensions_long : rightAnodyneExtensions long.{u} := by
  rw [rightAnodyneExtensions_eq_llp]
  intro E B p hp
  have : RightFibration p := ⟨hp⟩
  refine ⟨fun {x b} sq ↦ ?_⟩
  have h (n : ℕ) : ∃ s : Δ[2] ⟶ E, face 1 ≫ s = edge n ≫ x ∧ s ≫ p = triangle n ≫ b := by
    have := (show rightAnodyneExtensions (face.{u} 1) from
      (rightAnodyneExtensions.cancel_left_of_respectsIso _ _).2
        rightAnodyneExtensions.δ_two_one).hasLiftingProperty p
    have sq : CommSq (edge n ≫ x) (face 1) p (triangle n ≫ b) := ⟨by
      rw [Category.assoc, sq.w, ← Category.assoc, edge_long, Category.assoc]⟩
    exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩
  choose s hs hs' using h
  obtain ⟨f, hf, hf'⟩ := exists_desc_triangles x s fun n ↦ (hs n).symm
  exact ⟨⟨f, hf, triangles_hom_ext (by rw [← Category.assoc, hf, sq.w]) fun n ↦ by
    rw [← Category.assoc, hf', hs']⟩⟩

private lemma rightAnodyneExtensions_interleaved {z : infiniteSpine.{u} ⟶ triangles}
    (h₀ : ∀ n, edge (2 * n) ≫ z = face 2 ≫ triangle n)
    (h₁ : ∀ n, edge (2 * n + 1) ≫ z = face 0 ≫ triangle n) : rightAnodyneExtensions z := by
  rw [rightAnodyneExtensions_eq_llp]
  intro E B p hp
  have : RightFibration p := ⟨hp⟩
  refine ⟨fun {x b} sq ↦ ?_⟩
  choose s hs hs₂ hs₀ using fun n ↦ exists_lift_triangle p (edge (2 * n) ≫ x)
    (edge (2 * n + 1) ≫ x) (inr_edge_assoc _ _) (triangle n ≫ b)
    (by rw [Category.assoc, sq.w, ← Category.assoc, h₀, Category.assoc])
    (by rw [Category.assoc, sq.w, ← Category.assoc, h₁, Category.assoc])
  have hc (n : ℕ) : join.inr _ _ ≫ face 1 ≫ s n = join.inl _ _ ≫ face 1 ≫ s (n + 1) := by
    rw [← Category.assoc, ← inr_face_zero, Category.assoc, hs₀, inr_edge_assoc,
      ← Category.assoc (join.inl _ _) (face 1), ← inl_face_two, Category.assoc, hs₂]
    rfl
  obtain ⟨f, -, hf'⟩ := exists_desc_triangles (desc (fun n ↦ face 1 ≫ s n) hc) s fun n ↦ by
    rw [edge_desc]
  refine ⟨⟨f, hom_ext_of_parity (fun n ↦ ?_) fun n ↦ ?_, triangles_hom_ext
    (hom_ext fun n ↦ ?_) fun n ↦ by rw [← Category.assoc, hf', hs]⟩⟩
  · rw [← Category.assoc, h₀, Category.assoc, hf', hs₂]
  · rw [← Category.assoc, h₁, Category.assoc, hf', hs₀]
  · rw [← Category.assoc, ← Category.assoc, edge_long, Category.assoc (face 1), hf', Category.assoc,
      hs, ← Category.assoc, ← Category.assoc, edge_long]

/-- The sequence without its first edge. -/
noncomputable def tail : infiniteSpine.{u} ⟶ infiniteSpine :=
  desc (fun n ↦ edge (n + 1)) fun n ↦ inr_edge (n + 1)

lemma edge_tail (n : ℕ) : edge.{u} n ≫ tail = edge (n + 1) :=
  edge_desc _ _ _

/-- The inclusion of the sequence without its first edge is right anodyne. -/
lemma rightAnodyneExtensions_tail : rightAnodyneExtensions tail.{u} := by
  rw [rightAnodyneExtensions_eq_llp]
  intro E B p hp
  have : RightFibration p := ⟨hp⟩
  refine ⟨fun {x b} sq ↦ ?_⟩
  have hx (n : ℕ) : (edge n ≫ x) ≫ p = edge (n + 1) ≫ b := by
    rw [Category.assoc, sq.w, tail, edge_desc_assoc]
  have := (join.rightAnodyneExtensions_inr (Δ[0] : SSet.{u})).hasLiftingProperty p
  have sq' : CommSq (join.inl _ _ ≫ edge 0 ≫ x) (join.inr _ _) p (edge 0 ≫ b) := ⟨by
    rw [Category.assoc, hx, ← inr_edge_assoc]⟩
  let f (n : ℕ) : join (Δ[0] : SSet.{u}) Δ[0] ⟶ E := Nat.casesOn n sq'.lift fun n ↦ edge n ≫ x
  have hf (n : ℕ) : join.inr _ _ ≫ f n = join.inl _ _ ≫ f (n + 1) := by
    cases n with
    | zero => exact sq'.fac_left
    | succ n => exact inr_edge_assoc _ _
  refine ⟨⟨desc f hf, hom_ext fun n ↦ ?_, hom_ext fun n ↦ ?_⟩⟩
  · rw [tail, edge_desc_assoc, edge_desc]
  · rw [edge_desc_assoc]
    cases n with
    | zero => exact sq'.fac_right
    | succ n => exact hx n

/-- **Colimits of interleaved sequences.** Let `t n : xₙ ⟶ qₙ ⟶ xₙ₊₁` and `t' n : qₙ ⟶ xₙ₊₁ ⟶ qₙ₊₁`
be triangles in a quasicategory, such that the second edge of `t n` is the first edge of `t' n` and
the second edge of `t' n` is the first edge of `t (n + 1)`. The sequences `a` and `b` of their long
edges have the same colimits. -/
theorem exists_isColimit_π_iff_of_triangles [Quasicategory X] {a b : infiniteSpine.{u} ⟶ X}
    {t t' : ℕ → (Δ[2] ⟶ X)} (ha : ∀ n, edge n ≫ a = (join.coneIso 0).hom ≫ stdSimplex.δ 1 ≫ t n)
    (hb : ∀ n, edge n ≫ b = (join.coneIso 0).hom ≫ stdSimplex.δ 1 ≫ t' n)
    (h : ∀ n, stdSimplex.δ 0 ≫ t n = stdSimplex.δ 2 ≫ t' n)
    (h' : ∀ n, stdSimplex.δ 0 ≫ t' n = stdSimplex.δ 2 ≫ t (n + 1)) (x : X _⦋0⦌) :
    (∃ c, coslice.IsColimit a c ∧ (coslice.π a).app _ c = x) ↔
      ∃ c, coslice.IsColimit b c ∧ (coslice.π b).app _ c = x := by
  have key {a : infiniteSpine.{u} ⟶ X} {t : ℕ → (Δ[2] ⟶ X)}
      (ha : ∀ n, edge n ≫ a = (join.coneIso 0).hom ≫ stdSimplex.δ 1 ≫ t n) :
      ∃ z : infiniteSpine.{u} ⟶ X, (∀ n, edge (2 * n) ≫ z = face 2 ≫ t n) ∧
        (∀ n, edge (2 * n + 1) ≫ z = face 0 ≫ t n) ∧
        ((∃ c, coslice.IsColimit a c ∧ (coslice.π a).app _ c = x) ↔
          ∃ c, coslice.IsColimit z c ∧ (coslice.π z).app _ c = x) := by
    replace ha (n : ℕ) : edge n ≫ a = face 1 ≫ t n := by rw [ha, face, Category.assoc]
    obtain ⟨f, hf, hf'⟩ := exists_desc_triangles a t ha
    obtain ⟨z, h₀, h₁⟩ := exists_interleaved triangle.{u} fun n ↦ by
      rw [← edge_long, ← edge_long, inr_edge_assoc]
    refine ⟨z ≫ f, fun n ↦ ?_, fun n ↦ ?_, ?_⟩
    · rw [← Category.assoc, h₀, Category.assoc, hf']
    · rw [← Category.assoc, h₁, Category.assoc, hf']
    · rw [coslice.exists_isColimit_π_iff_of_rightAnodyneExtensions rightAnodyneExtensions_long hf,
        coslice.exists_isColimit_π_iff_of_rightAnodyneExtensions
          (rightAnodyneExtensions_interleaved h₀ h₁) rfl]
  obtain ⟨z, hz₀, hz₁, hz⟩ := key ha
  obtain ⟨z', hz₀', hz₁', hz'⟩ := key hb
  rw [hz, hz', ← coslice.exists_isColimit_π_iff_of_rightAnodyneExtensions
    rightAnodyneExtensions_tail (q := z) (p := z')]
  refine hom_ext_of_parity (fun n ↦ ?_) fun n ↦ ?_
  · rw [tail, edge_desc_assoc, hz₁, hz₀', face, face, Category.assoc, Category.assoc, h]
  · rw [tail, edge_desc_assoc, hz₁', show 2 * n + 1 + 1 = 2 * (n + 1) by omega, hz₀, face, face,
      Category.assoc, Category.assoc, h']

/-- The map out of the infinite spine given by a sequence of composable edges. -/
noncomputable def ofEdges {x : ℕ → X _⦋0⦌} (e : ∀ n, Edge (x n) (x (n + 1))) :
    infiniteSpine.{u} ⟶ X :=
  desc (fun n ↦ (join.coneIso 0).hom ≫ yonedaEquiv.symm (e n).edge) fun n ↦ by
    rw [← Category.assoc, ← Category.assoc, inl_coneIso_hom, inr_coneIso_hom,
      stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm, (e n).tgt_eq,
      (e (n + 1)).src_eq]

lemma edge_ofEdges {x : ℕ → X _⦋0⦌} (e : ∀ n, Edge (x n) (x (n + 1))) (n : ℕ) :
    edge n ≫ ofEdges e = (join.coneIso 0).hom ≫ yonedaEquiv.symm (e n).edge :=
  edge_desc _ _ _

/-- The image of a sequence of edges. -/
lemma ofEdges_comp {Y : SSet.{u}} {x : ℕ → X _⦋0⦌} (e : ∀ n, Edge (x n) (x (n + 1)))
    (f : X ⟶ Y) : ofEdges e ≫ f = ofEdges fun n ↦ (e n).map f :=
  hom_ext fun n ↦ by
    rw [← Category.assoc, edge_ofEdges, edge_ofEdges, Category.assoc, yonedaEquiv_symm_comp,
      Edge.map_edge]

/-- The initial vertex of the infinite spine. -/
noncomputable def initialVertex : infiniteSpine.{u} _⦋0⦌ :=
  yonedaEquiv (join.inl _ _ ≫ edge 0)

lemma ofEdges_app_initialVertex {x : ℕ → X _⦋0⦌} (e : ∀ n, Edge (x n) (x (n + 1))) :
    (ofEdges e).app _ initialVertex = x 0 := by
  rw [initialVertex, ← yonedaEquiv_comp, Category.assoc, edge_ofEdges, ← Category.assoc,
    inl_coneIso_hom, stdSimplex.δ_comp_yonedaEquiv_symm, (e 0).src_eq, Equiv.apply_symm_apply]

/-- The vertices of the diagram given by a sequence of edges. -/
lemma exists_ofEdges_app_eq {x : ℕ → X _⦋0⦌} (e : ∀ n, Edge (x n) (x (n + 1)))
    (k : infiniteSpine.{u} _⦋0⦌) : ∃ n, (ofEdges e).app _ k = x n := by
  obtain ⟨n, y, rfl⟩ := exists_edge_app_eq k
  rw [← NatTrans.comp_app_apply, edge_ofEdges, NatTrans.comp_app_apply]
  obtain ⟨i, hi⟩ := stdSimplex.obj₀Equiv.symm.surjective ((join.coneIso 0).hom.app _ y)
  have h (j : Fin 2) (z : X _⦋0⦌) (hj : stdSimplex.δ j ≫ yonedaEquiv.symm (e n).edge =
      yonedaEquiv.symm z) (hij : stdSimplex.obj₀Equiv.symm i = yonedaEquiv (stdSimplex.δ j)) :
      (yonedaEquiv.symm (e n).edge).app _ (stdSimplex.obj₀Equiv.symm i) = z := by
    rw [hij, ← yonedaEquiv_comp, hj, Equiv.apply_symm_apply]
  rw [← hi]
  fin_cases i
  · exact ⟨n, h 1 _ (by rw [stdSimplex.δ_comp_yonedaEquiv_symm, (e n).src_eq])
      (stdSimplex.ext _ _ fun j ↦ by fin_cases j; rfl)⟩
  · exact ⟨n + 1, h 0 _ (by rw [stdSimplex.δ_comp_yonedaEquiv_symm, (e n).tgt_eq])
      (stdSimplex.ext _ _ fun j ↦ by fin_cases j; rfl)⟩

/-- **Colimits of factored sequences.** Let `e n : xₙ ⟶ xₙ₊₁` be a sequence of edges in a
quasicategory, each of which is a composite of edges `f n : xₙ ⟶ qₙ` and `g n : qₙ ⟶ xₙ₊₁`. If the
sequence has a colimit `z`, then `z` is also the colimit of a sequence with objects `qₙ`. -/
theorem exists_isColimit_of_factorization [Quasicategory X] {x q : ℕ → X _⦋0⦌}
    (e : ∀ n, Edge (x n) (x (n + 1))) (f : ∀ n, Edge (x n) (q n))
    (g : ∀ n, Edge (q n) (x (n + 1))) (h : ∀ n, Nonempty (Edge.CompStruct (f n) (g n) (e n)))
    {c : (coslice (ofEdges e)) _⦋0⦌} (hc : coslice.IsColimit _ c) :
    ∃ (e' : ∀ n, Edge (q n) (q (n + 1))) (c' : (coslice (ofEdges e')) _⦋0⦌),
      coslice.IsColimit _ c' ∧ (coslice.π _).app _ c' = (coslice.π _).app _ c := by
  let t n := (h n).some
  choose e' t' using fun n ↦ Edge.exists_compStruct (g n) (f (n + 1))
  refine ⟨e', (exists_isColimit_π_iff_of_triangles (a := ofEdges e) (b := ofEdges e')
    (t := fun n ↦ yonedaEquiv.symm (t n).simplex)
    (t' := fun n ↦ yonedaEquiv.symm (t' n).some.simplex) (fun n ↦ ?_) (fun n ↦ ?_) (fun n ↦ ?_)
    (fun n ↦ ?_) _).1 ⟨c, hc, rfl⟩⟩
  · rw [edge_ofEdges, stdSimplex.δ_comp_yonedaEquiv_symm, (t n).d₁]
  · rw [edge_ofEdges, stdSimplex.δ_comp_yonedaEquiv_symm, (t' n).some.d₁]
  · rw [stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm, (t n).d₀,
      (t' n).some.d₂]
  · rw [stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm, (t (n + 1)).d₂,
      (t' n).some.d₀]

end infiniteSpine

end SSet

end
