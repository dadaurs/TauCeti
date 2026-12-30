/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Cleavage
public import TauCeti.AlgebraicTopology.SimplicialSet.Homotopy.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.InternalHom.Family

/-!
# CoCartesian transport of families of functors along simplices

Let `q : X ⟶ B` be a map with a unital cleavage and `β : P × Z ⟶ B` a family of maps with parameters
in `Z`. A functor `G : K ⟶ X` over the restriction of `β` along a map `k : K ⟶ P` can be transported
along the arrows of `P`: for an object `v` of `K` and an arrow `s : k v ⟶ x` of `P` we obtain an
object of `X` over `β x`, the target of the coCartesian lift of `β s` starting at `G v`. This is
done in families, and depends strictly naturally on all data (`SSet.FreeExtension.transport`).

The case needed most is the following. Let `θ` be a family of simplices of `P`. Any point of the
simplex has an arrow to the last vertex, and we transport along this arrow
(`SSet.FreeExtension.sweep`). This is used to write down functors, transformations and
homotopies between transformations with the same formulas.

## Main definitions

* `SSet.FreeExtension.transport`: coCartesian transport of a family of functors.
* `SSet.FreeExtension.sweepLift`, `SSet.FreeExtension.sweep`: transport to the last vertex of a
  simplex, as a homotopy and its end.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial

namespace SSet

variable {X B K K' P Z V V' : SSet.{u}}

namespace FreeExtension

variable {q : X ⟶ B} (c : UnitalCleavage q) {β : P ⊗ Z ⟶ B} {k : K ⟶ P} {f : K ⊗ Z ⟶ B}
  (hf : f = k ▷ Z ≫ β)

/-- Let `φ : V ⟶ Fun_B(K, X)` be a family of functors over the restriction of `β` along
`k : K ⟶ P`, let `v : V ⟶ K` be a family of objects and `s : V × Δ[1] ⟶ P` a family of arrows of `P`
which starts at `k v`. This is the coCartesian lift of `β s` starting at `φ v`. -/
noncomputable def transport (v : V ⟶ K) (s : V ⊗ Δ[1] ⟶ P) (hs : ι₀ ≫ s = v ≫ k)
    (φ : V ⟶ ihomFamily q f) : V ⊗ Δ[1] ⟶ X :=
  c.lift (lift v φ ≫ ihomFamily.ev q f) (lift s (fst _ _ ≫ φ ≫ ihomFamily.π q f) ≫ β) (by
    subst hf
    rw [Category.assoc, ihomFamily.ev_comp, comp_lift_assoc, hs, lift_whiskerLeft_assoc,
      lift_whiskerRight_assoc, ι₀_fst_assoc])

variable (v : V ⟶ K) (s : V ⊗ Δ[1] ⟶ P) (hs : ι₀ ≫ s = v ≫ k) (φ : V ⟶ ihomFamily q f)

@[reassoc (attr := simp)]
lemma ι₀_transport : ι₀ ≫ transport c hf v s hs φ = lift v φ ≫ ihomFamily.ev q f :=
  c.ι₀_lift _ _ _

@[reassoc (attr := simp)]
lemma transport_comp :
    transport c hf v s hs φ ≫ q = lift s (fst _ _ ≫ φ ≫ ihomFamily.π q f) ≫ β :=
  c.lift_comp _ _ _

lemma transport_congr {s s' : V ⊗ Δ[1] ⟶ P} (hs : ι₀ ≫ s = v ≫ k) (h : s = s') :
    transport c hf v s hs φ = transport c hf v s' (h ▸ hs) φ := by
  subst h
  rfl

@[reassoc]
lemma whiskerRight_transport (w : V' ⟶ V) : w ▷ Δ[1] ≫ transport c hf v s hs φ =
    transport c hf (w ≫ v) (w ▷ Δ[1] ≫ s) (by simp [hs]) (w ≫ φ) := by
  rw [transport, c.whiskerRight_lift, transport]
  congr 1

lemma transport_const : transport c hf v (fst _ _ ≫ v ≫ k) (by simp) φ =
    fst _ _ ≫ lift v φ ≫ ihomFamily.ev q f := by
  subst hf
  rw [transport, ← c.lift_fst_comp]
  congr 1
  rw [Category.assoc, ihomFamily.ev_comp, lift_whiskerLeft_assoc, lift_whiskerRight_assoc,
    comp_lift_assoc]

lemma transport_restr {f' : K' ⊗ Z ⟶ B} (j : K' ⟶ K) (h : f' = j ▷ Z ≫ f) (v' : V ⟶ K')
    (hs' : ι₀ ≫ s = v' ≫ j ≫ k) :
    transport c (β := β) (k := j ≫ k) (by rw [h, hf, comp_whiskerRight_assoc]) v' s hs'
      (φ ≫ ihomFamily.restr q j h) = transport c hf (v' ≫ j) s (by simpa using hs') φ := by
  rw [transport, transport]
  congr 1
  · rw [← lift_whiskerRight_assoc, ← ihomFamily.whiskerLeft_restr_ev _ h, lift_whiskerLeft_assoc]
  · simp

/-- The contraction of a simplex to its last vertex is compatible with maps of simplices that
preserve the last vertex. -/
private lemma whiskerRight_contractionLast {m n : ℕ} (d : Δ[m] ⟶ (Δ[n] : SSet.{u}))
    (hd : yonedaEquiv d (Fin.last m) = Fin.last n) :
    d ▷ _ ≫ (stdSimplex.contractionLast n).h = (stdSimplex.contractionLast m).h ≫ d := by
  ext ⟨⟨l⟩⟩ ⟨σ, e⟩ j
  refine congrArg Fin.val ?_
  refine (stdSimplex.contractionLast_h_app_apply (d.app _ σ) e j).trans ?_
  refine Eq.trans ?_ ((stdSimplex.hom_app_apply d _ j).trans (congrArg (yonedaEquiv d)
    (stdSimplex.contractionLast_h_app_apply σ e j))).symm
  rw [stdSimplex.hom_app_apply]
  split_ifs <;> simp [hd]

private lemma whiskerRight_const_contraction (V : SSet.{u}) (n : ℕ) :
    (const (stdSimplex.obj₀Equiv.symm (Fin.last n)) : V ⟶ Δ[n]) ▷ _ ≫
      (stdSimplex.contractionLast n).h = const (stdSimplex.obj₀Equiv.symm (Fin.last n)) := by
  have h : (const (stdSimplex.obj₀Equiv.symm (Fin.last n)) : V ⟶ Δ[n]) ▷ Δ[1] =
      lift (const (stdSimplex.obj₀Equiv.symm (Fin.last n))) (snd _ _) := by
    ext1 <;> simp
  rw [h, stdSimplex.lift_const_last_contractionLast_h]

section Sweep

variable {A A' W W' : SSet.{u}} {n : ℕ}

private lemma ι₀_path {a : W ⟶ Δ[n]} {θ : A ⊗ Δ[n] ⟶ P} {v : A ⊗ W ⟶ P} (hv : v = A ◁ a ≫ θ) :
    ι₀ ≫ lift (fst _ _ ≫ fst _ _)
      ((snd _ _ ≫ a) ▷ _ ≫ (stdSimplex.contractionLast n).h) ≫ θ = v := by
  rw [hv, comp_lift_assoc, ι₀_fst_assoc, ι₀_comp_assoc, (stdSimplex.contractionLast n).h₀,
    Category.comp_id]
  congr 1

/-- Let `θ : A × Δ[n] ⟶ P` be a family of simplices, `a : W ⟶ Δ[n]` a family of points of the
simplex, and `v` a lift of the resulting objects of `P` to `K`. For a family `φ` of functors
`G : K ⟶ X` over `β`, this is the coCartesian transport of `G v` along the arrow of `P` from the
point `a` of the simplex `θ` to its last vertex. -/
noncomputable def sweepLift (φ : W ⟶ ihomFamily q f) (a : W ⟶ Δ[n]) (θ : A ⊗ Δ[n] ⟶ P)
    (v : A ⊗ W ⟶ K) (hv : v ≫ k = A ◁ a ≫ θ) : (A ⊗ W) ⊗ Δ[1] ⟶ X :=
  transport c hf v (lift (fst _ _ ≫ fst _ _)
    ((snd _ _ ≫ a) ▷ _ ≫ (stdSimplex.contractionLast n).h) ≫ θ) (ι₀_path hv) (snd _ _ ≫ φ)

/-- The end of the coCartesian transport `SSet.FreeExtension.sweepLift`. -/
noncomputable def sweep (φ : W ⟶ ihomFamily q f) (a : W ⟶ Δ[n]) (θ : A ⊗ Δ[n] ⟶ P)
    (v : A ⊗ W ⟶ K) (hv : v ≫ k = A ◁ a ≫ θ) : A ⊗ W ⟶ X :=
  ι₁ ≫ sweepLift c hf φ a θ v hv

variable (φ : W ⟶ ihomFamily q f) (a : W ⟶ Δ[n]) (θ : A ⊗ Δ[n] ⟶ P) (v : A ⊗ W ⟶ K)
  (hv : v ≫ k = A ◁ a ≫ θ)

@[reassoc (attr := simp)]
lemma ι₁_sweepLift : ι₁ ≫ sweepLift c hf φ a θ v hv = sweep c hf φ a θ v hv := (rfl)

@[reassoc (attr := simp)]
lemma ι₀_sweepLift :
    ι₀ ≫ sweepLift c hf φ a θ v hv = lift v (snd _ _ ≫ φ) ≫ ihomFamily.ev q f :=
  ι₀_transport _ _ _ _ _ _

lemma isCoCartesian_sweepLift (x : (A ⊗ W) _⦋0⦌) : (Edge.mk' (yonedaEquiv
    (lift (const x) (𝟙 Δ[1]) ≫ sweepLift c hf φ a θ v hv))).IsCoCartesian q :=
  c.isCoCartesian_lift _ _ _ _

variable {φ a θ v} in
lemma sweepLift_congr {φ' : W ⟶ ihomFamily q f} {a' : W ⟶ Δ[n]} {θ' : A ⊗ Δ[n] ⟶ P}
    {v' : A ⊗ W ⟶ K} (hφ : φ = φ') (ha : a = a') (hθ : θ = θ') (hv' : v = v') :
    sweepLift c hf φ a θ v hv =
      sweepLift c hf φ' a' θ' v' (by subst hφ ha hθ hv'; exact hv) := by
  subst hφ ha hθ hv'
  rfl

variable {φ a θ v} in
lemma sweep_congr {φ' : W ⟶ ihomFamily q f} {a' : W ⟶ Δ[n]} {θ' : A ⊗ Δ[n] ⟶ P} {v' : A ⊗ W ⟶ K}
    (hφ : φ = φ') (ha : a = a') (hθ : θ = θ') (hv' : v = v') :
    sweep c hf φ a θ v hv = sweep c hf φ' a' θ' v' (by subst hφ ha hθ hv'; exact hv) :=
  congrArg (ι₁ ≫ ·) (sweepLift_congr c hf hv hφ ha hθ hv')

lemma sweep_comp {r : A ⟶ P}
    (hr : lift (𝟙 A) (const (stdSimplex.obj₀Equiv.symm (Fin.last n))) ≫ θ = r) :
    sweep c hf φ a θ v hv ≫ q = r ▷ _ ≫ P ◁ (φ ≫ ihomFamily.π q f) ≫ β := by
  subst hr
  rw [sweep, sweepLift, Category.assoc, transport_comp, comp_lift_assoc, comp_lift_assoc,
    ι₁_fst_assoc, ι₁_comp_assoc, (stdSimplex.contractionLast n).h₁, comp_const, ι₁_fst_assoc]
  simp only [← Category.assoc]
  congr 1

/-- The transport along a family of edges, starting at the sources of the edges, lies over these
edges. -/
lemma sweepLift_zero_comp {θ : A ⊗ Δ[1] ⟶ P}
    (hv : v ≫ k = A ◁ const (stdSimplex.obj₀Equiv.symm 0) ≫ θ) :
    sweepLift c hf φ (const (stdSimplex.obj₀Equiv.symm 0)) θ v hv ≫ q =
      lift (lift (fst _ _ ≫ fst _ _) (snd _ _) ≫ θ) (fst _ _ ≫ snd _ _ ≫ φ ≫ ihomFamily.π q f) ≫
        β := by
  have h : (snd A W ≫ (const (stdSimplex.obj₀Equiv.symm 0) : W ⟶ Δ[1])) ▷ Δ[1] ≫
      (stdSimplex.contractionLast.{u} 1).h = snd _ _ := by
    ext ⟨⟨m⟩⟩ ⟨x, y⟩ i
    refine congrArg Fin.val ((stdSimplex.contractionLast_h_app_apply _ y i).trans ?_)
    split_ifs with h
    · exact h.symm
    · exact (Fin.eq_one_of_ne_zero _ h).symm
  rw [sweepLift, transport_comp, h, Category.assoc]

lemma whiskerLeft_sweepLift (w : W' ⟶ W) : (A ◁ w) ▷ _ ≫ sweepLift c hf φ a θ v hv =
    sweepLift c hf (w ≫ φ) (w ≫ a) θ (A ◁ w ≫ v) (by simp [hv]) := by
  rw [sweepLift, whiskerRight_transport, sweepLift]
  congr 1

lemma whiskerLeft_sweep (w : W' ⟶ W) : A ◁ w ≫ sweep c hf φ a θ v hv =
    sweep c hf (w ≫ φ) (w ≫ a) θ (A ◁ w ≫ v) (by simp [hv]) := by
  rw [sweep, ← ι₁_comp_assoc, whiskerLeft_sweepLift, ι₁_sweepLift]

lemma whiskerRight_sweepLift (j : A' ⟶ A) : (j ▷ _) ▷ _ ≫ sweepLift c hf φ a θ v hv =
    sweepLift c hf φ a (j ▷ _ ≫ θ) (j ▷ _ ≫ v) (by simp [hv, whisker_exchange_assoc]) := by
  rw [sweepLift, whiskerRight_transport, sweepLift]
  congr 1

lemma whiskerRight_sweep (j : A' ⟶ A) : j ▷ _ ≫ sweep c hf φ a θ v hv =
    sweep c hf φ a (j ▷ _ ≫ θ) (j ▷ _ ≫ v) (by simp [hv, whisker_exchange_assoc]) := by
  rw [sweep, ← ι₁_comp_assoc, whiskerRight_sweepLift, ι₁_sweepLift]

lemma sweepLift_comp_simplex {m : ℕ} (b : W ⟶ Δ[m]) (d : Δ[m] ⟶ Δ[n])
    (hd : yonedaEquiv d (Fin.last m) = Fin.last n) (hv : v ≫ k = A ◁ (b ≫ d) ≫ θ) :
    sweepLift c hf φ (b ≫ d) θ v hv =
      sweepLift c hf φ b (A ◁ d ≫ θ) v (by simpa using hv) := by
  rw [sweepLift, sweepLift]
  congr 1
  rw [← Category.assoc (snd _ _), comp_whiskerRight_assoc, whiskerRight_contractionLast d hd,
    lift_whiskerLeft_assoc, Category.assoc]

lemma sweep_comp_simplex {m : ℕ} (b : W ⟶ Δ[m]) (d : Δ[m] ⟶ Δ[n])
    (hd : yonedaEquiv d (Fin.last m) = Fin.last n) (hv : v ≫ k = A ◁ (b ≫ d) ≫ θ) :
    sweep c hf φ (b ≫ d) θ v hv = sweep c hf φ b (A ◁ d ≫ θ) v (by simpa using hv) :=
  congrArg (ι₁ ≫ ·) (sweepLift_comp_simplex c hf φ θ v b d hd hv)

lemma sweepLift_const (hv : v ≫ k = A ◁ const (stdSimplex.obj₀Equiv.symm (Fin.last n)) ≫ θ) :
    sweepLift c hf φ (const (stdSimplex.obj₀Equiv.symm (Fin.last n))) θ v hv =
      fst _ _ ≫ lift v (snd _ _ ≫ φ) ≫ ihomFamily.ev q f := by
  have h : lift (fst _ _ ≫ fst _ _) ((snd A W ≫
      const (stdSimplex.obj₀Equiv.symm (Fin.last n))) ▷ Δ[1] ≫
        (stdSimplex.contractionLast n).h) ≫ θ = fst _ _ ≫ v ≫ k := by
    rw [comp_const, whiskerRight_const_contraction, hv]
    simp only [← Category.assoc]
    congr 1
  rw [sweepLift, transport_congr c hf _ _ _ h, transport_const]

lemma sweep_const (hv : v ≫ k = A ◁ const (stdSimplex.obj₀Equiv.symm (Fin.last n)) ≫ θ) :
    sweep c hf φ (const (stdSimplex.obj₀Equiv.symm (Fin.last n))) θ v hv =
      lift v (snd _ _ ≫ φ) ≫ ihomFamily.ev q f := by
  rw [sweep, sweepLift_const, ι₁_fst_assoc]

lemma sweepLift_fst_comp (θ₀ : A ⟶ P) (v₀ : A ⟶ K)
    (hv : (fst _ _ ≫ v₀) ≫ k = A ◁ a ≫ fst _ _ ≫ θ₀) (hθ : θ₀ = v₀ ≫ k) :
    sweepLift c hf φ a (fst _ _ ≫ θ₀) (fst _ _ ≫ v₀) hv =
      fst _ _ ≫ v₀ ▷ _ ≫ K ◁ φ ≫ ihomFamily.ev q f := by
  subst hθ
  have h : lift (fst _ _ ≫ fst _ _) ((snd A W ≫ a) ▷ Δ[1] ≫ (stdSimplex.contractionLast n).h) ≫
      fst _ _ ≫ v₀ ≫ k = fst _ _ ≫ (fst _ _ ≫ v₀) ≫ k := by simp
  rw [sweepLift, transport_congr c hf _ _ _ h, transport_const, ← tensorHom_def_assoc]
  congr 1

lemma sweep_fst_comp (θ₀ : A ⟶ P) (v₀ : A ⟶ K) (hv : (fst _ _ ≫ v₀) ≫ k = A ◁ a ≫ fst _ _ ≫ θ₀)
    (hθ : θ₀ = v₀ ≫ k) :
    sweep c hf φ a (fst _ _ ≫ θ₀) (fst _ _ ≫ v₀) hv = v₀ ▷ _ ≫ K ◁ φ ≫ ihomFamily.ev q f := by
  rw [sweep, sweepLift_fst_comp c hf _ _ _ _ _ hθ, ι₁_fst_assoc]

lemma sweepLift_restr {f' : K' ⊗ Z ⟶ B} (j : K' ⟶ K) (h : f' = j ▷ Z ≫ f) (v' : A ⊗ W ⟶ K')
    (hv' : v' ≫ j ≫ k = A ◁ a ≫ θ) :
    sweepLift c (β := β) (k := j ≫ k) (by rw [h, hf, comp_whiskerRight_assoc])
      (φ ≫ ihomFamily.restr q j h) a θ v' hv' =
        sweepLift c hf φ a θ (v' ≫ j) (by simpa using hv') := by
  rw [sweepLift, sweepLift, ← transport_restr c hf _ _ j h v' (by rw [ι₀_path hv']),
    Category.assoc]

lemma sweep_restr {f' : K' ⊗ Z ⟶ B} (j : K' ⟶ K) (h : f' = j ▷ Z ≫ f) (v' : A ⊗ W ⟶ K')
    (hv' : v' ≫ j ≫ k = A ◁ a ≫ θ) :
    sweep c (β := β) (k := j ≫ k) (by rw [h, hf, comp_whiskerRight_assoc])
      (φ ≫ ihomFamily.restr q j h) a θ v' hv' = sweep c hf φ a θ (v' ≫ j) (by simpa using hv') :=
  congrArg (ι₁ ≫ ·) (sweepLift_restr c hf φ a θ j h v' hv')

end Sweep

end FreeExtension

end SSet
