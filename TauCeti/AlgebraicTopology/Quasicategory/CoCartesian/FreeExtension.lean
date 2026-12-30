/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.Relative
public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Cleavage
public import TauCeti.AlgebraicTopology.SimplicialSet.InternalHom.Family

/-!
# Free extension of functors along a coreflection

TODO
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial

namespace SSet

variable {X B K K' P L Z V V' : SSet.{u}}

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
`G : K ⟶ X` over `β`, this is the family of objects of `X` obtained from `G v` by coCartesian
transport along the arrow of `P` from the point `a` of the simplex `θ` to its last vertex. -/
noncomputable def sweep (φ : W ⟶ ihomFamily q f) (a : W ⟶ Δ[n]) (θ : A ⊗ Δ[n] ⟶ P)
    (v : A ⊗ W ⟶ K) (hv : v ≫ k = A ◁ a ≫ θ) : A ⊗ W ⟶ X :=
  ι₁ ≫ transport c hf v (lift (fst _ _ ≫ fst _ _)
    ((snd _ _ ≫ a) ▷ _ ≫ (stdSimplex.contractionLast n).h) ≫ θ) (ι₀_path hv) (snd _ _ ≫ φ)

variable (φ : W ⟶ ihomFamily q f) (a : W ⟶ Δ[n]) (θ : A ⊗ Δ[n] ⟶ P) (v : A ⊗ W ⟶ K)
  (hv : v ≫ k = A ◁ a ≫ θ)

variable {φ a θ v} in
lemma sweep_congr {φ' : W ⟶ ihomFamily q f} {a' : W ⟶ Δ[n]} {θ' : A ⊗ Δ[n] ⟶ P} {v' : A ⊗ W ⟶ K}
    (hφ : φ = φ') (ha : a = a') (hθ : θ = θ') (hv' : v = v') :
    sweep c hf φ a θ v hv = sweep c hf φ' a' θ' v' (by subst hφ ha hθ hv'; exact hv) := by
  subst hφ ha hθ hv'
  rfl

lemma sweep_comp {r : A ⟶ P}
    (hr : lift (𝟙 A) (const (stdSimplex.obj₀Equiv.symm (Fin.last n))) ≫ θ = r) :
    sweep c hf φ a θ v hv ≫ q = r ▷ _ ≫ P ◁ (φ ≫ ihomFamily.π q f) ≫ β := by
  subst hr
  rw [sweep, Category.assoc, transport_comp, comp_lift_assoc, comp_lift_assoc, ι₁_fst_assoc,
    ι₁_comp_assoc, (stdSimplex.contractionLast n).h₁, comp_const, ι₁_fst_assoc]
  simp only [← Category.assoc]
  congr 1

lemma whiskerLeft_sweep (w : W' ⟶ W) : A ◁ w ≫ sweep c hf φ a θ v hv =
    sweep c hf (w ≫ φ) (w ≫ a) θ (A ◁ w ≫ v) (by simp [hv]) := by
  rw [sweep, ← ι₁_comp_assoc, whiskerRight_transport, sweep]
  congr 2

lemma whiskerRight_sweep (j : A' ⟶ A) : j ▷ _ ≫ sweep c hf φ a θ v hv =
    sweep c hf φ a (j ▷ _ ≫ θ) (j ▷ _ ≫ v) (by simp [hv, whisker_exchange_assoc]) := by
  rw [sweep, ← ι₁_comp_assoc, whiskerRight_transport, sweep]
  congr 2

lemma sweep_comp_simplex {m : ℕ} (b : W ⟶ Δ[m]) (d : Δ[m] ⟶ Δ[n])
    (hd : yonedaEquiv d (Fin.last m) = Fin.last n) (hv : v ≫ k = A ◁ (b ≫ d) ≫ θ) :
    sweep c hf φ (b ≫ d) θ v hv = sweep c hf φ b (A ◁ d ≫ θ) v (by simpa using hv) := by
  rw [sweep, sweep]
  congr 2
  rw [← Category.assoc (snd _ _), comp_whiskerRight_assoc, whiskerRight_contractionLast d hd,
    lift_whiskerLeft_assoc, Category.assoc]

lemma sweep_const (hv : v ≫ k = A ◁ const (stdSimplex.obj₀Equiv.symm (Fin.last n)) ≫ θ) :
    sweep c hf φ (const (stdSimplex.obj₀Equiv.symm (Fin.last n))) θ v hv =
      lift v (snd _ _ ≫ φ) ≫ ihomFamily.ev q f := by
  have h : lift (fst _ _ ≫ fst _ _) ((snd A W ≫
      const (stdSimplex.obj₀Equiv.symm (Fin.last n))) ▷ Δ[1] ≫
        (stdSimplex.contractionLast n).h) ≫ θ = fst _ _ ≫ v ≫ k := by
    rw [comp_const, whiskerRight_const_contraction, hv]
    simp only [← Category.assoc]
    congr 1
  rw [sweep, transport_congr c hf _ _ _ h, transport_const, ι₁_fst_assoc]

lemma sweep_fst_comp (θ₀ : A ⟶ P) (v₀ : A ⟶ K) (hv : (fst _ _ ≫ v₀) ≫ k = A ◁ a ≫ fst _ _ ≫ θ₀)
    (hθ : θ₀ = v₀ ≫ k) :
    sweep c hf φ a (fst _ _ ≫ θ₀) (fst _ _ ≫ v₀) hv = v₀ ▷ _ ≫ K ◁ φ ≫ ihomFamily.ev q f := by
  subst hθ
  have h : lift (fst _ _ ≫ fst _ _) ((snd A W ≫ a) ▷ Δ[1] ≫ (stdSimplex.contractionLast n).h) ≫
      fst _ _ ≫ v₀ ≫ k = fst _ _ ≫ (fst _ _ ≫ v₀) ≫ k := by simp
  rw [sweep, transport_congr c hf _ _ _ h, transport_const, ι₁_fst_assoc, ← tensorHom_def_assoc]
  congr 1

lemma sweep_restr {f' : K' ⊗ Z ⟶ B} (j : K' ⟶ K) (h : f' = j ▷ Z ≫ f) (v' : A ⊗ W ⟶ K')
    (hv' : v' ≫ j ≫ k = A ◁ a ≫ θ) :
    sweep c (β := β) (k := j ≫ k) (by rw [h, hf, comp_whiskerRight_assoc])
      (φ ≫ ihomFamily.restr q j h) a θ v' hv' = sweep c hf φ a θ (v' ≫ j) (by simpa using hv') := by
  rw [sweep, sweep, ← transport_restr c hf _ _ j h v' (by rw [ι₀_path hv']), Category.assoc]

end Sweep

end FreeExtension

variable {K₀ : SSet.{u}}

/-- A coreflection of simplicial sets: functors `i : L ⟶ P` and `T : P ⟶ L`, with a unit
`l ⟶ T i l` and a counit `i T x ⟶ x` which satisfy the triangle identities. The first one is
given by a homotopy, and the second one is only required objectwise. -/
structure Coreflection (i : L ⟶ P) where
  /-- The right adjoint. -/
  right : P ⟶ L
  /-- The unit. -/
  unit : Homotopy (𝟙 L) (i ≫ right)
  /-- The counit. -/
  counit : Homotopy (right ≫ i) (𝟙 P)
  /-- The triangle `i l ⟶ i T i l ⟶ i l`. -/
  triangle : L ⊗ Δ[2] ⟶ P
  δ_two_triangle : L ◁ stdSimplex.δ 2 ≫ triangle = unit.h ≫ i
  δ_zero_triangle : L ◁ stdSimplex.δ 0 ≫ triangle = i ▷ _ ≫ counit.h
  δ_one_triangle : L ◁ stdSimplex.δ 1 ≫ triangle = fst _ _ ≫ i
  nonempty_compStruct (x : P _⦋0⦌) : Nonempty (Edge.CompStruct (unit.component (right.app _ x))
    ((counit.component x).map right) (Edge.id (right.app _ x)))

/-- The structure of a coreflection is constant on `k₀ : K₀ ⟶ L`. -/
structure Coreflection.IsConstantOn {i : L ⟶ P} (R : Coreflection i) (k₀ : K₀ ⟶ L) : Prop where
  right : k₀ ≫ i ≫ R.right = k₀
  unit : k₀ ▷ _ ≫ R.unit.h = fst _ _ ≫ k₀
  counit : (k₀ ≫ i) ▷ _ ≫ R.counit.h = fst _ _ ≫ k₀ ≫ i
  triangle : k₀ ▷ _ ≫ R.triangle = fst _ _ ≫ k₀ ≫ i

namespace Coreflection

variable {i : L ⟶ P} (R : Coreflection i) {q : X ⟶ B} (c : UnitalCleavage q) (β : P ⊗ Z ⟶ B)

open FreeExtension

/-- The initial vertex of a simplex, as a constant map. -/
private abbrev zero (W : SSet.{u}) (n : ℕ) : W ⟶ Δ[n] := const (stdSimplex.obj₀Equiv.symm 0)

/-- The final vertex of a simplex, as a constant map. -/
private abbrev last (W : SSet.{u}) (n : ℕ) : W ⟶ Δ[n] :=
  const (stdSimplex.obj₀Equiv.symm (Fin.last n))

private lemma whiskerLeft_zero_comp {A W : SSet.{u}} {f g : A ⟶ P} (H : Homotopy f g) :
    A ◁ zero W 1 ≫ H.h = fst _ _ ≫ f := by
  refine Eq.trans ?_ (congrArg (fst A W ≫ ·) H.h₀)
  rw [← Category.assoc]
  congr 1

private lemma whiskerLeft_last_comp {A W : SSet.{u}} {f g : A ⟶ P} (H : Homotopy f g) :
    A ◁ last W 1 ≫ H.h = fst _ _ ≫ g := by
  refine Eq.trans ?_ (congrArg (fst A W ≫ ·) H.h₁)
  rw [← Category.assoc]
  congr 1

private lemma lift_last_comp {A : SSet.{u}} {f g : A ⟶ P} (H : Homotopy f g) :
    lift (𝟙 A) (last A 1) ≫ H.h = g :=
  H.h₁

private lemma lift_last_triangle :
    lift (𝟙 L) (last L 2) ≫ R.triangle = i := by
  have h : lift (𝟙 L) (last L 2) = lift (𝟙 L) (last L 1) ≫ L ◁ stdSimplex.δ 0 := by
    ext1
    · simp
    · rw [lift_snd, lift_whiskerLeft, lift_snd, const_comp]
      congr 1
  rw [h, Category.assoc, δ_zero_triangle, lift_whiskerRight_assoc, Category.id_comp]
  have := congrArg (i ≫ ·) (lift_last_comp R.counit)
  rw [Category.comp_id, comp_lift_assoc, comp_const, Category.comp_id] at this
  exact this

/-- The free functor: a functor `G` on `L` over `β` is sent to the functor `x ↦ β(ε_x)_! G (T x)`
on `P`, where `ε` is the counit of the coreflection. -/
noncomputable def freeFunctor : ihomFamily q (i ▷ Z ≫ β) ⟶ ihomFamily q β :=
  ihomFamily.lift (ihomFamily.π q _) (sweep c (β := β) (k := i) rfl (𝟙 _) (zero _ 1) R.counit.h
    (fst _ _ ≫ R.right) (by rw [whiskerLeft_zero_comp, Category.assoc])) (by
      rw [sweep_comp c rfl _ _ _ _ _ (lift_last_comp R.counit), id_whiskerRight, Category.id_comp,
        Category.id_comp])

@[reassoc (attr := simp)]
lemma freeFunctor_π : R.freeFunctor c β ≫ ihomFamily.π q β = ihomFamily.π q _ :=
  ihomFamily.lift_π _ _ _

private lemma whiskerLeft_freeFunctor_ev : P ◁ R.freeFunctor c β ≫ ihomFamily.ev q β =
    sweep c (β := β) (k := i) rfl (𝟙 _) (zero _ 1) R.counit.h (fst _ _ ≫ R.right)
      (by rw [whiskerLeft_zero_comp, Category.assoc]) :=
  ihomFamily.whiskerLeft_lift_ev _ _ _

private lemma ι₀_snd_δ_two (W : SSet.{u}) :
    ι₀ ≫ snd W Δ[1] ≫ stdSimplex.δ 2 = zero W 1 ≫ stdSimplex.δ 1 := by
  rw [ι₀_snd_assoc, const_comp, const_comp]
  congr 1

private lemma ι₁_snd_δ_two (W : SSet.{u}) :
    ι₁ ≫ snd W Δ[1] ≫ stdSimplex.δ 2 = zero W 1 ≫ stdSimplex.δ 0 := by
  rw [ι₁_snd_assoc, const_comp, const_comp]
  congr 1

private lemma whiskerLeft_ι₀_comp {A W : SSet.{u}} {f g : A ⟶ P} (H : Homotopy f g) :
    A ◁ (ι₀ : W ⟶ _) ≫ A ◁ snd _ _ ≫ H.h = fst _ _ ≫ f := by
  rw [← whiskerLeft_zero_comp H, ← whiskerLeft_comp_assoc]
  congr 1

private lemma whiskerLeft_ι₁_comp {A W : SSet.{u}} {f g : A ⟶ P} (H : Homotopy f g) :
    A ◁ (ι₁ : W ⟶ _) ≫ A ◁ snd _ _ ≫ H.h = fst _ _ ≫ g := by
  rw [← whiskerLeft_last_comp H, ← whiskerLeft_comp_assoc]
  congr 1

/-- The unit of the free functor. -/
noncomputable def freeUnit : Homotopy (𝟙 (ihomFamily q (i ▷ Z ≫ β)))
    (R.freeFunctor c β ≫ ihomFamily.restr q i rfl) :=
  .mk' (ihomFamily.lift (fst _ _ ≫ ihomFamily.π q _)
    (sweep c (β := β) (k := i) rfl (fst _ _) (snd _ _ ≫ stdSimplex.δ 2) R.triangle
      (L ◁ snd _ _ ≫ R.unit.h) (by simp [δ_two_triangle])) (by
        rw [sweep_comp c rfl _ _ _ _ _ R.lift_last_triangle, whisker_exchange_assoc]))
    (ihomFamily.hom_ext (by simp) (by
      rw [whiskerLeft_comp_assoc, ihomFamily.whiskerLeft_lift_ev, whiskerLeft_sweep]
      refine (sweep_congr c rfl _ (φ' := 𝟙 _) (by simp) (ι₀_snd_δ_two _) rfl
        (whiskerLeft_ι₀_comp _)).trans ?_
      rw [sweep_comp_simplex c rfl _ _ _ _ _ (by rfl)]
      refine (sweep_congr c rfl _ rfl rfl R.δ_one_triangle rfl).trans ?_
      rw [sweep_fst_comp c rfl _ _ _ _ _ (by simp)]
      simp)) (ihomFamily.hom_ext (by simp) (by
      have h : L ◁ (R.freeFunctor c β ≫ ihomFamily.restr q i rfl) ≫ ihomFamily.ev q (i ▷ Z ≫ β) =
          sweep c (β := β) (k := i) rfl (𝟙 _) (zero _ 1) (i ▷ _ ≫ R.counit.h)
            (i ▷ _ ≫ fst _ _ ≫ R.right) (by
              rw [whisker_exchange_assoc, whiskerLeft_zero_comp, Category.assoc, Category.assoc]) := by
        rw [whiskerLeft_comp_assoc, ihomFamily.whiskerLeft_restr_ev, whisker_exchange_assoc,
          whiskerLeft_freeFunctor_ev, whiskerRight_sweep]
      rw [h, whiskerLeft_comp_assoc, ihomFamily.whiskerLeft_lift_ev, whiskerLeft_sweep]
      refine (sweep_congr c rfl _ (φ' := 𝟙 _) (by simp) (ι₁_snd_δ_two _) rfl
        (v' := i ▷ _ ≫ fst _ _ ≫ R.right) ((whiskerLeft_ι₁_comp _).trans (by simp))).trans ?_
      rw [sweep_comp_simplex c rfl _ _ _ _ _ (by rfl)]
      exact sweep_congr c rfl _ rfl rfl R.δ_zero_triangle rfl))

/-- The counit of the free functor. -/
noncomputable def freeCounit : Homotopy (ihomFamily.restr q i rfl ≫ R.freeFunctor c β)
    (𝟙 (ihomFamily q β)) :=
  .mk' (ihomFamily.lift (fst _ _ ≫ ihomFamily.π q _)
    (sweep c (β := β) (k := 𝟙 P) (by simp) (fst _ _) (snd _ _) R.counit.h
      (P ◁ snd _ _ ≫ R.counit.h) (by simp)) (by
        rw [sweep_comp c _ _ _ _ _ _ (lift_last_comp R.counit)]; simp))
    (ihomFamily.hom_ext (by simp) (by
      have h : P ◁ (ihomFamily.restr q i rfl ≫ R.freeFunctor c β) ≫ ihomFamily.ev q β =
          sweep c (β := β) (k := i ≫ 𝟙 P) (by simp) (𝟙 _ ≫ ihomFamily.restr q i rfl)
            (zero _ 1) R.counit.h (fst _ _ ≫ R.right) (by rw [whiskerLeft_zero_comp]; simp) := by
        rw [whiskerLeft_comp_assoc, whiskerLeft_freeFunctor_ev, whiskerLeft_sweep]
        exact sweep_congr c rfl _ (by simp) (comp_const _ _) rfl (whiskerLeft_fst_assoc _ _ _)
      rw [h, whiskerLeft_comp_assoc, ihomFamily.whiskerLeft_lift_ev, whiskerLeft_sweep,
        sweep_restr c (by simp)]
      refine sweep_congr c _ _ (by simp) rfl rfl ((whiskerLeft_ι₀_comp _).trans (by simp))))
    (ihomFamily.hom_ext (by simp) (by
      rw [whiskerLeft_comp_assoc, ihomFamily.whiskerLeft_lift_ev, whiskerLeft_sweep]
      refine (sweep_congr c _ _ (φ' := 𝟙 _) (a' := last _ 1)
        (v' := fst _ _) (by simp) rfl rfl ((whiskerLeft_ι₁_comp _).trans (by simp))).trans ?_
      rw [sweep_const]
      simp))

section RelativeAdjunction

@[reassoc]
lemma freeUnit_π : (R.freeUnit c β).h ≫ ihomFamily.π q _ = fst _ _ ≫ ihomFamily.π q _ :=
  ihomFamily.lift_π _ _ _

@[reassoc]
lemma freeCounit_π : (R.freeCounit c β).h ≫ ihomFamily.π q _ = fst _ _ ≫ ihomFamily.π q _ :=
  ihomFamily.lift_π _ _ _

private lemma whiskerLeft_freeUnit_ev : L ◁ (R.freeUnit c β).h ≫ ihomFamily.ev q _ =
    sweep c (β := β) (k := i) rfl (fst _ _) (snd _ _ ≫ stdSimplex.δ 2) R.triangle
      (L ◁ snd _ _ ≫ R.unit.h) (by simp [δ_two_triangle]) :=
  ihomFamily.whiskerLeft_lift_ev _ _ _

private lemma whiskerLeft_freeCounit_ev : P ◁ (R.freeCounit c β).h ≫ ihomFamily.ev q _ =
    sweep c (β := β) (k := 𝟙 P) (by simp) (fst _ _) (snd _ _) R.counit.h
      (P ◁ snd _ _ ≫ R.counit.h) (by simp) :=
  ihomFamily.whiskerLeft_lift_ev _ _ _

/-- The triangle identity for the restriction functor. -/
noncomputable def freeTriangle : ihomFamily q β ⊗ Δ[2] ⟶ ihomFamily q (i ▷ Z ≫ β) :=
  ihomFamily.lift (fst _ _ ≫ ihomFamily.π q _)
    (sweep c (β := β) (k := 𝟙 P) (by simp) (fst _ _) (snd _ _) R.triangle
      (L ◁ snd _ _ ≫ R.triangle) (by simp)) (by
        rw [sweep_comp c _ _ _ _ _ _ R.lift_last_triangle, whisker_exchange_assoc])

@[reassoc]
lemma freeTriangle_π :
    R.freeTriangle c β ≫ ihomFamily.π q _ = fst _ _ ≫ ihomFamily.π q _ :=
  ihomFamily.lift_π _ _ _

private lemma whiskerLeft_freeTriangle_ev : L ◁ R.freeTriangle c β ≫ ihomFamily.ev q _ =
    sweep c (β := β) (k := 𝟙 P) (by simp) (fst _ _) (snd _ _) R.triangle
      (L ◁ snd _ _ ≫ R.triangle) (by simp) :=
  ihomFamily.whiskerLeft_lift_ev _ _ _

private lemma δ_two_freeTriangle : _ ◁ stdSimplex.δ 2 ≫ R.freeTriangle c β =
    ihomFamily.restr q i rfl ▷ _ ≫ (R.freeUnit c β).h := by
  refine ihomFamily.hom_ext (by simp [freeTriangle_π, freeUnit_π]) ?_
  rw [whiskerLeft_comp_assoc, whiskerLeft_comp_assoc, whiskerLeft_freeTriangle_ev,
    whiskerLeft_freeUnit_ev, whiskerLeft_sweep, whiskerLeft_sweep]
  have h : L ◁ ihomFamily.restr q i rfl ▷ Δ[1] ≫ L ◁ snd _ _ ≫ R.unit.h =
      L ◁ snd (ihomFamily q β) Δ[1] ≫ R.unit.h := by
    rw [← whiskerLeft_comp_assoc, whiskerRight_snd]
  refine .trans ?_ (sweep_congr c rfl _ (φ' := fst _ _ ≫ ihomFamily.restr q i rfl)
    (by simp) (whiskerRight_snd_assoc _ _ _) rfl h).symm
  refine .trans ?_ (sweep_restr c (k := 𝟙 P) (by simp) _ _ _ i rfl _ (by
    simp [δ_two_triangle])).symm
  refine sweep_congr c _ _ (by simp) (by simp) rfl ?_
  rw [← whiskerLeft_comp_assoc, whiskerLeft_snd, whiskerLeft_comp_assoc, δ_two_triangle,
    Category.assoc]

private lemma δ_zero_freeTriangle : _ ◁ stdSimplex.δ 0 ≫ R.freeTriangle c β =
    (R.freeCounit c β).h ≫ ihomFamily.restr q i rfl := by
  refine ihomFamily.hom_ext (by simp [freeTriangle_π, freeCounit_π]) ?_
  rw [whiskerLeft_comp_assoc, whiskerLeft_comp_assoc, whiskerLeft_freeTriangle_ev,
    ihomFamily.whiskerLeft_restr_ev, whisker_exchange_assoc,
    whiskerLeft_freeCounit_ev, whiskerLeft_sweep, whiskerRight_sweep]
  refine (sweep_congr c _ _ (φ' := fst _ _) (a' := snd _ _ ≫ stdSimplex.δ 0) (by simp) (by simp)
    rfl (v' := i ▷ _ ≫ P ◁ snd _ _ ≫ R.counit.h) ?_).trans ?_
  · rw [← whiskerLeft_comp_assoc, whiskerLeft_snd, whiskerLeft_comp_assoc, δ_zero_triangle,
      whisker_exchange_assoc]
  · rw [sweep_comp_simplex c _ _ _ _ _ _ (by rfl)]
    exact sweep_congr c _ _ rfl rfl R.δ_zero_triangle rfl

private lemma δ_one_freeTriangle : _ ◁ stdSimplex.δ 1 ≫ R.freeTriangle c β =
    fst _ _ ≫ ihomFamily.restr q i rfl := by
  refine ihomFamily.hom_ext (by simp [freeTriangle_π]) ?_
  rw [whiskerLeft_comp_assoc, whiskerLeft_comp_assoc, whiskerLeft_freeTriangle_ev,
    ihomFamily.whiskerLeft_restr_ev, whiskerLeft_sweep]
  refine (sweep_congr c _ _ (φ' := fst _ _) (a' := snd _ _ ≫ stdSimplex.δ 1) (by simp) (by simp)
    rfl (v' := fst _ _ ≫ i) ?_).trans ?_
  · rw [← whiskerLeft_comp_assoc, whiskerLeft_snd, whiskerLeft_comp_assoc, δ_one_triangle,
      whiskerLeft_fst_assoc]
  · rw [sweep_comp_simplex c _ _ _ _ _ _ (by rfl)]
    refine (sweep_congr c _ _ rfl rfl R.δ_one_triangle rfl).trans ?_
    rw [sweep_fst_comp c _ _ _ _ _ _ (by simp), whisker_exchange_assoc]

variable {k₀ : K₀ ⟶ L} (h₀ : R.IsConstantOn k₀)

/-- The free functor is left adjoint to restriction along the coreflective inclusion, relative to
the functors on a part `K₀` on which the coreflection is constant. -/
noncomputable def relativeAdjunction :
    RelativeAdjunction (ihomFamily.restr q k₀ rfl : ihomFamily q (i ▷ Z ≫ β) ⟶ _)
      (ihomFamily.restr q (k₀ ≫ i) (by simp) : ihomFamily q β ⟶ _) where
  left := R.freeFunctor c β
  right := ihomFamily.restr q i rfl
  left_comp := by
    refine ihomFamily.hom_ext (by simp) ?_
    rw [whiskerLeft_comp_assoc, ihomFamily.whiskerLeft_restr_ev, whisker_exchange_assoc,
      whiskerLeft_freeFunctor_ev, whiskerRight_sweep, ihomFamily.whiskerLeft_restr_ev]
    refine (sweep_congr c _ _ rfl rfl h₀.counit (v' := fst _ _ ≫ k₀) ?_).trans ?_
    · rw [whiskerRight_fst_assoc, Category.assoc, h₀.right]
    · rw [sweep_fst_comp c _ _ _ _ _ _ rfl, MonoidalCategory.whiskerLeft_id, Category.id_comp]
  right_comp := ihomFamily.restr_restr _ _ _ _ _
  unit := R.freeUnit c β
  counit := R.freeCounit c β
  unit_comp := by
    refine ihomFamily.hom_ext (by simp [freeUnit_π]) ?_
    rw [whiskerLeft_comp_assoc, ihomFamily.whiskerLeft_restr_ev, whisker_exchange_assoc,
      whiskerLeft_freeUnit_ev, whiskerRight_sweep]
    refine (sweep_congr c _ _ rfl rfl h₀.triangle (v' := fst _ _ ≫ k₀) ?_).trans ?_
    · rw [← whisker_exchange_assoc, h₀.unit, whiskerLeft_fst_assoc]
    · rw [sweep_fst_comp c _ _ _ _ _ _ rfl, whiskerLeft_comp_assoc,
        ihomFamily.whiskerLeft_restr_ev, whisker_exchange_assoc]
  counit_comp := by
    refine ihomFamily.hom_ext (by simp [freeCounit_π]) ?_
    rw [whiskerLeft_comp_assoc, ihomFamily.whiskerLeft_restr_ev, whisker_exchange_assoc,
      whiskerLeft_freeCounit_ev, whiskerRight_sweep, whiskerLeft_comp_assoc,
      ihomFamily.whiskerLeft_restr_ev]
    refine (sweep_congr c _ _ rfl rfl h₀.counit (v' := fst _ _ ≫ k₀ ≫ i) ?_).trans ?_
    · rw [← whisker_exchange_assoc, h₀.counit, whiskerLeft_fst_assoc]
    · rw [sweep_fst_comp c _ _ _ _ _ _ (by simp), whisker_exchange_assoc]
  triangle := R.freeTriangle c β
  δ_two_triangle := R.δ_two_freeTriangle c β
  δ_zero_triangle := R.δ_zero_freeTriangle c β
  δ_one_triangle := R.δ_one_freeTriangle c β
  triangle_comp := by
    refine ihomFamily.hom_ext (by simp [freeTriangle_π]) ?_
    rw [whiskerLeft_comp_assoc, ihomFamily.whiskerLeft_restr_ev, whisker_exchange_assoc,
      whiskerLeft_freeTriangle_ev, whiskerRight_sweep, whiskerLeft_comp_assoc,
      ihomFamily.whiskerLeft_restr_ev]
    refine (sweep_congr c _ _ rfl rfl h₀.triangle (v' := fst _ _ ≫ k₀ ≫ i) ?_).trans ?_
    · rw [← whisker_exchange_assoc, h₀.triangle, whiskerLeft_fst_assoc]
    · rw [sweep_fst_comp c _ _ _ _ _ _ (by simp), whisker_exchange_assoc]

end RelativeAdjunction

end Coreflection

end SSet
