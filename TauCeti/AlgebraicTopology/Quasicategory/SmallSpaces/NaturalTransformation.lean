/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.WeaklyContractible
public import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.PushoutProduct
public import TauCeti.AlgebraicTopology.Quasicategory.InitialVertex
public import TauCeti.AlgebraicTopology.Quasicategory.SmallSpaces.Total
import TauCeti.AlgebraicTopology.Quasicategory.SmallSpaces.Equivalence
import TauCeti.AlgebraicTopology.Quasicategory.PointwiseEquivalence
import TauCeti.AlgebraicTopology.Quasicategory.SmallSpaces.Extension
import TauCeti.AlgebraicTopology.Quasicategory.SmallSpaces.Gluing
import TauCeti.AlgebraicTopology.Quasicategory.VertexContraction
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.Sieve

/-!
# Natural transformations of functors to spaces

Let `φ : X ⟶ smallSpaces` classify the left fibration `R ⟶ X`. The maps over `X` from `R` to the left
fibration classified by a functor `F` form a left fibration over `Fun(X, smallSpaces)`, as `F`
varies; call it `L` (`SSet.smallSpaces.homTotal`). We prove that the identity of `R` is an initial
vertex of `L` (`SSet.smallSpaces.isInitialVertex_homTotal`). Hence `L` is corepresented by `φ`, and
the natural transformations from `φ` to `F` are the maps from `R` to the left fibration classified by
`F`, over `X`.

For the proof, let `E ⟶ X ⊗ L` be the left fibration classified by the evaluation map. There is a
universal map `R ⊗ L ⟶ E` over `X ⊗ L`. Glueing along this map gives a left fibration over
`X ⊗ L ⊗ Δ[1]`, whose classifying map is a contraction of `L` to `φ`.

## References

* J. Lurie, *Higher Topos Theory*, Proposition 5.1.3.1.
* D.-C. Cisinski, *Higher Categories and Homotopical Algebra*, Section 5.4.
-/

public section

universe w u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open Limits (pullback)

namespace SSet.smallSpaces

variable {X : SSet.{w + 1}}

/-- The total space of the universal left fibration. -/
abbrev universalTotal : SSet.{w + 1} := (fibration (𝟙 smallSpaces.{w})).total

/-- The universal left fibration. -/
abbrev universalProj : universalTotal.{w} ⟶ smallSpaces.{w} := (fibration (𝟙 smallSpaces.{w})).proj

/-- The left fibration over `Fun(X, smallSpaces)` whose fibre over `F` consists of the maps over `X`
from the left fibration classified by `φ` to the one classified by `F`. -/
@[expose]
noncomputable def homTotal (φ : X ⟶ smallSpaces.{w}) : SSet.{w + 1} :=
  pullback ((ihom ((fibration φ).total : SSet)).map universalProj.{w})
    ((pre (fibration φ).proj).app smallSpaces.{w})

namespace homTotal

variable (φ : X ⟶ smallSpaces.{w})

/-- The projection of `homTotal` to the simplicial set of functors. -/
@[expose]
noncomputable def proj : homTotal φ ⟶ (ihom X).obj smallSpaces.{w} := Limits.pullback.snd _ _

/-- The projection of `homTotal` to the maps from the left fibration classified by `φ` to the
universal left fibration. -/
@[expose]
noncomputable def toIhom :
    homTotal φ ⟶ (ihom ((fibration φ).total : SSet)).obj universalTotal.{w} :=
  Limits.pullback.fst _ _

lemma isPullback : IsPullback (toIhom φ) (proj φ)
    ((ihom ((fibration φ).total : SSet)).map universalProj.{w})
    ((pre (fibration φ).proj).app smallSpaces.{w}) :=
  .of_hasPullback _ _

/-- The universal map on `homTotal`. -/
@[expose]
noncomputable def ev : ((fibration φ).total : SSet) ⊗ homTotal φ ⟶ universalTotal.{w} :=
  uncurry (toIhom φ)

instance : LeftFibration (proj φ) := .of_isPullback (isPullback φ)

/-- The universal map lies over the evaluation map. -/
@[reassoc]
lemma ev_universalProj :
    ev φ ≫ universalProj = (fibration φ).proj ▷ _ ≫ uncurry (proj φ) := by
  apply curry_injective
  rw [ev, curry_natural_right, curry_uncurry, (isPullback φ).w, ← curry_pre_app, curry_uncurry]

variable {φ} {Z : SSet.{w + 1}}

/-- The map to `homTotal` given by a map `g` of functors and a map `h` over it. -/
noncomputable def lift (g : Z ⟶ (ihom X).obj smallSpaces.{w})
    (h : ((fibration φ).total : SSet) ⊗ Z ⟶ universalTotal.{w})
    (w : h ≫ universalProj = (fibration φ).proj ▷ Z ≫ uncurry g) : Z ⟶ homTotal φ :=
  (isPullback φ).lift (curry h) g (by
    rw [← curry_natural_right, w, ← curry_pre_app, curry_uncurry])

@[reassoc (attr := simp)]
lemma lift_proj (g : Z ⟶ (ihom X).obj smallSpaces.{w})
    (h : ((fibration φ).total : SSet) ⊗ Z ⟶ universalTotal.{w}) (w) :
    lift g h w ≫ proj φ = g :=
  (isPullback φ).lift_snd _ _ _

@[reassoc (attr := simp)]
lemma whiskerLeft_lift_ev (g : Z ⟶ (ihom X).obj smallSpaces.{w})
    (h : ((fibration φ).total : SSet) ⊗ Z ⟶ universalTotal.{w}) (w) :
    _ ◁ lift g h w ≫ ev φ = h := by
  rw [ev, ← uncurry_natural_left, lift, IsPullback.lift_fst, uncurry_curry]

lemma hom_ext {f g : Z ⟶ homTotal φ} (h₁ : f ≫ proj φ = g ≫ proj φ)
    (h₂ : _ ◁ f ≫ ev φ = _ ◁ g ≫ ev φ) : f = g := by
  refine (isPullback φ).hom_ext ?_ h₁
  rw [ev, ← uncurry_natural_left, ← uncurry_natural_left] at h₂
  exact uncurry_injective h₂

end homTotal

/-- The constant map at the vertex given by `φ`. -/
lemma curry_fst_comp (φ : X ⟶ smallSpaces.{w}) (Y : SSet.{w + 1}) :
    curry (fst X Y ≫ φ) = const ((ihomObj₀Equiv X smallSpaces.{w}).symm φ) := by
  have h := yonedaEquiv_symm_ihomObj₀Equiv_symm φ
  rw [yonedaEquiv_symm_zero] at h
  have h' := (const (stdSimplex.obj₀Equiv.symm 0) : Y ⟶ Δ[0]) ≫= h
  rw [comp_const, ← curry_natural_left, whiskerLeft_fst_assoc] at h'
  exact h'.symm

/-- The composite of evaluation with the inclusion of a vertex classifies the given map. -/
lemma lift_const_ihomObj₀Equiv_symm_ev (φ : X ⟶ smallSpaces.{w}) :
    lift (𝟙 X) (const ((ihomObj₀Equiv X smallSpaces.{w}).symm φ)) ≫
      (ihom.ev X).app smallSpaces.{w} = φ := by
  have h : X ◁ (const ((ihomObj₀Equiv X smallSpaces.{w}).symm φ) : X ⟶ _) ≫
      (ihom.ev X).app smallSpaces.{w} = fst X X ≫ φ := by
    rw [← curry_fst_comp, ← uncurry_eq, uncurry_curry]
  simpa using lift (𝟙 X) (𝟙 X) ≫= h

/-- **The identity is initial.** The vertex of `homTotal φ` given by the identity of the left fibration
classified by `φ` is initial. -/
theorem isInitialVertex_homTotal (φ : X ⟶ smallSpaces.{w}) {x : (homTotal φ) _⦋0⦌}
    (hx : (homTotal.proj φ).app _ x = (ihomObj₀Equiv _ _).symm φ)
    (hxr : lift (𝟙 _) (const x) ≫ homTotal.ev φ = totalMap φ (𝟙 _) (Category.comp_id _)) :
    IsInitialVertex x := by
  let S := smallSpaces.{w}
  let P := (ihom X).obj S
  let R : SSet := (fibration φ).total
  let L : SSet := homTotal φ
  let pL : L ⟶ P := homTotal.proj φ
  let φ₁ : X ⊗ L ⟶ S := uncurry pL
  let E : SSet := (fibration φ₁).total
  have hφ₁ : lift (𝟙 X) (const x) ≫ φ₁ = φ := by
    change _ ≫ uncurry pL = _
    rw [uncurry_eq, lift_whiskerLeft_assoc, const_comp, hx, lift_const_ihomObj₀Equiv_symm_ev]
  let t : R ⟶ E := totalMap (lift (𝟙 X) (const x)) φ₁ hφ₁
  have ht : t ≫ (fibration φ₁).proj = lift (fibration φ).proj (const x) := by
    rw [totalMap_proj, comp_lift, comp_const, Category.comp_id]
  -- The universal map `θ'`, which is the identity over `x`.
  have sqE := isPullback_totalMap φ₁ (𝟙 S) (Category.comp_id _)
  let θ' : R ⊗ L ⟶ E := sqE.lift (homTotal.ev φ) ((fibration φ).proj ▷ L)
    (homTotal.ev_universalProj φ)
  have hθ' : θ' ≫ (fibration φ₁).proj = (fibration φ).proj ▷ L := sqE.lift_snd _ _ _
  have hθ'₁ : θ' ≫ totalMap φ₁ (𝟙 S) (Category.comp_id _) = homTotal.ev φ := sqE.lift_fst _ _ _
  have hθ'n : θ' ≫ name φ₁ = homTotal.ev φ ≫ name (𝟙 _) := by
    rw [← hθ'₁, Category.assoc, totalMap_name]
  have htθ : lift (𝟙 R) (const x) ≫ θ' = t := by
    refine total_hom_ext ?_ ?_
    · rw [Category.assoc, hθ', ht, lift_whiskerRight, Category.id_comp]
    · rw [Category.assoc, hθ'n, reassoc_of% hxr, totalMap_name, totalMap_name]
  let B := X ⊗ (L ⊗ Δ[1])
  let z : B ⟶ X ⊗ L := X ◁ fst _ _
  let K : B.Subcomplex := (SSet.stdSimplex.initialFace (0 : Fin 2)).preimage
    (snd X (L ⊗ Δ[1]) ≫ snd L Δ[1])
  have : RightFibration K.ι := .of_isPullback
    (Subcomplex.isPullback_preimage (SSet.stdSimplex.initialFace (0 : Fin 2))
      (snd X (L ⊗ Δ[1]) ≫ snd L Δ[1])).flip
  let φ₀ : (K : SSet) ⟶ S := K.ι ≫ fst _ _ ≫ φ
  let tm : ((fibration φ₀).total : SSet) ⟶ R := totalMap (K.ι ≫ fst _ _) φ rfl
  let θ : ((fibration φ₀).total : SSet) ⟶ E :=
    lift tm ((fibration φ₀).proj ≫ K.ι ≫ snd _ _ ≫ fst _ _) ≫ θ'
  have hθ : θ ≫ (fibration φ₁).proj = (fibration φ₀).proj ≫ K.ι ≫ z := by
    rw [Category.assoc, hθ', lift_whiskerRight, totalMap_proj]
    ext1 <;> simp [z]
  let i₁ : X ⊗ L ⟶ B := X ◁ ι₁
  have hi₁ : i₁ ≫ z = 𝟙 _ := by
    rw [← whiskerLeft_comp, ι₁_fst, whiskerLeft_id]
  have : Mono i₁ := mono_of_mono_fac hi₁
  have hK₁ : K.preimage i₁ = ⊥ := by
    refine le_antisymm (fun n y hy ↦ ?_) bot_le
    obtain ⟨⟨n⟩⟩ := n
    have h := (stdSimplex.mem_initialFace_iff _ _).1 hy
    refine absurd ((ι₁_app_snd_apply y.2 (Fin.last n)).symm.trans_le h) (by decide)
  obtain ⟨ψ, e, hψ₀, hψ₁, he, he₀, he₁⟩ := exists_classify_gluing z K i₁ hK₁ φ₀ φ₁ θ hθ
  let b : R ⊗ (L ⊗ Δ[1]) ⟶ B := (fibration φ).proj ▷ _
  have sq₀ := isPullback_totalMap (K.ι ≫ fst _ _) φ rfl
  let u : (K.preimage b : SSet) ⟶ (fibration φ₀).total :=
    sq₀.lift ((K.preimage b).ι ≫ fst _ _) (K.fromPreimage b) (by
      rw [Subcomplex.fromPreimage_ι_assoc, whiskerRight_fst, Category.assoc])
  have hu₁ : u ≫ tm = (K.preimage b).ι ≫ fst _ _ := sq₀.lift_fst _ _ _
  have hu₂ : u ≫ (fibration φ₀).proj = K.fromPreimage b := sq₀.lift_snd _ _ _
  obtain ⟨G, hG₁, hG₂, hG₃⟩ := gluing.exists_lift (z := z) (p := (fibration φ₁).proj)
    (q := (fibration φ₀).proj) (θ := θ) b (R ◁ fst _ _ ≫ θ')
    (by rw [Category.assoc, hθ', whisker_exchange])
    u hu₂ (by
      have h : (K.preimage b).ι ≫ R ◁ fst L Δ[1] =
          lift ((K.preimage b).ι ≫ fst _ _) ((K.preimage b).ι ≫ snd _ _ ≫ fst _ _) :=
        CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
      rw [comp_lift_assoc, hu₁, ← Category.assoc u, hu₂, Subcomplex.fromPreimage_ι_assoc,
        whiskerRight_snd_assoc, ← h, Category.assoc])
  have hGe : (G ≫ e.hom) ≫ (fibration ψ).proj = b := by rw [Category.assoc, he, hG₁]
  obtain ⟨g, hg, hgn⟩ : ∃ g : R ⊗ (L ⊗ Δ[1]) ⟶ universalTotal,
      g ≫ universalProj = b ≫ ψ ∧ g ≫ name (𝟙 S) = G ≫ e.hom ≫ name ψ := by
    refine ⟨(G ≫ e.hom) ≫ totalMap ψ (𝟙 S) (Category.comp_id _), ?_, ?_⟩
    · have h := totalMap_proj ψ (𝟙 S) (Category.comp_id _)
      exact (Category.assoc _ _ _).trans ((congrArg ((G ≫ e.hom) ≫ ·) h).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ ψ) hGe)))
    · rw [Category.assoc, Category.assoc, totalMap_name]
  let H : L ⊗ Δ[1] ⟶ L := homTotal.lift (curry ψ) g (by rw [hg, uncurry_curry])
  have hH : H ≫ pL = curry ψ := homTotal.lift_proj _ _ _
  have hH' : R ◁ H ≫ homTotal.ev φ = g := homTotal.whiskerLeft_lift_ev _ _ _
  have hHι (i : L ⟶ L ⊗ Δ[1]) : R ◁ (i ≫ H) ≫ homTotal.ev φ = R ◁ i ≫ g := by
    rw [← hH', whiskerLeft_comp, Category.assoc]
  have hxr' : R ◁ (const x : L ⟶ L) ≫ homTotal.ev φ =
      fst R L ≫ totalMap φ (𝟙 S) (Category.comp_id _) := by
    rw [← hxr, ← Category.assoc]
    congr 1
  have hψ₀' : X ◁ ι₀ ≫ ψ = fst X L ≫ φ := by
    have h : ∃ j : X ⊗ L ⟶ K, j ≫ K.ι = X ◁ ι₀ := by
      refine ⟨Subcomplex.lift (X ◁ ι₀) ?_, Subcomplex.lift_ι _ _⟩
      rintro ⟨⟨n⟩⟩ _ ⟨y, rfl⟩
      exact (stdSimplex.mem_initialFace_iff _ _).2 (ι₀_app_snd_apply y.2 (Fin.last n)).le
    obtain ⟨j, hj⟩ := h
    rw [← hj, Category.assoc, hψ₀, reassoc_of% hj, whiskerLeft_fst_assoc]
  have hψ₁' : X ◁ ι₁ ≫ ψ = φ₁ := by rw [hψ₁, reassoc_of% hi₁]
  have hK₀ (n : ℕ) (l : (R ⊗ L : SSet) _⦋n⦌) : b.app _ ((R ◁ ι₀).app _ l) ∈ K.obj (op ⦋n⦌) := by
    exact (stdSimplex.mem_initialFace_iff _ _).2 (ι₀_app_snd_apply l.2 (Fin.last n)).le
  have hH₀ : ι₀ ≫ H = const x := by
    refine homTotal.hom_ext ?_ (total_hom_ext ?_ ?_)
    · change (_ ≫ H) ≫ pL = _
      rw [Category.assoc, hH, ← curry_natural_left, hψ₀', curry_fst_comp, const_comp, hx]
    · refine (congrArg (· ≫ _) (hHι _)).trans (.trans ?_ (congrArg (· ≫ _) hxr').symm)
      have h := totalMap_proj φ (𝟙 S) (Category.comp_id _)
      rw [Category.assoc, Category.assoc, hg, h, whisker_exchange_assoc, hψ₀',
        whiskerRight_fst_assoc]
    · refine (congrArg (· ≫ _) (hHι _)).trans (.trans ?_ (congrArg (· ≫ _) hxr').symm)
      have h := totalMap_name φ (𝟙 S) (Category.comp_id _)
      rw [Category.assoc, Category.assoc, hgn, h]
      ext n l
      obtain ⟨⟨n⟩⟩ := n
      have hl := hK₀ n l
      have hl' : G.app _ ((R ◁ ι₀).app _ l) ∈ (K.preimage (gluing.π _ _ _ θ)).obj (op ⦋n⦌) := by
        have h : (gluing.π _ _ _ θ).app _ (G.app _ ((R ◁ ι₀).app _ l)) =
          b.app _ ((R ◁ ι₀).app _ l) := congr($(hG₁).app _ _)
        change (gluing.π _ _ _ θ).app _ _ ∈ K.obj _
        rwa [h]
      refine (he₀ n _ hl').trans ((congrArg (fun v ↦ v.val.2) (hG₃ n _ hl hl')).trans ?_)
      exact congr((name φ).app _ ($(hu₁).app _ ⟨_, hl⟩))
  have hH₁ : ι₁ ≫ H = 𝟙 _ := by
    refine homTotal.hom_ext ?_ (total_hom_ext ?_ ?_)
    · change (_ ≫ H) ≫ pL = _
      rw [Category.assoc, hH, ← curry_natural_left, hψ₁', Category.id_comp]
      exact curry_uncurry _
    · refine (congrArg (· ≫ _) (hHι _)).trans (.trans ?_ (congrArg (· ≫ _)
        ((congrArg (· ≫ _) (whiskerLeft_id _ _)).trans (Category.id_comp _))).symm)
      rw [Category.assoc, hg, homTotal.ev_universalProj, whisker_exchange_assoc, hψ₁']
    · refine (congrArg (· ≫ _) (hHι _)).trans (.trans ?_ (congrArg (· ≫ _)
        ((congrArg (· ≫ _) (whiskerLeft_id _ _)).trans (Category.id_comp _))).symm)
      rw [Category.assoc, hgn, ← hθ'n]
      ext n l
      obtain ⟨⟨n⟩⟩ := n
      refine (he₁ n (G.app _ ((R ◁ ι₁).app _ l)) (((fibration φ).proj ▷ L).app _ l)
        congr($(hG₁).app _ ((R ◁ ι₁).app _ l))).trans ?_
      exact congrArg (fun v ↦ v.val.2) congr($(hG₂).app _ ((R ◁ ι₁).app _ l))
  have : Quasicategory P := inferInstance
  have : Quasicategory L := quasicategory_of_innerFibration pL
  refine isInitialVertex_of_contraction_of_isEquivalence x H hH₀ hH₁ ?_
  -- It suffices that the components of the contraction at `x` are equivalences of spaces.
  rw [← Edge.isEquivalence_map_iff_of_leftFibration pL,
    Edge.isEquivalence_iff_forall_isEquivalence_map_evalAt]
  intro y
  let β : Δ[1] ⟶ B := lift (const y) (lift (const x) (𝟙 _))
  refine (Edge.isEquivalence_iff_of_edge_eq (e := Edge.mk' (yonedaEquiv (β ≫ ψ))) ?_).1 ?_
  · rw [Edge.mk'_edge, Edge.map_edge, Edge.map_edge, Homotopy.component_edge, ← yonedaEquiv_comp,
      ← yonedaEquiv_comp]
    congr 1
    change _ = ((lift (const x) (𝟙 _) ≫ H) ≫ pL) ≫ evalAt y S
    rw [Category.assoc, Category.assoc, reassoc_of% hH, curry_evalAt, comp_lift_assoc, comp_const,
      Category.comp_id]
  -- The left fibration classified by such a component is constant.
  let F : SSet := (fibration ((const y : Δ[0] ⟶ X) ≫ φ)).total
  let j : F ⟶ R := totalMap (const y) φ rfl
  have sq₁ : IsPullback (fst F Δ[1] ≫ j) (snd F Δ[1]) (fibration φ).proj (const y) := by
    have h : IsPullback (fst F Δ[1]) (snd F Δ[1]) (fibration ((const y : Δ[0] ⟶ X) ≫ φ)).proj
        (const (stdSimplex.obj₀Equiv.symm 0)) := by
      refine .of_isLimit' ⟨stdSimplex.isTerminalObj₀.hom_ext _ _⟩
        (Limits.PullbackCone.IsLimit.mk _ (fun c ↦ lift c.fst c.snd) (fun c ↦ by simp)
          (fun c ↦ by simp) fun c m h₁ h₂ ↦ ?_)
      ext1
      · simpa using h₁
      · simpa using h₂
    simpa only [comp_const] using h.paste_horiz (isPullback_totalMap (const y) φ rfl)
  have sq₂ : IsPullback ((fst F Δ[1] ≫ j) ≫ t) (snd F Δ[1]) (fibration φ₁).proj (β ≫ z) := by
    have h := sq₁.paste_horiz (isPullback_totalMap (lift (𝟙 X) (const x)) φ₁ hφ₁)
    have h' : const y ≫ lift (𝟙 X) (const x) = β ≫ z := by
      rw [lift_whiskerLeft, lift_fst, comp_lift, comp_const, Category.comp_id]
    rw [h'] at h
    exact h
  let K' := (K.preimage β).preimage (snd F Δ[1])
  have sq₃ : IsPullback (K'.ι ≫ fst F Δ[1] ≫ j) ((K.preimage β).fromPreimage (snd F Δ[1]))
      (fibration φ).proj (K.fromPreimage β ≫ K.ι ≫ fst _ _) := by
    have h := (Subcomplex.isPullback_preimage (K.preimage β) (snd F Δ[1])).paste_horiz sq₁
    have h' : (K.preimage β).ι ≫ const y = K.fromPreimage β ≫ K.ι ≫ fst _ _ := by
      rw [Subcomplex.fromPreimage_ι_assoc, lift_fst]
    rw [h'] at h
    exact h
  have sq₄ := isPullback_totalMap (K.ι ≫ fst _ _) φ rfl
  let v : (K' : SSet) ⟶ (fibration φ₀).total := sq₄.lift (K'.ι ≫ fst F Δ[1] ≫ j)
    ((K.preimage β).fromPreimage (snd F Δ[1]) ≫ K.fromPreimage β) (by rw [sq₃.w, Category.assoc])
  have hv₁ : v ≫ tm = K'.ι ≫ fst F Δ[1] ≫ j := sq₄.lift_fst _ _ _
  have hv₂ : v ≫ (fibration φ₀).proj =
      (K.preimage β).fromPreimage (snd F Δ[1]) ≫ K.fromPreimage β :=
    sq₄.lift_snd _ _ _
  have sq₅ : IsPullback v ((K.preimage β).fromPreimage (snd F Δ[1])) (fibration φ₀).proj
      (K.fromPreimage β) := .of_right (by rw [hv₁]; exact sq₃) hv₂ sq₄
  obtain ⟨g, -, hg⟩ := gluing.isPullback_of_isPullback (z := z) (θ := θ) β sq₂ v (by
      have h : β ≫ snd _ _ ≫ fst _ _ = const x := by rw [lift_snd_assoc, lift_fst]
      rw [comp_lift_assoc, hv₁, ← Category.assoc v, hv₂, Category.assoc,
        Subcomplex.fromPreimage_ι_assoc, h, ← htθ, Category.assoc, comp_lift_assoc, comp_lift_assoc,
        comp_lift_assoc]
      simp only [comp_const]
      rfl) sq₅
  have sq₆ : IsPullback (g ≫ e.hom) (snd F Δ[1]) (fibration ψ).proj β := by
    simpa using hg.paste_horiz (IsPullback.of_horiz_isIso ⟨show e.hom ≫ _ = _ ≫ 𝟙 _ by
      rw [he, Category.comp_id]⟩)
  exact isEquivalence_of_iso _ (sq₆.isoIsPullback _ _ (isPullback_totalMap β ψ rfl))
    (IsPullback.isoIsPullback_hom_snd _ _ _ _)

end SSet.smallSpaces
