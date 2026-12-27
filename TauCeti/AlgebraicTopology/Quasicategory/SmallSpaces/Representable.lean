/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.InitialVertex
public import TauCeti.AlgebraicTopology.Quasicategory.SmallSpaces.Total
public import TauCeti.AlgebraicTopology.SimplicialSet.WeaklyContractible
import TauCeti.AlgebraicTopology.Quasicategory.PointwiseEquivalence
import TauCeti.AlgebraicTopology.Quasicategory.SmallSpaces.Equivalence
import TauCeti.AlgebraicTopology.Quasicategory.SmallSpaces.Extension
import TauCeti.AlgebraicTopology.Quasicategory.SmallSpaces.Gluing
import TauCeti.AlgebraicTopology.Quasicategory.VertexContraction
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.PushoutProduct
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.Sieve

/-!
# The universal property of representable functors to spaces

Let `X` be a simplicial set and let `φ : X ⟶ smallSpaces` classify a left fibration `R ⟶ X`. Suppose
that `R` has an initial vertex `r`, over the vertex `a` of `X`; then `φ` is said to be corepresented
by `a`. We prove that `(φ, r)` is an initial vertex of the left fibration over `Fun(X, smallSpaces)`
which is classified by evaluation at `a`
(`SSet.smallSpaces.isInitialVertex_of_isInitialVertex`). In other words, maps from `φ` to `F` are
the points of `F a`, which is the Yoneda lemma.

For the proof, let `L` be this left fibration over `Fun(X, smallSpaces)`, and let `E ⟶ X ⊗ L` be the
left fibration classified by the evaluation map. It has a tautological section over `{a} ⊗ L`. Since
the inclusion of `r` in `R` is left anodyne, the section extends to a map `R ⊗ L ⟶ E` over `X ⊗ L`,
which can be chosen to be the identity over `(φ, r)`. Glueing along this map gives a left fibration
over `X ⊗ L ⊗ Δ[1]`, whose classifying map is a contraction of `L` to `(φ, r)`.

## References

* J. Lurie, *Higher Topos Theory*, Lemma 5.1.5.2 and Proposition 5.1.3.1.
* D.-C. Cisinski, *Higher Categories and Homotopical Algebra*, Section 5.8.
-/

public section

universe w u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed

namespace SSet

/-- Let `r` be a vertex of `R` whose inclusion is left anodyne, and let `x` be a vertex of `L`. Then
a lift to a left fibration of a map on `R ⊗ L` can be prescribed on `{r} ⊗ L` and `R ⊗ {x}`. -/
private lemma exists_lift_of_leftAnodyneExtensions_const {R L E B : SSet.{u}} {r : R _⦋0⦌}
    (hr : leftAnodyneExtensions (const r : Δ[0] ⟶ R)) (x : L _⦋0⦌) (p : E ⟶ B) [LeftFibration p]
    (b : R ⊗ L ⟶ B) (s : L ⟶ E) (t : R ⟶ E) (hs : s ≫ p = lift (const r) (𝟙 L) ≫ b)
    (ht : t ≫ p = lift (𝟙 R) (const x) ≫ b) (hst : s.app _ x = t.app _ r) :
    ∃ θ : R ⊗ L ⟶ E, θ ≫ p = b ∧ lift (const r) (𝟙 L) ≫ θ = s ∧ lift (𝟙 R) (const x) ≫ θ = t := by
  let sq := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) (const r : Δ[0] ⟶ R)
    (const x : Δ[0] ⟶ L)
  have : Mono (const x : Δ[0] ⟶ L) := stdSimplex.isTerminalObj₀.mono_from _
  have := (leftAnodyneExtensions_pushoutObjObjι' sq hr).hasLiftingProperty p
  let f : sq.pt ⟶ E := sq.isPushout.desc (fst _ _ ≫ t) (snd _ _ ≫ s) (by
    change const r ▷ Δ[0] ≫ fst _ _ ≫ t = Δ[0] ◁ const x ≫ snd _ _ ≫ s
    rw [whiskerRight_fst_assoc, whiskerLeft_snd_assoc, const_comp, const_comp, hst]
    simp only [comp_const])
  have hf₁ : sq.inl ≫ f = fst R Δ[0] ≫ t := sq.isPushout.inl_desc _ _ _
  have hf₂ : sq.inr ≫ f = snd Δ[0] L ≫ s := sq.isPushout.inr_desc _ _ _
  have h₁ : ((curriedTensor SSet).obj R).map (const x : Δ[0] ⟶ L) =
      fst R Δ[0] ≫ lift (𝟙 R) (const x) := by
    change R ◁ (const x : Δ[0] ⟶ L) = _
    ext1 <;> simp [comp_const]
  have h₂ : ((curriedTensor SSet).map (const r : Δ[0] ⟶ R)).app L =
      snd Δ[0] L ≫ lift (const r) (𝟙 L) := by
    change (const r : Δ[0] ⟶ R) ▷ L = _
    ext1 <;> simp [comp_const]
  have w : CommSq f sq.ι p b := ⟨sq.hom_ext
    (by rw [reassoc_of% hf₁, sq.inl_ι_assoc, h₁, Category.assoc, ht])
    (by rw [reassoc_of% hf₂, sq.inr_ι_assoc, h₂, Category.assoc, hs])⟩
  have e₁ := sq.inl ≫= w.fac_left
  have e₂ := sq.inr ≫= w.fac_left
  rw [sq.inl_ι_assoc, h₁, hf₁] at e₁
  rw [sq.inr_ι_assoc, h₂, hf₂] at e₂
  refine ⟨w.lift, w.fac_right, ?_, ?_⟩
  · simpa only [Category.assoc, lift_snd_assoc, Category.id_comp] using
      lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 L) ≫= e₂
  · simpa only [Category.assoc, lift_fst_assoc, Category.id_comp] using
      lift (𝟙 R) (const (stdSimplex.obj₀Equiv.symm 0)) ≫= e₁

namespace smallSpaces

variable {X : SSet.{w + 1}}

/-- The constant map at the vertex given by `φ`. -/
private lemma curry_fst_comp (φ : X ⟶ smallSpaces.{w}) (Y : SSet.{w + 1}) :
    curry (fst X Y ≫ φ) = const ((ihomObj₀Equiv X smallSpaces.{w}).symm φ) := by
  have h := yonedaEquiv_symm_ihomObj₀Equiv_symm φ
  rw [yonedaEquiv_symm_zero] at h
  have h' := (const (stdSimplex.obj₀Equiv.symm 0) : Y ⟶ Δ[0]) ≫= h
  rw [comp_const, ← curry_natural_left, whiskerLeft_fst_assoc] at h'
  exact h'.symm

/-- The composite of evaluation with the inclusion of a vertex classifies the given map. -/
private lemma lift_const_ihomObj₀Equiv_symm_ev (φ : X ⟶ smallSpaces.{w}) :
    lift (𝟙 X) (const ((ihomObj₀Equiv X smallSpaces.{w}).symm φ)) ≫
      (ihom.ev X).app smallSpaces.{w} = φ := by
  have h : X ◁ (const ((ihomObj₀Equiv X smallSpaces.{w}).symm φ) : X ⟶ _) ≫
      (ihom.ev X).app smallSpaces.{w} = fst X X ≫ φ := by
    rw [← curry_fst_comp, ← uncurry_eq, uncurry_curry]
  simpa using lift (𝟙 X) (𝟙 X) ≫= h

/-- Evaluation at `a` of a map to the simplicial set of maps `X ⟶ smallSpaces`. -/
private lemma lift_const_id_whiskerLeft_ev {Y : SSet.{w + 1}} (a : X _⦋0⦌)
    (g : Y ⟶ (ihom X).obj smallSpaces.{w}) :
    lift (const a) (𝟙 Y) ≫ X ◁ g ≫ (ihom.ev X).app smallSpaces.{w} = g ≫ evalAt a _ := by
  rw [evalAt_eq, lift_whiskerLeft_assoc, comp_lift_assoc, comp_const, Category.id_comp,
    Category.comp_id]

/-- **The Yoneda lemma for functors to spaces.** Let `φ : X ⟶ smallSpaces` classify a left fibration
which has an initial vertex `r` over `a`. Then the pair of `φ` and `r` is an initial vertex of the
left fibration over `Fun(X, smallSpaces)` classified by evaluation at `a`. -/
theorem isInitialVertex_of_isInitialVertex (φ : X ⟶ smallSpaces.{w}) (a : X _⦋0⦌)
    {r : ((fibration φ).total : SSet) _⦋0⦌} (hr : IsInitialVertex r)
    (hra : (fibration φ).proj.app _ r = a)
    {x : ((fibration (evalAt a smallSpaces.{w})).total : SSet) _⦋0⦌}
    (hx : (fibration (evalAt a smallSpaces.{w})).proj.app _ x = (ihomObj₀Equiv _ _).symm φ)
    (hxr : (name _).app _ x = (name φ).app _ r) : IsInitialVertex x := by
  let S := smallSpaces.{w}
  let P := (ihom X).obj S
  let R : SSet := (fibration φ).total
  let L : SSet := (fibration (evalAt a S)).total
  let pL : L ⟶ P := (fibration (evalAt a S)).proj
  let φ₁ : X ⊗ L ⟶ S := X ◁ pL ≫ (ihom.ev X).app S
  let E : SSet := (fibration φ₁).total
  -- The section `s` of `E` over `{a} ⊗ L`, and the inclusion `t` of `R` over `X ⊗ {x}`.
  let s : L ⟶ E := tautologicalSection (evalAt a S) ≫
    totalMap (lift (const a) (𝟙 L)) φ₁ (lift_const_id_whiskerLeft_ev a pL)
  have hφ₁ : lift (𝟙 X) (const x) ≫ φ₁ = φ := by
    rw [lift_whiskerLeft_assoc, const_comp, hx, lift_const_ihomObj₀Equiv_symm_ev]
  let t : R ⟶ E := totalMap (lift (𝟙 X) (const x)) φ₁ hφ₁
  have hs : s ≫ (fibration φ₁).proj = lift (const a) (𝟙 L) := by
    rw [Category.assoc, totalMap_proj, ← Category.assoc, tautologicalSection_proj,
      Category.id_comp]
  have hsn : s ≫ name φ₁ = name (evalAt a S) := by
    rw [Category.assoc, totalMap_name, tautologicalSection_name]
  have ht : t ≫ (fibration φ₁).proj = lift (fibration φ).proj (const x) := by
    rw [totalMap_proj, comp_lift, comp_const, Category.comp_id]
  have hst : s.app _ x = t.app _ r := by
    have h : (const x : Δ[0] ⟶ L) ≫ s = const r ≫ t := by
      refine total_hom_ext ?_ ?_
      · rw [Category.assoc _ s, Category.assoc _ t, hs, ht, comp_lift, comp_lift, comp_const,
          comp_const, Category.comp_id, const_comp, hra]
      · rw [Category.assoc _ s, Category.assoc _ t, hsn, totalMap_name, const_comp, const_comp, hxr]
    rw [const_comp, const_comp] at h
    simpa only [yonedaEquiv_const] using congrArg yonedaEquiv h
  obtain ⟨θ', hθ', hsθ, htθ⟩ := exists_lift_of_leftAnodyneExtensions_const
    hr.leftAnodyneExtensions_const x (fibration φ₁).proj ((fibration φ).proj ▷ L) s t
    (by rw [hs, lift_whiskerRight, const_comp, hra])
    (by rw [ht, lift_whiskerRight, Category.id_comp]) hst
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
  -- The section over `{a} ⊗ L ⊗ Δ[1]`.
  have hu : ∃ u : (K.preimage (lift (const a) (𝟙 (L ⊗ Δ[1]))) : SSet) ⟶ (fibration φ₀).total,
      u ≫ tm = const r ∧ u ≫ (fibration φ₀).proj = K.fromPreimage _ := by
    have h : const r ≫ (fibration φ).proj =
        K.fromPreimage (lift (const a) (𝟙 (L ⊗ Δ[1]))) ≫ K.ι ≫ fst _ _ := by
      rw [Subcomplex.fromPreimage_ι_assoc, lift_fst, comp_const, const_comp, hra]
    exact ⟨(isPullback_totalMap (K.ι ≫ fst _ _) φ rfl).lift _ _ h, IsPullback.lift_fst _ _ _ _,
      IsPullback.lift_snd _ _ _ _⟩
  obtain ⟨u, hu₁, hu₂⟩ := hu
  obtain ⟨G, hG₁, hG₂, hG₃⟩ := gluing.exists_lift (z := z) (p := (fibration φ₁).proj)
    (q := (fibration φ₀).proj) (θ := θ) (lift (const a) (𝟙 (L ⊗ Δ[1]))) (fst _ _ ≫ s)
    (by
      rw [Category.assoc, hs, comp_lift, comp_const, Category.comp_id, lift_whiskerLeft,
        Category.id_comp])
    u hu₂ (by
      rw [comp_lift_assoc, hu₁, ← Category.assoc u, hu₂, Subcomplex.fromPreimage_ι_assoc,
        lift_snd_assoc, Category.id_comp, ← hsθ, comp_lift_assoc, comp_lift_assoc]
      simp only [comp_const]
      rfl)
  let H₁ := (isPullback_totalMap (lift (const a) (𝟙 (L ⊗ Δ[1]))) ψ rfl).lift (G ≫ e.hom) (𝟙 _)
    (by rw [Category.assoc, he, hG₁, Category.id_comp])
  let H : L ⊗ Δ[1] ⟶ L := H₁ ≫ totalMap (curry ψ) (evalAt a S) (curry_evalAt a ψ)
  have hH₁' : H₁ ≫ totalMap (lift (const a) (𝟙 (L ⊗ Δ[1]))) ψ rfl = G ≫ e.hom :=
    IsPullback.lift_fst _ _ _ _
  have hH : H ≫ pL = curry ψ := by
    rw [Category.assoc, totalMap_proj, ← Category.assoc, IsPullback.lift_snd, Category.id_comp]
  have hH' : H ≫ name _ = G ≫ e.hom ≫ name _ := by
    rw [Category.assoc, totalMap_name, ← totalMap_name (lift (const a) (𝟙 (L ⊗ Δ[1]))) ψ rfl,
      reassoc_of% hH₁']
  have hK₀ (n : ℕ) (l : L _⦋n⦌) :
      (lift (const a) (𝟙 (L ⊗ Δ[1]))).app _ (ι₀.app _ l) ∈ K.obj (op ⦋n⦌) := by
    exact (stdSimplex.mem_initialFace_iff _ _).2 (ι₀_app_snd_apply l (Fin.last n)).le
  have hH₀ : ι₀ ≫ H = const x := by
    refine total_hom_ext ?_ ?_
    · have h : ∃ j : X ⊗ L ⟶ K, j ≫ K.ι = X ◁ ι₀ := by
        refine ⟨Subcomplex.lift (X ◁ ι₀) ?_, Subcomplex.lift_ι _ _⟩
        rintro ⟨⟨n⟩⟩ _ ⟨y, rfl⟩
        exact (stdSimplex.mem_initialFace_iff _ _).2 (ι₀_app_snd_apply y.2 (Fin.last n)).le
      obtain ⟨j, hj⟩ := h
      rw [Category.assoc, hH, ← curry_natural_left, ← hj, Category.assoc, hψ₀, reassoc_of% hj,
        whiskerLeft_fst_assoc, curry_fst_comp, const_comp, hx]
    · rw [Category.assoc, hH', const_comp, hxr]
      ext n l
      obtain ⟨⟨n⟩⟩ := n
      have hl := hK₀ n l
      have hl' : G.app _ (ι₀.app _ l) ∈ (K.preimage (gluing.π _ _ _ θ)).obj (op ⦋n⦌) := by
        have h : (gluing.π _ _ _ θ).app _ (G.app _ (ι₀.app _ l)) =
          (lift (const a) (𝟙 (L ⊗ Δ[1]))).app _ (ι₀.app _ l) := congr($(hG₁).app _ _)
        change (gluing.π _ _ _ θ).app _ _ ∈ K.obj _
        rwa [h]
      refine (he₀ n _ hl').trans ((congrArg (fun v ↦ v.val.2) (hG₃ n _ hl hl')).trans ?_)
      refine congr((name φ).app _ ($(hu₁).app _ ⟨_, hl⟩)).trans ?_
      exact congr($(const_comp r (name φ)).app _ l)
  have hH₁ : ι₁ ≫ H = 𝟙 _ := by
    refine total_hom_ext ?_ ?_
    · have h : φ₁ = uncurry pL := (uncurry_eq _).symm
      rw [Category.assoc, hH, ← curry_natural_left, hψ₁, reassoc_of% hi₁, h, curry_uncurry,
        Category.id_comp]
    · rw [Category.assoc, hH', Category.id_comp]
      ext n l
      obtain ⟨⟨n⟩⟩ := n
      refine (he₁ n (G.app _ (ι₁.app _ l)) ((const a : L ⟶ X).app _ l, l)
        congr($(hG₁).app _ (ι₁.app _ l))).trans ?_
      refine (congrArg (fun v ↦ v.val.2) congr($(hG₂).app _ (ι₁.app _ l))).trans ?_
      exact congr($(hsn).app _ l)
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

end smallSpaces

end SSet
