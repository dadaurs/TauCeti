/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.LastVertex
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.ExtendFibration

/-!
# Localizing coCartesian fibrations over unions of faces

Let `B` be a subcomplex of `Δ[n]` and `p : X ⟶ B` a coCartesian fibration. We compare the fibres of
`p` with the localizations at the coCartesian edges of the parts of `X` over subcomplexes of `B`.

* Over a face with last vertex `t`, the localization is the fibre over `t`
  (`SSet.CoCartesianFibration.isMarkedEquivalence_fiber_face`), since the face contracts to `t`.
* Over a horn `Λ[n, k]` with `0 < k`, it is the fibre over the last vertex `n`
  (`SSet.CoCartesianFibration.isMarkedEquivalence_fiber_horn`).

For the second statement, the horn is a union of faces. A union of faces with a common last vertex
`t` is treated by induction on their number, as marked equivalences are stable under cobase change.
If `k < n`, then the only face of the horn that does not contain `n` meets the others in the horn
`Λ[n - 1, k]`, and one concludes by induction on `n`.

## References

* J. Lurie, *Higher Topos Theory*, Proposition 3.3.4.2.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial

namespace SSet

namespace stdSimplex

variable {n : ℕ}

/-- The homotopy of `Δ[n]` which moves every vertex `x` to `max x t`. -/
private def toMax (t : Fin (n + 1)) : (Δ[n] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[n] where
  app m := ↾fun p ↦ objMk
    ⟨fun k ↦ if asOrderHom p.2 k = 0 then asOrderHom p.1 k else max (asOrderHom p.1 k) t,
      fun k l hkl ↦ by
        have h₁ := (asOrderHom p.1).monotone hkl
        have h₂ := (asOrderHom p.2).monotone hkl
        dsimp only
        split_ifs with hk hl hl
        · exact h₁
        · exact h₁.trans (le_max_left _ _)
        · exact absurd (Fin.le_zero_iff.1 (hl ▸ h₂)) hk
        · exact max_le_max_right _ h₁⟩
  naturality m m' φ := by
    ext p
    rfl

private lemma toMax_app_apply (t : Fin (n + 1)) {m : ℕ} (x : (Δ[n] : SSet.{u}) _⦋m⦌)
    (e : (Δ[1] : SSet.{u}) _⦋m⦌) (k : Fin (m + 1)) :
    dsimp% ((toMax t).app _ (x, e) : (Δ[n] : SSet.{u}) _⦋m⦌) k =
      if e k = 0 then x k else max (x k) t := rfl

/-- The standard simplex contracts to its last vertex, relative to this vertex. -/
lemma exists_contraction_last (n : ℕ) : ∃ c : (Δ[n] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[n], ι₀ ≫ c = 𝟙 _ ∧
    ι₁ ≫ c = SSet.const (obj₀Equiv.symm (Fin.last n)) ∧
      lift (SSet.const (obj₀Equiv.symm (Fin.last n))) (𝟙 Δ[1]) ≫ c =
        SSet.const (obj₀Equiv.symm (Fin.last n)) := by
  refine ⟨toMax (Fin.last n), ?_, ?_, ?_⟩
  · ext ⟨⟨m⟩⟩ x
    rfl
  · ext ⟨⟨m⟩⟩ x k
    exact congrArg Fin.val (max_eq_right (Fin.le_last (x k)))
  · ext ⟨⟨m⟩⟩ e k
    refine congrArg Fin.val ((toMax_app_apply.{u} (Fin.last n) _ e k).trans ?_)
    exact (if_congr Iff.rfl rfl (max_self (Fin.last n))).trans (ite_self _)

/-- A face contracts to its last vertex. -/
private lemma exists_contraction_face (T : Finset (Fin (n + 1))) {t : Fin (n + 1)} (ht : t ∈ T)
    (htT : ∀ x ∈ T, x ≤ t) :
    ∃ (v : (face.{u} T : SSet) _⦋0⦌) (c : (face.{u} T : SSet) ⊗ Δ[1] ⟶ face.{u} T),
      v.val = obj₀Equiv.symm t ∧ ι₀ ≫ c = 𝟙 _ ∧ ι₁ ≫ c = SSet.const v ∧
        lift (SSet.const v) (𝟙 Δ[1]) ≫ c = SSet.const v := by
  let K : (Δ[n] : SSet.{u}).Subcomplex := face T
  let v : (K : SSet) _⦋0⦌ := ⟨obj₀Equiv.symm t, (mem_face_iff _ _).2 fun _ ↦ ht⟩
  let c : (K : SSet) ⊗ Δ[1] ⟶ K := Subcomplex.lift (K.ι ▷ _ ≫ toMax t) (by
    rintro ⟨⟨m⟩⟩ _ ⟨⟨x, e⟩, rfl⟩
    have hx := (mem_face_iff T x.val).1 x.property
    refine (mem_face_iff T _).2 fun i ↦ ?_
    refine toMax_app_apply.{u} t x.val e i ▸ ?_
    split_ifs
    · exact hx i
    · rwa [max_eq_right (htT _ (hx i))])
  have hc : c ≫ K.ι = K.ι ▷ _ ≫ toMax t := Subcomplex.lift_ι _ _
  refine ⟨v, c, rfl, ?_, ?_, ?_⟩
  · rw [← cancel_mono K.ι, Category.assoc, hc]
    ext ⟨⟨m⟩⟩ x
    rfl
  · rw [← cancel_mono K.ι, Category.assoc, hc]
    ext ⟨⟨m⟩⟩ x k
    exact congrArg Fin.val (max_eq_right (htT _ ((mem_face_iff T x.val).1 x.property k)))
  · rw [← cancel_mono K.ι, Category.assoc, hc]
    ext ⟨⟨m⟩⟩ e k
    refine congrArg Fin.val ((toMax_app_apply.{u} t _ e k).trans ?_)
    exact (if_congr Iff.rfl rfl (max_self t)).trans (ite_self _)

end stdSimplex

private lemma iSup_inf_eq_iSup_inf {X : SSet.{u}} {ι : Type*} (s : Finset ι)
    (f : ι → X.Subcomplex) (K : X.Subcomplex) :
    (⨆ i ∈ s, f i) ⊓ K = ⨆ i ∈ s, f i ⊓ K := by
  ext m x
  simp only [Subfunctor.min_obj, Subfunctor.iSup_obj, Set.mem_inter_iff, Set.mem_iUnion]
  exact ⟨fun ⟨⟨i, hi, hx⟩, hK⟩ ↦ ⟨i, hi, hx, hK⟩, fun ⟨i, hi, hx, hK⟩ ↦ ⟨⟨i, hi, hx⟩, hK⟩⟩

namespace CoCartesianFibration

variable {X : SSet.{u}} {n : ℕ} {B : (Δ[n] : SSet.{u}).Subcomplex} (p : X ⟶ B)

/-- The inclusion of the fibre over the vertex `t` in the part of `X` over `K` is a marked
equivalence. -/
private def IsFiberEquivalence (K : (Δ[n] : SSet.{u}).Subcomplex) (t : Fin (n + 1)) : Prop :=
  ∃ h : fiber (p ≫ B.ι) (stdSimplex.obj₀Equiv.symm t) ≤ K.preimage (p ≫ B.ι),
    IsMarkedEquivalence (Subcomplex.homOfLE h) (coCartesianEdges p _) (coCartesianEdges p _)

variable {p} in
private lemma isPullback_of_le {K : (Δ[n] : SSet.{u}).Subcomplex} (hK : K ≤ B) :
    IsPullback (K.preimage (p ≫ B.ι)).ι (K.fromPreimage (p ≫ B.ι)) p (Subcomplex.homOfLE hK) := by
  have h := Subcomplex.isPullback_preimage K (p ≫ B.ι)
  refine ⟨⟨?_⟩, ⟨PullbackCone.IsLimit.mk _ (fun s ↦ h.lift s.fst s.snd ?_)
    (fun s ↦ h.lift_fst _ _ _) (fun s ↦ h.lift_snd _ _ _)
    fun s m h₁ h₂ ↦ h.hom_ext (by simpa using h₁) (by simpa using h₂)⟩⟩
  · rw [← cancel_mono B.ι, Category.assoc, Category.assoc]
    exact h.w
  · rw [reassoc_of% s.condition]
    rfl

variable {p} in
/-- Cobase change: if `K₁ ⊓ K₂ ⟶ K₂` induces a marked equivalence, then so does
`K₁ ⟶ K₁ ⊔ K₂`. -/
private lemma IsFiberEquivalence.sup {K₁ K₂ : (Δ[n] : SSet.{u}).Subcomplex} {s t : Fin (n + 1)}
    (h₁ : IsFiberEquivalence p K₁ t) (h₂ : IsFiberEquivalence p K₂ s)
    (h₁₂ : IsFiberEquivalence p (K₁ ⊓ K₂) s) : IsFiberEquivalence p (K₁ ⊔ K₂) t := by
  let q := p ≫ B.ι
  obtain ⟨i₁, h₁⟩ := h₁
  obtain ⟨_, h₂⟩ := h₂
  obtain ⟨i₁₂, h₁₂⟩ := h₁₂
  have hle : (K₁ ⊓ K₂).preimage q ≤ K₂.preimage q := fun _ _ hx ↦ hx.2
  have h : IsMarkedEquivalence (Subcomplex.homOfLE hle) (coCartesianEdges p _)
      (coCartesianEdges p _) := h₁₂.of_comp_left (fun _ hv ↦ hv) h₂
  have sq : Subcomplex.BicartSq ((K₁ ⊓ K₂).preimage q) (K₂.preimage q) (K₁.preimage q)
      ((K₁ ⊔ K₂).preimage q) :=
    { sup_eq := by
        ext m x
        exact or_comm
      inf_eq := by
        ext m x
        exact and_comm }
  have hpo := h.of_isPushout sq.isPushout (U := coCartesianEdges p (K₁.preimage q))
    fun _ hv ↦ hv
  have hU : (Subcomplex.homOfLE sq.le₂₄).app _ '' coCartesianEdges p (K₂.preimage q) ∪
      (Subcomplex.homOfLE sq.le₃₄).app _ '' coCartesianEdges p (K₁.preimage q) =
        coCartesianEdges p ((K₁ ⊔ K₂).preimage q) := by
    ext ⟨x, hx⟩
    constructor
    · rintro (⟨y, hy, hyx⟩ | ⟨y, hy, hyx⟩) <;> rw [← hyx] <;> exact hy
    · rintro hx'
      obtain hx | hx := hx
      · exact Or.inr ⟨⟨x, hx⟩, hx', rfl⟩
      · exact Or.inl ⟨⟨x, hx⟩, hx', rfl⟩
  rw [hU] at hpo
  exact ⟨i₁.trans sq.le₃₄, h₁.comp hpo⟩

variable [CoCartesianFibration p]

/-- Over a subcomplex which contracts to the vertex `t`, the fibre over `t` is the localization. -/
private lemma isFiberEquivalence_of_contraction {K : (Δ[n] : SSet.{u}).Subcomplex} (hK : K ≤ B)
    {t : Fin (n + 1)} (v : (K : SSet) _⦋0⦌) (hv : v.val = stdSimplex.obj₀Equiv.symm t)
    (c : (K : SSet) ⊗ Δ[1] ⟶ K) (hc₀ : ι₀ ≫ c = 𝟙 _) (hc₁ : ι₁ ≫ c = const v)
    (hcv : lift (const v) (𝟙 Δ[1]) ≫ c = const v) : IsFiberEquivalence p K t := by
  rw [IsFiberEquivalence, ← hv]
  let i : (K : SSet) ⟶ B := Subcomplex.homOfLE hK
  have hi : fiber (p ≫ B.ι) v.val = fiber p (i.app _ v) := by
    ext m x
    rw [mem_fiber_iff, mem_fiber_iff]
    exact ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩
  have hle : fiber (p ≫ B.ι) v.val ≤ K.preimage (p ≫ B.ι) := by
    intro m x hx
    rw [mem_fiber_iff] at hx
    change (p ≫ B.ι).app m x ∈ K.obj m
    rw [hx]
    exact K.map _ v.property
  generalize fiber (p ≫ B.ι) v.val = F at hi hle
  subst hi
  exact ⟨hle, isMarkedEquivalence_fiber i (isPullback_of_le hK) v c hc₀ hc₁ hcv hle⟩

/-- Over a face with last vertex `t`, the fibre over `t` is the localization. -/
private lemma isFiberEquivalence_face (T : Finset (Fin (n + 1))) (hT : stdSimplex.face T ≤ B)
    {t : Fin (n + 1)} (ht : t ∈ T) (htT : ∀ x ∈ T, x ≤ t) :
    IsFiberEquivalence p (stdSimplex.face T) t := by
  obtain ⟨v, c, hv, hc₀, hc₁, hc₂⟩ := stdSimplex.exists_contraction_face.{u} T ht htT
  exact isFiberEquivalence_of_contraction p hT v hv c hc₀ hc₁ hc₂

/-- Over a union of faces with last vertex `t`, the fibre over `t` is the localization. -/
private lemma isFiberEquivalence_iSup {t : Fin (n + 1)} :
    ∀ (m : ℕ) (𝒯 : Finset (Finset (Fin (n + 1)))), 𝒯.card = m → 𝒯.Nonempty →
      (∀ T ∈ 𝒯, stdSimplex.face T ≤ B) → (∀ T ∈ 𝒯, t ∈ T ∧ ∀ x ∈ T, x ≤ t) →
        IsFiberEquivalence p (⨆ T ∈ 𝒯, stdSimplex.face T) t := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro 𝒯 hm h𝒯 hB ht
    obtain ⟨T, hT⟩ := h𝒯
    obtain ⟨𝒯', hT', rfl⟩ : ∃ 𝒯', T ∉ 𝒯' ∧ insert T 𝒯' = 𝒯 :=
      ⟨𝒯.erase T, by simp, Finset.insert_erase hT⟩
    have hface := isFiberEquivalence_face p T (hB _ hT) (ht _ hT).1 (ht _ hT).2
    obtain rfl | hne := 𝒯'.eq_empty_or_nonempty
    · simpa using hface
    rw [Finset.card_insert_of_notMem hT'] at hm
    rw [Finset.iSup_insert, sup_comm]
    refine (ih _ (by omega) 𝒯' rfl hne (fun U hU ↦ hB _ (Finset.mem_insert_of_mem hU))
      fun U hU ↦ ht _ (Finset.mem_insert_of_mem hU)).sup hface ?_
    have h : (⨆ U ∈ 𝒯', stdSimplex.face.{u} U) ⊓ stdSimplex.face T =
        ⨆ U ∈ 𝒯'.image (· ∩ T), stdSimplex.face U := by
      rw [Finset.iSup_finset_image, iSup_inf_eq_iSup_inf]
      simp only [stdSimplex.face_inter_face]
    rw [h]
    refine ih (𝒯'.image (· ∩ T)).card (Finset.card_image_le.trans_lt (by omega)) _ rfl
      (hne.image _) ?_ ?_
    · intro U hU
      obtain ⟨V, hV, rfl⟩ := Finset.mem_image.1 hU
      exact ((stdSimplex.face_le_face_iff _ _).2 Finset.inter_subset_left).trans
        (hB _ (Finset.mem_insert_of_mem hV))
    · intro U hU
      obtain ⟨V, hV, rfl⟩ := Finset.mem_image.1 hU
      exact ⟨Finset.mem_inter.2 ⟨(ht _ (Finset.mem_insert_of_mem hV)).1, (ht _ hT).1⟩,
        fun x hx ↦ (ht _ hT).2 x (Finset.mem_inter.1 hx).2⟩

/-- Let `T` be a set of vertices with last element `t`, and let `i` be an element of `T` which is
not the first one. Over the horn with vertices `T` which omits the face opposite to `i`, the fibre
over `t` is the localization. -/
private lemma isFiberEquivalence_horn (i : Fin (n + 1)) :
    ∀ (m : ℕ) (T : Finset (Fin (n + 1))), T.card = m →
      (∀ j ∈ T.erase i, stdSimplex.face (T.erase j) ≤ B) → i ∈ T →
      (∃ a ∈ T, a < i) → ∀ t ∈ T, (∀ x ∈ T, x ≤ t) →
        IsFiberEquivalence p (⨆ U ∈ (T.erase i).image T.erase, stdSimplex.face U) t := by
  intro m
  induction m with
  | zero =>
    intro T hT _ hi
    rw [Finset.card_eq_zero.1 hT] at hi
    simp at hi
  | succ m ih =>
    intro T hm hB hi ⟨a, ha, hai⟩ t ht htT
    obtain rfl | hit := eq_or_ne i t
    · refine isFiberEquivalence_iSup p _ _ rfl ⟨T.erase a, ?_⟩ ?_ ?_
      · exact Finset.mem_image_of_mem _ (Finset.mem_erase.2 ⟨hai.ne, ha⟩)
      · intro U hU
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hU
        exact hB j hj
      · intro U hU
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hU
        exact ⟨Finset.mem_erase.2 ⟨(Finset.ne_of_mem_erase hj).symm, ht⟩,
          fun x hx ↦ htT x (Finset.mem_of_mem_erase hx)⟩
    have hit' : i < t := lt_of_le_of_ne (htT i hi) hit
    -- The union of the faces that contain `t`, and the face opposite to `t`.
    have h₁ : (⨆ U ∈ (T.erase i).image T.erase, stdSimplex.face.{u} U) =
        (⨆ U ∈ ((T.erase i).erase t).image T.erase, stdSimplex.face.{u} U) ⊔
          stdSimplex.face (T.erase t) := by
      rw [← Finset.insert_erase (Finset.mem_erase.2 ⟨hit.symm, ht⟩ : t ∈ T.erase i),
        Finset.image_insert, Finset.iSup_insert, sup_comm, Finset.erase_insert_eq_erase,
        Finset.erase_idem]
    have h₂ : (⨆ U ∈ ((T.erase i).erase t).image T.erase, stdSimplex.face.{u} U) ⊓
        stdSimplex.face (T.erase t) =
          ⨆ U ∈ ((T.erase t).erase i).image (T.erase t).erase, stdSimplex.face U := by
      rw [Finset.iSup_finset_image, Finset.iSup_finset_image, iSup_inf_eq_iSup_inf,
        Finset.erase_right_comm]
      refine iSup_congr fun j ↦ iSup_congr fun _ ↦ ?_
      rw [stdSimplex.face_inter_face]
      congr 1
      ext x
      simp only [Finset.mem_inter, Finset.mem_erase]
      tauto
    have hiT : i ∈ T.erase t := Finset.mem_erase.2 ⟨hit, hi⟩
    let s := (T.erase t).max' ⟨i, hiT⟩
    have hs : s ∈ T.erase t := Finset.max'_mem _ _
    have hsT (x) (hx : x ∈ T.erase t) : x ≤ s := Finset.le_max' _ _ hx
    have htB : stdSimplex.face.{u} (T.erase t) ≤ B :=
      hB t (Finset.mem_erase.2 ⟨hit.symm, ht⟩)
    rw [h₁]
    refine IsFiberEquivalence.sup (isFiberEquivalence_iSup p _ _ rfl ⟨T.erase a, ?_⟩ ?_ ?_)
      (isFiberEquivalence_face p _ htB hs hsT) ?_
    · exact Finset.mem_image_of_mem _
        (Finset.mem_erase.2 ⟨(hai.trans hit').ne, Finset.mem_erase.2 ⟨hai.ne, ha⟩⟩)
    · intro U hU
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hU
      exact hB j (Finset.mem_of_mem_erase hj)
    · intro U hU
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hU
      exact ⟨Finset.mem_erase.2 ⟨(Finset.ne_of_mem_erase hj).symm, ht⟩,
        fun x hx ↦ htT x (Finset.mem_of_mem_erase hx)⟩
    · rw [h₂]
      exact ih (T.erase t) (by rw [Finset.card_erase_of_mem ht]; omega)
        (fun j _ ↦ ((stdSimplex.face_le_face_iff _ _).2 (Finset.erase_subset _ _)).trans htB) hiT
        ⟨a, Finset.mem_erase.2 ⟨(hai.trans hit').ne, ha⟩, hai⟩ s hs hsT

/-- **The localization over a face.** Let `p` be a coCartesian fibration over a subcomplex `B` of
`Δ[n]` that contains the face with vertices `T`, and let `t` be the last element of `T`. The
inclusion of the fibre over `t` in the part of the total space over this face is a marked
equivalence for the coCartesian edges. -/
theorem isMarkedEquivalence_fiber_face (T : Finset (Fin (n + 1))) (hT : stdSimplex.face T ≤ B)
    {t : Fin (n + 1)} (ht : t ∈ T) (htT : ∀ x ∈ T, x ≤ t)
    (h : fiber (p ≫ B.ι) (stdSimplex.obj₀Equiv.symm t) ≤
      (stdSimplex.face T).preimage (p ≫ B.ι)) :
    IsMarkedEquivalence (Subcomplex.homOfLE h) (coCartesianEdges p _) (coCartesianEdges p _) :=
  (isFiberEquivalence_face p T hT ht htT).2

/-- **The localization over a horn.** Let `p` be a coCartesian fibration over the horn `Λ[n, k]`,
where `0 < k`. The inclusion of the fibre over the last vertex in the total space is a marked
equivalence for the coCartesian edges. -/
theorem isMarkedEquivalence_fiber_horn {X : SSet.{u}} {n : ℕ} {k : Fin (n + 1)} (hk : 0 < k)
    (p : X ⟶ Λ[n, k]) [CoCartesianFibration p]
    (h : fiber (p ≫ Λ[n, k].ι) (stdSimplex.obj₀Equiv.symm (Fin.last n)) ≤
      Λ[n, k].preimage (p ≫ Λ[n, k].ι)) :
    IsMarkedEquivalence (Subcomplex.homOfLE h) (coCartesianEdges p _) (coCartesianEdges p _) := by
  have hhorn : (⨆ U ∈ (Finset.univ.erase k).image Finset.univ.erase, stdSimplex.face.{u} U) =
      Λ[n, k] := by
    rw [Finset.iSup_finset_image, horn_eq_iSup]
    ext m x
    simp [Finset.compl_singleton]
  have hle (j) (hj : j ∈ Finset.univ.erase k) :
      stdSimplex.face.{u} (Finset.univ.erase j) ≤ Λ[n, k] := by
    rw [← hhorn]
    exact le_iSup₂_of_le _ (Finset.mem_image_of_mem _ hj) le_rfl
  have key := isFiberEquivalence_horn p k _ Finset.univ rfl hle (Finset.mem_univ _)
    ⟨0, Finset.mem_univ _, hk⟩ (Fin.last n) (Finset.mem_univ _) fun x _ ↦ Fin.le_last x
  rw [hhorn] at key
  exact key.2

end CoCartesianFibration

end SSet
