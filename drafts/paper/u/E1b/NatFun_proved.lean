module

public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.TypeUnion
public import TauCeti.Algebra.Module.ProjectiveLattice.DemazureChain.Basic
import TauCeti.Algebra.Module.ProjectiveLattice.DemazureChain.Cons
import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Resolution.FirstStep
import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Resolution.Local
import TauCeti.RingTheory.Perfect.PointModule.Pow
import TauCeti.RingTheory.Perfect.PointModule.VCover
import TauCeti.RingTheory.RingHom.VCover.PerfectField

public section

open CategoryTheory Finset

namespace TauCeti.AffineGrassmannian

open ProjectiveLattice

universe u

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {A B C : PerfAlg.{u} p}

local notation "𝕎" => WittVector p

/-- -/
private structure IsChain (μ : Fin n → ℕ) (Λ₀ Λ : WittLattice n A) (φ : A ⟶ B)
    (c : ℕ → WittLattice n B) : Prop where
  zero : c 0 = (perfectWittLatticeFunctor p n).map φ Λ₀
  chain : IsDemazureChain (p : 𝕎 B.obj) μ c
  last : c (univ.sup μ) = (perfectWittLatticeFunctor p n).map φ Λ

variable {μ : Fin n → ℕ} {Λ₀ Λ : WittLattice n A} {φ : A ⟶ B}

/-- -/
private theorem map_comp_apply (φ : A ⟶ B) (g : B ⟶ C) (Λ : WittLattice n A) :
    (perfectWittLatticeFunctor p n).map (φ ≫ g) Λ =
      (perfectWittLatticeFunctor p n).map g ((perfectWittLatticeFunctor p n).map φ Λ) :=
  congr($((perfectWittLatticeFunctor p n).map_comp φ g) Λ)

namespace IsChain

private theorem map {c : ℕ → WittLattice n B} (h : IsChain μ Λ₀ Λ φ c) (g : B ⟶ C) :
    IsChain μ Λ₀ Λ (φ ≫ g) fun i ↦ (perfectWittLatticeFunctor p n).map g (c i) where
  zero := by rw [h.zero, map_comp_apply]
  chain := h.chain.awayNatCastBaseChange _ (map_natCast _ p)
  last := by rw [h.last, map_comp_apply]

private theorem comp_iff {g : B ⟶ C} {c : ℕ → WittLattice n C} :
    IsChain μ Λ₀ Λ (φ ≫ g) c ↔ IsChain μ ((perfectWittLatticeFunctor p n).map φ Λ₀)
      ((perfectWittLatticeFunctor p n).map φ Λ) g c := by
  constructor <;> rintro ⟨h₀, hc, h⟩ <;> [rw [map_comp_apply] at h₀ h; rw [← map_comp_apply] at h₀ h] <;>
    exact ⟨h₀, hc, h⟩

private theorem cons {Λ₀' Λ₁ : WittLattice n B} (h₀ : (perfectWittLatticeFunctor p n).map φ Λ₀ = Λ₀')
    (h : IsModification (p : 𝕎 B.obj) #{j | 0 < μ j} Λ₀' Λ₁) {g : B ⟶ C} {c : ℕ → WittLattice n C}
    (hc : IsChain (μ - 1) Λ₁ ((perfectWittLatticeFunctor p n).map φ Λ) g c) :
    IsChain μ Λ₀ Λ (φ ≫ g)
      fun i ↦ i.casesOn ((perfectWittLatticeFunctor p n).map (φ ≫ g) Λ₀) c := by
  subst h₀
  have h₁ := h.awayNatCastBaseChange (WittVector.map g.hom.hom) (map_natCast _ p)
  have hc₀ : c 0 = Λ₁.awayNatCastBaseChange _ := hc.zero
  have h := isDemazureChain_casesOn_iff.mpr ⟨hc₀ ▸ h₁, hc.chain⟩
  rw [comp_iff, map_comp_apply]
  exact ⟨rfl, h, h.apply_sup_sub_one_add_one.symm.trans hc.last⟩

private theorem tail {c : ℕ → WittLattice n B} (h : IsChain μ Λ₀ Λ φ c) :
    IsChain (μ - 1) (c 1) ((perfectWittLatticeFunctor p n).map φ Λ) (𝟙 B) fun i ↦ c (i + 1) where
  zero := congr($((perfectWittLatticeFunctor p n).map_id B) (c 1)).symm
  chain := h.chain.tail
  last := h.chain.apply_sup_sub_one_add_one.trans <| h.last.trans
    congr($((perfectWittLatticeFunctor p n).map_id B) _).symm

private theorem eq_of_sup_eq_zero {c c' : ℕ → WittLattice n B} (hμ : univ.sup μ = 0)
    (h : IsChain μ Λ₀ Λ φ c) (h' : IsChain μ Λ₀ Λ φ c') : c = c' := by
  ext1 i
  rw [h.chain.eq_of_sup_le (hμ.trans_le i.zero_le), h'.chain.eq_of_sup_le (hμ.trans_le i.zero_le),
    h.last, h'.last]

end IsChain

/-- -/
private def IsNatural (μ : Fin n → ℕ) (Λ₀ Λ : WittLattice n A)
    (s : ∀ (T : PerfAlg.{u} p) (_ : A ⟶ T), (ℕ → WittLattice n T) → T.obj) : Prop :=
  ∀ (T T' : PerfAlg.{u} p) (φ : A ⟶ T) (g : T ⟶ T') (c : ℕ → WittLattice n T),
    IsChain μ Λ₀ Λ φ c →
      s T' (φ ≫ g) (fun i ↦ (perfectWittLatticeFunctor p n).map g (c i)) = g.hom.hom (s T φ c)

/-- -/
private def IsConstant (μ : Fin n → ℕ) (Λ₀ Λ : WittLattice n A)
    (s : ∀ (T : PerfAlg.{u} p) (_ : A ⟶ T), (ℕ → WittLattice n T) → T.obj) : Prop :=
  ∀ (T : PerfAlg.{u} p) (φ : A ⟶ T) (c c' : ℕ → WittLattice n T),
    IsChain μ Λ₀ Λ φ c → IsChain μ Λ₀ Λ φ c' → s T φ c = s T φ c'

private def HasValue (μ : Fin n → ℕ) (Λ₀ Λ : WittLattice n A)
    (s : ∀ (T : PerfAlg.{u} p) (_ : A ⟶ T), (ℕ → WittLattice n T) → T.obj) (a : A.obj) : Prop :=
  ∀ (T : PerfAlg.{u} p) (φ : A ⟶ T) (c : ℕ → WittLattice n T),
    IsChain μ Λ₀ Λ φ c → s T φ c = φ.hom.hom a

variable {s : ∀ (T : PerfAlg.{u} p) (_ : A ⟶ T), (ℕ → WittLattice n T) → T.obj}

private theorem exists_map_eq_of_isVCover {κ : Type} [Finite κ] {B : κ → PerfAlg.{u} p}
    {f : ∀ k, A ⟶ B k} (hf : (RingHom.pi fun k ↦ (f k).hom.hom).IsVCover) {t : ∀ k, (B k).obj}
    (ht : ∀ k l (C : PerfAlg.{u} p) (g₁ : B k ⟶ C) (g₂ : B l ⟶ C), f k ≫ g₁ = f l ≫ g₂ →
      g₁.hom.hom (t k) = g₂.hom.hom (t l)) :
    ∃ a, ∀ k, (f k).hom.hom a = t k := by
  let F : PerfAlg.{u} p ⥤ Type u := (Functor.const _).obj PUnit
  have hF := PointModule.isVectorBundle_unit (p := p) (F := F)
  have := hF.projective (A := A) PUnit.unit
  obtain ⟨a, ha, -⟩ := hF.isCartesian.existsUnique_restrict_eq PUnit.unit f hf t
    fun k l C g₁ g₂ hg ↦ (PointModule.restrict_unit ..).trans
      ((ht k l C g₁ g₂ hg).trans (PointModule.restrict_unit ..).symm)
  exact ⟨a, fun k ↦ (PointModule.restrict_unit ..).symm.trans (ha k)⟩

private theorem exists_hasValue (hs : IsNatural μ Λ₀ Λ s) (hconst : IsConstant μ Λ₀ Λ s)
    (h : ∀ (L : PerfAlg.{u} p) (_ : IsField L.obj) (ψ : A ⟶ L), ∃ c, IsChain μ Λ₀ Λ ψ c) :
    ∃ a, HasValue μ Λ₀ Λ s a := by
  obtain ⟨B, f, hf, hc⟩ := exists_isVCover_and_isDemazureChain (S := {μ}) (Λ₀ := Λ₀) (Λ := Λ)
    fun L hL ψ ↦ ⟨μ, rfl, (h L hL ψ).imp fun c hc ↦ ⟨hc.zero, hc.chain, hc.last⟩⟩
  replace hc : ∀ k : ({μ} : Set (Fin n → ℕ)), ∃ c, IsChain μ Λ₀ Λ (f k) c := by
    rintro ⟨_, rfl⟩
    exact (hc _).imp fun _ h ↦ ⟨h.1, h.2.1, h.2.2⟩
  choose c hc using hc
  obtain ⟨a, ha⟩ := exists_map_eq_of_isVCover hf (t := fun k ↦ s (B k) (f k) (c k))
    fun k l C g₁ g₂ hg ↦ by
      rw [← hs _ _ _ _ _ (hc k), ← hs _ _ _ _ _ (hc l), ← hg]
      exact hconst _ _ _ _ ((hc k).map g₁) (hg ▸ (hc l).map g₂)
  refine ⟨a, fun T φ d hd ↦ PerfAlg.eq_of_forall_isField fun L hL ψ ↦ ?_⟩
  let := hL.toField
  have : CharP L.obj p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr L.natCast_eq_zero
  obtain ⟨k, L', _, _, _, i, χ, hχ⟩ := RingHom.exists_perfectField_comp_eq p hf.comap_surjective
    ((φ ≫ ψ).hom.hom)
  let M : PerfAlg.{u} p := ⟨.of L', isPerfectFpAlgebra_iff.mpr ⟨inferInstance, CharP.cast_eq_zero L' p⟩⟩
  let i' : L ⟶ M := ObjectProperty.homMk (CommRingCat.ofHom i)
  let χ' : B k ⟶ M := ObjectProperty.homMk (CommRingCat.ofHom χ)
  have hi : f k ≫ χ' = φ ≫ ψ ≫ i' := by
    ext a
    exact congr($hχ a)
  refine i.injective ?_
  have h₁ := hs _ _ _ (ψ ≫ i') _ hd
  have h₂ := hs _ _ _ χ' _ (hc k)
  have h₃ := hconst _ _ _ _ (hd.map (ψ ≫ i')) (hi ▸ (hc k).map χ')
  rw [← hi, h₂, ← ha, hi, h₁] at h₃
  exact h₃.trans congr($(hi).hom.hom a)

private theorem HasValue.eq {a a' : A.obj} (ha : HasValue μ Λ₀ Λ s a) (ha' : HasValue μ Λ₀ Λ s a')
    (h : ∀ (L : PerfAlg.{u} p) (_ : IsField L.obj) (ψ : A ⟶ L), ∃ c, IsChain μ Λ₀ Λ ψ c) :
    a = a' :=
  PerfAlg.eq_of_forall_isField fun L hL ψ ↦ by
    obtain ⟨c, hc⟩ := h L hL ψ
    rw [← ha L ψ c hc, ha' L ψ c hc]

/-- -/
private noncomputable def shift (Λ₀ : WittLattice n A)
    (s : ∀ (T : PerfAlg.{u} p) (_ : A ⟶ T), (ℕ → WittLattice n T) → T.obj) (φ : A ⟶ B)
    (T : PerfAlg.{u} p) (g : B ⟶ T) (c : ℕ → WittLattice n T) : T.obj :=
  s T (φ ≫ g) fun i ↦ i.casesOn ((perfectWittLatticeFunctor p n).map (φ ≫ g) Λ₀) c

private theorem IsNatural.shift (hs : IsNatural μ Λ₀ Λ s) (φ : A ⟶ B) {Λ₀' Λ₁ : WittLattice n B}
    (h₀ : (perfectWittLatticeFunctor p n).map φ Λ₀ = Λ₀')
    (h : IsModification (p : 𝕎 B.obj) #{j | 0 < μ j} Λ₀' Λ₁) :
    IsNatural (μ - 1) Λ₁ ((perfectWittLatticeFunctor p n).map φ Λ) (shift Λ₀ s φ) := by
  intro T T' ψ g c hc
  rw [AffineGrassmannian.shift, AffineGrassmannian.shift, ← hs _ _ _ g _ (hc.cons h₀ h), Category.assoc]
  congr 1
  ext1 i
  cases i with
  | zero =>
    exact (congrArg (fun χ ↦ (perfectWittLatticeFunctor p n).map χ Λ₀)
      (Category.assoc φ ψ g).symm).trans (map_comp_apply _ _ _)
  | succ i => rfl

private theorem HasValue.map {a : A.obj} (h : HasValue μ Λ₀ Λ s a) (g : A ⟶ B) :
    HasValue μ ((perfectWittLatticeFunctor p n).map g Λ₀) ((perfectWittLatticeFunctor p n).map g Λ)
      (fun T φ ↦ s T (g ≫ φ)) (g.hom.hom a) :=
  fun T φ c hc ↦ h T (g ≫ φ) c (IsChain.comp_iff.mpr hc)

private theorem shift_comp (φ : A ⟶ B) (g : B ⟶ C) :
    (fun (T : PerfAlg.{u} p) (ψ : C ⟶ T) ↦ shift Λ₀ s φ T (g ≫ ψ)) = shift Λ₀ s (φ ≫ g) := by
  ext T ψ c
  simp only [shift, Category.assoc]

private theorem eq_of_isField {A L : PerfAlg.{u} p} {Λ₀ Λ : WittLattice n A}
    {s : ∀ (T : PerfAlg.{u} p) (_ : A ⟶ T), (ℕ → WittLattice n T) → T.obj}
    (hs : IsNatural μ Λ₀ Λ s) (hL : IsField L.obj) (χ : A ⟶ L) 
    (ih : ∀ {A : PerfAlg.{u} p} {Λ₀ Λ : WittLattice n A}
    {s : ∀ (T : PerfAlg.{u} p) (_ : A ⟶ T), (ℕ → WittLattice n T) → T.obj}, IsNatural (μ - 1) Λ₀ Λ s → IsConstant (μ - 1) Λ₀ Λ s)
    {c c' : ℕ → WittLattice n L} (hc : IsChain μ Λ₀ Λ χ c) (hc' : IsChain μ Λ₀ Λ χ c') :
    s L χ c = s L χ c' := by
  -- The value of `s` on the chains that start with `Λ₀` and `Λ₁`.
  let v (T : PerfAlg.{u} p) (φ : L ⟶ T) (Λ₁ : WittLattice n T) : T.obj :=
    Classical.epsilon (HasValue (μ - 1) Λ₁ ((perfectWittLatticeFunctor p n).map (χ ≫ φ) Λ)
      (shift Λ₀ s (χ ≫ φ)))
  have hv {T : PerfAlg.{u} p} {φ : L ⟶ T} {Λ₀' Λ₁ : WittLattice n T}
      (h₀ : (perfectWittLatticeFunctor p n).map (χ ≫ φ) Λ₀ = Λ₀')
      (h : IsModification (p : 𝕎 T.obj) #{j | 0 < μ j} Λ₀' Λ₁)
      (hΛ : ∀ (M : PerfAlg.{u} p) (_ : IsField M.obj) (ψ : T ⟶ M), ∃ d,
        IsChain (μ - 1) Λ₁ ((perfectWittLatticeFunctor p n).map (χ ≫ φ) Λ) ψ d) :
      HasValue (μ - 1) Λ₁ ((perfectWittLatticeFunctor p n).map (χ ≫ φ) Λ) (shift Λ₀ s (χ ≫ φ)) (v T φ Λ₁) :=
    Classical.epsilon_spec (exists_hasValue (hs.shift _ h₀ h) (ih (hs.shift _ h₀ h)) hΛ)
  have key {c : ℕ → WittLattice n L} (hc : IsChain μ Λ₀ Λ χ c) : s L χ c = v L (𝟙 L) (c 1) := by
    have hχ : χ ≫ 𝟙 L = χ := Category.comp_id χ
    have h := hv (φ := 𝟙 L) (Λ₁ := c 1) (by rw [hχ]) (hc.zero ▸ hc.chain 0) fun M _ ψ ↦
      ⟨_, by simpa [hχ] using hc.tail.map ψ⟩
    refine .trans ?_ (h L (𝟙 L) _ (hχ.symm ▸ hc.tail))
    rw [shift, hχ, hχ, ← hc.zero]
    congr 1
    ext1 i
    cases i <;> rfl
  rw [key hc, key hc']
  refine apply_eq_of_exists_isDemazureChain_sub_one hL (Λ₀ := (perfectWittLatticeFunctor p n).map χ Λ₀)
    (Λ := (perfectWittLatticeFunctor p n).map χ Λ) (fun T T' φ g Λ₀' Λ₁ h₀ h hΛ ↦ ?_) (hc.zero ▸ hc.chain 0) (hc'.zero ▸ hc'.chain 0) 
    ⟨_, rfl, hc.chain.tail, hc.chain.apply_sup_sub_one_add_one.trans hc.last⟩ 
    ⟨_, rfl, hc'.chain.tail, hc'.chain.apply_sup_sub_one_add_one.trans hc'.last⟩ 
  rw [← map_comp_apply] at h₀
  replace hΛ (M : PerfAlg.{u} p) (hM : IsField M.obj) (ψ : T ⟶ M) :
      ∃ d, IsChain (μ - 1) Λ₁ ((perfectWittLatticeFunctor p n).map (χ ≫ φ) Λ) ψ d :=
    (hΛ M hM ψ).imp fun d ⟨h₀, h, h₁⟩ ↦ ⟨h₀, h, by rw [h₁, map_comp_apply, map_comp_apply]⟩
  have hΛ' (M : PerfAlg.{u} p) (hM : IsField M.obj) (ψ : T' ⟶ M) :
      ∃ d, IsChain (μ - 1) ((perfectWittLatticeFunctor p n).map g Λ₁)
        ((perfectWittLatticeFunctor p n).map (χ ≫ φ ≫ g) Λ) ψ d := by
    refine (hΛ M hM (g ≫ ψ)).imp fun d hd ↦ ?_
    rwa [← Category.assoc, map_comp_apply (χ ≫ φ), ← IsChain.comp_iff]
  have hval := (hv h₀ h hΛ).map g
  rw [shift_comp, ← map_comp_apply, Category.assoc] at hval
  refine (hv ?_ (h.awayNatCastBaseChange _ (map_natCast _ p)) hΛ').eq hval hΛ'
  rw [← Category.assoc, map_comp_apply, h₀]
  rfl

private theorem isConstant (μ : Fin n → ℕ) {A : PerfAlg.{u} p} {Λ₀ Λ : WittLattice n A}
    {s : ∀ (T : PerfAlg.{u} p) (_ : A ⟶ T), (ℕ → WittLattice n T) → T.obj}
    (hs : IsNatural μ Λ₀ Λ s) : IsConstant μ Λ₀ Λ s := by
  induction hm : univ.sup μ using Nat.strong_induction_on generalizing μ A with | _ m ih
  refine fun T φ c c' hc hc' ↦ PerfAlg.eq_of_forall_isField fun L hL ψ ↦ ?_
  rw [← hs _ _ _ _ _ hc, ← hs _ _ _ _ _ hc']
  obtain h₀ | h₀ := Nat.eq_zero_or_pos (univ.sup μ)
  · rw [hc.eq_of_sup_eq_zero h₀ hc']
  · have hlt : univ.sup (μ - 1) < m := hm ▸ (Finset.sup_lt_iff h₀).mpr fun j _ ↦
      (Nat.sub_le_sub_right (le_sup (mem_univ j)) 1).trans_lt (Nat.sub_lt h₀ one_pos)
    exact eq_of_isField hs hL _ (fun hs ↦ ih _ hlt _ hs rfl) (hc.map ψ) (hc'.map ψ)

end TauCeti.AffineGrassmannian
