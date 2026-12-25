module

public import TauCeti.RingTheory.WittVector.DeterminantLine.Canonical
public import TauCeti.RingTheory.Filtration.Demazure.CompleteFlag
import TauCeti.RingTheory.Filtration.Demazure.ProjectiveDimension
import TauCeti.RingTheory.RingHom.VCover.ValuationRing
import TauCeti.RingTheory.WittVector.DemazureFiltration.ValuationRing
import TauCeti.RingTheory.Localization.Reduced
import TauCeti.RingTheory.Perfect.Basic
import TauCeti.RingTheory.Perfect.Pi
import TauCeti.FieldTheory.Perfect
import TauCeti.RingTheory.WittVector.Units
import TauCeti.LinearAlgebra.TensorProduct.Submodule

public section

open Finset Function TensorProduct _root_.WittVector

universe u

namespace TauCeti.WittVector

variable {p : ℕ} [Fact p.Prime]

local notation "𝕎" => WittVector p

section BaseChange

variable {A B C M : Type*} [CommRing A] [CommRing B] [CommRing C] [Algebra A B] [Algebra A C]
  [Algebra B C] [IsScalarTower A B C] [AddCommGroup M] [Module A M]

/-- An intersection of base changes to `C` can be computed after base change to `B`. -/
private theorem inf_baseChange_baseChange_eq {N N' L : Submodule A M}
    (h : N.baseChange C ⊓ N'.baseChange C = L.baseChange C) :
    (N.baseChange B).baseChange C ⊓ (N'.baseChange B).baseChange C =
      (L.baseChange B).baseChange C := by
  let ε := AlgebraTensorModule.cancelBaseChange A B C C M
  have hε (N : Submodule A M) :
      ((N.baseChange B).baseChange C).map ε.toLinearMap = N.baseChange C := by simp [ε]
  apply Submodule.map_injective_of_injective ε.injective
  rw [Submodule.map_inf _ ε.injective, hε, hε, hε, h]

end BaseChange

section Adjacent

variable {A : Type u} [CommRing A] [PerfectRing A p] {I : Ideal (WittVector p A)} {Q : Type*}
  [AddCommGroup Q] [Module (WittVector p A) Q] {κ κ' : Type*} [Fintype κ] [Fintype κ']
  {μ : κ → ℕ} {ν : κ' → ℕ}

/-- detection for variable ideal -/
private theorem mem_N_of_forall_one_tmul_mem (hA : (p : A) = 0) (hI : I = Ideal.span {(p : 𝕎 A)})
    {ι : Type*} {K : ι → Type*} [∀ i, CommRing (K i)] [∀ i, IsReduced (K i)]
    [∀ i, Algebra (𝕎 A) (𝕎 (K i))] {f : ∀ i, A →+* K i} (hf : Injective (RingHom.pi f))
    (halg : ∀ i, algebraMap (𝕎 A) (𝕎 (K i)) = WittVector.map (f i))
    (F : I.DemazureFiltration μ Q) {j : ℕ} {x : Q}
    (hx : ∀ i, (1 : 𝕎 (K i)) ⊗ₜ[𝕎 A] x ∈ (F.N j).baseChange (𝕎 (K i))) : x ∈ F.N j := by
  subst hI
  exact (mem_demazureFiltration_N_iff_of_injective hA hf halg F j x).2 hx

/-- steps -/
private theorem N_eq_of_forall_baseChange_eq (hA : (p : A) = 0) (hI : I = Ideal.span {(p : 𝕎 A)})
    {ι : Type*} {K : ι → Type*} [∀ i, CommRing (K i)] [∀ i, IsReduced (K i)]
    [∀ i, Algebra (𝕎 A) (𝕎 (K i))] {f : ∀ i, A →+* K i} (hf : Injective (RingHom.pi f))
    (halg : ∀ i, algebraMap (𝕎 A) (𝕎 (K i)) = WittVector.map (f i))
    (F : I.DemazureFiltration μ Q) (G : I.DemazureFiltration ν Q) {j l : ℕ}
    (h : ∀ i, (F.N j).baseChange (𝕎 (K i)) = (G.N l).baseChange (𝕎 (K i))) : F.N j = G.N l :=
  le_antisymm
    (fun _ hx ↦ mem_N_of_forall_one_tmul_mem hA hI hf halg G fun i ↦
      h i ▸ Submodule.tmul_mem_baseChange_of_mem _ hx)
    (fun _ hx ↦ mem_N_of_forall_one_tmul_mem hA hI hf halg F fun i ↦
      h i ▸ Submodule.tmul_mem_baseChange_of_mem _ hx)

/-- inf -/
private theorem inf_N_eq (hA : (p : A) = 0)
    (hI : I = Ideal.span {(p : 𝕎 A)}) {ι : Type*} {K : ι → Type*} [∀ i, CommRing (K i)]
    [∀ i, IsReduced (K i)] [∀ i, Algebra (𝕎 A) (𝕎 (K i))] {f : ∀ i, A →+* K i}
    (hf : Injective (RingHom.pi f))
    (halg : ∀ i, algebraMap (𝕎 A) (𝕎 (K i)) = WittVector.map (f i))
    (F : I.DemazureFiltration μ Q) (G : I.DemazureFiltration ν Q) {j l : ℕ} (hjl : j ≤ l)
    (h : ∀ i, (F.N j).baseChange (𝕎 (K i)) ⊓ (G.N j).baseChange (𝕎 (K i)) =
      (F.N l).baseChange (𝕎 (K i))) : F.N j ⊓ G.N j = F.N l := by
  refine le_antisymm (fun x hx ↦ ?_) (le_inf (F.antitone hjl) fun x hx ↦ ?_)
  · exact mem_N_of_forall_one_tmul_mem hA hI hf halg F fun i ↦ h i ▸
      ⟨Submodule.tmul_mem_baseChange_of_mem _ hx.1, Submodule.tmul_mem_baseChange_of_mem _ hx.2⟩
  · exact mem_N_of_forall_one_tmul_mem hA hI hf halg G fun i ↦
      ((h i).ge (Submodule.tmul_mem_baseChange_of_mem _ hx)).2

omit [PerfectRing A p] in
/-- Two -/
private theorem exists_isCanonicalDetLineEquiv_of_inf_eq (hI : I = Ideal.span {(p : 𝕎 A)})
    (F : I.DemazureFiltration μ Q) (G : I.DemazureFiltration ν Q) {j l : ℕ}
    (h : ∀ k ≠ j, F.N k = G.N k) (hF' : F.N j ⊓ G.N j = F.N l) (hG' : F.N j ⊓ G.N j = G.N l) :
    ∃ e : F.detLine ≃ₗ[𝕎 A ⧸ I] G.detLine, IsCanonicalDetLineEquiv hI F G e := by
  refine exists_isCanonicalDetLineEquiv_of_refines hI F G (F.toFiltration ⊓ G.toFiltration)
    (h := univ.sup μ) (by simp) (by simp [F.N_sup_eq_bot]) (fun i _ ↦ ?_) fun i _ ↦ ?_
  · obtain rfl | hi := eq_or_ne i j
    · exact ⟨l, hF'⟩
    · exact ⟨i, by simp [h i hi]⟩
  · obtain rfl | hi := eq_or_ne i j
    · exact ⟨l, hG'⟩
    · exact ⟨i, by simp [h i hi]⟩

end Adjacent

section Pi

variable {ι : Type u} {V K : ι → Type u} [∀ i, CommRing (V i)] [∀ i, CharP (V i) p]
  [∀ i, PerfectRing (V i) p] {I : Ideal (WittVector p (∀ i, V i))} {Q : Type*} [AddCommGroup Q]
  [Module (WittVector p (∀ i, V i)) Q] {κ κ' : Type*} [Fintype κ] [Fintype κ'] {μ : κ → ℕ}
  {ν : κ' → ℕ}

omit [Fact p.Prime] [∀ i, PerfectRing (V i) p] in
variable (p V) in
/-- In a product of rings of characteristic `p`, possibly empty, `p = 0`. -/
private theorem natCast_pi_eq_zero : (p : ∀ i, V i) = 0 :=
  funext fun i ↦ CharP.cast_eq_zero (V i) p

omit [∀ i, CharP (V i) p] [∀ i, PerfectRing (V i) p] in
variable (V K) in
/-- A product of rings embeds into the product of their total rings of fractions. -/
private theorem injective_pi_algebraMap [∀ i, CommRing (K i)] [∀ i, Algebra (V i) (K i)]
    [∀ i, IsFractionRing (V i) (K i)] :
    Injective (RingHom.pi fun i ↦ (algebraMap (V i) (K i)).comp (Pi.evalRingHom V i)) :=
  fun _ _ h ↦ funext fun i ↦ IsFractionRing.injective (V i) (K i) (congrFun h i)

/-- sub -/
private theorem exists_isCanonicalDetLineEquiv_baseChange_subtype
    (hI : I = Ideal.span {(p : 𝕎 (∀ i, V i))}) [∀ i, CommRing (K i)] [∀ i, IsReduced (K i)]
    [∀ i, Algebra (𝕎 (∀ i, V i)) (𝕎 (K i))] {g : ∀ i, V i →+* K i} (hg : ∀ i, Injective (g i))
    (halg : ∀ i, algebraMap (𝕎 (∀ i, V i)) (𝕎 (K i)) =
      WittVector.map ((g i).comp (Pi.evalRingHom V i)))
    (F : I.DemazureFiltration μ Q) (G : I.DemazureFiltration ν Q) {j l : ℕ} (hjl : j ≤ l)
    (h : ∀ k ≠ j, F.N k = G.N k) (S : Set ι)
    (hF : ∀ i ∈ S, (F.N j).baseChange (𝕎 (K i)) ⊓ (G.N j).baseChange (𝕎 (K i)) =
      (F.N l).baseChange (𝕎 (K i)))
    (hG : ∀ i ∈ S, (G.N j).baseChange (𝕎 (K i)) ⊓ (F.N j).baseChange (𝕎 (K i)) =
      (G.N l).baseChange (𝕎 (K i)))
    [Algebra (𝕎 (∀ i, V i)) (𝕎 (∀ i : S, V i))]
    (hS : algebraMap (𝕎 (∀ i, V i)) (𝕎 (∀ i : S, V i)) =
      WittVector.map (RingHom.pi fun i : S ↦ Pi.evalRingHom V i))
    (hinj : Injective (I.subtype.lTensor (𝕎 (∀ i : S, V i)))) :
    ∃ e, IsCanonicalDetLineEquiv (by rw [hI, Ideal.map_span_natCast])
      (F.baseChange (𝕎 (∀ i : S, V i)) hinj) (G.baseChange (𝕎 (∀ i : S, V i)) hinj) e := by
  let f (i : S) : (∀ i : S, V i) →+* K i := (g i).comp (Pi.evalRingHom _ i)
  let (i : S) := (WittVector.map (p := p) (f i)).toAlgebra
  have hf : Injective (RingHom.pi f) := fun x y hxy ↦ funext fun i ↦ hg i (congrFun hxy i)
  have (i : S) : IsScalarTower (𝕎 (∀ i, V i)) (𝕎 (∀ i : S, V i)) (𝕎 (K i)) :=
    .of_algebraMap_eq fun a ↦ by
      ext n
      simp [RingHom.algebraMap_toAlgebra, halg, hS, map_coeff, f]
  have hp : (p : ∀ i : S, V i) = 0 := funext fun i ↦ CharP.cast_eq_zero (V i) p
  have hI' := (congrArg (Ideal.map (algebraMap _ (𝕎 (∀ i : S, V i)))) hI).trans (Ideal.map_span_natCast _ _)
  have hF' := inf_N_eq hp hI' hf (fun i ↦ rfl) (F.baseChange _ hinj) (G.baseChange _ hinj) hjl
    fun i ↦ by simpa using inf_baseChange_baseChange_eq (hF i i.property)
  have hG' := inf_N_eq hp hI' hf (fun i ↦ rfl) (G.baseChange _ hinj) (F.baseChange _ hinj) hjl
    fun i ↦ by simpa using inf_baseChange_baseChange_eq (hG i i.property)
  exact exists_isCanonicalDetLineEquiv_of_inf_eq _ _ _ (fun k hk ↦ by simp [h k hk]) hF'
    ((inf_comm _ _).trans hG')

private theorem exists_isCanonicalDetLineEquiv_pi_of_adjacent
    (hI : I = Ideal.span {(p : 𝕎 (∀ i, V i))}) [∀ i, CommRing (K i)] [∀ i, IsReduced (K i)]
    [∀ i, Algebra (𝕎 (∀ i, V i)) (𝕎 (K i))] {g : ∀ i, V i →+* K i} (hg : ∀ i, Injective (g i))
    (halg : ∀ i, algebraMap (𝕎 (∀ i, V i)) (𝕎 (K i)) =
      WittVector.map ((g i).comp (Pi.evalRingHom V i)))
    (F : I.DemazureFiltration μ Q) (G : I.DemazureFiltration ν Q) {j : ℕ}
    (h : ∀ k ≠ j, F.N k = G.N k)
    (hj : ∀ i, (F.N j).baseChange (𝕎 (K i)) = (G.N j).baseChange (𝕎 (K i)) ∨
      (F.N j).baseChange (𝕎 (K i)) ⊓ (G.N j).baseChange (𝕎 (K i)) =
        (F.N (j + 1)).baseChange (𝕎 (K i))) :
    ∃ e, IsCanonicalDetLineEquiv hI F G e := by
  classical
  -- The factor `S true` belongs to the points where `F` and `G` agree, `S false` to the others.
  let S (b : Bool) : Set ι := {i | decide
    ((F.N j).baseChange (𝕎 (K i)) = (G.N j).baseChange (𝕎 (K i))) = b}
  let ρ (b : Bool) : (∀ i, V i) →+* ∀ i : S b, V i := RingHom.pi fun i ↦ Pi.evalRingHom V i
  have hρ : Bijective (RingHom.pi ρ) := by
    refine ⟨fun x y hxy ↦ funext fun i ↦ congrFun (congrFun hxy _) (⟨i, rfl⟩ : S _), fun y ↦
      ⟨fun i ↦ y _ ⟨i, rfl⟩, funext fun b ↦ funext fun ⟨i, hi⟩ ↦ ?_⟩⟩
    obtain rfl : _ = b := hi
    rfl
  have (b : Bool) : IsReduced (∀ i : S b, V i) :=
    isReduced_of_perfectRing_of_natCast_eq_zero (p := p)
      (funext fun i ↦ CharP.cast_eq_zero (V i) p)
  let (b : Bool) := (WittVector.map (p := p) (ρ b)).toAlgebra
  refine exists_isCanonicalDetLineEquiv_of_isVCover (funext fun i ↦ CharP.cast_eq_zero (V i) p) hI
    F G (.of_bijective hρ) (fun _ ↦ rfl)
    (fun b ↦ lTensor_subtype_injective_of_eq_span_p hI _) fun b ↦ ?_
  have hG : G.N (j + 1) = F.N (j + 1) := (h _ (by simp)).symm
  cases b with
  | true =>
    have hS (i) (hi : i ∈ S true) := of_decide_eq_true hi
    exact exists_isCanonicalDetLineEquiv_baseChange_subtype hI hg halg F G le_rfl h _
      (fun i hi ↦ by simp [hS i hi]) (fun i hi ↦ by simp [hS i hi]) rfl _
  | false =>
    have hS (i) (hi : i ∈ S false) := (hj i).resolve_left (of_decide_eq_false hi)
    exact exists_isCanonicalDetLineEquiv_baseChange_subtype hI hg halg F G j.le_succ h _ hS
      (fun i hi ↦ by rw [inf_comm, hG, hS i hi]) rfl _

section Flag

variable [∀ i, IsDomain (V i)] [∀ i, ValuationRing (V i)] [∀ i, Field (K i)]
  [∀ i, Algebra (V i) (K i)] [∀ i, IsFractionRing (V i) (K i)] [∀ i, CharP (K i) p]
  [∀ i, PerfectRing (K i) p] [∀ i, Algebra (WittVector p (∀ i, V i)) (WittVector p (K i))]
  (halg : ∀ i, algebraMap (WittVector p (∀ i, V i)) (WittVector p (K i)) =
      WittVector.map ((algebraMap (V i) (K i)).comp (Pi.evalRingHom V i)))
   {d : ℕ}

include halg

omit [∀ i, IsDomain (V i)] [∀ i, ValuationRing (V i)] in
/-- adjacent flags -/
private theorem exists_flag_of_adjacent (hI : I = Ideal.span {(p : 𝕎 (∀ i, V i))})
    (F G : I.DemazureFiltration (fun _ : Unit ↦ d) Q) {j : ℕ}
    (h : ∀ i, ∀ k ≠ j, (F.N k).baseChange (𝕎 (K i)) = (G.N k).baseChange (𝕎 (K i))) :
    ∃ e, IsCanonicalDetLineEquiv hI F G e := by
  have hFG (k : ℕ) (hk : k ≠ j) : F.N k = G.N k :=
    N_eq_of_forall_baseChange_eq (natCast_pi_eq_zero p V) hI (injective_pi_algebraMap V K) halg F G
      fun i ↦ h i k hk
  refine exists_isCanonicalDetLineEquiv_pi_of_adjacent hI (fun i ↦ IsFractionRing.injective (V i) (K i))
    halg F G hFG fun i ↦ or_iff_not_imp_left.2 fun hne ↦ ?_
  have := isMaximal_map_of_eq_span_p hI (K i)
  have hF := (F.baseChange (𝕎 (K i)) (lTensor_subtype_injective_of_eq_span_p hI _)).isCovByChain
  have hG := (G.baseChange (𝕎 (K i)) (lTensor_subtype_injective_of_eq_span_p hI _)).isCovByChain
  simp only [Ideal.DemazureFiltration.baseChange_N] at hF hG
  have hjd : j < d := by
    by_contra! hjd
    exact hne ((hF.eq_of_le j hjd).trans (hG.eq_of_le j hjd).symm)
  have hG' := hG.covBy j hjd
  rw [← h i (j + 1) (by simp)] at hG'
  exact (hF.covBy j hjd).ofDual.wcovBy.inf_eq hG'.ofDual.wcovBy hne

omit [∀ i, CharP (K i) p] [∀ i, PerfectRing (K i) p] in
/-- saturation -/
private theorem existsUnique_forall_baseChange_N_eq (hI : I = Ideal.span {(p : 𝕎 (∀ i, V i))})
    (F : I.DemazureFiltration μ Q)
    (Φ : ∀ i, (I.map (algebraMap (𝕎 (∀ i, V i)) (𝕎 (K i)))).DemazureFiltration ν
      (𝕎 (K i) ⊗[𝕎 (∀ i, V i)] Q)) :
    ∃! G : I.DemazureFiltration ν Q, ∀ i k, (G.N k).baseChange (𝕎 (K i)) = (Φ i).N k := by
  subst hI
  have : IsReduced (∀ i, V i) :=
    isReduced_of_perfectRing_of_natCast_eq_zero (p := p) (funext fun i ↦ CharP.cast_eq_zero (V i) p)
  simpa only [Ideal.DemazureFiltration.ext_iff, Ideal.DemazureFiltration.baseChange_N] using
    existsUnique_demazureFiltration_pi_valuationRing halg
      (Ideal.DemazureFiltration.isFPD_one_of_span_singleton p_mem_nonZeroDivisors_of_isReduced F)
      (F.isTorsion'_powers (Ideal.mem_span_singleton_self _)) Φ

/-- connected flags -/
private theorem exists_flag (hI : I = Ideal.span {(p : 𝕎 (∀ i, V i))})
    (F G : I.DemazureFiltration (fun _ : Unit ↦ d) Q) :
    ∃ e, IsCanonicalDetLineEquiv hI F G e := by
  have hinj (i : ι) : Injective (I.subtype.lTensor (𝕎 (K i))) :=
    lTensor_subtype_injective_of_eq_span_p hI _
  have (i : ι) := isMaximal_map_of_eq_span_p hI (K i)
  -- A family `Φ` of complete flags over the `K i` comes from a complete flag `σ Φ` of `Q`.
  have hex := existsUnique_forall_baseChange_N_eq (K := K) halg hI (ν := fun _ : Unit ↦ d) F
  choose σ hσ using fun Φ ↦ (hex Φ).exists
  have hσ' (F : I.DemazureFiltration (fun _ : Unit ↦ d) Q) :
      σ (fun i ↦ F.baseChange (𝕎 (K i)) (hinj i)) = F :=
    (hex _).unique (hσ _) fun i k ↦ by simp
  rw [← hσ' F, ← hσ' G]
  generalize (fun i ↦ F.baseChange (𝕎 (K i)) (hinj i)) = Φ, (fun i ↦ G.baseChange (𝕎 (K i)) (hinj i)) = Ψ
  have h := Ideal.DemazureFiltration.reflTransGen_completeFlag Φ Ψ
  induction h with
  | refl => exact ⟨_, .refl hI _⟩
  | tail _ h ih =>
    obtain ⟨j, hj⟩ := h
    obtain ⟨e, he⟩ := ih
    obtain ⟨e', he'⟩ := exists_flag_of_adjacent halg hI (σ _) (σ _) (j := j) fun i k hk ↦
      (hσ _ i k).trans ((hj i k hk).trans (hσ _ i k).symm)
    exact ⟨_, he.trans he'⟩

/-- refine -/
private theorem exists_flag_refinement (hI : I = Ideal.span {(p : 𝕎 (∀ i, V i))})
    (F : I.DemazureFiltration μ Q) (hd : ∑ j, μ j = d) :
    ∃ (F' : I.DemazureFiltration (fun _ : Unit ↦ d) Q) (e : _), IsCanonicalDetLineEquiv hI F F' e := by
  subst hd
  have (i : ι) := isMaximal_map_of_eq_span_p hI (K i)
  choose Φ hΦ using fun i ↦ (F.baseChange (𝕎 (K i))
    (lTensor_subtype_injective_of_eq_span_p hI _)).exists_completeFlag_forall_N_eq
  obtain ⟨F', hF', -⟩ := existsUnique_forall_baseChange_N_eq halg hI F Φ
  refine ⟨F', exists_isCanonicalDetLineEquiv_of_refines hI F F' F.toFiltration F.N_zero F.N_sup_eq_bot
    (fun i _ ↦ ⟨i, rfl⟩) fun i _ ↦ ⟨∑ j, min i (μ j), ?_⟩⟩
  exact N_eq_of_forall_baseChange_eq (natCast_pi_eq_zero p V) hI (injective_pi_algebraMap V K)
    halg F F' fun k ↦ by rw [hF', ← hΦ, Ideal.DemazureFiltration.baseChange_N]

end Flag

/-- val -/
private theorem exists_isCanonicalDetLineEquiv_pi [∀ i, IsDomain (V i)] [∀ i, ValuationRing (V i)]
    (hI : I = Ideal.span {(p : 𝕎 (∀ i, V i))}) (F : I.DemazureFiltration μ Q)
    (G : I.DemazureFiltration ν Q) : ∃ e, IsCanonicalDetLineEquiv hI F G e := by
  obtain hι | ⟨⟨i⟩⟩ := isEmpty_or_nonempty ι
  · -- Over the zero ring there is nothing to check.
    have := Module.subsingleton (𝕎 (∀ i, V i)) (𝕎 (∀ i, V i) ⧸ I)
    have := Module.subsingleton (𝕎 (∀ i, V i) ⧸ I) F.detLine
    have := Module.subsingleton (𝕎 (∀ i, V i) ⧸ I) G.detLine
    exact ⟨0, (isCanonicalDetLineEquiv_iff hI).2 fun K _ _ _ _ φ _ ↦
      (not_subsingleton (∀ i, V i) φ.domain_nontrivial).elim⟩
  let K (i : ι) := FractionRing (V i)
  have (i : ι) : CharP (K i) p := charP_of_injective_algebraMap (IsFractionRing.injective (V i) _) p
  have (i : ι) : PerfectRing (K i) p := IsFractionRing.perfectRing (V i) p
  let (i : ι) := (WittVector.map (p := p)
    ((algebraMap (V i) (K i)).comp (Pi.evalRingHom V i))).toAlgebra
  -- Both types have the same total, the length of the base change of `Q` to any `W(K i)`.
  have := isMaximal_map_of_eq_span_p hI (K i)
  have hinj := lTensor_subtype_injective_of_eq_span_p hI (K i)
  have hd : ∑ j, ν j = ∑ j, μ j := by
    exact_mod_cast (G.baseChange _ hinj).length_eq_sum.symm.trans (F.baseChange _ hinj).length_eq_sum
  obtain ⟨F', e, he⟩ := exists_flag_refinement (K := K) (fun _ ↦ rfl) hI F rfl
  obtain ⟨G', e', he'⟩ := exists_flag_refinement (K := K) (fun _ ↦ rfl) hI G hd
  obtain ⟨e'', he''⟩ := exists_flag (K := K) (fun _ ↦ rfl) hI F' G'
  exact ⟨_, (he.trans he'').trans he'.symm⟩

end Pi

/-- main -/
theorem existsUnique_isCanonicalDetLineEquiv {A : Type u} [CommRing A] [PerfectRing A p]
    {I : Ideal (𝕎 A)} {Q : Type*} [AddCommGroup Q] [Module (𝕎 A) Q] {κ κ' : Type*} [Fintype κ]
    [Fintype κ'] {μ : κ → ℕ} {ν : κ' → ℕ} (hA : (p : A) = 0)
    (hI : I = Ideal.span {(p : 𝕎 A)}) (F : I.DemazureFiltration μ Q)
    (G : I.DemazureFiltration ν Q) :
    ∃! e : F.detLine ≃ₗ[𝕎 A ⧸ I] G.detLine, IsCanonicalDetLineEquiv hI F G e := by
  suffices h : ∃ e, IsCanonicalDetLineEquiv hI F G e from
    existsUnique_of_exists_of_unique h fun _ _ he he' ↦ he.eq hA he'
  obtain ⟨ι, V, _, _, _, _, _, f, hf⟩ := exists_isVCover_pi_valuationRing A hA
  have : IsReduced (∀ i, V i) :=
    isReduced_of_perfectRing_of_natCast_eq_zero (natCast_pi_eq_zero p V)
  let := (WittVector.map (p := p) f).toAlgebra
  have hinj := lTensor_subtype_injective_of_eq_span_p hI (∀ i, V i)
  -- This v-cover is considered as a family with one member.
  have hf' : (RingHom.pi fun _ : Unit ↦ f).IsVCover :=
    .of_comp (g := Pi.evalRingHom (fun _ : Unit ↦ ∀ i, V i) ()) hf
  exact exists_isCanonicalDetLineEquiv_of_isVCover hA hI F G hf' (fun _ ↦ rfl) (fun _ ↦ hinj)
    fun _ ↦ exists_isCanonicalDetLineEquiv_pi _ _ _

end TauCeti.WittVector
