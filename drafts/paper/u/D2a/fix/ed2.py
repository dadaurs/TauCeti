P='/home/user/TauCeti/TauCeti/RingTheory/'
f=P+'RingHom/VCover/PerfectRefinement.lean'; s=open(f).read()
def r(a,b,n=1):
    global s
    assert s.count(a)==n,(s.count(a),a); s=s.replace(a,b)
r('hf.comp (.of_isPRadical _ p)⟩','hf.comp\n    (.of_isPRadical (RingHom.pi fun k ↦ (j k).comp (Pi.evalRingHom B k)) p)⟩')
open(f,'w').write(s)

f=P+'WittVector/DeterminantLine/Canonical.lean'; s=open(f).read()
r('import TauCeti.RingTheory.Ideal.Maps\n','import TauCeti.LinearAlgebra.TensorProduct.Submodule\nimport TauCeti.RingTheory.Flat.Reduced.PerfectField\nimport TauCeti.RingTheory.Ideal.Maps\n')
r('import TauCeti.RingTheory.RingHom.VCover.PerfectField\n','import TauCeti.RingTheory.RingHom.VCover.PerfectField\nimport TauCeti.RingTheory.RingHom.VCover.PerfectRefinement\n')
r('''that canonical isomorphisms are stable under base change, that they exist if `F` and `G` refine a
common filtration, and that their existence is local for the v-topology. In this way the determinant
line of the module `W(A)ⁿ ⧸ Λ`, for a lattice `Λ`, is made independent of the choice of a Demazure
filtration.
''','''that canonical isomorphisms are stable under base change, that they exist if `F` and `G` refine a
common filtration, and that their existence is local for the v-topology. These are the tools for
comparing the determinant lines of the module `W(A)ⁿ ⧸ Λ`, for a lattice `Λ`, which are defined by
different Demazure filtrations. Existence of a canonical isomorphism for arbitrary `F` and `G` is
not shown here.
''')
# refinement section
a=s.index('/-- If a filtration `H` consists of some'); b=s.index('/-! ### Change of rings -/')
s=s[:a]+'''section Refinement

variable {A : Type*} [CommRing A] {I : Ideal A} {M : Type*} [AddCommGroup M] [Module A M]
  (F : I.DemazureFiltration μ M) {H : I.Filtration M} {h : ℕ}

/-- If the steps of a filtration `H`, from `H.N 0 = M` to `H.N h = 0`, are steps of a Demazure
filtration `F`, they can be indexed increasingly, from `0` to the last index `univ.sup μ` of `F`.
The step `h + 1` is added since `H.N h` can be zero for an index of `F` before the last one. -/
private theorem exists_index_of_refinement (h₀ : H.N 0 = ⊤) (hh : H.N h = ⊥)
    (hF : ∀ i < h, ∃ j, H.N i = F.N j) :
    ∃ s : ℕ → ℕ, (∀ i < h + 1, s i ≤ s (i + 1)) ∧ s 0 = 0 ∧ s (h + 1) = univ.sup μ ∧
      ∀ i ≤ h + 1, H.N i = F.N (s i) := by
  classical
  have hex (i : ℕ) : ∃ j, F.N j ≤ H.N i := ⟨_, F.N_sup_eq_bot.trans_le bot_le⟩
  -- The index of the step `i ≤ h` is the least `j` with `F.N j ≤ H.N i`.
  refine ⟨fun i ↦ if i ≤ h then Nat.find (hex i) else univ.sup μ, fun i hi ↦ ?_, ?_, by simp,
    fun i hi ↦ ?_⟩
  · rw [if_pos (Nat.lt_succ_iff.1 hi)]
    split_ifs
    · exact Nat.find_min' _ ((Nat.find_spec (hex (i + 1))).trans (H.mono i))
    · exact Nat.find_min' _ (F.N_sup_eq_bot.trans_le bot_le)
  · simp [h₀]
  · split_ifs with hi'
    · refine le_antisymm ?_ (Nat.find_spec (hex i))
      obtain rfl | hi' := hi'.eq_or_lt
      · exact hh.trans_le bot_le
      · obtain ⟨j, hj⟩ := hF i hi'
        exact hj.trans_le (F.antitone (Nat.find_min' _ hj.ge))
    · rw [F.N_sup_eq_bot, eq_bot_iff, ← hh]
      exact H.antitone (by omega)

/-- If the steps of a filtration `H`, from `H.N 0 = M` to `H.N h = 0`, are steps of a Demazure
filtration `F`, the graded pieces of `H` are finite projective. -/
private theorem hasFiniteProjectiveGradedPieces_of_refinement (hh : H.N h = ⊥)
    (hF : ∀ i < h, ∃ j, H.N i = F.N j) : H.HasFiniteProjectiveGradedPieces := by
  have hF' (i : ℕ) : ∃ j, H.N i = F.N j := by
    obtain hi | hi := lt_or_ge i h
    · exact hF i hi
    · exact ⟨_, (eq_bot_iff.2 (hh ▸ H.antitone hi)).trans F.N_sup_eq_bot.symm⟩
  choose s hs using hF'
  exact .of_refinement (G := F.toFiltration) hs

/-- If the steps of a filtration `H`, from `H.N 0 = M` to `H.N h = 0`, are steps of a Demazure
filtration `F`, the determinant lines of `H` and `F` are isomorphic, compatibly with the
determinants of the adic graded modules. The determinant line of `H` is formed with `h + 1` steps,
as in `exists_index_of_refinement`. -/
private theorem exists_detLineEquiv_of_refinement [H.HasFiniteProjectiveGradedPieces]
    (h₀ : H.N 0 = ⊤) (hh : H.N h = ⊥) (hh' : H.N (h + 1) = ⊥)
    (hF : ∀ i < h, ∃ j, H.N i = F.N j) :
    ∃ e : H.detLine (h + 1) ≃ₗ[A ⧸ I] F.detLine, ∀ (A' : Type u) [CommRing A'] [Algebra A A']
      [(I.map (algebraMap A A')).IsMaximal] (hI : Injective (I.subtype.lTensor A')) (x),
        F.detLineBaseChangeAdicEquiv hI (1 ⊗ₜ e x) =
          Ideal.Filtration.detLineBaseChangeAdicEquiv hI h₀ hh' (1 ⊗ₜ x) := by
  obtain ⟨s, hs, hs₀, hsh, hF⟩ := exists_index_of_refinement F h₀ hh hF
  -- Replace the number of steps `univ.sup μ` of `F` by a variable `k`.
  suffices h : ∀ k (_ : s (h + 1) = k) (hk : F.N k = ⊥),
      ∃ e : H.detLine (h + 1) ≃ₗ[A ⧸ I] F.toFiltration.detLine k, ∀ (A' : Type u) [CommRing A']
        [Algebra A A'] [(I.map (algebraMap A A')).IsMaximal]
        (hI : Injective (I.subtype.lTensor A')) (x),
        Ideal.Filtration.detLineBaseChangeAdicEquiv hI F.N_zero hk (1 ⊗ₜ e x) =
          Ideal.Filtration.detLineBaseChangeAdicEquiv hI h₀ hh' (1 ⊗ₜ x) from
    h _ hsh F.N_sup_eq_bot
  rintro _ rfl _
  exact ⟨Ideal.Filtration.detLineRefineOfEqZero hs hF hs₀, fun A' _ _ _ hI x ↦
    Ideal.Filtration.detLineBaseChangeAdicEquiv_detLineRefineOfEqZero hI h₀ hh' hs hs₀ hF x⟩

end Refinement

/-- **Common coarsening.** Let `F` and `G` be Demazure filtrations of `Q`, of any types, which
refine the same filtration `H`: the filtration `H` goes from `H.N 0 = Q` to `H.N h = 0`, and its
steps before the step `h` are steps of `F` and steps of `G`. Then there is a canonical isomorphism
of the determinant lines of `F` and `G`. The filtration `H` need not be a Demazure filtration. -/
theorem exists_isCanonicalDetLineEquiv_of_refines (hI : I = Ideal.span {(p : 𝕎 A)})
    (F : I.DemazureFiltration μ Q) (G : I.DemazureFiltration ν Q) (H : I.Filtration Q) {h : ℕ}
    (h₀ : H.N 0 = ⊤) (hh : H.N h = ⊥) (hF : ∀ i < h, ∃ j, H.N i = F.N j)
    (hG : ∀ i < h, ∃ j, H.N i = G.N j) :
    ∃ e : F.detLine ≃ₗ[𝕎 A ⧸ I] G.detLine, IsCanonicalDetLineEquiv hI F G e := by
  have := hasFiniteProjectiveGradedPieces_of_refinement F hh hF
  have hh' : H.N (h + 1) = ⊥ := eq_bot_iff.2 (hh ▸ H.mono h)
  obtain ⟨e, he⟩ := exists_detLineEquiv_of_refinement F h₀ hh hh' hF
  obtain ⟨e', he'⟩ := exists_detLineEquiv_of_refinement G h₀ hh hh' hG
  refine ⟨e.symm ≪≫ₗ e', fun x K _ _ _ _ φ _ ↦ ?_⟩
  have := isMaximal_map_of_eq_span_p hI K
  refine (he' (𝕎 K) _ (e.symm x)).trans ((he (𝕎 K) _ (e.symm x)).symm.trans ?_)
  rw [LinearEquiv.apply_symm_apply]

'''+s[b:]
r('''h F.N_zero F.N_sup_eq_bot _ hF' F'.N_zero F'.N_sup_eq_bot,
    h G.N_zero G.N_sup_eq_bot _ hG' G'.N_zero G'.N_sup_eq_bot⟩''','''h F.N_zero F.N_sup_eq_bot _ hF',
    h G.N_zero G.N_sup_eq_bot _ hG'⟩''')
r('''  {f : A →+* B} (hf : algebraMap (WittVector p A) (WittVector p B) = WittVector.map f)
  (hB''','''  {f : A →+* B} (hf : algebraMap (WittVector p A) (WittVector p B) = WittVector.map f)
  (hB''',1)
r('''    rw [← mul_one b, ← smul_eq_mul, ← smul_tmul']
''','''    rw [tmul_eq_smul_one_tmul b x]
''')
r('''      rw [hy, ← mul_one b, ← smul_eq_mul, ← smul_tmul', map_smul,
        Ideal.Filtration.detLineBaseChangeAdicEquiv_one_tmul_smul, map_smul, Φ.map_smulₛₗ, hG, hθ',
        smul_eq_mul, mul_one]''','''      rw [hy, tmul_eq_smul_one_tmul b y, map_smul,
        Ideal.Filtration.detLineBaseChangeAdicEquiv_one_tmul_smul, map_smul, Φ.map_smulₛₗ, hG, hθ']''')
# corollary
r('''end Tower

/-- **Canonical''','''end Tower

/-- `exists_adicDet_map` for the base changes of `F` and `G` to `W(B) ⊗ Q`. -/
private theorem exists_adicDet_map_baseChange (F : I.DemazureFiltration μ Q)
    (G : I.DemazureFiltration ν Q) {B : Type u} [CommRing B] [Algebra (𝕎 A) (𝕎 B)] {f : A →+* B}
    (hf : algebraMap (𝕎 A) (𝕎 B) = WittVector.map f) (hI : I = Ideal.span {(p : 𝕎 A)})
    (hB : Injective (I.subtype.lTensor (𝕎 B))) {K L : Type u} [Field K] [CharP K p]
    [PerfectRing K p] [Field L] [CharP L p] [Algebra (𝕎 A) (𝕎 K)] [Algebra (𝕎 B) (𝕎 L)]
    {φ : A →+* K} {ψ : B →+* L} (hφ : algebraMap (𝕎 A) (𝕎 K) = WittVector.map φ)
    (hψ : algebraMap (𝕎 B) (𝕎 L) = WittVector.map ψ) (i : K →+* L) (hi : ψ.comp f = i.comp φ)
    [(I.map (algebraMap (𝕎 A) (𝕎 K))).IsMaximal]
    [((I.map (algebraMap (𝕎 A) (𝕎 B))).map (algebraMap (𝕎 B) (𝕎 L))).IsMaximal] :
    ∃ (θ : 𝕎 K ⧸ I.map (algebraMap (𝕎 A) (𝕎 K)) →+*
        𝕎 L ⧸ (I.map (algebraMap (𝕎 A) (𝕎 B))).map (algebraMap (𝕎 B) (𝕎 L)))
      (Φ : (I.map (algebraMap (𝕎 A) (𝕎 K))).AdicDet (𝕎 K ⊗[𝕎 A] Q) →ₛₗ[θ]
        ((I.map (algebraMap (𝕎 A) (𝕎 B))).map (algebraMap (𝕎 B) (𝕎 L))).AdicDet
          (𝕎 L ⊗[𝕎 B] (𝕎 B ⊗[𝕎 A] Q))),
      (∀ a, θ (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (WittVector.map i a)) ∧ Injective Φ ∧
      (∀ x, (F.baseChange (𝕎 B) hB).detLineBaseChangeAdicEquiv
          (lTensor_subtype_injective_of_eq_span_p (map_eq_span_p hI B) L)
          (1 ⊗ₜ F.detLineBaseChangeEquiv (𝕎 B) hB (1 ⊗ₜ x)) =
        Φ (F.detLineBaseChangeAdicEquiv (lTensor_subtype_injective_of_eq_span_p hI K)
          (1 ⊗ₜ x))) ∧
      ∀ y, (G.baseChange (𝕎 B) hB).detLineBaseChangeAdicEquiv
          (lTensor_subtype_injective_of_eq_span_p (map_eq_span_p hI B) L)
          (1 ⊗ₜ G.detLineBaseChangeEquiv (𝕎 B) hB (1 ⊗ₜ y)) =
        Φ (G.detLineBaseChangeAdicEquiv (lTensor_subtype_injective_of_eq_span_p hI K)
          (1 ⊗ₜ y)) := by
  simp only [Ideal.DemazureFiltration.detLineBaseChangeEquiv_apply]
  exact exists_adicDet_map hf hI (map_eq_span_p hI B) hB (ε := .refl _ _) (by simp) (by simp) hφ hψ
    i hi

/-- **Canonical''')
r('''exists_adicDet_map hf hI (map_eq_span_p hI B) hinj
    (ε := .refl _ _) (F := F) (G := G) (F' := F.baseChange (𝕎 B) hinj)
    (G' := G.baseChange (𝕎 B) hinj) (by simp) (by simp) hφ rfl (.id K) hcomp
  simp only [← F.detLineBaseChangeEquiv_apply, ← G.detLineBaseChangeEquiv_apply] at hF hG
''','''
    exists_adicDet_map_baseChange F G hf hI hinj hφ rfl (.id K) hcomp
''')
r('hf.exists_perfectField_comp_eq p φ','RingHom.exists_perfectField_comp_eq p hf.comap_surjective φ')
r('''exists_adicDet_map (halg k) hI (map_eq_span_p hI (B k)) (hinj k)
    (ε := .refl _ _) (F := F) (G := G) (F' := F.baseChange (𝕎 (B k)) (hinj k))
    (G' := G.baseChange (𝕎 (B k)) (hinj k)) (by simp) (by simp) hφ rfl i hi
  simp only [← F.detLineBaseChangeEquiv_apply, ← G.detLineBaseChangeEquiv_apply] at hF hG
''','''
    exists_adicDet_map_baseChange F G (halg k) hI (hinj k) hφ rfl i hi
''')
r('hΦ, hF, hG⟩ := \n','hΦ, hF, hG⟩ :=\n',2)
# final theorem
r('''/-- **Existence of canonical isomorphisms is local''','''/-- `TauCeti.WittVector.exists_isCanonicalDetLineEquiv_of_isVCover` for perfect rings `B k`. -/
private theorem exists_isCanonicalDetLineEquiv_of_isVCover_of_perfectRing [PerfectRing A p]
    (hA : (p : A) = 0) (hI : I = Ideal.span {(p : 𝕎 A)}) (F : I.DemazureFiltration μ Q)
@@@
/-- **Existence of canonical isomorphisms is local''')
i=s.rindex('    (G : I.DemazureFiltration ν Q) {ι : Type}'); body=s[i:s.rindex('\nend TauCeti.WittVector')]
s=s.replace('@@@\n',body+'''
/-- Let `A → B → C` be ring homomorphisms, with `C` reduced. If there is a canonical isomorphism of
the determinant lines of the base changes of `F` and `G` to `W(B)`, there is one for their base
changes to `W(C)`. -/
private theorem exists_isCanonicalDetLineEquiv_baseChange_of_comp
    (hI : I = Ideal.span {(p : 𝕎 A)}) {F : I.DemazureFiltration μ Q}
    {G : I.DemazureFiltration ν Q} {B C : Type u} [CommRing B] [CommRing C] [IsReduced C]
    [Algebra (𝕎 A) (𝕎 B)] [Algebra (𝕎 A) (𝕎 C)] {f : A →+* B} (g : B →+* C)
    (hf : algebraMap (𝕎 A) (𝕎 B) = WittVector.map f)
    (hg : algebraMap (𝕎 A) (𝕎 C) = WittVector.map (g.comp f))
    (hB : Injective (I.subtype.lTensor (𝕎 B))) (hC : Injective (I.subtype.lTensor (𝕎 C)))
    (h : ∃ e, IsCanonicalDetLineEquiv (map_eq_span_p hI B) (F.baseChange (𝕎 B) hB)
      (G.baseChange (𝕎 B) hB) e) :
    ∃ e, IsCanonicalDetLineEquiv (map_eq_span_p hI C) (F.baseChange (𝕎 C) hC)
      (G.baseChange (𝕎 C) hC) e := by
  obtain ⟨e, he⟩ := h
  let := (WittVector.map (p := p) g).toAlgebra
  have : IsScalarTower (𝕎 A) (𝕎 B) (𝕎 C) := .of_algebraMap_eq fun a ↦ by
    ext n
    simp [RingHom.algebraMap_toAlgebra, hf, hg, map_coeff]
  let := (Ideal.quotientMap (I := I.map (algebraMap (𝕎 A) (𝕎 B)))
    (I.map (algebraMap (𝕎 A) (𝕎 C))) (algebraMap (𝕎 B) (𝕎 C)) (by
      rw [← Ideal.map_le_iff_le_comap, Ideal.map_map, ← IsScalarTower.algebraMap_eq])).toAlgebra
  have : IsScalarTower (𝕎 B) (𝕎 B ⧸ I.map (algebraMap (𝕎 A) (𝕎 B)))
      (𝕎 C ⧸ I.map (algebraMap (𝕎 A) (𝕎 C))) := .of_algebraMap_eq' rfl
  have hBC := lTensor_subtype_injective_of_eq_span_p (map_eq_span_p hI B) C
  let ε := AlgebraTensorModule.cancelBaseChange (𝕎 A) (𝕎 B) (𝕎 C) (𝕎 C) Q
  -- The steps over `W(C)` are the base changes of those over `W(B)`.
  have hε (N : Submodule (𝕎 A) Q) :
      ((N.baseChange (𝕎 B)).baseChange (𝕎 C)).map ε.toLinearMap = N.baseChange (𝕎 C) := by
    simpa using Submodule.map_baseChange_baseChange (LinearEquiv.refl _ _).toLinearMap
      ε.toLinearMap (LinearEquiv.refl _ _).toLinearMap (by simp [ε]) N
  let bF := Ideal.Filtration.detLineBaseChangeEquiv (F := (F.baseChange (𝕎 B) hB).toFiltration)
    (G := (F.baseChange (𝕎 C) hC).toFiltration) (h := univ.sup μ) ε (fun i _ ↦ by simp [hε])
    fun i _ ↦ (F.baseChange (𝕎 B) hB).lTensor_subtype_N_injective hBC i
  let bG := Ideal.Filtration.detLineBaseChangeEquiv (F := (G.baseChange (𝕎 B) hB).toFiltration)
    (G := (G.baseChange (𝕎 C) hC).toFiltration) (h := univ.sup ν) ε (fun i _ ↦ by simp [hε])
    fun i _ ↦ (G.baseChange (𝕎 B) hB).lTensor_subtype_N_injective hBC i
  exact ⟨bF.symm ≪≫ₗ e.baseChange _ _ _ _ ≪≫ₗ bG, he.of_forall_detLineBaseChangeEquiv (f := g) rfl
    hBC _ _ fun x ↦ (congrArg (bG ∘ e.baseChange _ _ _ _) (bF.symm_apply_apply _)).trans
      (congrArg bG (LinearEquiv.baseChange_tmul ..))⟩

''')
i=s.rindex('/-- **Existence of canonical')
s=s[:i]+'''/-- **Existence of canonical isomorphisms is local for the v-topology.** Let `A` be a perfect ring
in which `p = 0`, and `A → B k` a finite family of ring homomorphisms which is jointly a v-cover. If
there are canonical isomorphisms of the determinant lines of the base changes of `F` and `G` to all
`W(B k)`, there is a canonical isomorphism of the determinant lines of `F` and `G`. The rings `B k`
need not be perfect, only the base changes of the filtrations have to be defined; this holds for
`B k` reduced, by `TauCeti.WittVector.lTensor_subtype_injective_of_eq_span_p`. -/
'''+s[s.rindex('theorem exists_isCanonicalDetLineEquiv_of_isVCover ['):]
i=s.rindex('theorem exists_isCanonicalDetLineEquiv_of_isVCover ['); t=s[i:]
t=t.replace('    [∀ k, CommRing (B k)] [∀ k, PerfectRing (B k) p] {f : ∀ k, A →+* B k}\n    (hf : (RingHom.pi f).IsVCover) [','    [∀ k, CommRing (B k)] {f : ∀ k, A →+* B k} (hf : (RingHom.pi f).IsVCover)\n    [')
j=t.index('  choose e he')
t=t[:j]+'''  have hB (k : ι) : (p : B k) = 0 := by rw [← map_natCast (f k), hA, map_zero]
  -- Pass to the perfections `C k` of the `B k`.
  obtain ⟨C, _, _, j, _, hC⟩ := hf.exists_perfectRing_isPRadical p hB
  have (k : ι) : IsReduced (C k) := isReduced_of_perfectRing_of_natCast_eq_zero (p := p) <| by
    rw [← map_natCast (j k), hB, map_zero]
  let (k : ι) : Algebra (𝕎 A) (𝕎 (C k)) := (WittVector.map ((j k).comp (f k))).toAlgebra
  exact exists_isCanonicalDetLineEquiv_of_isVCover_of_perfectRing hA hI F G hC (fun _ ↦ rfl)
    (fun k ↦ lTensor_subtype_injective_of_eq_span_p hI (C k)) fun k ↦
      exists_isCanonicalDetLineEquiv_baseChange_of_comp hI (j k) (halg k) rfl (hinj k) _ (h k)

end TauCeti.WittVector
'''
s=s[:i]+t
open(f,'w').write(s)
