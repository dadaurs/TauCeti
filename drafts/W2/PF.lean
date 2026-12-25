module

public import PE
import TauCeti.Algebra.Module.Projective.Lift
import TauCeti.RingTheory.AdicCompletion.Finite
import Mathlib.RingTheory.Finiteness.Projective
import TauCeti.RingTheory.AdicCompletion.Surjective

public section

open CategoryTheory ModuleCat Bicategory Opposite
open scoped ChangeOfRings TensorProduct Pseudofunctor.StrongTrans

universe u v w t
set_option profiler true
set_option profiler.threshold 1000

namespace TauCeti.vect

section Adic

variable {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M] {p : ℕ}

private theorem mem_pow_smul_top_iff {k : ℕ} {x : M} :
    x ∈ (Ideal.span {(p : A)} ^ k • ⊤ : Submodule A M) ↔ ∃ z, x = p ^ k • z := by
  rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
    Submodule.mem_smul_pointwise_iff_exists]
  simp only [Submodule.mem_top, true_and, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
  exact exists_congr fun _ ↦ eq_comm

variable (A) in
/-- limit -/
theorem exists_limit [IsPrecomplete (Ideal.span {(p : A)}) M] {x : ℕ → M}
    (h : ∀ k, ∃ z, x (k + 1) = x k + p ^ (k + 1) • z) : ∃ L, ∀ k, ∃ z, L = x k + p ^ k • z := by
  have hx (k n) : ∃ z, x (k + n) = x k + p ^ k • z := by
    induction n with
    | zero => exact ⟨0, by simp⟩
    | succ n ih =>
      obtain ⟨z, hz⟩ := ih
      obtain ⟨z', hz'⟩ := h (k + n)
      exact ⟨z + p ^ (n + 1) • z', by rw [← add_assoc, hz', hz, smul_add, smul_smul]; ring_nf; abel⟩
  obtain ⟨L, hL⟩ := IsPrecomplete.prec' (I := Ideal.span {(p : A)}) x fun {m n} hmn ↦ by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hmn
    obtain ⟨z, hz⟩ := hx m n
    rw [SModEq.sub_mem, mem_pow_smul_top_iff]
    exact ⟨-z, by rw [hz]; simp⟩
  refine ⟨L, fun k ↦ ?_⟩
  obtain ⟨z, hz⟩ := mem_pow_smul_top_iff.mp (SModEq.sub_mem.mp (hL k).symm)
  exact ⟨z, by rw [← hz]; abel⟩

variable (A) in
theorem eq_zero_of_forall_exists_eq_pow_nsmul [IsHausdorff (Ideal.span {(p : A)}) M] {x : M}
    (h : ∀ k, ∃ z, x = p ^ k • z) : x = 0 :=
  IsHausdorff.haus' (I := Ideal.span {(p : A)}) x fun k ↦
    SModEq.zero.mpr (mem_pow_smul_top_iff.mpr (h k))

end Adic

variable {C : Type w} [Category.{v} C] {R R' : Cᵒᵖ ⥤ CommRingCat.{u}} {ρ : R ⟶ R'} {p : ℕ}
  {ι : Type t} {S : C} {X : ι → C} {f : ∀ i, X i ⟶ S} {D : (vect R).DescentData f}
  {N : (vect R').obj (.mk (op S))}
  (e : ((vect R').toDescentData f).obj N ≅ ((mapNat ρ).mapDescentData f).obj D)

theorem IsPadicLift.rd_add_pow_nsmul (hρ : IsPadicLift ρ p) {X : C}
    {M : (vect R).obj (.mk (op X))} {k : ℕ} (x z : mod M) :
    rd ρ M (x + p ^ (k + 1) • z) = rd ρ M x := by
  rw [map_add, map_nsmul, pow_succ, mul_nsmul, ← Nat.cast_smul_eq_nsmul (R'.obj (op X)) p,
    hρ.natCast_eq_zero, zero_smul, add_zero]

/-- lift of element. -/
theorem IsPadicLift.exists_isInv (hρ : IsPadicLift ρ p) (hf : SplitsCocycles R' f) (n : mod N) :
    ∃ x : ∀ i, mod (D.obj i), IsInv D x ∧
      ∀ i, lin (cmp (mapNat ρ) e i) (rd ρ _ (x i)) = pl (f i) N n := by
  choose x₀ hx₀ using fun i ↦ exists_cmp_rd_eq ρ e (hρ.surjective (X i)) (pl (f i) N n)
  choose z hz using fun k (x : {x : ∀ i, mod (D.obj i) // InvMod D p (k + 1) x}) ↦
    hρ.exists_invMod_succ e hf x.2
  let x (k : ℕ) : {x : ∀ i, mod (D.obj i) // InvMod D p (k + 1) x} :=
    Nat.rec ⟨x₀, hρ.invMod_one e hx₀⟩ (fun k x ↦ ⟨fun i ↦ x.1 i + p ^ (k + 1) • z k x i, hz k x⟩) k
  have hx (k i) : (x (k + 1)).1 i = (x k).1 i + p ^ (k + 1) • z k (x k) i := rfl
  have hc (i) : IsAdicComplete (Ideal.span {(p : R.obj (op (X i)))}) (mod (D.obj i)) :=
    have := hρ.isAdicComplete (X i)
    .of_finite_projective _ _
  choose L hL using fun i ↦ exists_limit (R.obj (op (X i))) (x := fun k ↦ (x k).1 i)
    fun k ↦ ⟨_, hx k i⟩
  refine ⟨L, fun Y q i j u v hu hv ↦ ?_, fun i ↦ ?_⟩
  · have : IsAdicComplete (Ideal.span {(p : R.obj (op Y))})
        (mod (((vect R).map v.op.toLoc).toFunctor.obj (D.obj j))) :=
      have := hρ.isAdicComplete Y
      .of_finite_projective _ _
    refine sub_eq_zero.mp (eq_zero_of_forall_exists_eq_pow_nsmul (p := p) (R.obj (op Y)) fun k ↦ ?_)
    obtain ⟨a, ha⟩ := (x k).2 q u v hu hv
    obtain ⟨b, hb⟩ := hL i k
    obtain ⟨c, hc⟩ := hL j k
    refine ⟨p • a + (lin (D.hom q u v hu hv) (pl u _ b) - pl v _ c), ?_⟩
    rw [hb, hc, map_add, map_add, map_add, map_nsmul, map_nsmul, map_nsmul, nsmul_add,
      ← mul_nsmul', ← pow_succ, ← ha, nsmul_sub]
    abel
  · obtain ⟨b, hb⟩ := hL i 1
    rw [hb]
    have h1 : rd ρ (D.obj i) ((x 1).1 i + p ^ 1 • b) = rd ρ _ (x₀ i) := by
      rw [hρ.rd_add_pow_nsmul (k := 0)]
      exact (congrArg _ (hx 0 i)).trans (hρ.rd_add_pow_nsmul (k := 0) _ _)
    rw [h1, hx₀]

/-- Nakayama. -/
theorem bijective_of_forall_exists {A M M' : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    [AddCommGroup M'] [Module A M'] {p : ℕ} [IsAdicComplete (Ideal.span {(p : A)}) A]
    [Module.Finite A M] [Module.Projective A M] [Module.Finite A M'] [Module.Projective A M']
    (φ : M →ₗ[A] M') (h : ∀ y, ∃ x z, y - φ x = p • z) (h' : ∀ x, φ x = 0 → ∃ z, x = p • z) :
    Function.Bijective φ := by
  have : IsAdicComplete (Ideal.span {(p : A)}) M := .of_finite_projective _ _
  have : IsAdicComplete (Ideal.span {(p : A)}) M' := .of_finite_projective _ _
  have hsurj : Function.Surjective φ :=
    φ.toAddMonoidHom.surjective_of_forall_exists_sub_eq_smul (a := (p : A)) (b := (p : A))
      (fun x ↦ φ.map_smul _ x) fun y ↦
        (h y).imp fun _ ↦ Exists.imp fun _ hz ↦ hz.trans (Nat.cast_smul_eq_nsmul A p _).symm
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property φ LinearMap.id hsurj
  replace hσ (y) : φ (σ y) = y := LinearMap.congr_fun hσ y
  refine ⟨(injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_, hsurj⟩
  -- The kernel `K` is a direct summand, so `K ≤ p M` implies `K = p K`.
  have key (k : ℕ) : ∃ z, φ z = 0 ∧ x = p ^ k • z := by
    induction k with
    | zero => exact ⟨x, hx, by simp⟩
    | succ k ih =>
      obtain ⟨z, hz, rfl⟩ := ih
      obtain ⟨w, rfl⟩ := h' z hz
      refine ⟨w - σ (φ w), by rw [map_sub, hσ, sub_self], ?_⟩
      rw [pow_succ, mul_nsmul', smul_sub p w, ← map_nsmul, ← map_nsmul, hz, map_zero, sub_zero]
  exact eq_zero_of_forall_exists_eq_pow_nsmul A fun k ↦ (key k).imp fun _ ↦ And.right

theorem exists_semilinear_lift {A A' : Type u} [CommRing A] [CommRing A'] {p : ℕ} (σ : A →+* A')
    (hσ : Function.Surjective σ) (hker : ∀ a, σ a = 0 → (p : A) ∣ a) (hp : (p : A') = 0)
    [IsAdicComplete (Ideal.span {(p : A)}) A] (N : Type u) [AddCommGroup N] [Module A' N]
    [Module.Finite A' N] [Module.Projective A' N] :
    ∃ (P : Type u) (_ : AddCommGroup P) (_ : Module A P), Module.Finite A P ∧
      Module.Projective A P ∧ ∃ g : P →ₛₗ[σ] N, Function.Surjective g ∧
        ∀ x, g x = 0 → ∃ z, x = p • z := by
  have hI : RingHom.ker σ = Ideal.span {(p : A)} := le_antisymm
    (fun a ha ↦ Ideal.mem_span_singleton.mpr (hker a ha))
    ((Ideal.span_singleton_le_iff_mem _).mpr (by rw [RingHom.mem_ker, map_natCast, hp]))
  let ε : A ⧸ Ideal.span {(p : A)} ≃+* A' :=
    (Ideal.quotEquivOfEq hI.symm).trans (RingHom.quotientKerEquivOfSurjective hσ)
  have hε (a) : ε (Ideal.Quotient.mk _ a) = σ a := rfl
  let _ : Module (A ⧸ Ideal.span {(p : A)}) N := Module.compHom N ε.toRingHom
  let _ : Module A N := Module.compHom N σ
  have : IsScalarTower A (A ⧸ Ideal.span {(p : A)}) N := .of_algebraMap_smul fun _ _ ↦ rfl
  -- A section of a surjection `A'ⁿ → N` gives one of `(A ⧸ (p))ⁿ → N`.
  obtain ⟨n, π, s, hπ, -, hs⟩ := Module.Finite.exists_comp_eq_id_of_projective A' N
  let π' : (Fin n → A ⧸ Ideal.span {(p : A)}) →ₗ[A ⧸ Ideal.span {(p : A)}] N :=
    { toFun x := π fun i ↦ ε (x i)
      map_add' x y := by rw [← map_add]; congr 1; ext; simp
      map_smul' a x := by
        rw [RingHom.id_apply]
        exact (congrArg π (funext fun i ↦ map_mul ε a (x i))).trans (π.map_smul (ε a) _) }
  let s' : N →ₗ[A ⧸ Ideal.span {(p : A)}] (Fin n → A ⧸ Ideal.span {(p : A)}) :=
    { toFun x i := ε.symm (s x i)
      map_add' x y := by ext; simp
      map_smul' a x := funext fun i ↦ ε.injective <| by
        rw [RingEquiv.apply_symm_apply]
        refine (congrFun (s.map_smul (ε a) x) i).trans ?_
        simp }
  have hs' : π' ∘ₗ s' = LinearMap.id := LinearMap.ext fun x ↦
    (congrArg π (funext fun i ↦ ε.apply_symm_apply _)).trans (LinearMap.congr_fun hs x)
  have : Module.Finite (A ⧸ Ideal.span {(p : A)}) N :=
    .of_surjective π' (LinearMap.surjective_of_comp_eq_id s' π' hs')
  have : Module.Projective (A ⧸ Ideal.span {(p : A)}) N := .of_split s' π' hs'
  obtain ⟨P, _, _, hfin, hproj, g, hg, hker⟩ := exists_finite_projective_lift
    (Ideal.span {(p : A)}) N
  refine ⟨P, _, _, hfin, hproj, { g with map_smul' := g.map_smul }, hg, fun x hx ↦ ?_⟩
  have : x ∈ LinearMap.ker g := hx
  rw [hker, ← pow_one (Ideal.span {(p : A)}), mem_pow_smul_top_iff] at this
  simpa using this

/-- lift of modules -/
theorem IsPadicLift.exists_lift (hρ : IsPadicLift ρ p) (N : (vect R').obj (.mk (op S))) :
    ∃ (M : (vect R).obj (.mk (op S))) (g : mod M →ₛₗ[(ρ.app (op S)).hom] mod N),
      Function.Surjective g ∧ ∀ x, g x = 0 → ∃ z, x = p • z := by
  have := hρ.isAdicComplete S
  obtain ⟨P, _, _, _, _, g, hg, hg'⟩ := exists_semilinear_lift (ρ.app (op S)).hom
    (hρ.surjective S) (hρ.dvd S) (hρ.natCast_eq_zero S) (mod N)
  let m := modOfModule S R P
  refine ⟨ofModule S R P, g.comp m.toLinearMap, hg.comp m.surjective, fun x hx ↦ ?_⟩
  obtain ⟨z, hz⟩ := hg' (m x) hx
  exact ⟨m.symm z, m.injective (by rw [hz, map_nsmul, LinearEquiv.apply_symm_apply])⟩

theorem IsInv.smul {x : ∀ i, mod (D.obj i)} (hx : IsInv D x) (a : R.obj (op S)) :
    IsInv D fun i ↦ (R.map (f i).op).hom a • x i := fun Y q i j u v hu hv ↦ by
  rw [(pl u _).map_smulₛₗ, (pl v _).map_smulₛₗ, map_smul, hx q u v hu hv, map_map_apply R hu,
    map_map_apply R hv]

/-- the invariant sections, as a semilinear family -/
theorem IsPadicLift.exists_isInv_family (hρ : IsPadicLift ρ p) (hf : SplitsCocycles R' f)
    {M : (vect R).obj (.mk (op S))} (g : mod M →ₛₗ[(ρ.app (op S)).hom] mod N) :
    ∃ s : ∀ i, mod M →ₛₗ[(R.map (f i).op).hom] mod (D.obj i),
      ∀ m, IsInv D (fun i ↦ s i m) ∧
        ∀ i, lin (cmp (mapNat ρ) e i) (rd ρ _ (s i m)) = pl (f i) N (g m) := by
  let _ (i : ι) : Module (R.obj (op S)) (mod (D.obj i)) :=
    Module.compHom _ (R.map (f i).op).hom
  let _ : Module (R.obj (op S)) (mod N) := Module.compHom _ (ρ.app (op S)).hom
  let G : Submodule (R.obj (op S)) ((∀ i, mod (D.obj i)) × mod N) :=
    { carrier := {x | IsInv D x.1 ∧ ∀ i, lin (cmp (mapNat ρ) e i) (rd ρ _ (x.1 i)) = pl (f i) N x.2}
      zero_mem' := ⟨fun Y q i j u v hu hv ↦ by simp, fun i ↦ by simp⟩
      add_mem' {x y} hx hy := ⟨fun Y q i j u v hu hv ↦ by
        simp only [Prod.fst_add, Pi.add_apply, map_add, hx.1 q u v hu hv, hy.1 q u v hu hv],
        fun i ↦ by simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add, hx.2, hy.2]⟩
      smul_mem' a x hx := ⟨hx.1.smul a, fun i ↦ by
        refine (congrArg _ ((rd ρ _).map_smulₛₗ ((R.map (f i).op).hom a) (x.1 i))).trans ?_
        rw [map_smul, hx.2 i, natTrans_map_apply]
        exact ((pl (f i) N).map_smulₛₗ _ _).symm⟩ }
  let π : G →ₗ[R.obj (op S)] mod N := LinearMap.snd _ _ _ ∘ₗ G.subtype
  have hπ : Function.Surjective π := fun n ↦ by
    obtain ⟨x, hx⟩ := hρ.exists_isInv e hf n
    exact ⟨⟨(x, n), hx⟩, rfl⟩
  let g' : mod M →ₗ[R.obj (op S)] mod N := { g with map_smul' := g.map_smulₛₗ }
  obtain ⟨h, hh⟩ := Module.projective_lifting_property π g' hπ
  refine ⟨fun i ↦
    { toFun m := (h m).1.1 i
      map_add' := by simp
      map_smul' a m := congrArg (fun x : G ↦ x.1.1 i) (h.map_smul a m) }, fun m ↦ ?_⟩
  have h2 : (h m).1.2 = g m := LinearMap.congr_fun hh m
  exact h2 ▸ (h m).2

/-- iso -/
theorem nonempty_iso_of_isInv {M : (vect R).obj (.mk (op S))}
    (s : ∀ i, mod M →ₛₗ[(R.map (f i).op).hom] mod (D.obj i)) (hs : ∀ m, IsInv D fun i ↦ s i m)
    (hb : ∀ i, Function.Bijective (lin (dsc (s i)))) :
    Nonempty (((vect R).toDescentData f).obj M ≅ D) := by
  have (i : ι) : IsIso (dsc (s i)) := isIso_of_bijective _ (hb i)
  refine ⟨ofObjIso (fun i ↦ asIso (dsc (s i))) fun Y q i j u v hu hv ↦ hom_ext₂ fun m ↦ ?_⟩
  rw [lin_comp, lin_comp, asIso_hom, asIso_hom, lin_map_pl, lin_dsc_pl, hs m q u v hu hv,
    lin_cIso_inv_hom_pl, lin_map_pl, lin_dsc_pl]

/-- eff -/
theorem IsPadicLift.exists_nonempty_iso (hρ : IsPadicLift ρ p) (hf : SplitsCocycles R' f)
    {N : (vect R').obj (.mk (op S))}
    (e : ((vect R').toDescentData f).obj N ≅ ((mapNat ρ).mapDescentData f).obj D) :
    ∃ M, Nonempty (((vect R).toDescentData f).obj M ≅ D) := by
  obtain ⟨M, g, hg, hg'⟩ := hρ.exists_lift N
  obtain ⟨s, hs⟩ := hρ.exists_isInv_family e hf g
  refine ⟨M, nonempty_iso_of_isInv s (fun m ↦ (hs m).1) fun i ↦ ?_⟩
  -- The reduction of `M` is `N`.
  have hγ : Function.Bijective (lin (rdsc ρ g)) := by
    refine ⟨(injective_iff_map_eq_zero _).mpr fun y hy ↦ ?_, fun y ↦ ?_⟩
    · obtain ⟨x, rfl⟩ := rd_surjective ρ (hρ.surjective S) M y
      rw [lin_rdsc_rd] at hy
      obtain ⟨z, rfl⟩ := hg' x hy
      rw [← zero_add (p • z), ← pow_one p, hρ.rd_add_pow_nsmul (k := 0), map_zero]
    · obtain ⟨x, rfl⟩ := hg y
      exact ⟨rd ρ M x, lin_rdsc_rd ρ g x⟩
  have := isIso_of_bijective _ hγ
  let γ := ((vect R').map (f i).op.toLoc).toFunctor.map (rdsc ρ g)
  have key (y) : lin (cmp (mapNat ρ) e i) (rd ρ _ (lin (dsc (s i)) y)) = lin γ (tw ρ (f i) M y) :=
    comp_ext (lin (dsc (s i))) ((lin (cmp (mapNat ρ) e i)).comp (rd ρ _)) (tw ρ (f i) M) (lin γ)
      rfl (fun m ↦ by
        rw [LinearMap.comp_apply, lin_dsc_pl, (hs m).2, tw_pl, lin_map_pl, lin_rdsc_rd]) y
  have hγ' : IsIso γ := inferInstance
  have := hρ.isAdicComplete (X i)
  refine bijective_of_forall_exists (p := p) _ (fun y ↦ ?_) fun y hy ↦ ?_
  · obtain ⟨x, hx⟩ := tw_surjective ρ (hρ.surjective (X i)) (f i) M
      (lin (inv γ) (lin (cmp (mapNat ρ) e i) (rd ρ _ y)))
    obtain ⟨z, hz⟩ := rd_eq_zero ρ (hρ.dvd (X i)) (x := y - lin (dsc (s i)) x)
      (eq_zero_of_lin_eq_zero (cmp (mapNat ρ) e i) (by
        rw [map_sub, map_sub, key, hx, ← lin_comp, IsIso.inv_hom_id, lin_id, sub_self]))
    exact ⟨x, z, hz.trans (Nat.cast_smul_eq_nsmul _ _ _)⟩
  · obtain ⟨z, hz⟩ := tw_eq_zero ρ (hρ.dvd (X i)) (f i) (x := y)
      (eq_zero_of_lin_eq_zero γ (by rw [← key, hy, map_zero, map_zero]))
    exact ⟨z, hz.trans (Nat.cast_smul_eq_nsmul _ _ _)⟩

end TauCeti.vect
