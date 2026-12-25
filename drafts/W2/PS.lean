module

public import PG
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.RingTheory.Finiteness.Finsupp
import Mathlib.Algebra.Module.Projective
import Mathlib.Algebra.DirectSum.Module

public section

open CategoryTheory ModuleCat Bicategory Opposite
open scoped ChangeOfRings TensorProduct Pseudofunctor.StrongTrans

universe u v w t

namespace TauCeti.vect

variable {C : Type w} [Category.{v} C] {R : Cᵒᵖ ⥤ CommRingCat.{u}}
  {ι : Type t} {S : C} {X : ι → C} {f : ∀ i, X i ⟶ S}

section Twist

variable {N : (vect R).obj (.mk (op S))} (e : mod N) (l : mod N →ₗ[R.obj (op S)] R.obj (op S))
  {y : ∀ ⦃Y : C⦄ ⦃i j : ι⦄ (u : Y ⟶ X i) (v : Y ⟶ X j), u ≫ f i = v ≫ f j → R.obj (op Y)}

/-- `x ↦ 1 ⊗ x + c l(x) ⊗ e`. -/
noncomputable def twistMap {Y : C} (q : Y ⟶ S) {j : ι} (v : Y ⟶ X j) (hv : v ≫ f j = q)
    (c : R.obj (op Y)) : mod N →ₛₗ[(R.map q.op).hom]
      mod (((vect R).map v.op.toLoc).toFunctor.obj (((vect R).map (f j).op.toLoc).toFunctor.obj N))
    where
  toFun x := pl v _ (pl (f j) N x) + (c * (R.map q.op).hom (l x)) • pl v _ (pl (f j) N e)
  map_add' x x' := by simp only [map_add, mul_add, add_smul]; abel
  map_smul' a x := by
    rw [(pl (f j) N).map_smulₛₗ, (pl v _).map_smulₛₗ, map_map_apply R hv, map_smul, smul_eq_mul,
      map_mul, smul_add, smul_smul, mul_left_comm]

/-- twisted hom -/
noncomputable def twistHom {Y : C} (q : Y ⟶ S) {i j : ι} (u : Y ⟶ X i) (v : Y ⟶ X j)
    (hu : u ≫ f i = q) (hv : v ≫ f j = q) (c : R.obj (op Y)) :
    ((vect R).map u.op.toLoc).toFunctor.obj (((vect R).map (f i).op.toLoc).toFunctor.obj N) ⟶
      ((vect R).map v.op.toLoc).toFunctor.obj (((vect R).map (f j).op.toLoc).toFunctor.obj N) :=
  (cIso (vect R) (f i) u q hu N).inv ≫ dsc (twistMap e l q v hv c)

theorem lin_twistHom {Y : C} (q : Y ⟶ S) {i j : ι} (u : Y ⟶ X i) (v : Y ⟶ X j)
    (hu : u ≫ f i = q) (hv : v ≫ f j = q) (c : R.obj (op Y)) (x : mod N) :
    lin (twistHom e l q u v hu hv c) (pl u _ (pl (f i) N x)) = 
      pl v _ (pl (f j) N x) + (c * (R.map q.op).hom (l x)) • pl v _ (pl (f j) N e) := by
  rw [twistHom, lin_comp, ← rs_apply, rs_pl, lin_dsc_pl, twistMap]
  rfl

/-- twistHom on general elements -/
theorem lin_twistHom_pl {Y : C} (q : Y ⟶ S) {i j : ι} (u : Y ⟶ X i) (v : Y ⟶ X j)
    (hu : u ≫ f i = q) (hv : v ≫ f j = q) (c : R.obj (op Y)) (t) :
    lin (twistHom e l q u v hu hv c) (pl u _ t) = lin (cIso (vect R) (f j) v q hv N).hom
      (rs (f i) u q hu N t + (c * fnl q l (rs (f i) u q hu N t)) • pl q N e) := by
  let G : mod (((vect R).map q.op.toLoc).toFunctor.obj N) →ₗ[R.obj (op Y)]
      mod (((vect R).map q.op.toLoc).toFunctor.obj N) :=
    LinearMap.id + c • (fnl q l).smulRight (pl q N e)
  have hG (z) : G z = z + (c * fnl q l z) • pl q N e := by simp [G, mul_smul]
  rw [← hG]
  refine comp_ext (pl u _) (lin (twistHom e l q u v hu hv c)) (rs (f i) u q hu N)
    (lin (cIso (vect R) (f j) v q hv N).hom ∘ₗ G) rfl (fun x ↦ ?_) t
  rw [lin_twistHom, LinearMap.comp_apply, hG, rs_pl, fnl_pl, map_add, map_smul, lin_cIso_hom_pl,
    lin_cIso_hom_pl]

/-- twisted datum -/
@[expose]
noncomputable def twist (hle : l e = 0) 
    (hnat : ∀ ⦃Y Z : C⦄ ⦃i j : ι⦄ (u : Y ⟶ X i) (v : Y ⟶ X j) (h : u ≫ f i = v ≫ f j) (g : Z ⟶ Y),
      y (g ≫ u) (g ≫ v) (by simp [h]) = (R.map g.op).hom (y u v h))
    (hadd : ∀ ⦃Y : C⦄ ⦃i j k : ι⦄ (u : Y ⟶ X i) (v : Y ⟶ X j) (w : Y ⟶ X k) (h : u ≫ f i = v ≫ f j)
      (h' : v ≫ f j = w ≫ f k), y u w (h.trans h') = y u v h + y v w h') :
    (vect R).DescentData f where
  obj i := ((vect R).map (f i).op.toLoc).toFunctor.obj N
  hom Y q i j u v hu hv := twistHom e l q u v hu hv (y u v (hu.trans hv.symm))
  pullHom_hom Y' Y g q q' hq i j u v hu hv gu gv hgu hgv := by
    subst hq hgu hgv
    refine hom_ext₂ fun x ↦ ?_
    rw [← rs_pl u g _ rfl, lin_pullHom, lin_twistHom, rs_pl, lin_twistHom, hnat, map_add,
      (rs v g _ rfl _).map_smulₛₗ, rs_pl, rs_pl, map_mul, map_map_apply R rfl]
  hom_self Y q i u hu := by
    refine hom_ext₂ fun x ↦ ?_
    have h0 : y u u rfl = 0 := by simpa using hadd u u u rfl rfl
    rw [lin_twistHom, h0, zero_mul, zero_smul, add_zero, lin_id]
  hom_comp Y q i j k u v w hu hv hw := by
    refine hom_ext₂ fun x ↦ ?_
    rw [lin_comp, lin_twistHom, lin_twistHom, map_add, map_smul, lin_twistHom, lin_twistHom, hle,
      map_zero, mul_zero, zero_smul, add_zero, hadd u v w (hu.trans hv.symm) (hv.trans hw.symm),
      add_mul, add_smul]
    abel

end Twist

/-- the coordinates of an element -/
theorem rs_eq_of_twistHom {N E : (vect R).obj (.mk (op S))} {e : mod N}
    {l : mod N →ₗ[R.obj (op S)] R.obj (op S)}
    {α : ∀ i, ((vect R).map (f i).op.toLoc).toFunctor.obj E ⟶
      ((vect R).map (f i).op.toLoc).toFunctor.obj N} {Y : C} {q : Y ⟶ S} {i j : ι} {u : Y ⟶ X i}
    {v : Y ⟶ X j} {hu : u ≫ f i = q} {hv : v ≫ f j = q} {c : R.obj (op Y)}
    (h : ((vect R).map u.op.toLoc).toFunctor.map (α i) ≫ twistHom e l q u v hu hv c =
      ((cIso (vect R) (f i) u q hu E).inv ≫ (cIso (vect R) (f j) v q hv E).hom) ≫
        ((vect R).map v.op.toLoc).toFunctor.map (α j)) (x : mod E) :
    rs (f j) v q hv N (lin (α j) (pl (f j) E x)) =
      rs (f i) u q hu N (lin (α i) (pl (f i) E x)) +
        (c * fnl q l (rs (f i) u q hu N (lin (α i) (pl (f i) E x)))) • pl q N e := by
  have h1 := congrArg (fun k ↦ lin k (pl u _ (pl (f i) E x))) h
  beta_reduce at h1
  rw [lin_comp, lin_map_pl, lin_comp, lin_cIso_inv_hom_pl, lin_map_pl, lin_twistHom_pl,
    ← lin_cIso_hom_rs (f j) v q hv] at h1
  have h2 := congrArg (lin (cIso (vect R) (f j) v q hv N).inv) h1
  rw [← lin_comp, ← lin_comp, Iso.hom_inv_id, lin_id, lin_id] at h2
  exact h2.symm

/-- H1 -/
theorem Glues.splitsCocycles (h : Glues R f) [((vect R).toDescentData f).EssSurj]
    (hI : ∀ I : Ideal (R.obj (op S)), (∀ i, I.map (R.map (f i).op).hom = ⊤) → I = ⊤) :
    SplitsCocycles R f := by
  intro y hnat hadd
  let m := modOfModule S R (R.obj (op S) × R.obj (op S))
  let l₀ := LinearMap.fst _ _ _ ∘ₗ m.toLinearMap
  let l := LinearMap.snd _ _ _ ∘ₗ m.toLinearMap
  have hle : l (m.symm (1, 0)) = 0 := by simp [l]
  have hl₀e : l₀ (m.symm (1, 0)) = 1 := by simp [l₀]
  have hl : l (m.symm (0, 1)) = 1 := by simp [l]
  obtain ⟨E, ⟨φ⟩⟩ := Functor.EssSurj.mem_essImage (F := (vect R).toDescentData f)
    (twist (m.symm (1, 0)) l (y := y) hle hnat hadd)
  let α (i : ι) : ((vect R).map (f i).op.toLoc).toFunctor.obj E ≅
    ((vect R).map (f i).op.toLoc).toFunctor.obj _ := cmpEffective φ i
  have ht (x) ⦃Y : C⦄ ⦃i j : ι⦄ (u : Y ⟶ X i) (v : Y ⟶ X j) (huv : u ≫ f i = v ≫ f j) :=
    rs_eq_of_twistHom (α := fun i ↦ (α i).hom) (cmpEffective_comm φ _ u v rfl huv.symm) x
  choose a ha _ using fun x ↦ h (fun i ↦ fnl (f i) l (lin (α i).hom (pl (f i) E x)))
    fun Y i j u v huv ↦ by
      have := congrArg (fnl _ l) (ht x u v huv)
      rw [map_add, map_smul, fnl_pl, hle, map_zero, smul_zero, add_zero, fnl_rs, fnl_rs] at this
      exact this.symm
  let I : Ideal (R.obj (op S)) := Ideal.span (Set.range a)
  have hI' (i : ι) : I.map (R.map (f i).op).hom = ⊤ := by
    obtain ⟨n, x, l', -, hx⟩ := exists_dualBasis E
    refine (Ideal.eq_top_iff_one _).mpr ?_
    let w := lin (α i).inv (pl (f i) _ (m.symm (0, 1)))
    have hw : fnl (f i) l (lin (α i).hom w) = 1 := by
      rw [← lin_comp, Iso.inv_hom_id, lin_id, fnl_pl, hl, map_one]
    rw [← hw, ← hx (f i) w, map_sum, map_sum]
    refine sum_mem fun b _ ↦ ?_
    rw [map_smul, map_smul, ← ha, smul_eq_mul]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨_, rfl⟩))
  have key (b) (hb : b ∈ I) : ∃ x, ∀ i, (R.map (f i).op).hom b =
      fnl (f i) l (lin (α i).hom (pl (f i) E x)) := by
    induction hb using Submodule.span_induction with
    | mem b hb => obtain ⟨x, rfl⟩ := hb; exact ⟨x, ha x⟩
    | zero => exact ⟨0, fun i ↦ by simp⟩
    | add b b' _ _ hb hb' =>
      obtain ⟨x, hx⟩ := hb
      obtain ⟨x', hx'⟩ := hb'
      exact ⟨x + x', fun i ↦ by simp only [map_add, hx, hx']⟩
    | smul c b _ hb =>
      obtain ⟨x, hx⟩ := hb
      exact ⟨c • x, fun i ↦ by
        rw [smul_eq_mul, map_mul, hx, (pl (f i) E).map_smulₛₗ, map_smul, map_smul, smul_eq_mul]⟩
  obtain ⟨x, hx⟩ := key 1 (hI I hI' ▸ Submodule.mem_top)
  refine ⟨fun i ↦ fnl (f i) l₀ (lin (α i).hom (pl (f i) E x)), fun Y i j u v huv ↦ ?_⟩
  have := congrArg (fnl _ l₀) (ht x u v huv)
  rw [map_add, map_smul, fnl_pl, hl₀e, map_one, fnl_rs, fnl_rs, fnl_rs, ← hx, map_one, map_one,
    mul_one, smul_eq_mul, mul_one] at this
  rw [this, add_sub_cancel_left]

/-- main abstract -/
theorem IsPadicLift.isEquivalence_toDescentData {R' : Cᵒᵖ ⥤ CommRingCat.{u}} {ρ : R ⟶ R'} {p : ℕ}
    (hρ : IsPadicLift ρ p) (hR : Glues R f) (hR' : Glues R' f)
    [((vect R').toDescentData f).EssSurj]
    (hI : ∀ I : Ideal (R'.obj (op S)), (∀ i, I.map (R'.map (f i).op).hom = ⊤) → I = ⊤) :
    ((vect R).toDescentData f).IsEquivalence := by
  have := hR.full
  have := hR.faithful
  have : ((vect R).toDescentData f).EssSurj := ⟨fun D ↦ by
    obtain ⟨N, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage (F := (vect R').toDescentData f)
      (((mapNat ρ).mapDescentData f).obj D)
    exact hρ.exists_nonempty_iso (hR'.splitsCocycles hI) e⟩
  exact { }

end TauCeti.vect
