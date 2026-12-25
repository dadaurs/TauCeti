module

public import PF

public section

open CategoryTheory ModuleCat Bicategory Opposite
open scoped ChangeOfRings TensorProduct Pseudofunctor.StrongTrans

universe u v w t

namespace TauCeti.vect

variable {C : Type w} [Category.{v} C] {R : Cᵒᵖ ⥤ CommRingCat.{u}}
  {ι : Type t} {S : C} {X : ι → C} {f : ∀ i, X i ⟶ S}

/-- sheaf for the family. -/
@[expose]
def Glues (R : Cᵒᵖ ⥤ CommRingCat.{u}) (f : ∀ i, X i ⟶ S) : Prop :=
  ∀ c : ∀ i, R.obj (op (X i)), (∀ ⦃Y : C⦄ ⦃i j : ι⦄ (u : Y ⟶ X i) (v : Y ⟶ X j),
    u ≫ f i = v ≫ f j → (R.map u.op).hom (c i) = (R.map v.op).hom (c j)) →
      ∃! a : R.obj (op S), ∀ i, (R.map (f i).op).hom a = c i

theorem Glues.eq_of_forall (h : Glues R f) (M : (vect R).obj (.mk (op S))) {m m' : mod M}
    (hm : ∀ i, pl (f i) M m = pl (f i) M m') : m = m' := by
  obtain ⟨n, e, l, hl, -⟩ := exists_dualBasis M
  rw [← hl m, ← hl m']
  refine Finset.sum_congr rfl fun a _ ↦ congrArg (· • e a) ?_
  refine (h (fun i ↦ (R.map (f i).op).hom (l a m)) fun Y i j u v huv ↦ ?_).unique (fun _ ↦ rfl)
    fun i ↦ ?_
  · rw [map_map_apply R rfl, map_map_apply R huv.symm]
  · rw [← fnl_pl, ← fnl_pl, hm]

theorem Glues.exists_pl_eq (h : Glues R f) (M : (vect R).obj (.mk (op S)))
    {t : ∀ i, mod (((vect R).map (f i).op.toLoc).toFunctor.obj M)}
    (ht : ∀ ⦃Y : C⦄ (q : Y ⟶ S) ⦃i j : ι⦄ (u : Y ⟶ X i) (v : Y ⟶ X j) (hu : u ≫ f i = q)
      (hv : v ≫ f j = q), rs (f i) u q hu M (t i) = rs (f j) v q hv M (t j)) :
    ∃ m, ∀ i, pl (f i) M m = t i := by
  obtain ⟨n, e, l, -, hl⟩ := exists_dualBasis M
  choose a ha _ using fun b ↦ h (fun i ↦ fnl (f i) (l b) (t i)) fun Y i j u v huv ↦ by
    rw [← fnl_rs (f i) u _ rfl, ← fnl_rs (f j) v _ huv.symm, ht _ u v rfl huv.symm]
  refine ⟨∑ b, a b • e b, fun i ↦ ?_⟩
  rw [map_sum, ← hl (f i) (t i)]
  exact Finset.sum_congr rfl fun b _ ↦ by rw [LinearMap.map_smulₛₗ, ha]

theorem Glues.exists_map_eq (h : Glues R f) {M M' : (vect R).obj (.mk (op S))}
    (ψ : ((vect R).toDescentData f).obj M ⟶ ((vect R).toDescentData f).obj M') :
    ∃ φ, ((vect R).toDescentData f).map φ = ψ := by
  choose φ hφ using fun m ↦ h.exists_pl_eq M' (t := fun i ↦ lin (cmpHom ψ i) (pl (f i) M m))
    fun Y q i j u v hu hv ↦ by
      have h1 := congrArg (fun k ↦ lin k (pl u _ (pl (f i) M m))) (cmpHom_comm ψ q u v hu hv)
      beta_reduce at h1
      rw [lin_comp, lin_map_pl, lin_comp, ← rs_apply, lin_comp, lin_cIso_inv_hom_pl, lin_map_pl,
        ← lin_cIso_hom_rs (f j) v q hv] at h1
      have h2 := congrArg (lin (cIso (vect R) (f j) v q hv M').inv) h1
      rwa [← lin_comp, ← lin_comp, Iso.hom_inv_id, lin_id, lin_id] at h2
  let φ' : mod M →ₗ[R.obj (op S)] mod M' :=
    { toFun := φ
      map_add' m m' := h.eq_of_forall M' fun i ↦ by simp only [map_add, hφ]
      map_smul' a m := h.eq_of_forall M' fun i ↦ by
        simp only [LinearMap.map_smulₛₗ, hφ, map_smul, RingHom.id_apply] }
  refine ⟨ofLin φ', (toDescentData_map_eq_iff _ _).mpr fun i ↦ hom_ext fun m ↦ ?_⟩
  rw [lin_map_pl, lin_ofLin]
  exact hφ m i

theorem Glues.full (h : Glues R f) : ((vect R).toDescentData f).Full := ⟨fun ψ ↦ h.exists_map_eq ψ⟩

theorem Glues.faithful (h : Glues R f) : ((vect R).toDescentData f).Faithful := ⟨by
  intro M M' φ φ' hφ
  refine lin_injective (LinearMap.ext fun m ↦ h.eq_of_forall M' fun i ↦ ?_)
  rw [← lin_map_pl, ← lin_map_pl, (toDescentData_map_eq_iff _ _).mp hφ i,
    ← (toDescentData_map_eq_iff _ _).mp rfl i]⟩

end TauCeti.vect
