module

public import PB

public section

open CategoryTheory ModuleCat Bicategory Opposite
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat (pullHom)
open scoped ChangeOfRings TensorProduct Pseudofunctor.StrongTrans

universe u v w t
set_option profiler true
set_option profiler.threshold 1000

namespace TauCeti.vect

section Generic

variable {C : Type w} [Category.{v} C] {F G : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{u, u + 1}} (η : F ⟶ G)
  {ι : Type t} {S : C} {X : ι → C} {f : ∀ i, X i ⟶ S} {D : F.DescentData f}
  {N : G.obj (.mk (op S))} (e : (G.toDescentData f).obj N ≅ (η.mapDescentData f).obj D)

def cmp (i : ι) : (η.app (.mk (op (X i)))).toFunctor.obj (D.obj i) ⟶
    (G.map (f i).op.toLoc).toFunctor.obj N :=
  e.inv.hom i

#check "before  "
instance (i : ι) : IsIso (cmp η e i) :=
  ⟨e.hom.hom i, congrArg (fun φ ↦ φ.hom i) e.inv_hom_id, congrArg (fun φ ↦ φ.hom i) e.hom_inv_id⟩

#check "before  cmp_comm"
theorem cmp_comm {Y : C} (q : Y ⟶ S) {i j : ι} (u : Y ⟶ X i) (v : Y ⟶ X j)
      (hu : u ≫ f i = q) (hv : v ≫ f j = q) :
    (G.map u.op.toLoc).toFunctor.map (cmp η e i) ≫
        (cIso G (f i) u q hu N).inv ≫ (cIso G (f j) v q hv N).hom =
      Pseudofunctor.StrongTrans.mapPullHom η (D.hom q u v hu hv) ≫
        (G.map v.op.toLoc).toFunctor.map (cmp η e j) :=
  e.inv.comm q u v hu hv

end Generic

variable {C : Type w} [Category.{v} C] {R R' : Cᵒᵖ ⥤ CommRingCat.{u}} (ρ : R ⟶ R')
  {ι : Type t} {S : C} {X : ι → C} {f : ∀ i, X i ⟶ S} {D : (vect R).DescentData f}
  {N : (vect R').obj (.mk (op S))}
  (e : ((vect R').toDescentData f).obj N ≅ ((mapNat ρ).mapDescentData f).obj D)

#check "before  theta"
noncomputable def theta {Y : C} (q : Y ⟶ S) {i : ι} (u : Y ⟶ X i) (hu : u ≫ f i = q) :
    mod (((vect R).map u.op.toLoc).toFunctor.obj (D.obj i)) →ₛₗ[(ρ.app (op Y)).hom]
      mod (((vect R').map q.op.toLoc).toFunctor.obj N) :=
  (lin (((vect R').map u.op.toLoc).toFunctor.map (cmp (mapNat ρ) e i) ≫
    (cIso (vect R') (f i) u q hu N).inv)).comp (tw ρ u (D.obj i))

#check "before  theta_apply"
theorem theta_apply {Y : C} (q : Y ⟶ S) {i : ι} (u : Y ⟶ X i) (hu : u ≫ f i = q) (y) :
    theta ρ e q u hu y = lin (((vect R').map u.op.toLoc).toFunctor.map (cmp (mapNat ρ) e i) ≫
      (cIso (vect R') (f i) u q hu N).inv) (tw ρ u (D.obj i) y) := by
  rw [theta, LinearMap.comp_apply]

#check "before  theta_pl"
theorem theta_pl {Y : C} (q : Y ⟶ S) {i : ι} (u : Y ⟶ X i) (hu : u ≫ f i = q)
    (x : mod (D.obj i)) :
    theta ρ e q u hu (pl u _ x) = rs (f i) u q hu N (lin (cmp (mapNat ρ) e i) (rd ρ _ x)) := by
  rw [theta_apply, tw_pl, lin_comp, lin_map_pl, rs_apply]

#check "before  theta_hom"
theorem theta_hom
    {Y : C} (q : Y ⟶ S) {i j : ι} (u : Y ⟶ X i) (v : Y ⟶ X j)
    (hu : u ≫ f i = q) (hv : v ≫ f j = q) (y) :
    theta ρ e q v hv (lin (D.hom q u v hu hv) y) = theta ρ e q u hu y := by
  have h := congrArg (fun φ ↦ lin φ (tw ρ u _ y)) (cmp_comm (mapNat ρ) e q u v hu hv)
  simp only [lin_comp, lin_mapPullHom] at h
  rw [theta_apply, theta_apply, lin_comp, lin_comp, ← h, ← lin_comp, Iso.hom_inv_id, lin_id]

#check "before  theta_rs"
theorem theta_rs {Y Z : C} (q : Y ⟶ S) {i : ι} (u : Y ⟶ X i) (hu : u ≫ f i = q) (g : Z ⟶ Y)
    (gq : Z ⟶ S) (hq : g ≫ q = gq) (gu : Z ⟶ X i) (hgu : g ≫ u = gu) (hu' : gu ≫ f i = gq) (y) :
    theta ρ e gq gu hu' (rs u g gu hgu _ y) = rs q g gq hq N (theta ρ e q u hu y) := by
  exact comp_ext (rs u g gu hgu _) (theta ρ e gq gu hu') (theta ρ e q u hu) (rs q g gq hq N)
    (congrArg CommRingCat.Hom.hom (ρ.naturality g.op))
    (fun x ↦ by rw [rs_pl, theta_pl, theta_pl, rs_rs _ _ _ hu _ _ hgu]) y

#check "before  theta_eq_zero"
theorem theta_eq_zero {Y : C} {r : R.obj (op Y)} (hr : ∀ a, (ρ.app (op Y)).hom a = 0 → r ∣ a)
    (q : Y ⟶ S) {i : ι} (u : Y ⟶ X i) (hu : u ≫ f i = q) {y}
    (hy : theta ρ e q u hu y = 0) : ∃ z, y = r • z := by
  refine tw_eq_zero ρ hr u ?_
  rw [theta_apply] at hy
  rw [← lin_id (tw ρ u _ y), ← IsIso.hom_inv_id (((vect R').map u.op.toLoc).toFunctor.map
    (cmp (mapNat ρ) e i) ≫ (cIso (vect R') (f i) u q hu N).inv), lin_comp, hy, map_zero]

#check "before  exists_eq_nsmul"
theorem exists_eq_nsmul {Y Z : C} {p k : ℕ}
    (hG : ∀ a b : R.obj (op Y), (p : R.obj (op Y)) ^ k * a = (p : R.obj (op Y)) ^ (k + 1) * b →
      (p : R.obj (op Y)) ∣ a)
    {u : Y ⟶ Z} {M : (vect R).obj (.mk (op Z))}
    {a b : mod (((vect R).map u.op.toLoc).toFunctor.obj M)} (h : p ^ k • a = p ^ (k + 1) • b) :
    ∃ c, a = p • c := by
  obtain ⟨n, m, l, -, hl⟩ := exists_dualBasis M
  choose c hc using fun i ↦ hG (fnl u (l i) a) (fnl u (l i) b) (by
    simpa [nsmul_eq_mul] using congrArg (fnl u (l i)) h)
  refine ⟨∑ i, c i • pl u M (m i), ?_⟩
  simp only [← Nat.cast_smul_eq_nsmul (R.obj (op Y)), Finset.smul_sum, smul_smul, ← hc, hl]

end TauCeti.vect
