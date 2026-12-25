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

/-- comp -/
def cmp (i : ι) : (η.app (.mk (op (X i)))).toFunctor.obj (D.obj i) ⟶
    (G.map (f i).op.toLoc).toFunctor.obj N :=
  e.inv.hom i

instance (i : ι) : IsIso (cmp η e i) :=
  ⟨e.hom.hom i, congrArg (fun φ ↦ φ.hom i) e.inv_hom_id, congrArg (fun φ ↦ φ.hom i) e.hom_inv_id⟩

theorem cmp_comm {Y : C} (q : Y ⟶ S) {i j : ι} (u : Y ⟶ X i) (v : Y ⟶ X j)
      (hu : u ≫ f i = q) (hv : v ≫ f j = q) :
    (G.map u.op.toLoc).toFunctor.map (cmp η e i) ≫
        (cIso G (f i) u q hu N).inv ≫ (cIso G (f j) v q hv N).hom =
      Pseudofunctor.StrongTrans.mapPullHom η (D.hom q u v hu hv) ≫
        (G.map v.op.toLoc).toFunctor.map (cmp η e j) :=
  e.inv.comm q u v hu hv

/-- components -/
def cmpHom {M M' : F.obj (.mk (op S))}
    (ψ : (F.toDescentData f).obj M ⟶ (F.toDescentData f).obj M') (i : ι) :
    (F.map (f i).op.toLoc).toFunctor.obj M ⟶ (F.map (f i).op.toLoc).toFunctor.obj M' :=
  ψ.hom i

theorem cmpHom_comm {M M' : F.obj (.mk (op S))}
    (ψ : (F.toDescentData f).obj M ⟶ (F.toDescentData f).obj M') {Y : C} (q : Y ⟶ S) {i j : ι}
    (u : Y ⟶ X i) (v : Y ⟶ X j) (hu : u ≫ f i = q) (hv : v ≫ f j = q) :
    (F.map u.op.toLoc).toFunctor.map (cmpHom ψ i) ≫
        (cIso F (f i) u q hu M').inv ≫ (cIso F (f j) v q hv M').hom =
      ((cIso F (f i) u q hu M).inv ≫ (cIso F (f j) v q hv M).hom) ≫
        (F.map v.op.toLoc).toFunctor.map (cmpHom ψ j) :=
  ψ.comm q u v hu hv

theorem toDescentData_map_eq_iff {M M' : F.obj (.mk (op S))} (φ : M ⟶ M')
    (ψ : (F.toDescentData f).obj M ⟶ (F.toDescentData f).obj M') :
    (F.toDescentData f).map φ = ψ ↔
      ∀ i, (F.map (f i).op.toLoc).toFunctor.map φ = cmpHom ψ i :=
  ⟨fun h i ↦ congrArg (fun g ↦ Pseudofunctor.DescentData.Hom.hom g i) h,
    fun h ↦ Pseudofunctor.DescentData.hom_ext h⟩

/-- comp of iso -/
def cmpEffective {M : F.obj (.mk (op S))} (φ : (F.toDescentData f).obj M ≅ D) (i : ι) :
    (F.map (f i).op.toLoc).toFunctor.obj M ≅ D.obj i where
  hom := φ.hom.hom i
  inv := φ.inv.hom i
  hom_inv_id := congrArg (fun φ ↦ φ.hom i) φ.hom_inv_id
  inv_hom_id := congrArg (fun φ ↦ φ.hom i) φ.inv_hom_id

theorem cmpEffective_comm {M : F.obj (.mk (op S))} (φ : (F.toDescentData f).obj M ≅ D) {Y : C}
    (q : Y ⟶ S) {i j : ι} (u : Y ⟶ X i) (v : Y ⟶ X j) (hu : u ≫ f i = q) (hv : v ≫ f j = q) :
    (F.map u.op.toLoc).toFunctor.map (cmpEffective φ i).hom ≫ D.hom q u v hu hv =
      ((cIso F (f i) u q hu M).inv ≫ (cIso F (f j) v q hv M).hom) ≫
        (F.map v.op.toLoc).toFunctor.map (cmpEffective φ j).hom :=
  φ.hom.comm q u v hu hv

/-- iso constructor -/
def ofObjIso {M : F.obj (.mk (op S))} (φ : ∀ i, (F.map (f i).op.toLoc).toFunctor.obj M ≅ D.obj i)
    (h : ∀ ⦃Y : C⦄ (q : Y ⟶ S) ⦃i j : ι⦄ (u : Y ⟶ X i) (v : Y ⟶ X j) (hu : u ≫ f i = q)
      (hv : v ≫ f j = q), (F.map u.op.toLoc).toFunctor.map (φ i).hom ≫ D.hom q u v hu hv =
        ((cIso F (f i) u q hu M).inv ≫ (cIso F (f j) v q hv M).hom) ≫
          (F.map v.op.toLoc).toFunctor.map (φ j).hom) : (F.toDescentData f).obj M ≅ D :=
  Pseudofunctor.DescentData.isoMk φ h

end Generic

theorem hom_ext₂ {C : Type w} [Category.{v} C] {R : Cᵒᵖ ⥤ CommRingCat.{u}} {X Y Z : C}
    {u : Y ⟶ X} {g : Z ⟶ Y} {M : (vect R).obj (.mk (op X))} {N : (vect R).obj (.mk (op Z))}
    {φ ψ : ((vect R).map g.op.toLoc).toFunctor.obj (((vect R).map u.op.toLoc).toFunctor.obj M) ⟶ N}
    (h : ∀ x, lin φ (pl g _ (pl u M x)) = lin ψ (pl g _ (pl u M x))) : φ = ψ :=
  hom_ext fun y ↦ comp_ext (pl g _) (lin φ) (pl g _) (lin ψ) rfl h y

theorem eq_zero_of_lin_eq_zero {C : Type w} [Category.{v} C] {R : Cᵒᵖ ⥤ CommRingCat.{u}} {X : C}
    {M N : (vect R).obj (.mk (op X))} (φ : M ⟶ N) [IsIso φ] {x : mod M} (h : lin φ x = 0) :
    x = 0 := by
  rw [← lin_id x, ← IsIso.hom_inv_id φ, lin_comp, h, map_zero]

theorem map_map_apply {C : Type w} [Category.{v} C] (R : Cᵒᵖ ⥤ CommRingCat.{u}) {X Y Z : C}
    {u : Y ⟶ X} {g : Z ⟶ Y} {gu : Z ⟶ X} (h : g ≫ u = gu) (a : R.obj (op X)) :
    (R.map g.op).hom ((R.map u.op).hom a) = (R.map gu.op).hom a := by
  rw [← h, op_comp, R.map_comp, CommRingCat.hom_comp, RingHom.comp_apply]

theorem natTrans_map_apply {C : Type w} [Category.{v} C] {R R' : Cᵒᵖ ⥤ CommRingCat.{u}}
    (ρ : R ⟶ R') {X Y : C} (u : Y ⟶ X) (a : R.obj (op X)) :
    (ρ.app (op Y)).hom ((R.map u.op).hom a) = (R'.map u.op).hom ((ρ.app (op X)).hom a) :=
  RingHom.congr_fun (congrArg CommRingCat.Hom.hom (ρ.naturality u.op)) a

theorem lin_cIso_inv_hom_pl {C : Type w} [Category.{v} C] {R : Cᵒᵖ ⥤ CommRingCat.{u}}
    {Y S X X' : C} {f : X ⟶ S} {f' : X' ⟶ S} (M : (vect R).obj (.mk (op S))) (q : Y ⟶ S)
    (u : Y ⟶ X) (v : Y ⟶ X') (hu : u ≫ f = q) (hv : v ≫ f' = q) (x : mod M) :
    lin ((cIso (vect R) f u q hu M).inv ≫ (cIso (vect R) f' v q hv M).hom)
      (pl u _ (pl f M x)) = pl v _ (pl f' M x) := by
  rw [lin_comp, ← rs_apply, rs_pl, lin_cIso_hom_pl]

theorem lin_hom_rs {C : Type w} [Category.{v} C] {R : Cᵒᵖ ⥤ CommRingCat.{u}} {Y Z : C} {ι : Type t} {S : C} {X : ι → C} {f : ∀ i, X i ⟶ S}
    (D : (vect R).DescentData f) (q : Y ⟶ S) {i j : ι} (u : Y ⟶ X i) (v : Y ⟶ X j)
    (hu : u ≫ f i = q) (hv : v ≫ f j = q) (g : Z ⟶ Y) {gq : Z ⟶ S} {gu : Z ⟶ X i} {gv : Z ⟶ X j}
    (hq : g ≫ q = gq) (hgu : g ≫ u = gu) (hgv : g ≫ v = gv) (hu' : gu ≫ f i = gq)
    (hv' : gv ≫ f j = gq) (y) :
    lin (D.hom gq gu gv hu' hv') (rs u g gu hgu _ y) =
      rs v g gv hgv _ (lin (D.hom q u v hu hv) y) := by
  rw [← D.pullHom_hom g q gq hq u v hu hv gu gv hgu hgv, lin_pullHom]

variable {C : Type w} [Category.{v} C] {R R' : Cᵒᵖ ⥤ CommRingCat.{u}} (ρ : R ⟶ R')
  {ι : Type t} {S : C} {X : ι → C} {f : ∀ i, X i ⟶ S} {D : (vect R).DescentData f}
  {N : (vect R').obj (.mk (op S))}
  (e : ((vect R').toDescentData f).obj N ≅ ((mapNat ρ).mapDescentData f).obj D)

/-- θ -/
noncomputable def theta {Y : C} (q : Y ⟶ S) {i : ι} (u : Y ⟶ X i) (hu : u ≫ f i = q) :
    mod (((vect R).map u.op.toLoc).toFunctor.obj (D.obj i)) →ₛₗ[(ρ.app (op Y)).hom]
      mod (((vect R').map q.op.toLoc).toFunctor.obj N) :=
  (lin (((vect R').map u.op.toLoc).toFunctor.map (cmp (mapNat ρ) e i) ≫
    (cIso (vect R') (f i) u q hu N).inv)).comp (tw ρ u (D.obj i))

theorem theta_apply {Y : C} (q : Y ⟶ S) {i : ι} (u : Y ⟶ X i) (hu : u ≫ f i = q) (y) :
    theta ρ e q u hu y = lin (((vect R').map u.op.toLoc).toFunctor.map (cmp (mapNat ρ) e i) ≫
      (cIso (vect R') (f i) u q hu N).inv) (tw ρ u (D.obj i) y) := by
  rw [theta, LinearMap.comp_apply]

theorem theta_pl {Y : C} (q : Y ⟶ S) {i : ι} (u : Y ⟶ X i) (hu : u ≫ f i = q)
    (x : mod (D.obj i)) :
    theta ρ e q u hu (pl u _ x) = rs (f i) u q hu N (lin (cmp (mapNat ρ) e i) (rd ρ _ x)) := by
  rw [theta_apply, tw_pl, lin_comp, lin_map_pl, rs_apply]

theorem theta_hom
    {Y : C} (q : Y ⟶ S) {i j : ι} (u : Y ⟶ X i) (v : Y ⟶ X j)
    (hu : u ≫ f i = q) (hv : v ≫ f j = q) (y) :
    theta ρ e q v hv (lin (D.hom q u v hu hv) y) = theta ρ e q u hu y := by
  have h : lin (((vect R').map u.op.toLoc).toFunctor.map (cmp (mapNat ρ) e i) ≫
      (cIso (vect R') (f i) u q hu N).inv ≫ (cIso (vect R') (f j) v q hv N).hom) (tw ρ u _ y) =
      lin (((vect R').map v.op.toLoc).toFunctor.map (cmp (mapNat ρ) e j))
        (tw ρ v _ (lin (D.hom q u v hu hv) y)) := by
    rw [cmp_comm (mapNat ρ) e q u v hu hv, lin_comp, lin_mapPullHom]
  rw [theta_apply, theta_apply, lin_comp, ← h, ← lin_comp, Category.assoc, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]

theorem theta_rs {Y Z : C} (q : Y ⟶ S) {i : ι} (u : Y ⟶ X i) (hu : u ≫ f i = q) (g : Z ⟶ Y)
    (gq : Z ⟶ S) (hq : g ≫ q = gq) (gu : Z ⟶ X i) (hgu : g ≫ u = gu) (hu' : gu ≫ f i = gq) (y) :
    theta ρ e gq gu hu' (rs u g gu hgu _ y) = rs q g gq hq N (theta ρ e q u hu y) := by
  exact comp_ext (rs u g gu hgu _) (theta ρ e gq gu hu') (theta ρ e q u hu) (rs q g gq hq N)
    (congrArg CommRingCat.Hom.hom (ρ.naturality g.op))
    (fun x ↦ by rw [rs_pl, theta_pl, theta_pl, rs_rs _ _ _ hu _ _ hgu]) y

theorem theta_eq_zero {Y : C} {r : R.obj (op Y)} (hr : ∀ a, (ρ.app (op Y)).hom a = 0 → r ∣ a)
    (q : Y ⟶ S) {i : ι} (u : Y ⟶ X i) (hu : u ≫ f i = q) {y}
    (hy : theta ρ e q u hu y = 0) : ∃ z, y = r • z := by
  refine tw_eq_zero ρ hr u ?_
  rw [theta_apply] at hy
  rw [← lin_id (tw ρ u _ y), ← IsIso.hom_inv_id (((vect R').map u.op.toLoc).toFunctor.map
    (cmp (mapNat ρ) e i) ≫ (cIso (vect R') (f i) u q hu N).inv), lin_comp, hy, map_zero]

theorem exists_cmp_rd_eq {i : ι} (hρ : Function.Surjective (ρ.app (op (X i))).hom) (y) :
    ∃ x, lin (cmp (mapNat ρ) e i) (rd ρ (D.obj i) x) = y := by
  obtain ⟨x, hx⟩ := rd_surjective ρ hρ _ (lin (inv (cmp (mapNat ρ) e i)) y)
  exact ⟨x, by rw [hx, ← lin_comp, IsIso.inv_hom_id, lin_id]⟩

/-- Division. -/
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
