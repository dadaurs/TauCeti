import PC
import Lean
open CategoryTheory ModuleCat Bicategory Opposite Lean Meta Elab
open scoped ChangeOfRings TensorProduct Pseudofunctor.StrongTrans
universe u v w t

partial def diff (a b : Expr) (path : String) : StateT (Std.HashSet (UInt64 × UInt64)) MetaM Unit := do
  let a := a.consumeMData; let b := b.consumeMData
  if a == b then return
  let k := (a.hash, b.hash)
  if (← get).contains k then return
  modify (·.insert k)
  match a, b with
  | .app f x, .app g y => 
    if a.getAppNumArgs == b.getAppNumArgs && a.getAppFn.constName? == b.getAppFn.constName? then
      if a.getAppFn != b.getAppFn then logInfo m!"LVL {path} {repr a.getAppFn} {repr b.getAppFn}"
      let args := a.getAppArgs; let brgs := b.getAppArgs
      for i in [0:args.size] do
        diff args[i]! brgs[i]! (path ++ s!"/{a.getAppFn.constName?.getD `x}.{i}")
    else
      logInfo m!"{path}\nA: {a.getAppFn} {a.getAppNumArgs}: {a}\nB: {b.getAppFn}: {b}"
  | .lam _ t x _, .lam _ s y _ => diff t s path; diff x y (path ++ "/lam")
  | .forallE _ t x _, .forallE _ s y _ => diff t s path; diff x y (path ++ "/pi")
  | _, _ => logInfo m!"{path}\nA: {a}\nB: {b}\n {repr a} {repr b}"

namespace TauCeti.vect

variable {C : Type w} [Category.{v} C]

section Cocycles

variable {ι : Type t} {S : C} {X : ι → C} 

/-- Additive cocycles are coboundaries. -/
def SplitsCocycles (R : Cᵒᵖ ⥤ CommRingCat.{u}) (f : ∀ i, X i ⟶ S) : Prop :=
  ∀ y : ∀ ⦃Y : C⦄ ⦃i j : ι⦄ (u : Y ⟶ X i) (v : Y ⟶ X j), u ≫ f i = v ≫ f j → R.obj (op Y),
    (∀ ⦃Y Z : C⦄ ⦃i j : ι⦄ (u : Y ⟶ X i) (v : Y ⟶ X j) (h : u ≫ f i = v ≫ f j) (g : Z ⟶ Y),
      y (g ≫ u) (g ≫ v) (by simp [h]) = (R.map g.op).hom (y u v h)) →
    (∀ ⦃Y : C⦄ ⦃i j k : ι⦄ (u : Y ⟶ X i) (v : Y ⟶ X j) (w : Y ⟶ X k) (h : u ≫ f i = v ≫ f j)
      (h' : v ≫ f j = w ≫ f k), y u w (h.trans h') = y u v h + y v w h') →
    ∃ z : ∀ i, R.obj (op (X i)), ∀ ⦃Y : C⦄ ⦃i j : ι⦄ (u : Y ⟶ X i) (v : Y ⟶ X j)
      (h : u ≫ f i = v ≫ f j), y u v h = (R.map v.op).hom (z j) - (R.map u.op).hom (z i)

variable {R : Cᵒᵖ ⥤ CommRingCat.{u}} {f : ∀ i, X i ⟶ S}

private theorem eq_sub_of_coordinates {A A' B M M' N κ : Type*} [CommRing A] [CommRing A']
    [CommRing B] [AddCommGroup M] [AddCommGroup M'] [AddCommGroup N] [Module A M] [Module A' M']
    [Module B N] [Fintype κ] {σ : A →+* B} {σ' : A' →+* B} (φ : M →ₛₗ[σ] N) (φ' : M' →ₛₗ[σ'] N)
    {c : κ → A} {c' : κ → A'} {d : κ → B} {m : κ → M} {m' : κ → M'} {n : κ → N} {y : N}
    (hy : ∑ a, d a • n a = y) (hd : ∀ a, d a = σ' (c' a) - σ (c a)) (h : ∀ a, φ (m a) = n a)
    (h' : ∀ a, φ' (m' a) = n a) : y = φ' (∑ a, c' a • m' a) - φ (∑ a, c a • m a) := by
  simp only [map_sum, LinearMap.map_smulₛₗ, h, h', ← hy, hd, sub_smul, Finset.sum_sub_distrib]

theorem SplitsCocycles.exists_eq_sub (h : SplitsCocycles R f) (N : (vect R).obj (.mk (op S)))
    (y : ∀ ⦃Y : C⦄ (q : Y ⟶ S) ⦃i j : ι⦄ (u : Y ⟶ X i) (v : Y ⟶ X j), u ≫ f i = q → v ≫ f j = q →
      mod (((vect R).map q.op.toLoc).toFunctor.obj N))
    (hnat : ∀ ⦃Y Z : C⦄ (q : Y ⟶ S) ⦃i j : ι⦄ (u : Y ⟶ X i) (v : Y ⟶ X j) (hu : u ≫ f i = q)
      (hv : v ≫ f j = q) (g : Z ⟶ Y), y (g ≫ q) (g ≫ u) (g ≫ v) (by simp [hu]) (by simp [hv]) =
        rs q g (g ≫ q) rfl N (y q u v hu hv))
    (hadd : ∀ ⦃Y : C⦄ (q : Y ⟶ S) ⦃i j k : ι⦄ (u : Y ⟶ X i) (v : Y ⟶ X j) (w : Y ⟶ X k)
      (hu : u ≫ f i = q) (hv : v ≫ f j = q) (hw : w ≫ f k = q),
      y q u w hu hw = y q u v hu hv + y q v w hv hw) :
    ∃ z : ∀ i, mod (((vect R).map (f i).op.toLoc).toFunctor.obj N), ∀ ⦃Y : C⦄ (q : Y ⟶ S)
      ⦃i j : ι⦄ (u : Y ⟶ X i) (v : Y ⟶ X j) (hu : u ≫ f i = q) (hv : v ≫ f j = q),
      y q u v hu hv = rs (f j) v q hv N (z j) - rs (f i) u q hu N (z i) := by
  obtain ⟨n, e, l, -, hl⟩ := exists_dualBasis N
  have hq (a : Fin n) {Y : C} {q q' : Y ⟶ S} (h : q = q') {i j : ι} (u : Y ⟶ X i) (v : Y ⟶ X j)
      (hu : u ≫ f i = q) (hv : v ≫ f j = q) :
      fnl q (l a) (y q u v hu hv) = fnl q' (l a) (y q' u v (hu.trans h) (hv.trans h)) := by
    subst h
    rfl
  -- The coordinates of `y` are additive cocycles.
  have hz (a : Fin n) := h (fun Y i j u v h ↦ fnl (u ≫ f i) (l a) (y _ u v rfl h.symm))
    (fun Y Z i j u v h g ↦ by
      rw [← fnl_rs (u ≫ f i) g (g ≫ u ≫ f i) rfl, ← hnat]
      exact hq a (Category.assoc _ _ _) _ _ _ _)
    (fun Y i j k u v w h h' ↦ by
      rw [hadd _ u v w rfl h.symm (h.trans h').symm, map_add]
      exact congrArg _ (hq a h _ _ _ _))
  choose z hz using hz
  refine ⟨fun i ↦ ∑ a, z a i • pl (f i) N (e a), fun Y q i j u v hu hv ↦ ?_⟩
  subst hu
  have h1 := fun a ↦ rs_pl (f j) v _ hv N (e a)
  have H := eq_sub_of_coordinates (rs (f i) u _ rfl N) (rs (f j) v _ hv N) (hl _ (y (u ≫ f i) u v rfl hv)) (fun a ↦ hz a u v hv.symm) (fun a ↦ rs_pl (f i) u _ rfl N (e a))
    h1
  run_tac Tactic.withMainContext do
    let t ← instantiateMVars ((← getLCtx).lastDecl.get!.type)
    let s ← instantiateMVars (← Tactic.getMainTarget)
    (diff t s "").run' {}
    let v ← instantiateMVars ((← getLCtx).lastDecl.get!.type)
    let some h1 := (← getLCtx).findFromUserName? `h1 | return
    logInfo m!"now"
  sorry

end Cocycles

end TauCeti.vect
