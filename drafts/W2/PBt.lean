module

public import PA
public import Mathlib.CategoryTheory.Sites.Descent.DescentData
public import Mathlib.RingTheory.Ideal.Maps
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.LocallyDiscrete
public import TauCeti.CategoryTheory.Sites.Descent.StrongTrans

public section

open CategoryTheory ModuleCat Bicategory Opposite
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat (pullHom)
open scoped ChangeOfRings TensorProduct Pseudofunctor.StrongTrans

universe u v w t
set_option profiler true
set_option profiler.threshold 1000

namespace TauCeti

open finiteProjectivePseudofunctor

variable {C : Type w} [Category.{v} C] (R : Cᵒᵖ ⥤ CommRingCat.{u})

section Generic

variable {F G : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{u, u + 1}} {X₁ X₂ Y Z : C}

def cIso (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{u, u + 1}) {X Y Z : C} (u : Y ⟶ X) (g : Z ⟶ Y)
    (gu : Z ⟶ X) (h : g ≫ u = gu) (M : F.obj (.mk (op X))) :
    (F.map gu.op.toLoc).toFunctor.obj M ≅
      (F.map g.op.toLoc).toFunctor.obj ((F.map u.op.toLoc).toFunctor.obj M) :=
  (Cat.Hom.toNatIso (F.mapComp' u.op.toLoc g.op.toLoc gu.op.toLoc (by rw [← h]; rfl))).app M

#check "before  cIso_hom"
theorem cIso_hom (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{u, u + 1}) {X Y Z : C} (u : Y ⟶ X) (g : Z ⟶ Y)
    (gu : Z ⟶ X) (h : g ≫ u = gu) (M : F.obj (.mk (op X))) :
    (cIso F u g gu h M).hom = (F.mapComp' u.op.toLoc g.op.toLoc gu.op.toLoc
      (by rw [← h]; rfl)).hom.toNatTrans.app M := rfl

#check "before  pullHom_eq"
private theorem pullHom_eq {M₁ : F.obj (.mk (op X₁))} {M₂ : F.obj (.mk (op X₂))}
    {u₁ : Y ⟶ X₁} {u₂ : Y ⟶ X₂}
    (φ : (F.map u₁.op.toLoc).toFunctor.obj M₁ ⟶ (F.map u₂.op.toLoc).toFunctor.obj M₂) (g : Z ⟶ Y)
    (gu₁ : Z ⟶ X₁) (gu₂ : Z ⟶ X₂) (h₁ : g ≫ u₁ = gu₁) (h₂ : g ≫ u₂ = gu₂) :
    pullHom φ g gu₁ gu₂ h₁ h₂ = (cIso F u₁ g gu₁ h₁ M₁).hom ≫
      (F.map g.op.toLoc).toFunctor.map φ ≫
        (cIso F u₂ g gu₂ h₂ M₂).inv :=
  rfl

#check "before  mapPullHom_eq"
private theorem mapPullHom_eq (η : F ⟶ G) {M₁ : F.obj (.mk (op X₁))} {M₂ : F.obj (.mk (op X₂))}
    {u₁ : Y ⟶ X₁} {u₂ : Y ⟶ X₂}
    (φ : (F.map u₁.op.toLoc).toFunctor.obj M₁ ⟶ (F.map u₂.op.toLoc).toFunctor.obj M₂) :
    Pseudofunctor.StrongTrans.mapPullHom η φ =
      (Pseudofunctor.StrongTrans.naturalityObjIso η u₁.op.toLoc M₁).inv ≫
        (η.app (.mk (op Y))).toFunctor.map φ ≫
          (Pseudofunctor.StrongTrans.naturalityObjIso η u₂.op.toLoc M₂).hom := by
  rw [Pseudofunctor.StrongTrans.mapPullHom_def, Pseudofunctor.StrongTrans.naturalityObjIso_hom,
    Pseudofunctor.StrongTrans.naturalityObjIso_inv]

end Generic

noncomputable abbrev vect : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{u, u + 1} :=
  R.toPseudofunctor.comp finiteProjectivePseudofunctor.{u}

namespace vect

variable {R} {X Y Z : C}

def mod (M : (vect R).obj (.mk (op X))) : ModuleCat.{u} (R.obj (op X)) :=
  finiteProjectivePseudofunctor.module (R := R.toPseudofunctor.obj (.mk (op X))) M

abbrev rg (R : Cᵒᵖ ⥤ CommRingCat.{u}) (u : Y ⟶ X) :
    R.toPseudofunctor.obj (.mk (op X)) ⟶ R.toPseudofunctor.obj (.mk (op Y)) :=
  R.toPseudofunctor.map u.op.toLoc

def lin {M N : (vect R).obj (.mk (op X))} (φ : M ⟶ N) : mod M →ₗ[R.obj (op X)] mod N :=
  finiteProjectivePseudofunctor.linearMap (R := R.toPseudofunctor.obj (.mk (op X))) φ

#check "before  lin_comp"
theorem lin_comp {M N P : (vect R).obj (.mk (op X))} (φ : M ⟶ N) (ψ : N ⟶ P) (x : mod M) :
    lin (φ ≫ ψ) x = lin ψ (lin φ x) := rfl

#check "before  lin_id"
theorem lin_id {M : (vect R).obj (.mk (op X))} (x : mod M) : lin (𝟙 M) x = x := rfl

#check "before  pl"
noncomputable def pl (u : Y ⟶ X) (M : (vect R).obj (.mk (op X))) :
    mod M →ₛₗ[(R.map u.op).hom] mod (((vect R).map u.op.toLoc).toFunctor.obj M) :=
  pull (rg R u) M

#check "before  hom_ext"
theorem hom_ext {u : Y ⟶ X} {M : (vect R).obj (.mk (op X))} {N : (vect R).obj (.mk (op Y))}
    {φ ψ : ((vect R).map u.op.toLoc).toFunctor.obj M ⟶ N}
    (h : ∀ x, lin φ (pl u M x) = lin ψ (pl u M x)) : φ = ψ :=
  linearMap_ext (f := rg R u) h

#check "before  semilinear_ext"
theorem semilinear_ext {u : Y ⟶ X} {M : (vect R).obj (.mk (op X))} {S : Type*} [CommRing S]
    {N : Type*} [AddCommGroup N] [Module S N] {σ : R.obj (op Y) →+* S}
    {φ ψ : mod (((vect R).map u.op.toLoc).toFunctor.obj M) →ₛₗ[σ] N}
    (h : ∀ x, φ (pl u M x) = ψ (pl u M x)) : φ = ψ :=
  finiteProjectivePseudofunctor.semilinear_ext (f := rg R u) h

#check "before  comp_ext"
theorem comp_ext {u : Y ⟶ X} {M : (vect R).obj (.mk (op X))} {A A' B : Type*} [CommRing A]
    [CommRing A'] [CommRing B] {N N' P : Type*} [AddCommGroup N] [Module A N] [AddCommGroup N']
    [Module A' N'] [AddCommGroup P] [Module B P] {σ : R.obj (op Y) →+* A} {τ : A →+* B}
    {σ' : R.obj (op Y) →+* A'} {τ' : A' →+* B}
    (k : mod (((vect R).map u.op.toLoc).toFunctor.obj M) →ₛₗ[σ] N) (l : N →ₛₗ[τ] P)
    (k' : mod (((vect R).map u.op.toLoc).toFunctor.obj M) →ₛₗ[σ'] N') (l' : N' →ₛₗ[τ'] P)
    (hσ : τ.comp σ = τ'.comp σ') (h : ∀ x, l (k (pl u M x)) = l' (k' (pl u M x))) (y) :
    l (k y) = l' (k' y) := by
  have : RingHomCompTriple σ τ (τ.comp σ) := ⟨rfl⟩
  have : RingHomCompTriple σ' τ' (τ.comp σ) := ⟨hσ.symm⟩
  exact LinearMap.congr_fun (semilinear_ext (φ := l.comp k) (ψ := l'.comp k') h) y

#check "before  lin_map_pl"
theorem lin_map_pl (u : Y ⟶ X) {M N : (vect R).obj (.mk (op X))} (φ : M ⟶ N) (x : mod M) :
    lin (((vect R).map u.op.toLoc).toFunctor.map φ) (pl u M x) = pl u N (lin φ x) :=
  linearMap_map_pull (rg R u) φ x

#check "before  rs"
noncomputable def rs (u : Y ⟶ X) (g : Z ⟶ Y) (gu : Z ⟶ X) (h : g ≫ u = gu)
    (M : (vect R).obj (.mk (op X))) :
    mod (((vect R).map u.op.toLoc).toFunctor.obj M) →ₛₗ[(R.map g.op).hom]
      mod (((vect R).map gu.op.toLoc).toFunctor.obj M) :=
  (lin (cIso (vect R) u g gu h M).inv).comp (pl g _)

#check "before  rs_apply"
theorem rs_apply (u : Y ⟶ X) (g : Z ⟶ Y) (gu : Z ⟶ X) (h : g ≫ u = gu)
    (M : (vect R).obj (.mk (op X))) (y) : rs u g gu h M y =
      lin (cIso (vect R) u g gu h M).inv (pl g _ y) := by
  rw [rs, LinearMap.comp_apply]

#check "before  lin_cIso_hom_pl"
theorem lin_cIso_hom_pl (u : Y ⟶ X) (g : Z ⟶ Y) (gu : Z ⟶ X) (h : g ≫ u = gu)
    (M : (vect R).obj (.mk (op X))) (x : mod M) :
    lin (cIso (vect R) u g gu h M).hom (pl gu M x) =
      pl g _ (pl u M x) := by
  rw [cIso_hom]
  exact linearMap_comp_mapComp'_hom_pull R.toPseudofunctor u.op.toLoc g.op.toLoc gu.op.toLoc _ M x

#check "before  rs_pl"
theorem rs_pl (u : Y ⟶ X) (g : Z ⟶ Y) (gu : Z ⟶ X) (h : g ≫ u = gu)
    (M : (vect R).obj (.mk (op X))) (x : mod M) :
    rs u g gu h M (pl u M x) = pl gu M x := by
  rw [rs_apply, ← lin_cIso_hom_pl u g gu h, ← lin_comp,
    Iso.hom_inv_id, lin_id]

#check "before  lin_cIso_hom_rs"
theorem lin_cIso_hom_rs (u : Y ⟶ X) (g : Z ⟶ Y) (gu : Z ⟶ X) (h : g ≫ u = gu)
    (M : (vect R).obj (.mk (op X))) (y) :
    lin (cIso (vect R) u g gu h M).hom (rs u g gu h M y) =
      pl g _ y := by
  rw [rs_apply, ← lin_comp, Iso.inv_hom_id, lin_id]

#check "before  lin_pullHom"
theorem lin_pullHom {X₁ X₂ : C} {M₁ : (vect R).obj (.mk (op X₁))}
    {M₂ : (vect R).obj (.mk (op X₂))} {u₁ : Y ⟶ X₁} {u₂ : Y ⟶ X₂}
    (φ : ((vect R).map u₁.op.toLoc).toFunctor.obj M₁ ⟶
      ((vect R).map u₂.op.toLoc).toFunctor.obj M₂) (g : Z ⟶ Y) (gu₁ : Z ⟶ X₁) (gu₂ : Z ⟶ X₂)
    (h₁ : g ≫ u₁ = gu₁) (h₂ : g ≫ u₂ = gu₂) (y) :
    lin (pullHom φ g gu₁ gu₂ h₁ h₂) (rs u₁ g gu₁ h₁ M₁ y) = rs u₂ g gu₂ h₂ M₂ (lin φ y) := by
  rw [pullHom_eq, lin_comp, lin_comp, lin_cIso_hom_rs, lin_map_pl, rs_apply]

#check "before  rs_rs"
theorem rs_rs {W : C} (u : Y ⟶ X) (g : Z ⟶ Y) (gu : Z ⟶ X) (h : g ≫ u = gu) (k : W ⟶ Z)
    (kg : W ⟶ Y) (h' : k ≫ g = kg) (kgu : W ⟶ X) (h'' : k ≫ gu = kgu) (hc : kg ≫ u = kgu)
    (M : (vect R).obj (.mk (op X))) (y) :
    rs gu k kgu h'' M (rs u g gu h M y) = rs u kg kgu hc M y :=
  comp_ext (rs u g gu h M) (rs gu k kgu h'' M) (rs u kg kgu hc M) LinearMap.id
    (by simp [← h']) (fun x ↦ by simp only [rs_pl, LinearMap.id_apply]) y

#check "before  lin_map_rs"
theorem lin_map_rs (u : Y ⟶ X) (g : Z ⟶ Y) (gu : Z ⟶ X) (h : g ≫ u = gu)
    {M N : (vect R).obj (.mk (op X))} (φ : M ⟶ N) (y) :
    lin (((vect R).map gu.op.toLoc).toFunctor.map φ) (rs u g gu h M y) =
      rs u g gu h N (lin (((vect R).map u.op.toLoc).toFunctor.map φ) y) := by
  exact comp_ext (rs u g gu h M) (lin (((vect R).map gu.op.toLoc).toFunctor.map φ))
    (lin (((vect R).map u.op.toLoc).toFunctor.map φ)) (rs u g gu h N) rfl
    (fun x ↦ by rw [rs_pl, lin_map_pl, lin_map_pl, rs_pl]) y

#check "before  fnl"
noncomputable def fnl (u : Y ⟶ X) {M : (vect R).obj (.mk (op X))}
    (l : mod M →ₗ[R.obj (op X)] R.obj (op X)) :
    mod (((vect R).map u.op.toLoc).toFunctor.obj M) →ₗ[R.obj (op Y)] R.obj (op Y) :=
  functional (rg R u) l

#check "before  fnl_pl"
theorem fnl_pl (u : Y ⟶ X) {M : (vect R).obj (.mk (op X))}
    (l : mod M →ₗ[R.obj (op X)] R.obj (op X)) (x : mod M) :
    fnl u l (pl u M x) = (R.map u.op).hom (l x) :=
  functional_pull (rg R u) l x

#check "before  fnl_rs"
theorem fnl_rs (u : Y ⟶ X) (g : Z ⟶ Y) (gu : Z ⟶ X) (h : g ≫ u = gu)
    {M : (vect R).obj (.mk (op X))} (l : mod M →ₗ[R.obj (op X)] R.obj (op X)) (y) :
    fnl gu l (rs u g gu h M y) = (R.map g.op).hom (fnl u l y) := by
  have key : (fnl gu l).comp (rs u g gu h M) =
      (R.map g.op).hom.toSemilinearMap.comp (fnl u l) := semilinear_ext fun x ↦ by
    simp [rs_pl, fnl_pl, ← h]
  exact LinearMap.congr_fun key y

#check "before  exists_dualBasis"
theorem exists_dualBasis (M : (vect R).obj (.mk (op X))) :
    ∃ (n : ℕ) (e : Fin n → mod M) (l : Fin n → mod M →ₗ[R.obj (op X)] R.obj (op X)),
      (∀ x, ∑ i, l i x • e i = x) ∧
        ∀ ⦃Y : C⦄ (u : Y ⟶ X) (y), ∑ i, fnl u (l i) y • pl u M (e i) = y := by
  obtain ⟨n, e, l, h, h'⟩ := finiteProjectivePseudofunctor.exists_dualBasis
    (R := R.toPseudofunctor.obj (.mk (op X))) M
  exact ⟨n, e, l, h, fun Y u ↦ h' (rg R u)⟩

section NatTrans

variable {R' : Cᵒᵖ ⥤ CommRingCat.{u}} (ρ : R ⟶ R')

#check "before  mapNat"
noncomputable def mapNat : vect R ⟶ vect R' :=
  finiteProjectivePseudofunctor.{u}.mapNatTrans ρ

#check "before  rd"
noncomputable def rd (M : (vect R).obj (.mk (op X))) :
    mod M →ₛₗ[(ρ.app (op X)).hom] mod (((mapNat ρ).app (.mk (op X))).toFunctor.obj M) :=
  pull (R := R.toPseudofunctor.obj (.mk (op X))) (S := .mk (R'.obj (op X))) (ρ.app (op X)).toLoc M

#check "before  lin_map_rd"
theorem lin_map_rd {M N : (vect R).obj (.mk (op X))} (φ : M ⟶ N) (x : mod M) :
    lin (((mapNat ρ).app (.mk (op X))).toFunctor.map φ) (rd ρ M x) = rd ρ N (lin φ x) :=
  linearMap_map_pull (R := R.toPseudofunctor.obj (.mk (op X))) (S := .mk (R'.obj (op X)))
    (ρ.app (op X)).toLoc φ x

#check "before  lin_naturality_hom_rd"
theorem lin_naturality_hom_rd (u : Y ⟶ X) (M : (vect R).obj (.mk (op X))) (x : mod M) :
    lin ((mapNat ρ).naturalityObjIso u.op.toLoc M).hom (rd ρ _ (pl u M x)) =
      pl u _ (rd ρ M x) := by
  rw [Pseudofunctor.StrongTrans.naturalityObjIso_hom]
  exact linearMap_isoMapOfCommSq_hom_pull (CommSq.mk (ρ.naturality u.op)).toLoc M x

#check "before  rd_surjective"
theorem rd_surjective (hρ : Function.Surjective (ρ.app (op X)).hom)
    (M : (vect R).obj (.mk (op X))) : Function.Surjective (rd ρ M) :=
  pull_surjective (f := (ρ.app (op X)).toLoc) hρ M

#check "before  rd_eq_zero"
theorem rd_eq_zero {r : R.obj (op X)} (hr : ∀ a, (ρ.app (op X)).hom a = 0 → r ∣ a)
    {M : (vect R).obj (.mk (op X))} {x : mod M} (hx : rd ρ M x = 0) : ∃ y, x = r • y :=
  exists_eq_smul_of_pull_eq_zero (f := (ρ.app (op X)).toLoc) hr hx

#check "before  tw"
noncomputable def tw (u : Y ⟶ X) (M : (vect R).obj (.mk (op X))) :
    mod (((vect R).map u.op.toLoc).toFunctor.obj M) →ₛₗ[(ρ.app (op Y)).hom]
      mod (((vect R').map u.op.toLoc).toFunctor.obj
        (((mapNat ρ).app (.mk (op X))).toFunctor.obj M)) :=
  (lin ((mapNat ρ).naturalityObjIso u.op.toLoc M).hom).comp (rd ρ _)

#check "before  tw_apply"
theorem tw_apply (u : Y ⟶ X) (M : (vect R).obj (.mk (op X))) (y) :
    tw ρ u M y = lin ((mapNat ρ).naturalityObjIso u.op.toLoc M).hom (rd ρ _ y) := by
  rw [tw, LinearMap.comp_apply]

#check "before  tw_pl"
theorem tw_pl (u : Y ⟶ X) (M : (vect R).obj (.mk (op X))) (x : mod M) :
    tw ρ u M (pl u M x) = pl u _ (rd ρ M x) := by
  rw [tw_apply, lin_naturality_hom_rd]

#check "before  tw_rs"
theorem tw_rs (u : Y ⟶ X) (g : Z ⟶ Y) (gu : Z ⟶ X) (h : g ≫ u = gu)
    (M : (vect R).obj (.mk (op X))) (y) :
    tw ρ gu M (rs u g gu h M y) = rs u g gu h _ (tw ρ u M y) := by
  exact comp_ext (rs u g gu h M) (tw ρ gu M) (tw ρ u M) (rs u g gu h _)
    (congrArg CommRingCat.Hom.hom (ρ.naturality g.op))
    (fun x ↦ by rw [rs_pl, tw_pl, tw_pl, rs_pl]) y

#check "before  lin_inv_hom"
private theorem lin_inv_hom (u : Y ⟶ X) (M : (vect R).obj (.mk (op X))) (z) :
    lin ((mapNat ρ).naturalityObjIso u.op.toLoc M).inv
      (lin ((mapNat ρ).naturalityObjIso u.op.toLoc M).hom z) = z := by
  rw [← lin_comp, Iso.hom_inv_id, lin_id]

#check "before  lin_mapPullHom"
theorem lin_mapPullHom {X₁ X₂ : C} {M₁ : (vect R).obj (.mk (op X₁))}
    {M₂ : (vect R).obj (.mk (op X₂))} {u₁ : Y ⟶ X₁} {u₂ : Y ⟶ X₂}
    (φ : ((vect R).map u₁.op.toLoc).toFunctor.obj M₁ ⟶
      ((vect R).map u₂.op.toLoc).toFunctor.obj M₂) (y) :
    lin (Pseudofunctor.StrongTrans.mapPullHom (mapNat ρ) φ) (tw ρ u₁ M₁ y) =
      tw ρ u₂ M₂ (lin φ y) := by
  rw [mapPullHom_eq, lin_comp, lin_comp, tw_apply,
    lin_inv_hom, lin_map_rd, tw_apply]

#check "before  tw_surjective"
theorem tw_surjective (hρ : Function.Surjective (ρ.app (op Y)).hom) (u : Y ⟶ X)
    (M : (vect R).obj (.mk (op X))) : Function.Surjective (tw ρ u M) := fun y ↦ by
  obtain ⟨x, hx⟩ := rd_surjective ρ hρ _
    (lin ((mapNat ρ).naturalityObjIso u.op.toLoc M).inv y)
  refine ⟨x, ?_⟩
  rw [tw_apply, hx, ← lin_comp, Iso.inv_hom_id, lin_id]

#check "before  tw_eq_zero"
theorem tw_eq_zero {r : R.obj (op Y)} (hr : ∀ a, (ρ.app (op Y)).hom a = 0 → r ∣ a) (u : Y ⟶ X)
    {M : (vect R).obj (.mk (op X))} {x} (hx : tw ρ u M x = 0) : ∃ y, x = r • y := by
  refine rd_eq_zero ρ hr ?_
  rw [tw_apply] at hx
  rw [← lin_inv_hom ρ u M (rd ρ _ x), hx, map_zero]

end NatTrans

end vect

end TauCeti
