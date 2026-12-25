module

public import TauCeti.RingTheory.Perfect.PointModule.Basic
public import TauCeti.RingTheory.RingHom.VCover

import TauCeti.RingTheory.Perfect.PointModule.Hom
import TauCeti.RingTheory.Perfect.PointModule.HomGluing
import TauCeti.RingTheory.Perfect.PointModule.VCover
import TauCeti.RingTheory.RingHom.VCover.Pi
import TauCeti.RingTheory.RingHom.VCover.ValuativeLift

public section

open CategoryTheory Opposite TensorProduct

universe u

namespace TauCeti.PointModule

variable {p : ℕ} {F G : PerfAlg.{u} p ⥤ Type u} {A B C : PerfAlg.{u} p}

/-! ### Descent data -/

/-- A *descent datum* on a module `M` on `F`, relative to a map of functors `η : F ⟶ G`. -/
structure DescentDatum (η : F ⟶ G) (M : PointModule F) where
  /-- The map `M_y ⟶ M_{y'}` for two points with the same image in `G`. -/
  hom {A : PerfAlg.{u} p} (y y' : F.obj A) (h : η.app A y = η.app A y') : M.value y ⟶ M.value y'
  /-- The maps commute with the transition maps of `M`. -/
  restrict_hom {A B : PerfAlg.{u} p} (f : A ⟶ B) (y y' : F.obj A) (h : η.app A y = η.app A y')
    (h' : η.app B (F.map f y) = η.app B (F.map f y')) (m : M.value y) :
    M.restrict f rfl (hom y y' h m) = hom (F.map f y) (F.map f y') h' (M.restrict f rfl m)
  /-- The map from `M_y` to itself is the identity. -/
  hom_self {A : PerfAlg.{u} p} (y : F.obj A) (m : M.value y) : hom y y rfl m = m
  /-- The cocycle condition. -/
  hom_hom {A : PerfAlg.{u} p} (y₁ y₂ y₃ : F.obj A) (h : η.app A y₁ = η.app A y₂)
    (h' : η.app A y₂ = η.app A y₃) (m : M.value y₁) :
    hom y₂ y₃ h' (hom y₁ y₂ h m) = hom y₁ y₃ (h.trans h') m

namespace DescentDatum

variable {η : F ⟶ G} {M : PointModule F} (D : DescentDatum η M)

/-- The transition maps of a module with descent datum. -/
noncomputable def restrict (f : A ⟶ B) {y : F.obj A} {z : F.obj B}
    (h : G.map f (η.app A y) = η.app B z) : M.value y →ₛₗ[f.hom.hom] M.value z where
  toFun m := D.hom (F.map f y) z ((η.naturality_apply f y).trans h) (M.restrict f rfl m)
  map_add' m m' := (congrArg _ (map_add (M.restrict f rfl).hom m m')).trans (map_add _ _ _)
  map_smul' a m := (congrArg _ (M.restrict_smul f rfl a m)).trans (map_smul (D.hom _ _ _).hom _ _)

/-- The transition maps of a descent datum, computed at any point `v` with `F(f) y = v`. -/
theorem restrict_eq_hom_restrict (f : A ⟶ B) {y : F.obj A} {v z : F.obj B}
    (hv : F.map f y = v) (h : G.map f (η.app A y) = η.app B z) (h' : η.app B v = η.app B z)
    (m : M.value y) : D.restrict f h m = D.hom v z h' (M.restrict f hv m) := by
  subst hv
  rfl

/-- Along maps of points of `F`, the transition maps of a descent datum are those of the module. -/
theorem restrict_eq (f : A ⟶ B) {y : F.obj A} {z : F.obj B} (h : F.map f y = z)
    (h' : G.map f (η.app A y) = η.app B z) (m : M.value y) :
    D.restrict f h' m = M.restrict f h m :=
  (D.restrict_eq_hom_restrict f h h' rfl m).trans (D.hom_self _ _)

/-- The transition maps of a descent datum along the identity are its maps `M_y ⟶ M_z`. -/
theorem restrict_id {y z : F.obj A} (h : η.app A y = η.app A z)
    (h' : G.map (𝟙 A) (η.app A y) = η.app A z) (m : M.value y) :
    D.restrict (𝟙 A) h' m = D.hom y z h m :=
  (D.restrict_eq_hom_restrict (𝟙 A) (by simp) h' h m).trans (congrArg _ (M.restrict_id y _ m))

/-- The transition maps of a descent datum are compatible with composition. -/
theorem restrict_restrict {f : A ⟶ B} {g : B ⟶ C} {f' : A ⟶ C} (e : f ≫ g = f') {y : F.obj A}
    {z : F.obj B} {w : F.obj C} (h : G.map f (η.app A y) = η.app B z)
    (h' : G.map g (η.app B z) = η.app C w) (h'' : G.map f' (η.app A y) = η.app C w)
    (m : M.value y) : D.restrict g h' (D.restrict f h m) = D.restrict f' h'' m := by
  have h₁ : η.app C (F.map g (F.map f y)) = η.app C (F.map g z) := by
    rw [η.naturality_apply, η.naturality_apply, η.naturality_apply, h]
  have h₂ : η.app C (F.map g z) = η.app C w := (η.naturality_apply g z).trans h'
  refine (congrArg (D.hom _ _ h₂) (D.restrict_hom g _ z _ h₁ (M.restrict f rfl m))).trans ?_
  refine (D.hom_hom _ _ _ h₁ h₂ _).trans ?_
  refine Eq.trans ?_ (D.restrict_eq_hom_restrict f' (v := F.map g (F.map f y)) (by simp [← e]) h''
    (h₁.trans h₂) m).symm
  exact congrArg _ (M.restrict_restrict_of_comp_eq e rfl rfl _ m)


/-! ### Compatible families -/

/-- A point of `F` over the point `x ∈ G(A)`. -/
structure PointOver (η : F ⟶ G) (x : G.obj A) where
  /-- The ring over which the point is defined. -/
  ring : PerfAlg.{u} p
  /-- The map from `A`. -/
  map : A ⟶ ring
  /-- The point of `F`. -/
  point : F.obj ring
  /-- The point of `F` lies over the image of `x`. -/
  map_eq : G.map map x = η.app ring point

theorem PointOver.map_app_eq {x : G.obj A} (i j : PointOver η x) (c : i.ring ⟶ j.ring)
    (h : i.map ≫ c = j.map) : G.map c (η.app _ i.point) = η.app _ j.point := by
  rw [← i.map_eq, ← j.map_eq, ← h, G.map_comp_apply]

/-- The compatible families. -/
noncomputable def families (x : G.obj A) : Submodule A.obj
    (∀ i : PointOver η x, (ModuleCat.restrictScalars i.map.hom.hom).obj (M.value i.point)) where
  carrier := {n | ∀ (i j : PointOver η x) (c : i.ring ⟶ j.ring) (h : i.map ≫ c = j.map),
    D.restrict c (i.map_app_eq j c h) (n i) = n j}
  add_mem' {n n'} hn hn' i j c h :=
    (map_add (D.restrict c (i.map_app_eq j c h)) _ _).trans
      (congrArg₂ (· + ·) (hn i j c h) (hn' i j c h))
  zero_mem' i j c h := map_zero (D.restrict c (i.map_app_eq j c h))
  smul_mem' a n hn i j c h := by
    refine (map_smulₛₗ (D.restrict c (i.map_app_eq j c h)) (i.map.hom.hom a) (n i)).trans ?_
    refine (congrArg (_ • ·) (hn i j c h)).trans ?_
    exact congrArg (· • (n j : M.value j.point)) congr($(h).hom.hom a)

/-- The value of a compatible family at a point over `x`. -/
noncomputable def value {x : G.obj A} (n : D.families x) (i : PointOver η x) : M.value i.point :=
  n.val i

theorem restrict_value {x : G.obj A} (n : D.families x) (i j : PointOver η x)
    (c : i.ring ⟶ j.ring) (h : i.map ≫ c = j.map) :
    D.restrict c (i.map_app_eq j c h) (D.value n i) = D.value n j :=
  n.property i j c h

/-- The transition map. -/
noncomputable def familiesMap (f : A ⟶ B) {x : G.obj A} {x' : G.obj B} (h : G.map f x = x') :
    D.families x →ₛₗ[f.hom.hom] D.families x' where
  toFun n := ⟨fun i ↦ D.value n ⟨i.ring, f ≫ i.map, i.point, by simpa [h] using i.map_eq⟩,
    fun i j c hc ↦ D.restrict_value n ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ c (by simp [hc])⟩
  map_add' n n' := rfl
  map_smul' a n := rfl

theorem value_familiesMap (f : A ⟶ B) {x : G.obj A} {x' : G.obj B} (h : G.map f x = x')
    (n : D.families x) (i : PointOver η x') : D.value (D.familiesMap f h n) i =
      D.value n ⟨i.ring, f ≫ i.map, i.point, by simpa [h] using i.map_eq⟩ :=
  (rfl)

@[ext]
theorem families_ext {x : G.obj A} {n n' : D.families x}
    (h : ∀ i : PointOver η x, D.value n i = D.value n' i) : n = n' :=
  Subtype.ext (funext h)

/-! ### Local models -/

/-- A local model of the module with descent datum at `x`. -/
structure LocalModel (x : G.obj A) (r : ℕ) where
  /-- The index set of a finite family of maps out of `A`. -/
  ι : Type
  [finite : Finite ι]
  /-- The rings of the family. -/
  ring : ι → PerfAlg.{u} p
  /-- The maps of the family. -/
  map (k : ι) : A ⟶ ring k
  /-- The family is jointly a v-cover. -/
  isVCover : (RingHom.pi fun k ↦ (map k).hom.hom).IsVCover
  /-- The points of `F` over the images of `x`. -/
  point (k : ι) : F.obj (ring k)
  /-- The points lie over the images of `x`. -/
  map_eq (k : ι) : G.map (map k) x = η.app _ (point k)
  /-- The module on the functor represented by `A`. -/
  module : PointModule (coyoneda.obj (op A))
  /-- It is a vector bundle. -/
  isVectorBundle : module.IsVectorBundle r
  /-- The identification over the family. -/
  equiv (k : ι) {C : PerfAlg.{u} p} (b : ring k ⟶ C) (q : A ⟶ C) (h : map k ≫ b = q) :
    module.value (A := C) q ≃ₗ[C.obj] M.value (F.map b (point k))
  /-- Compatibility. -/
  equiv_restrict {k l : ι} {B C : PerfAlg.{u} p} {b : ring k ⟶ B} {b' : ring l ⟶ C} {q : A ⟶ B}
    {q' : A ⟶ C} (h : map k ≫ b = q) (h' : map l ≫ b' = q') (c : B ⟶ C) (hc : q ≫ c = q')
    (hG : G.map c (η.app B (F.map b (point k))) = η.app C (F.map b' (point l)))
    (m : module.value (A := B) q) :
    equiv l b' q' h' (module.restrict (x := q) (y := q') c hc m) =
      D.restrict c hG (equiv k b q h m)

/-- pushouts -/
private theorem exists_isPushout_isVCover [Fact p.Prime] {ι : Type} [Finite ι] {R : ι → PerfAlg.{u} p}
    (f : ∀ k, A ⟶ R k) (hf : (RingHom.pi fun k ↦ (f k).hom.hom).IsVCover) (g : A ⟶ B) :
    ∃ (S : ι → PerfAlg.{u} p) (d : ∀ k, B ⟶ S k) (c : ∀ k, R k ⟶ S k),
      (RingHom.pi fun k ↦ (d k).hom.hom).IsVCover ∧ ∀ k, IsPushout (f k) g (c k) (d k) := by
  let := g.hom.hom.toAlgebra
  let (k : ι) : Algebra A.obj (R k).obj := (f k).hom.hom.toAlgebra
  refine ⟨fun k ↦ ⟨.of (B.obj ⊗[A.obj] (R k).obj),
      A.property.tensorProduct B.property (R k).property⟩,
    fun k ↦ ObjectProperty.homMk (CommRingCat.ofHom (algebraMap B.obj (B.obj ⊗[A.obj] (R k).obj))),
    fun k ↦ ObjectProperty.homMk (CommRingCat.ofHom
      (Algebra.TensorProduct.includeRight : (R k).obj →ₐ[A.obj] B.obj ⊗[A.obj] _).toRingHom),
    ?_, fun k ↦ ?_⟩
  · refine (RingHom.isVCover_iff_forall_hasValuativeLift _).mpr fun V _ _ _ φ ↦ ?_
    obtain ⟨k, hk⟩ := RingHom.hasValuativeLift_pi_iff.mp
      ((RingHom.isVCover_iff_forall_hasValuativeLift _).mp hf V (φ.comp g.hom.hom))
    exact RingHom.hasValuativeLift_pi_iff.mpr ⟨k, hk.tensorProduct⟩
  · exact .flip (.of_map_of_faithful (ObjectProperty.ι _)
      (CommRingCat.isPushout_tensorProduct A.obj B.obj (R k).obj))

namespace LocalModel

attribute [instance] LocalModel.finite

variable {D} {x : G.obj A} {r : ℕ} (L : D.LocalModel x r)

private theorem map_eq_of_comp_eq (f : A ⟶ B) {x' : G.obj B} (hx : G.map f x = x') {k : L.ι}
    {b : L.ring k ⟶ C} {g : B ⟶ C} (h : L.map k ≫ b = f ≫ g) :
    G.map g x' = η.app C (F.map b (L.point k)) := by
  rw [η.naturality_apply, ← L.map_eq, ← G.map_comp_apply, h, ← hx, G.map_comp_apply]

private theorem restrict_equiv_restrict {f : A ⟶ B} (m : L.module.value (A := B) f) {k l : L.ι}
    {C C' : PerfAlg.{u} p} {b : L.ring k ⟶ C} {b' : L.ring l ⟶ C'} {a : B ⟶ C} {a' : B ⟶ C'}
    (h : L.map k ≫ b = f ≫ a) (h' : L.map l ≫ b' = f ≫ a') (c : C ⟶ C') (hc : a ≫ c = a')
    (hG : G.map c (η.app C (F.map b (L.point k))) = η.app C' (F.map b' (L.point l))) :
    D.restrict c hG (L.equiv k b (f ≫ a) h (L.module.restrict (x := f) (y := f ≫ a) a rfl m)) =
      L.equiv l b' (f ≫ a') h' (L.module.restrict (x := f) (y := f ≫ a') a' rfl m) := by
  refine (L.equiv_restrict h h' c (by simp [hc]) hG _).symm.trans (congrArg _ ?_)
  exact L.module.restrict_restrict_of_comp_eq hc (x := f) (y := f ≫ a) (z := f ≫ a') rfl _ rfl m

private def Corresponds (f : A ⟶ B) {x' : G.obj B} (hx : G.map f x = x') (m : L.module.value (A := B) f)
    (n : D.families x') : Prop :=
  ∀ (k : L.ι) (C : PerfAlg.{u} p) (b : L.ring k ⟶ C) (g : B ⟶ C) (h : L.map k ≫ b = f ≫ g),
    L.equiv k b (f ≫ g) h (L.module.restrict (x := f) (y := f ≫ g) g rfl m) =
      D.value n ⟨C, g, F.map b (L.point k), L.map_eq_of_comp_eq f hx h⟩

variable [Fact p.Prime] {L}

private theorem existsUnique_corresponds (f : A ⟶ B) {x' : G.obj B} (hx : G.map f x = x')
    (n : D.families x') : ∃! m, L.Corresponds f hx m n := by
  obtain ⟨S, d, c, hd, hS⟩ := exists_isPushout_isVCover L.map L.isVCover f
  let s (k : L.ι) : PointOver η x' :=
    ⟨S k, d k, F.map (c k) (L.point k), L.map_eq_of_comp_eq f hx (hS k).w⟩
  have := L.isVectorBundle.projective (A := B) f
  refine (existsUnique_congr fun m ↦ ⟨fun hm k C b g h ↦ ?_, fun hm k ↦ ?_⟩).mp
    (L.isVectorBundle.isCartesian.existsUnique_restrict_eq (A := B) f d hd
      (fun k ↦ (L.equiv k (c k) (f ≫ d k) (hS k).w).symm (D.value n (s k))) fun k l C g₁ g₂ h ↦ ?_)
  · -- The point over `C` factors through the member `S k` of the family.
    have ht := (hS k).inr_desc b g h
    have hc := (hS k).inl_desc b g h
    have e : F.map ((hS k).desc b g h) (F.map (c k) (L.point k)) = F.map b (L.point k) := by
      rw [← F.map_comp_apply, hc]
    rw [← L.module.restrict_restrict_of_comp_eq ht (x := f) (y := f ≫ d k) (z := f ≫ g) rfl
      (by simp [ht]) rfl, hm k]
    refine (L.equiv_restrict (hS k).w h _ (by simp [ht]) (by rw [← η.naturality_apply, e]) _).trans ?_
    rw [LinearEquiv.apply_symm_apply]
    exact D.restrict_value n (s k) ⟨C, g, _, _⟩ _ ht
  · exact (LinearEquiv.eq_symm_apply _).mpr (hm k (S k) (c k) (d k) (hS k).w)
  · have h₁ : L.map k ≫ c k ≫ g₁ = f ≫ d k ≫ g₁ := by rw [(hS k).w_assoc]
    refine (L.equiv k (c k ≫ g₁) (f ≫ d k ≫ g₁) h₁).injective ?_
    let t : PointOver η x' :=
      ⟨C, d k ≫ g₁, F.map (c k ≫ g₁) (L.point k), L.map_eq_of_comp_eq f hx h₁⟩
    refine (L.equiv_restrict (hS k).w h₁ g₁ (by simp) ((s k).map_app_eq t g₁ rfl) _).trans
      (Eq.trans ?_ (L.equiv_restrict (hS l).w h₁ g₂ (by simp [h])
        ((s l).map_app_eq t g₂ h.symm) _).symm)
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    exact (D.restrict_value n (s k) t g₁ rfl).trans (D.restrict_value n (s l) t g₂ h.symm).symm

omit [Fact p.Prime] in
private theorem map_app_point (f : A ⟶ B) {x' : G.obj B} (hx : G.map f x = x') (i : PointOver η x')
    {k : L.ι} {b : L.ring k ⟶ C} {g : i.ring ⟶ C} {a : B ⟶ C} (hg : i.map ≫ g = a)
    (h : L.map k ≫ b = f ≫ a) : G.map g (η.app _ i.point) = η.app C (F.map b (L.point k)) := by
  rw [← i.map_eq, ← L.map_eq_of_comp_eq f hx h, ← hg, G.map_comp_apply]

/-- `z` is the value at `i` -/
private def IsValue (f : A ⟶ B) {x' : G.obj B} (hx : G.map f x = x') (m : L.module.value (A := B) f)
    (i : PointOver η x') (z : M.value i.point) : Prop :=
  ∀ (k : L.ι) (C : PerfAlg.{u} p) (b : L.ring k ⟶ C) (g : i.ring ⟶ C) (a : B ⟶ C)
    (hg : i.map ≫ g = a) (h : L.map k ≫ b = f ≫ a),
    D.restrict g (map_app_point f hx i hg h) z =
      L.equiv k b (f ≫ a) h (L.module.restrict (x := f) (y := f ≫ a) a rfl m)

private theorem existsUnique_isValue (hM : M.IsVectorBundle r) (f : A ⟶ B) {x' : G.obj B}
    (hx : G.map f x = x') (m : L.module.value (A := B) f) (i : PointOver η x') :
    ∃! z, L.IsValue f hx m i z := by
  obtain ⟨S, d, c, hd, hS⟩ := exists_isPushout_isVCover L.map L.isVCover (f ≫ i.map)
  have := hM.projective i.point
  have h₀ (k : L.ι) : L.map k ≫ c k = f ≫ i.map ≫ d k := by simp [(hS k).w]
  let E (k : L.ι) := L.equiv k (c k) (f ≫ i.map ≫ d k) (h₀ k)
    (L.module.restrict (x := f) (i.map ≫ d k) rfl m)
  have h₂ (k : L.ι) : G.map (𝟙 _) (η.app _ (F.map (c k) (L.point k))) =
      η.app _ (F.map (d k) i.point) := by
    rw [← map_app_point f hx i rfl (h₀ k), η.naturality_apply, G.map_id_apply]
  refine (existsUnique_congr fun z ↦ ⟨fun hz k C b g a hg h ↦ ?_, fun hz k ↦ ?_⟩).mp
    (hM.isCartesian.existsUnique_restrict_eq i.point d hd
      (fun k ↦ D.restrict (𝟙 (S k)) (h₂ k) (E k)) fun k l C g₁ g₂ h ↦ ?_)
  · subst hg
    have hw : L.map k ≫ b = (f ≫ i.map) ≫ g := by simpa using h
    have ht := (hS k).inr_desc b g hw
    have h₃ : G.map ((hS k).desc b g hw) (η.app _ (F.map (c k) (L.point k))) =
        η.app C (F.map b (L.point k)) := by
      rw [η.naturality_apply, η.naturality_apply, ← G.map_comp_apply, (hS k).inl_desc b g hw]
    refine (D.restrict_restrict ht (η.naturality_apply _ _).symm (by
      rw [η.naturality_apply, ← G.map_comp_apply, ht, map_app_point f hx i rfl h]) _ z).symm.trans ?_
    refine (congrArg _ ((D.restrict_eq (d k) rfl _ z).trans (hz k))).trans ?_
    exact (D.restrict_restrict (Category.id_comp _) _ _ h₃ _).trans
      (L.restrict_equiv_restrict m _ h _ (by simp [ht]) h₃)
  · refine (D.restrict_eq (d k) rfl (η.naturality_apply _ _).symm z).symm.trans
      (Eq.trans ?_ (congrArg _ (hz k (S k) (c k) (d k) _ rfl (h₀ k))))
    exact (D.restrict_restrict (Category.comp_id _) _ _ _ z).symm
  · -- Both sides are the image of `m` at the point `y k`, read at the point `i`.
    have h₃ : L.map k ≫ c k ≫ g₁ = f ≫ i.map ≫ d k ≫ g₁ := by rw [reassoc_of% h₀ k]
    have H (l : L.ι) (g : S l ⟶ C) (h : d k ≫ g₁ = d l ≫ g) :
        M.restrict (y := F.map (d k ≫ g₁) i.point) g (by rw [h]; simp)
            (D.restrict (𝟙 (S l)) (h₂ l) (E l)) =
          D.restrict (𝟙 C) (by rw [← map_app_point f hx i rfl h₃, η.naturality_apply, G.map_id_apply])
            (L.equiv k (c k ≫ g₁) _ h₃ (L.module.restrict (x := f) (i.map ≫ d k ≫ g₁) rfl m)) := by
      have h₄ : G.map g (η.app _ (F.map (c l) (L.point l))) =
          η.app C (F.map (c k ≫ g₁) (L.point k)) := by
        rw [← map_app_point f hx i rfl h₃, ← map_app_point f hx i rfl (h₀ l), h, G.map_comp_apply]
      have h₅ : G.map g (η.app _ (F.map (d l) i.point)) =
          η.app C (F.map (d k ≫ g₁) i.point) := by
        rw [η.naturality_apply, η.naturality_apply, h, G.map_comp_apply]
      refine (D.restrict_eq g _ h₅ _).symm.trans ((D.restrict_restrict (Category.id_comp g) _ _
        ?_ _).trans ?_)
      · rw [← map_app_point f hx i rfl (h₀ l), η.naturality_apply, h, G.map_comp_apply]
      · rw [← L.restrict_equiv_restrict m (h₀ l) h₃ g (by simp [h]) h₄]
        exact (D.restrict_restrict (Category.comp_id g) _ _ _ _).symm
    exact (H k g₁ rfl).trans (H l g₂ h).symm

private theorem existsUnique_corresponds' (hM : M.IsVectorBundle r) (f : A ⟶ B) {x' : G.obj B}
    (hx : G.map f x = x')
    (m : L.module.value (A := B) f) : ∃! n, L.Corresponds f hx m n := by
  choose v hv hv' using existsUnique_isValue hM f hx m
  refine ⟨⟨v, fun i j c hc ↦ hv' _ _ fun k C b g a hg h ↦ ?_⟩, fun k C b g h ↦ ?_,
    fun n hn ↦ families_ext _ fun i ↦ hv' i _ fun k C b g a hg h ↦ ?_⟩
  · have e : i.map ≫ c ≫ g = a := by rw [reassoc_of% hc, hg]
    exact (D.restrict_restrict rfl _ _ (map_app_point f hx i e h) _).trans
      (hv i k C b (c ≫ g) a e h)
  · let i : PointOver η x' := ⟨C, g, F.map b (L.point k), L.map_eq_of_comp_eq f hx h⟩
    refine (hv i k C b (𝟙 C) g (Category.comp_id g) h).symm.trans ?_
    exact (D.restrict_id rfl _ (v i)).trans (D.hom_self _ _)
  · exact (D.restrict_value n i ⟨C, a, _, L.map_eq_of_comp_eq f hx h⟩ g hg).trans
      (hn k C b a h).symm

variable (L) in
/-- The identification of the module of compatible families with the value of the local model. -/
private theorem exists_linearEquiv (hM : M.IsVectorBundle r) (f : A ⟶ B) {x' : G.obj B}
    (hx : G.map f x = x') :
    ∃ e : D.families x' ≃ₗ[B.obj] L.module.value (A := B) f, ∀ n, L.Corresponds f hx (e n) n := by
  choose l hl hl' using L.existsUnique_corresponds f hx
  refine ⟨.ofBijective { toFun := l, map_add' := fun n n' ↦ ?_, map_smul' := fun a n ↦ ?_ }
    ⟨fun n n' h ↦ ?_, fun m ↦ ?_⟩, hl⟩
  · refine (hl' _ _ fun k C b g h ↦ ?_).symm
    refine (congrArg _ (map_add (L.module.restrict (x := f) g rfl).hom _ _)).trans
      ((map_add _ _ _).trans ?_)
    exact congrArg₂ (· + ·) (hl n k C b g h) (hl n' k C b g h)
  · refine (hl' _ _ fun k C b g h ↦ ?_).symm
    refine (congrArg _ (L.module.restrict_smul (x := f) g rfl a (l n))).trans
      ((map_smul _ _ _).trans ?_)
    exact congrArg (g.hom.hom a • ·) (hl n k C b g h)
  · exact (existsUnique_corresponds' hM f hx (l n)).unique (hl n)
      ((show l n = l n' from h) ▸ hl n')
  · obtain ⟨n, hn, -⟩ := existsUnique_corresponds' hM f hx m
    exact ⟨n, (hl' n m hn).symm⟩

variable (L) in
private noncomputable def familiesEquiv (hM : M.IsVectorBundle r) (f : A ⟶ B) {x' : G.obj B}
    (hx : G.map f x = x') : D.families x' ≃ₗ[B.obj] L.module.value (A := B) f :=
  (L.exists_linearEquiv hM f hx).choose

private theorem corresponds_familiesEquiv (hM : M.IsVectorBundle r) (f : A ⟶ B) {x' : G.obj B}
    (hx : G.map f x = x') (n : D.families x') :
    L.Corresponds f hx (L.familiesEquiv hM f hx n) n :=
  (L.exists_linearEquiv hM f hx).choose_spec n

/-- The transition maps -/
private theorem familiesEquiv_familiesMap (hM : M.IsVectorBundle r) {f : A ⟶ B} {g : B ⟶ C}
    {f' : A ⟶ C} (e : f ≫ g = f') {x' : G.obj B} {x'' : G.obj C} (hx : G.map f x = x')
    (hx' : G.map g x' = x'') (hx'' : G.map f' x = x'') (n : D.families x') :
    L.familiesEquiv hM f' hx'' (D.familiesMap g hx' n) =
      L.module.restrict (x := f) (y := f') g e (L.familiesEquiv hM f hx n) := by
  subst e
  refine (existsUnique_corresponds (f ≫ g) hx'' _).unique (corresponds_familiesEquiv hM _ _ _)
    fun k C b a h ↦ ?_
  refine (congrArg _ ?_).trans
    (corresponds_familiesEquiv hM f hx n k C b (g ≫ a) (by simpa using h))
  exact L.module.restrict_restrict_of_comp_eq rfl (x := f) (y := f ≫ g) (z := (f ≫ g) ≫ a) rfl rfl
    _ _

end LocalModel

/-! ### The descended module -/

private theorem familiesMap_id {x : G.obj A} (h : G.map (𝟙 A) x = x) (n : D.families x) :
    D.familiesMap (𝟙 A) h n = n :=
  families_ext _ fun i ↦ by
    rw [value_familiesMap]
    congr 1

private theorem familiesMap_familiesMap {f : A ⟶ B} {g : B ⟶ C} {f' : A ⟶ C} (e : f ≫ g = f')
    {x : G.obj A} {x' : G.obj B} {x'' : G.obj C}
    (h : G.map f x = x') (h' : G.map g x' = x'') (h'' : G.map f' x = x'') (n : D.families x) :
    D.familiesMap g h' (D.familiesMap f h n) = D.familiesMap f' h'' n := by
  subst e
  refine families_ext _ fun i ↦ ?_
  rw [value_familiesMap, value_familiesMap, value_familiesMap]
  congr 1

section Glue

variable [Fact p.Prime] {D} {r : ℕ} (hM : M.IsVectorBundle r)
  (L : ∀ (A : PerfAlg.{u} p) (x : G.obj A), D.LocalModel x r)

/-- the identification -/
private noncomputable def gluedEquiv {A : PerfAlg.{u} p} (x : G.obj A) :
    D.families x ≃ₗ[A.obj] (L A x).module.value (A := A) (𝟙 A) :=
  (L A x).familiesEquiv hM (𝟙 A) (by simp)

/-- The transition maps -/
private noncomputable def gluedMap (f : A ⟶ B) {x : G.obj A} {x' : G.obj B} (h : G.map f x = x') :
    (L A x).module.value (A := A) (𝟙 A) →ₛₗ[f.hom.hom] (L B x').module.value (A := B) (𝟙 B) :=
  (gluedEquiv hM L x').toLinearMap.comp
    ((D.familiesMap f h).comp (gluedEquiv hM L x).symm.toLinearMap)

private theorem gluedMap_gluedEquiv (f : A ⟶ B) {x : G.obj A} {x' : G.obj B} (h : G.map f x = x')
    (n : D.families x) :
    gluedMap hM L f h (gluedEquiv hM L x n) = gluedEquiv hM L x' (D.familiesMap f h n) :=
  congrArg (fun n ↦ gluedEquiv hM L x' (D.familiesMap f h n)) (LinearEquiv.symm_apply_apply _ n)

/-- The glued module. -/
private noncomputable def glued : PointModule G where
  obj X := (L _ X.unop.unop.val).module.value (A := X.unop.unop.obj) (𝟙 X.unop.unop.obj)
  map {X Y} g := ModuleCat.semilinearMapAddEquiv _ _ _
    (gluedMap hM L g.unop.unop.hom g.unop.unop.map_val)
  map_id X := by
    refine ModuleCat.hom_ext (LinearMap.ext fun m ↦ ?_)
    obtain ⟨n, rfl⟩ := (gluedEquiv hM L _).surjective m
    exact (gluedMap_gluedEquiv hM L _ _ n).trans (congrArg _ (D.familiesMap_id _ n))
  map_comp f g := by
    refine ModuleCat.hom_ext (LinearMap.ext fun m ↦ ?_)
    obtain ⟨n, rfl⟩ := (gluedEquiv hM L _).surjective m
    refine (gluedMap_gluedEquiv hM L _ _ n).trans ?_
    refine Eq.trans ?_ (congrArg (gluedMap hM L _ _) (gluedMap_gluedEquiv hM L _ _ n)).symm
    refine Eq.trans ?_ (gluedMap_gluedEquiv hM L _ _ _).symm
    exact congrArg _ (D.familiesMap_familiesMap rfl _ _ _ n).symm

private theorem restrict_glued (f : A ⟶ B) {x : G.obj A} {x' : G.obj B} (h : G.map f x = x')
    (n : D.families x) : (glued hM L).restrict f h (gluedEquiv hM L x n) =
      gluedEquiv hM L x' (D.familiesMap f h n) := by
  rw [PointModule.restrict_eq_map]
  exact gluedMap_gluedEquiv hM L f h n

/-- The glued module is a vector bundle. -/
private theorem isVectorBundle_glued : (glued hM L).IsVectorBundle r where
  isCartesian := isCartesian_iff.mpr fun A B f x x' h ↦ by
    let N : PointModule (coyoneda.obj (op A)) := (L A x).module
    have hf : (coyoneda.obj (op A)).map f (𝟙 A) = f := Category.id_comp f
    let e : N.value (A := B) f ≃ₗ[B.obj] (glued hM L).value x' :=
      ((L A x).familiesEquiv hM f h).symm.trans (gluedEquiv hM L x')
    let adj := ModuleCat.extendRestrictScalarsAdj f.hom.hom
    have key : (glued hM L).restrict f h = N.restrict (x := 𝟙 A) (y := f) f hf ≫
        (ModuleCat.restrictScalars f.hom.hom).map e.toModuleIso.hom := by
      refine ModuleCat.hom_ext (LinearMap.ext fun m ↦ ?_)
      obtain ⟨n, rfl⟩ := (gluedEquiv hM L _).surjective m
      refine (restrict_glued hM L f h n).trans (congrArg (gluedEquiv hM L x') ?_)
      refine (LinearEquiv.eq_symm_apply _).mpr ?_
      exact LocalModel.familiesEquiv_familiesMap hM (Category.id_comp f) _ h h n
    have := isCartesian_iff.mp (L A x).isVectorBundle.isCartesian f (𝟙 A) f hf
    have H : IsIso ((adj.homEquiv _ _).symm (N.restrict (x := 𝟙 A) (y := f) f hf ≫
        (ModuleCat.restrictScalars f.hom.hom).map e.toModuleIso.hom)) := by
      rw [Adjunction.homEquiv_naturality_right_symm]
      infer_instance
    exact key ▸ H
  finite x := (L _ x).isVectorBundle.finite (𝟙 _)
  projective x := (L _ x).isVectorBundle.projective (𝟙 _)
  rank x := (L _ x).isVectorBundle.rank (𝟙 _)

omit [Fact p.Prime] in
variable (D) in
/-- The value of families at a lift, as a linear equivalence. -/
private theorem bijective_value (y : F.obj A) (h : G.map (𝟙 A) (η.app A y) = η.app A y) :
    Function.Bijective fun n : D.families (η.app A y) ↦ D.value n ⟨A, 𝟙 A, y, h⟩ := by
  refine ⟨fun n n' h' ↦ families_ext _ fun i ↦ ?_, fun m ↦ ?_⟩
  · rw [← D.restrict_value n ⟨A, 𝟙 A, y, h⟩ i i.map (Category.id_comp _),
      ← D.restrict_value n' ⟨A, 𝟙 A, y, h⟩ i i.map (Category.id_comp _)]
    exact congrArg _ h'
  · refine ⟨⟨fun i ↦ D.restrict i.map i.map_eq m, fun i j c hc ↦
      D.restrict_restrict hc _ _ _ m⟩, ?_⟩
    exact (D.restrict_id rfl h m).trans (D.hom_self _ _)

private noncomputable def gluedValueEquiv (y : F.obj A) :
    (glued hM L).value (η.app A y) ≃ₗ[A.obj] M.value y :=
  (gluedEquiv hM L (η.app A y)).symm.trans <| .ofBijective
    { toFun n := D.value n ⟨A, 𝟙 A, y, by simp⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl } (D.bijective_value y (by simp))

private theorem gluedValueEquiv_gluedEquiv (y : F.obj A) (n : D.families (η.app A y)) :
    gluedValueEquiv hM L y (gluedEquiv hM L (η.app A y) n) =
      D.value n ⟨A, 𝟙 A, y, by simp⟩ :=
  congrArg (fun n ↦ D.value n ⟨A, 𝟙 A, y, by simp⟩) (LinearEquiv.symm_apply_apply _ n)

private theorem gluedValueEquiv_restrict (f : A ⟶ B) {y : F.obj A} {z : F.obj B}
    (h : G.map f (η.app A y) = η.app B z) (m : (glued hM L).value (η.app A y)) :
    gluedValueEquiv hM L z ((glued hM L).restrict f h m) =
      D.restrict f h (gluedValueEquiv hM L y m) := by
  obtain ⟨n, rfl⟩ := (gluedEquiv hM L _).surjective m
  rw [gluedValueEquiv_gluedEquiv]
  refine (congrArg _ (restrict_glued hM L f h n)).trans
    ((gluedValueEquiv_gluedEquiv hM L z _).trans ?_)
  rw [value_familiesMap]
  exact (D.restrict_value n ⟨A, 𝟙 A, y, by simp⟩ ⟨B, f ≫ 𝟙 B, z, by simpa using h⟩ f
    (by simp)).symm

/-- The pullback of the glued module is `M`. -/
private noncomputable def gluedIso : (PointModule.pullback η).obj (glued hM L) ≅ M :=
  isoMk (fun _ y ↦ gluedValueEquiv hM L y) fun _ _ f _ z h m ↦
    (congrArg (gluedValueEquiv hM L z) (restrict_pullback η _ f h m)).trans
      ((gluedValueEquiv_restrict hM L f _ m).trans (D.restrict_eq f h _ _))

private theorem appAt_gluedIso_hom (y : F.obj A) (m : (glued hM L).value (η.app A y)) :
    appAt (gluedIso hM L).hom y m = gluedValueEquiv hM L y m := by
  rw [gluedIso]
  exact appAt_isoMk_hom (M := (PointModule.pullback η).obj (glued hM L)) _ _ y m

end Glue

/-- Gluing. -/
theorem exists_iso_of_forall_localModel [Fact p.Prime] {r : ℕ} (hM : M.IsVectorBundle r)
    (H : ∀ (A : PerfAlg.{u} p) (x : G.obj A), Nonempty (D.LocalModel x r)) :
    ∃ (N : PointModule G) (_ : N.IsVectorBundle r) (θ : (PointModule.pullback η).obj N ≅ M),
      ∀ {A : PerfAlg.{u} p} (y y' : F.obj A) (h : η.app A y = η.app A y')
        (h' : G.map (𝟙 A) (η.app A y) = η.app A y') (m : N.value (η.app A y)),
        appAt θ.hom y' (N.restrict (𝟙 A) h' m) = D.hom y y' h (appAt θ.hom y m) := by
  let L (A : PerfAlg.{u} p) (x : G.obj A) := (H A x).some
  refine ⟨glued hM L, isVectorBundle_glued hM L, gluedIso hM L, fun {A} y y' h h' m ↦ ?_⟩
  refine (appAt_gluedIso_hom hM L y' _).trans ((gluedValueEquiv_restrict hM L (𝟙 A) h' m).trans ?_)
  exact (D.restrict_id h h' _).trans (congrArg _ (appAt_gluedIso_hom hM L y m).symm)

end DescentDatum
end TauCeti.PointModule
