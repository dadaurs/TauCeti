module

public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.Descent.Gluing
public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.Descent.Elements
public import TauCeti.Algebra.Module.ProjectiveLattice.AwayNatCast

public section

open CategoryTheory Bicategory Opposite TensorProduct
open CategoryTheory.Pseudofunctor (mapCompIso)
open CategoryTheory.Pseudofunctor.DescentData (objIsoApp objIsoApp_comm)

universe u v w t

namespace TauCeti.finiteProjectiveOver

variable {C : Type w} [Category.{v} C] {R : Cᵒᵖ ⥤ CommRingCat.{u}} {n : ℕ} {σ : Type} [Finite σ]

/-- `R(X)[1/n]^σ` -/
abbrev Vec (R : Cᵒᵖ ⥤ CommRingCat.{u}) (n : ℕ) (σ : Type) (X : C) : Type u :=
  σ → Localization.Away (n : R.obj (op X))

abbrev Lat (R : Cᵒᵖ ⥤ CommRingCat.{u}) (n : ℕ) (σ : Type) (X : C) : Type u :=
  ProjectiveLattice (R.obj (op X)) (Localization.Away (n : R.obj (op X))) (Vec R n σ X)

/-- restriction of vectors -/
noncomputable def vec {X Y : C} (u : Y ⟶ X) : Vec R n σ X →ₛₗ[(R.map u.op).hom] Vec R n σ Y :=
  (Localization.awayNatCastSemilinearMap n (R.map u.op).hom).compLeftSemilinear σ

theorem vec_apply {X Y : C} (u : Y ⟶ X) (v : Vec R n σ X) :
    vec u v = (Localization.awayNatCastMap n (R.map u.op).hom).compLeft σ v :=
  congrFun (Localization.coe_compLeftSemilinear_awayNatCastSemilinearMap _ _ _) v

theorem vec_vec {X Y Z : C} (u : Y ⟶ X) (g : Z ⟶ Y) (gu : Z ⟶ X) (h : g ≫ u = gu)
    (v : Vec R n σ X) : vec g (vec u v) = vec gu v := by
  subst h
  funext s
  rw [vec_apply, vec_apply, vec_apply]
  simp [Localization.awayNatCastMap_comp]

variable [hn : ∀ X : C, FaithfulSMul (R.obj (op X)) (Localization.Away (n : R.obj (op X)))]

/-- the lattice as object -/
noncomputable def latObj {X : C} (Λ : Lat R n σ X) : Fiber R X :=
  ofModule X R Λ.toSubmodule

/-- the inclusion -/
noncomputable def val {X : C} (Λ : Lat R n σ X) : carrier (latObj Λ) →ₗ[R.obj (op X)] Vec R n σ X :=
  Λ.toSubmodule.subtype ∘ₗ (ofModuleEquiv X R Λ.toSubmodule).toLinearMap

theorem val_injective {X : C} (Λ : Lat R n σ X) : Function.Injective (val Λ) :=
  Subtype.val_injective.comp (LinearEquiv.injective _)

theorem range_val {X : C} (Λ : Lat R n σ X) : LinearMap.range (val Λ) = Λ.toSubmodule := by
  exact (LinearEquiv.range_comp (ofModuleEquiv X R Λ.toSubmodule) Λ.toSubmodule.subtype).trans
    (Submodule.range_subtype _)

theorem val_mem {X : C} (Λ : Lat R n σ X) (x) : val Λ x ∈ Λ := by
  rw [← ProjectiveLattice.mem_toSubmodule, ← range_val]
  exact ⟨x, rfl⟩

theorem exists_val_eq {X : C} {Λ : Lat R n σ X} {v} (h : v ∈ Λ) : ∃ x, val Λ x = v := by
  rwa [← ProjectiveLattice.mem_toSubmodule, ← range_val] at h

/-- embedding of the restriction -/
theorem exists_ext {X Y : C} (u : Y ⟶ X) (Λ : Lat R n σ X) :
    ∃ j : carrier (pullbackObj u (latObj Λ)) →ₗ[R.obj (op Y)] Vec R n σ Y,
      (∀ x, j (oneTmul u _ x) = vec u (val Λ x)) ∧ Function.Injective j ∧
        LinearMap.range j = (Λ.awayNatCastBaseChange (R.map u.op).hom).toSubmodule := by
  let _ := (R.map u.op).hom.toAlgebra
  let E := Λ.awayNatCastBaseChangeEquiv (R.map u.op).hom
  let m := ofModuleEquiv X R Λ.toSubmodule
  let T := (tensorEquivPullbackObj u (latObj Λ)).symm ≪≫ₗ
    LinearEquiv.baseChange (R.obj (op X)) (R.obj (op Y)) _ _ m ≪≫ₗ E
  refine ⟨Submodule.subtype _ ∘ₗ T.toLinearMap, fun x ↦ ?_,
    Subtype.val_injective.comp T.injective, ?_⟩
  · have h : oneTmul u _ x = tensorEquivPullbackObj u (latObj Λ) (1 ⊗ₜ x) := by
      rw [tensorEquivPullbackObj_tmul, one_smul]
    simp only [LinearMap.comp_apply, T, LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply, h,
      LinearEquiv.symm_apply_apply]
    refine (ProjectiveLattice.awayNatCastBaseChangeEquiv_tmul _ Λ 1 (m x)).trans ?_
    rw [one_smul, vec_apply]
    rfl
  · rw [LinearEquiv.range_comp, Submodule.range_subtype]


/-- embedding of the restriction -/
noncomputable def rval {X Y : C} (u : Y ⟶ X) (Λ : Lat R n σ X) :
    carrier (pullbackObj u (latObj Λ)) →ₗ[R.obj (op Y)] Vec R n σ Y :=
  (exists_ext u Λ).choose

theorem rval_oneTmul {X Y : C} (u : Y ⟶ X) (Λ : Lat R n σ X) (x) :
    rval u Λ (oneTmul u _ x) = vec u (val Λ x) := (exists_ext u Λ).choose_spec.1 x

theorem rval_injective {X Y : C} (u : Y ⟶ X) (Λ : Lat R n σ X) : Function.Injective (rval u Λ) :=
  (exists_ext u Λ).choose_spec.2.1

theorem range_rval {X Y : C} (u : Y ⟶ X) (Λ : Lat R n σ X) : LinearMap.range (rval u Λ) =
    (Λ.awayNatCastBaseChange (R.map u.op).hom).toSubmodule := (exists_ext u Λ).choose_spec.2.2

theorem rval_restrict {X Y Z : C} (u : Y ⟶ X) (g : Z ⟶ Y) (gu : Z ⟶ X) (h : g ≫ u = gu)
    (Λ : Lat R n σ X) (y) : rval gu Λ (restrict u g gu h _ y) = vec g (rval u Λ y) :=
  comp_ext (restrict u g gu h _) (rval gu Λ) (rval u Λ) (vec g) rfl
    (fun x ↦ by rw [restrict_oneTmul, rval_oneTmul, rval_oneTmul, vec_vec _ _ _ h]) y

theorem exists_hom {X X' Y : C} (u : Y ⟶ X) (v : Y ⟶ X') (Λ : Lat R n σ X) (Λ' : Lat R n σ X')
    (h : Λ.awayNatCastBaseChange (R.map u.op).hom = Λ'.awayNatCastBaseChange (R.map v.op).hom) :
    ∃ φ : pullbackObj u (latObj Λ) ⟶ pullbackObj v (latObj Λ'),
      ∀ y, rval v Λ' (linearMap φ y) = rval u Λ y := by
  have hr : LinearMap.range (rval u Λ) = LinearMap.range (rval v Λ') := by
    rw [range_rval, range_rval, h]
  let e := LinearEquiv.ofInjective _ (rval_injective u Λ) ≪≫ₗ LinearEquiv.ofEq _ _ hr ≪≫ₗ
    (LinearEquiv.ofInjective _ (rval_injective v Λ')).symm
  refine ⟨homOfLinearMap e.toLinearMap, fun y ↦ ?_⟩
  rw [linearMap_homOfLinearMap]
  exact congrArg Subtype.val ((LinearEquiv.ofInjective _ (rval_injective v Λ')).apply_symm_apply
    (LinearEquiv.ofEq _ _ hr (LinearEquiv.ofInjective _ (rval_injective u Λ) y)))

variable {ι : Type t} {S : C} {X : ι → C} {f : ∀ i, X i ⟶ S} {Λ : ∀ i, Lat R n σ (X i)}


/-- the module descending the lattices, with compatible vectors -/
theorem exists_descended [((finiteProjectiveOver R).toDescentData f).EssSurj]
    (h : ∀ ⦃Y : C⦄ ⦃i j : ι⦄ (u : Y ⟶ X i) (v : Y ⟶ X j),
      u ≫ f i = v ≫ f j → (Λ i).awayNatCastBaseChange (R.map u.op).hom =
        (Λ j).awayNatCastBaseChange (R.map v.op).hom) :
    ∃ (M : Fiber R S) (α : ∀ i, pullbackObj (f i) M ≅ latObj (Λ i)),
      ∀ ⦃Y : C⦄ ⦃i j : ι⦄ (u : Y ⟶ X i) (v : Y ⟶ X j) (_ : u ≫ f i = v ≫ f j) (x : carrier M),
        vec u (val (Λ i) (linearMap (α i).hom (oneTmul (f i) M x))) =
          vec v (val (Λ j) (linearMap (α j).hom (oneTmul (f j) M x))) := by
  choose φ hφ using fun (Y : C) (i j : ι) (u : Y ⟶ X i) (v : Y ⟶ X j) (huv : u ≫ f i = v ≫ f j) ↦
    exists_hom u v (Λ i) (Λ j) (h u v huv)
  obtain ⟨M, α, hα⟩ := exists_iso_of_essSurj_toDescentData (f := f) (fun i ↦ latObj (Λ i))
    (fun Y i j ↦ φ Y i j) (fun Y Z i j u v h g gu gv hu hv y ↦ rval_injective _ _ (by
      rw [hφ, rval_restrict, rval_restrict, hφ]))
    (fun Y i u y ↦ rval_injective _ _ (hφ _ _ _ _ _ _ _))
    (fun Y i j k u v w h h' y ↦ rval_injective _ _ (by rw [hφ, hφ, hφ]))
  refine ⟨M, α, fun Y i j u v huv x ↦ ?_⟩
  rw [← rval_oneTmul, ← rval_oneTmul, ← hα u v huv x, hφ]

/-- common denominators -/
theorem exists_numerator {X : C} (x : Localization.Away (n : R.obj (op X))) :
    ∃ m : ℕ, ∀ N, m ≤ N → ∃ a, algebraMap (R.obj (op X)) _ a =
      (n : Localization.Away (n : R.obj (op X))) ^ N * x := by
  obtain ⟨m, a, h⟩ := IsLocalization.Away.surj (n : R.obj (op X)) x
  refine ⟨m, fun N hN ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hN
  refine ⟨(n : R.obj (op X)) ^ k * a, ?_⟩
  rw [map_mul, ← h, map_pow, map_natCast]
  ring

theorem isUnit_natCast (X : C) : IsUnit (n : Localization.Away (n : R.obj (op X))) := by
  have := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (n : R.obj (op X)))
    (n : R.obj (op X))
  rwa [map_natCast] at this

/-- gluing scalars -/
theorem exists_away_eq [Finite ι] (hR : Glues R f)
    (x : ∀ i, Localization.Away (n : R.obj (op (X i))))
    (hx : ∀ ⦃Y : C⦄ ⦃i j : ι⦄ (u : Y ⟶ X i) (v : Y ⟶ X j), u ≫ f i = v ≫ f j →
      Localization.awayNatCastMap n (R.map u.op).hom (x i) =
        Localization.awayNatCastMap n (R.map v.op).hom (x j)) :
    ∃ w, ∀ i, Localization.awayNatCastMap n (R.map (f i).op).hom w = x i := by
  cases nonempty_fintype ι
  choose m hm using fun i ↦ exists_numerator (x i)
  choose a ha using fun i ↦ hm i (∑ k, m k) (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
    (Finset.mem_univ i))
  obtain ⟨c, hc, -⟩ := hR a fun Y i j u v huv ↦ by
    apply FaithfulSMul.algebraMap_injective (R.obj (op Y)) (Localization.Away (n : R.obj (op Y)))
    rw [← Localization.awayNatCastMap_algebraMap, ← Localization.awayNatCastMap_algebraMap, ha, ha,
      map_mul, map_mul, hx u v huv]
    simp
  obtain ⟨e, he⟩ := (isUnit_natCast (R := R) (n := n) S).pow (∑ k, m k)
  refine ⟨↑e⁻¹ * algebraMap _ _ c, fun i ↦ ?_⟩
  refine ((isUnit_natCast (R := R) (n := n) (X i)).pow (∑ k, m k)).mul_left_cancel ?_
  rw [← ha i, ← hc i, ← Localization.awayNatCastMap_algebraMap]
  have h1 : (n : Localization.Away (n : R.obj (op (X i)))) ^ (∑ k, m k) =
      Localization.awayNatCastMap n (R.map (f i).op).hom ↑e := by rw [he]; simp
  rw [h1, ← map_mul, Units.mul_inv_cancel_left]

/-- gluing vectors -/
theorem exists_vec_eq [Finite ι] (hR : Glues R f) (x : ∀ i, Vec R n σ (X i))
    (hx : ∀ ⦃Y : C⦄ ⦃i j : ι⦄ (u : Y ⟶ X i) (v : Y ⟶ X j), u ≫ f i = v ≫ f j →
      vec u (x i) = vec v (x j)) : ∃ w : Vec R n σ S, ∀ i, vec (f i) w = x i := by
  simp only [vec_apply] at hx ⊢
  choose w hw using fun s ↦ exists_away_eq hR (fun i ↦ x i s) fun Y i j u v huv ↦
    congrFun (hx u v huv) s
  exact ⟨w, fun i ↦ funext fun s ↦ hw s i⟩

theorem vec_injective (hR : Glues R f) {w w' : Vec R n σ S}
    (h : ∀ i, vec (f i) w = vec (f i) w') : w = w' := by
  funext s
  obtain ⟨m, hm⟩ := exists_numerator (w s - w' s)
  obtain ⟨a, ha⟩ := hm m le_rfl
  have h0 (i) : Localization.awayNatCastMap n (R.map (f i).op).hom (w s - w' s) = 0 := by
    have := congrFun (h i) s
    rw [vec_apply, vec_apply] at this
    rw [map_sub, sub_eq_zero]
    exact this
  have ha0 : a = 0 := by
    refine (hR (fun _ ↦ 0) fun Y i j u v huv ↦ by simp).unique (fun i ↦ ?_) fun i ↦ map_zero _
    apply FaithfulSMul.algebraMap_injective (R.obj (op (X i)))
      (Localization.Away (n : R.obj (op (X i))))
    rw [← Localization.awayNatCastMap_algebraMap, ha, map_mul, h0, mul_zero, map_zero]
  rw [ha0, map_zero] at ha
  exact sub_eq_zero.mp (((isUnit_natCast (R := R) (n := n) S).pow m).mul_right_eq_zero.mp ha.symm)

/-- embedding of the restriction of M -/
theorem restrict_eq {M : Fiber R S} (α : ∀ i, pullbackObj (f i) M ≅ latObj (Λ i))
    {Y : C} (q : Y ⟶ S) {i j : ι} (u : Y ⟶ X i) (v : Y ⟶ X j) (hu : u ≫ f i = q) (hv : v ≫ f j = q)
    (hα : ∀ x, vec u (val (Λ i) (linearMap (α i).hom (oneTmul (f i) M x))) =
      vec v (val (Λ j) (linearMap (α j).hom (oneTmul (f j) M x)))) {y y'}
    (h : vec u (val (Λ i) (linearMap (α i).hom y)) = vec v (val (Λ j) (linearMap (α j).hom y'))) :
    restrict (f i) u q hu M y = restrict (f j) v q hv M y' := by
  let J {i : ι} (u : Y ⟶ X i) (hu : u ≫ f i = q) := rval u (Λ i) ∘ₗ
    linearMap (pullbackMap u (α i).hom) ∘ₗ
      linearMap (mapCompIso (finiteProjectiveOver R) (f i) u q hu M).hom
  have hJ {i : ι} (u : Y ⟶ X i) (hu : u ≫ f i = q) (y) : J u hu (restrict (f i) u q hu M y) =
      vec u (val (Λ i) (linearMap (α i).hom y)) := by
    simp only [J, LinearMap.comp_apply]
    rw [linearMap_mapCompIso_hom_restrict, linearMap_map_oneTmul, rval_oneTmul]
  have hJJ : J u hu = J v hv := semilinear_ext fun x ↦ by
    rw [← restrict_oneTmul (f i) u q hu, hJ, hα, ← hJ v hv, restrict_oneTmul, restrict_oneTmul]
  have hinj : Function.Injective (J u hu) :=
    (rval_injective u (Λ i)).comp ((injective_linearMap _).comp (injective_linearMap _))
  apply hinj
  rw [hJ, h, ← hJ v hv, hJJ]

theorem exists_lattice [Finite ι] [((finiteProjectiveOver R).toDescentData f).EssSurj]
    (hR : Glues R f)
    (h : ∀ ⦃Y : C⦄ ⦃i j : ι⦄ (u : Y ⟶ X i) (v : Y ⟶ X j),
      u ≫ f i = v ≫ f j → (Λ i).awayNatCastBaseChange (R.map u.op).hom =
        (Λ j).awayNatCastBaseChange (R.map v.op).hom) :
    ∃ Λ₀ : Lat R n σ S, ∀ i, Λ₀.awayNatCastBaseChange (R.map (f i).op).hom = Λ i := by
  classical
  cases nonempty_fintype ι
  obtain ⟨M, α, hα⟩ := exists_descended (f := f) h
  choose w hw using fun x ↦ exists_vec_eq hR _ fun Y i j u v huv ↦ hα u v huv x
  let W : carrier M →ₗ[R.obj (op S)] Vec R n σ S :=
    { toFun := w
      map_add' x y := vec_injective hR fun i ↦ by simp only [map_add, hw]
      map_smul' a x := vec_injective hR fun i ↦ by
        simp only [LinearMap.map_smulₛₗ, map_smul, hw, RingHom.id_apply] }
  have hW (i x) : vec (f i) (W x) = val (Λ i) (linearMap (α i).hom (oneTmul (f i) M x)) := hw x i
  have hinj : Function.Injective W := fun x y hxy ↦ hR.eq_of_forall M fun i ↦
    injective_linearMap (α i).hom (val_injective (Λ i) (by rw [← hW, ← hW, hxy]))
  -- A vector lies in the image as soon as its images lie in the `Λ i`.
  have hmem (v) (hv : ∀ i, vec (f i) v ∈ Λ i) : v ∈ LinearMap.range W := by
    choose y hy using fun i ↦ exists_val_eq (hv i)
    obtain ⟨m, hm⟩ := hR.exists_oneTmul_eq M (t := fun i ↦ linearMap (α i).inv (y i))
      fun Y q i j u v' hu hv' ↦ by
        refine restrict_eq α q u v' hu hv' (hα u v' (hu.trans hv'.symm)) ?_
        rw [← linearMap_comp_apply, ← linearMap_comp_apply, Iso.inv_hom_id, Iso.inv_hom_id,
          linearMap_id_apply, linearMap_id_apply, hy, hy, vec_vec _ _ _ hu, vec_vec _ _ _ hv']
    refine ⟨m, vec_injective hR fun i ↦ ?_⟩
    rw [hW, hm, ← linearMap_comp_apply, Iso.inv_hom_id, linearMap_id_apply, hy]
  let e := LinearEquiv.ofInjective W hinj
  refine ⟨⟨LinearMap.range W, Module.Finite.iff_fg.mp (.equiv e), .of_equiv e,
    (Submodule.span_eq_top_iff_forall_exists_smul_mem
      (Submonoid.powers (n : R.obj (op S)))).mpr fun v ↦ ?_⟩, fun i ↦ ?_⟩
  · choose s hs h using fun i ↦ (Submodule.span_eq_top_iff_forall_exists_smul_mem
      (Submonoid.powers (n : R.obj (op (X i))))).mp (Λ i).span_eq_top (vec (f i) v)
    choose m hm using hs
    refine ⟨_, ⟨∑ k, m k, rfl⟩, hmem _ fun k ↦ ?_⟩
    have : vec (f k) ((n : R.obj (op S)) ^ (∑ k, m k) • v) =
        (n : R.obj (op (X k))) ^ (∑ l ∈ Finset.univ.erase k, m l) • s k • vec (f k) v := by
      rw [← hm, smul_smul, ← pow_add, Finset.sum_erase_add _ _ (Finset.mem_univ k),
        LinearMap.map_smulₛₗ, map_pow, map_natCast]
    exact this ▸ SMulMemClass.smul_mem _ (h k)
  · rw [← ProjectiveLattice.toSubmodule_inj, ProjectiveLattice.toSubmodule_awayNatCastBaseChange]
    let J := val (Λ i) ∘ₗ linearMap (α i).hom
    have hJ : LinearMap.range J = (Λ i).toSubmodule := by
      rw [LinearMap.range_comp, LinearMap.range_eq_top.mpr, Submodule.map_top, range_val]
      exact fun y ↦ ⟨linearMap (α i).inv y, by
        rw [← linearMap_comp_apply, Iso.inv_hom_id, linearMap_id_apply]⟩
    have key : LinearMap.range J = Submodule.span (R.obj (op (X i)))
        ((Localization.awayNatCastMap n (R.map (f i).op).hom).compLeft σ ''
          (LinearMap.range W : Set (Vec R n σ S))) := by
      rw [← Submodule.map_top, ← span_range_oneTmul (f i) M, Submodule.map_span]
      congr 1
      ext z
      constructor
      · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
        exact ⟨_, ⟨x, rfl⟩, (vec_apply _ _).symm.trans (hW i x)⟩
      · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
        exact ⟨_, ⟨x, rfl⟩, (hW i x).symm.trans (vec_apply _ _)⟩
    exact key.symm.trans hJ

end TauCeti.finiteProjectiveOver
