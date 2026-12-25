module
public import Tri
public import TauCeti.Algebra.Homology.ModelCategory.KInjective.Resolution
public import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.Comp.Basic
public import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.Homology
public import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.TStructure
@[expose] public section

open CategoryTheory Limits DerivedCategory Pretriangulated TauCeti

universe w₁ w₂ v₁ v₂ u₁ u₂
noncomputable section
namespace E1

section Triangle
variable {C : Type u₁} [Category.{v₁} C] [Abelian C] [HasDerivedCategory.{w₁} C]
  [HasKInjectiveResolutions C] [EnoughInjectives C]
  {D : Type u₂} [Category.{v₂} D] [Abelian D] [HasDerivedCategory.{w₂} D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]

/-- `F X ⟶ RF X` in degree zero -/
abbrev η (X : C) : (singleFunctor D 0).obj (F.obj X) ⟶
    F.rightDerivedFunctor.obj ((singleFunctor C 0).obj X) :=
  (F.rightDerivedFunctorSingleUnit 0).app X

variable {P R : D}

/-- first map `P ⟶ RF M ⊞ R` -/
abbrev mvU {M : C} (φ : P ⟶ F.obj M) (r : P ⟶ R) :
    (singleFunctor D 0).obj P ⟶
      F.rightDerivedFunctor.obj ((singleFunctor C 0).obj M) ⊞ (singleFunctor D 0).obj R :=
  biprod.lift ((singleFunctor D 0).map φ ≫ η F M) ((singleFunctor D 0).map r)

/-- second map `RF M ⊞ R ⟶ RF N`, the difference -/
abbrev mvV {M N : C} (g : M ⟶ N) (s : R ⟶ F.obj N) :
    F.rightDerivedFunctor.obj ((singleFunctor C 0).obj M) ⊞ (singleFunctor D 0).obj R ⟶
      F.rightDerivedFunctor.obj ((singleFunctor C 0).obj N) :=
  biprod.desc (F.rightDerivedFunctor.map ((singleFunctor C 0).map g))
    (-((singleFunctor D 0).map s ≫ η F N))

omit [EnoughInjectives C] [PreservesFiniteLimits F] in
lemma η_naturality {M N : C} (g : M ⟶ N) : (singleFunctor D 0).map (F.map g) ≫ η F N =
    η F M ≫ F.rightDerivedFunctor.map ((singleFunctor C 0).map g) :=
  (F.rightDerivedFunctorSingleUnit 0).naturality g

omit [PreservesFiniteLimits F] in
/-- naturality of the connecting map -/
theorem connecting_naturality {M N M' N' : C} {P' R' : D} {g : M ⟶ N} {g' : M' ⟶ N'}
    {φ : P ⟶ F.obj M} {r : P ⟶ R} {s : R ⟶ F.obj N}
    {φ' : P' ⟶ F.obj M'} {r' : P' ⟶ R'} {s' : R' ⟶ F.obj N'}
    {δ : F.rightDerivedFunctor.obj ((singleFunctor C 0).obj N) ⟶ ((singleFunctor D 0).obj P)⟦(1 : ℤ)⟧}
    {δ' : F.rightDerivedFunctor.obj ((singleFunctor C 0).obj N') ⟶
      ((singleFunctor D 0).obj P')⟦(1 : ℤ)⟧}
    (h : Triangle.mk (mvU F φ r) (mvV F g s) δ ∈ distTriang (DerivedCategory D))
    (h' : Triangle.mk (mvU F φ' r') (mvV F g' s') δ' ∈ distTriang (DerivedCategory D))
    (a : P ⟶ P') (m : M ⟶ M') (n : N ⟶ N') (c : R ⟶ R')
    (h₁ : φ ≫ F.map m = a ≫ φ') (h₂ : r ≫ c = a ≫ r') (h₃ : g ≫ n = m ≫ g')
    (h₄ : s ≫ F.map n = c ≫ s') :
    δ ≫ ((singleFunctor D 0).map a)⟦(1 : ℤ)⟧' =
      F.rightDerivedFunctor.map ((singleFunctor C 0).map n) ≫ δ' := by
  refine mor₃_comp_of_subsingleton h h' ⟨fun k k' ↦ ?_⟩ _
    (biprod.map (F.rightDerivedFunctor.map ((singleFunctor C 0).map m)) ((singleFunctor D 0).map c))
    _ ?_ ?_
  · have h0 (k : ((singleFunctor D 0).obj P)⟦(1 : ℤ)⟧ ⟶
        F.rightDerivedFunctor.obj ((singleFunctor C 0).obj N')) : k = 0 := by
      have : (((singleFunctor D 0).obj P)⟦(1 : ℤ)⟧).IsLE (-1) :=
        DerivedCategory.TStructure.t.isLE_shift _ 0 1 (-1) (by lia)
      exact DerivedCategory.TStructure.t.zero k (-1) 0 (by lia)
    exact (h0 k).trans (h0 k').symm
  · change mvU F φ r ≫ _ = (singleFunctor D 0).map a ≫ mvU F φ' r'
    refine biprod.hom_ext _ _ ?_ ?_
    · simp only [Category.assoc, biprod.map_fst, biprod.lift_fst, biprod.lift_fst_assoc]
      rw [← η_naturality, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc, h₁]
    · simp only [Category.assoc, biprod.map_snd, biprod.lift_snd, biprod.lift_snd_assoc]
      rw [← Functor.map_comp, ← Functor.map_comp, h₂]
  · change mvV F g s ≫ _ = _ ≫ mvV F g' s'
    refine biprod.hom_ext' _ _ ?_ ?_
    · simp only [biprod.inl_desc_assoc, biprod.inl_map_assoc, biprod.inl_desc]
      rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, h₃]
    · simp only [biprod.inr_desc_assoc, biprod.inr_map_assoc, biprod.inr_desc,
        Preadditive.neg_comp, Preadditive.comp_neg, Category.assoc]
      rw [← η_naturality, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc, h₄]

lemma isIso_homology_η (X : C) : IsIso ((homologyFunctor D 0).map (η F X)) := by
  have h := F.toRightDerivedZero_app_eq_homologyFunctor_map_rightDerivedFunctorSingleUnit X
  have h1 : IsIso (F.toRightDerivedZero.app X) := inferInstance
  rw [h, isIso_comp_left_iff, isIso_comp_right_iff] at h1
  exact h1

lemma isZero_homology_biprod (A B : DerivedCategory D) (n : ℤ)
    (hA : IsZero ((homologyFunctor D n).obj A)) (hB : IsZero ((homologyFunctor D n).obj B)) :
    IsZero ((homologyFunctor D n).obj (A ⊞ B)) := by
  rw [IsZero.iff_id_eq_zero, ← CategoryTheory.Functor.map_id, ← biprod.total, Functor.map_add, Functor.map_comp,
    Functor.map_comp, hA.eq_of_tgt ((homologyFunctor D n).map biprod.fst) 0,
    hB.eq_of_tgt ((homologyFunctor D n).map biprod.snd) 0]
  simp

lemma isIso_homology_inl (A B : DerivedCategory D) (n : ℤ)
    (hB : IsZero ((homologyFunctor D n).obj B)) :
    IsIso ((homologyFunctor D n).map (biprod.inl : A ⟶ A ⊞ B)) := by
  refine ⟨(homologyFunctor D n).map biprod.fst, by simp [← Functor.map_comp], ?_⟩
  rw [← CategoryTheory.Functor.map_id, ← biprod.total, Functor.map_add,
    Functor.map_comp _ biprod.snd, hB.eq_of_tgt ((homologyFunctor D n).map biprod.snd) 0]
  simp

lemma isIso_homology_biprod_map {A A' B : DerivedCategory D} (f : A ⟶ A') (n : ℤ)
    [IsIso ((homologyFunctor D n).map f)] :
    IsIso ((homologyFunctor D n).map (biprod.map f (𝟙 B))) := by
  let H := homologyFunctor D n
  have := preservesBinaryBiproducts_of_preservesBiproducts H
  have : H.map (biprod.map f (𝟙 B)) ≫ (H.mapBiprod A' B).hom =
      (H.mapBiprod A B).hom ≫ (biprod.mapIso (asIso (H.map f)) (Iso.refl (H.obj B))).hom := by
    refine biprod.hom_ext _ _ ?_ ?_ <;> simp [← Functor.map_comp]
  rw [← isIso_comp_right_iff _ (H.mapBiprod A' B).hom, this]
  infer_instance

omit [PreservesFiniteLimits F] in
lemma isZero_homology_RF (X : C) (n : ℕ) (h : IsZero ((F.rightDerived n).obj X)) :
    IsZero ((homologyFunctor D n).obj (F.rightDerivedFunctor.obj ((singleFunctor C 0).obj X))) :=
  h.of_iso ((F.rightDerivedFunctorHomologyIso n).app X)

theorem existsUnique_distinguished_of_shortExact {S : ShortComplex C} (hS : S.ShortExact)
    {φ : P ⟶ F.obj S.X₂} {r : P ⟶ R} {s : R ⟶ F.obj S.X₃} (sq : IsPullback φ r (F.map S.g) s)
    (hF : ∀ q : ℕ, IsZero ((F.rightDerived (q + 1)).obj S.X₁)) :
    ∃! δ, Triangle.mk (mvU F φ r) (mvV F S.g s) δ ∈ distTriang (DerivedCategory D) := by
  let H (n : ℤ) := homologyFunctor D n
  -- the comparison `F X₂ ⊞ R ⟶ RF X₂ ⊞ R`
  let c : (singleFunctor D 0).obj (F.obj S.X₂ ⊞ R) ⟶
      F.rightDerivedFunctor.obj ((singleFunctor C 0).obj S.X₂) ⊞ (singleFunctor D 0).obj R :=
    biprod.lift ((singleFunctor D 0).map biprod.fst ≫ η F S.X₂) ((singleFunctor D 0).map biprod.snd)
  let l : P ⟶ F.obj S.X₂ ⊞ R := biprod.lift φ r
  let d : F.obj S.X₂ ⊞ R ⟶ F.obj S.X₃ := biprod.desc (F.map S.g) (-s)
  have hu : mvU F φ r = (singleFunctor D 0).map l ≫ c := by
    ext <;> simp [c, l, ← Functor.map_comp, ← Functor.map_comp_assoc]
  have hv : c ≫ mvV F S.g s = (singleFunctor D 0).map d ≫ η F S.X₃ := by
    have : d = biprod.fst ≫ F.map S.g - biprod.snd ≫ s := by
      ext <;> simp [d]
    rw [this, Functor.map_sub, Preadditive.sub_comp, Functor.map_comp_assoc, η_naturality,
      Functor.map_comp_assoc]
    simp [c, sub_eq_add_neg]
  have hc : IsIso ((H 0).map c) := by
    have := preservesBinaryBiproducts_of_preservesBiproducts (singleFunctor D 0)
    have h1 : c = ((singleFunctor D 0).mapBiprod (F.obj S.X₂) R).hom ≫ biprod.map (η F S.X₂) (𝟙 _) := by
      refine biprod.hom_ext _ _ ?_ ?_ <;> simp [c]
    have := isIso_homology_η F S.X₂
    have := isIso_homology_biprod_map (B := (singleFunctor D 0).obj R) (η F S.X₂) 0
    rw [h1, Functor.map_comp]
    infer_instance
  have hη := isIso_homology_η F S.X₃
  have hld : l ≫ d = 0 := by simp [l, d, sq.w]
  have huv : mvU F φ r ≫ mvV F S.g s = 0 := by
    rw [hu, Category.assoc, hv, ← Functor.map_comp_assoc, hld, Functor.map_zero, zero_comp]
  -- the triangle of `RF`
  have hT := F.rightDerivedFunctor.map_distinguished _ (hS.singleTriangle_distinguished)
  have hepi (n : ℕ) : Epi ((H n).map (F.rightDerivedFunctor.map ((singleFunctor C 0).map S.g))) := by
    refine (HomologySequence.epi_homologyMap_mor₂_iff _ hT n (n + 1) rfl).2 ?_
    exact (isZero_homology_RF F S.X₁ (n + 1) (hF n)).eq_of_tgt _ _
  have hmono (n : ℕ) : Mono ((H (n + 1 : ℕ)).map
      (F.rightDerivedFunctor.map ((singleFunctor C 0).map S.g))) := by
    refine (HomologySequence.mono_homologyMap_mor₂_iff _ hT _).2 ?_
    exact (isZero_homology_RF F S.X₁ (n + 1) (hF n)).eq_of_src _ _
  have hB : (F.rightDerivedFunctor.obj ((singleFunctor C 0).obj S.X₂) ⊞
      (singleFunctor D 0).obj R).IsGE 0 := by
    rw [isGE_iff]
    exact fun i hi ↦ isZero_homology_biprod _ _ _ (isZero_of_isGE _ 0 i hi) (isZero_of_isGE _ 0 i hi)
  have hinl : biprod.inl ≫ mvV F S.g s = F.rightDerivedFunctor.map ((singleFunctor C 0).map S.g) := by
    simp
  have hSC : (ShortComplex.mk l d hld).Exact :=
    ShortComplex.exact_of_f_is_kernel _ sq.isLimitKernelFork
  have hml : Mono l := sq.mono_shortComplex'_f
  let e := singleFunctorCompHomologyFunctorIso D 0
  refine existsUnique_distinguished P _ _ huv ?_ ?_ ?_ ?_
  · have : Mono ((singleFunctor D 0 ⋙ H 0).map l) := by
      have h2 : e.hom.app P ≫ l = (singleFunctor D 0 ⋙ H 0).map l ≫ e.hom.app _ :=
        (e.hom.naturality l).symm
      exact mono_of_mono_fac h2.symm
    have h1 : (H 0).map (mvU F φ r) = (singleFunctor D 0 ⋙ H 0).map l ≫ (H 0).map c := by
      rw [hu, Functor.map_comp]; rfl
    rw [h1]
    infer_instance
  · have h1 : ((ShortComplex.mk l d hld).map (singleFunctor D 0 ⋙ H 0)).Exact :=
      ShortComplex.exact_of_iso ((ShortComplex.mk l d hld).mapNatIso e.symm) hSC
    refine ShortComplex.exact_of_iso (S₁ := (ShortComplex.mk l d hld).map (singleFunctor D 0 ⋙ H 0))
      (ShortComplex.isoMk (Iso.refl _) (asIso ((H 0).map c)) (asIso ((H 0).map (η F S.X₃))) ?_ ?_) h1
    · change 𝟙 _ ≫ (H 0).map _ = (H 0).map ((singleFunctor D 0).map l) ≫ (H 0).map c
      rw [Category.id_comp, ← Functor.map_comp, hu]
    · change (H 0).map c ≫ (H 0).map _ = (H 0).map ((singleFunctor D 0).map d) ≫ (H 0).map _
      rw [← Functor.map_comp, hv, Functor.map_comp]
  · have := hepi 0
    exact epi_of_epi_fac ((Functor.map_comp _ _ _).symm.trans (congrArg _ hinl))
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = ((m + 1 : ℕ) : ℤ) := ⟨(n - 1).toNat, by lia⟩
    have := hepi (m + 1)
    have := hmono m
    have h1 : IsIso ((H (m + 1 : ℕ)).map (F.rightDerivedFunctor.map ((singleFunctor C 0).map S.g))) :=
      isIso_of_mono_of_epi _
    have := isIso_homology_inl (F.rightDerivedFunctor.obj ((singleFunctor C 0).obj S.X₂))
      ((singleFunctor D 0).obj R) (m + 1 : ℕ) (isZero_of_isLE _ 0 _ hn)
    rw [← hinl, Functor.map_comp, isIso_comp_left_iff] at h1
    exact h1

end Triangle
end E1
#print axioms E1.connecting_naturality
#print axioms E1.existsUnique_distinguished_of_shortExact
