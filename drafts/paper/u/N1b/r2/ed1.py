f='/tmp/claude-0/s/646376591868/scratchpad/paper/u/N1b/r2/HomGluing.lean'
s=open(f).read()
i=s.index('/-! ### Images of elements under the glued morphism -/')
head=s[:i]
new='''/-! ### Families of maps along which elements descend -/

/-- The family of maps `f k : B ⟶ C k` is a *descent family* for `M` at `y ∈ F(B)`, if elements of
the values of `M` at the points `F(f k) y`, which agree over every perfect ring that receives two of
the `C k` over `B`, come from an element of `M_y`, and if elements of `M` are determined locally for
this family, also after base change along any `g : B ⟶ K`. An example is a finite v-covering family,
if the values of `M` are flat
(`TauCeti.PointModule.IsCartesian.isDescentFamily_of_isVCover`). -/
structure IsDescentFamily (M : PointModule F) (y : F.obj B) {κ : Type*} {C : κ → PerfAlg.{u} p}
    (f : ∀ k, B ⟶ C k) : Prop where
  /-- Compatible elements of the values at the points `z k` come from an element of `M_y`. -/
  exists_restrict_eq {z : ∀ k, F.obj (C k)} (hz : ∀ k, F.map (f k) y = z k)
    (s : ∀ k, M.value (z k))
    (hs : ∀ k l (E : PerfAlg.{u} p) (g₁ : C k ⟶ E) (g₂ : C l ⟶ E) (w : F.obj E)
      (h₁ : F.map g₁ (z k) = w) (h₂ : F.map g₂ (z l) = w), f k ≫ g₁ = f l ≫ g₂ →
        M.restrict g₁ h₁ (s k) = M.restrict g₂ h₂ (s l)) :
    ∃ m : M.value y, ∀ k, M.restrict (f k) (hz k) m = s k
  /-- Elements of `M_z`, for a point `z ∈ F(K)` under `y`, agree if they agree over the perfect
  rings which receive `K` and a member of the family. -/
  eq_of_restrict_eq {K : PerfAlg.{u} p} (g : B ⟶ K) {z : F.obj K} (hz : F.map g y = z)
    {m m' : M.value z}
    (h : ∀ k (L : PerfAlg.{u} p) (s : K ⟶ L) (c : C k ⟶ L) (w : F.obj L) (hw : F.map s z = w),
      g ≫ s = f k ≫ c → M.restrict s hw m = M.restrict s hw m') : m = m'

/-! ### Images of elements under the glued morphism -/

section Glue

variable {ι : Type*} {A : ι → PerfAlg.{u} p} {x : ∀ i, F.obj (A i)}
  {θ : ∀ i, N.value (x i) →ₗ[(A i).obj] M.value (x i)}

variable (θ) in
/-- The element `m` of `M_y` is the image of `n ∈ N_y` under the maps given by base change from the
`θ i`, at all points under `y` which are pullbacks of an `x i`. -/
private def IsImage {B : PerfAlg.{u} p} {y : F.obj B} (n : N.value y) (m : M.value y) : Prop :=
  ∀ (K : PerfAlg.{u} p) (g : B ⟶ K) (z : F.obj K) (hz : F.map g y = z) (i : ι)
    (a : A i ⟶ K) (ha : F.map a (x i) = z) (φ : N.value z →ₗ[K.obj] M.value z),
    (∀ v, φ (N.restrict a ha v) = M.restrict a ha (θ i v)) →
      φ (N.restrict g hz n) = M.restrict g hz m
'''
j=s.index('/-- Images are compatible with addition. -/')
k=s.index('/-! ### v-covering families -/')
mid=s[j:k].replace('intro K hK g','intro K g').replace('intro K _ g','intro K g').replace('(h K hK g','(h K g').replace("(h' K hK g","(h' K g").replace('(h K hK (f','(h K (f')
rest='''/-- A linear map between the values at `z` which extends `θ i` is compatible with the linear maps
between the values at the points under `z` which extend `θ i`. -/
private theorem IsCartesian.map_restrict_eq (hN : N.IsCartesian) {i : ι} (a : A i ⟶ B) (s : B ⟶ C)
    {z : F.obj B} {w : F.obj C} (ha : F.map a (x i) = z) (hw : F.map s z = w)
    (haw : F.map (a ≫ s) (x i) = w) {φ : N.value z →ₗ[B.obj] M.value z}
    (hφ : ∀ v, φ (N.restrict a ha v) = M.restrict a ha (θ i v))
    {ψ : N.value w →ₗ[C.obj] M.value w}
    (hψ : ∀ v, ψ (N.restrict (a ≫ s) haw v) = M.restrict (a ≫ s) haw (θ i v)) (v : N.value z) :
    ψ (N.restrict s hw v) = M.restrict s hw (φ v) := by
  have H : ψ.comp (N.restrictSemilinear s hw) = (M.restrictSemilinear s hw).comp φ :=
    LinearMap.ext_on (hN.span_range_restrict a ha) <| by
      rintro _ ⟨v, rfl⟩
      exact ((congrArg ψ (N.restrict_restrict a s ha hw v)).trans (hψ v)).trans
        ((M.restrict_restrict a s ha hw _).symm.trans (congrArg (M.restrict s hw) (hφ v).symm))
  exact congr($H v)

variable {κ : Type*} {C : κ → PerfAlg.{u} p} {y : F.obj B} {f : ∀ k, B ⟶ C k}
  (hf : M.IsDescentFamily y f)

include hf in
/-- Images are unique, if a descent family consists of pullbacks of the points `x i`. -/
private theorem IsImage.eq (hN : N.IsCartesian)
    (hx : ∀ k, ∃ i, ∃ a : A i ⟶ C k, F.map a (x i) = F.map (f k) y) {n : N.value y}
    {m m' : M.value y} (h : IsImage θ n m) (h' : IsImage θ n m') : m = m' := by
  refine hf.eq_of_restrict_eq (𝟙 B) (by simp) fun k L s c w hw e ↦ ?_
  obtain ⟨i, a, ha⟩ := hx k
  have ha' : F.map (a ≫ c) (x i) = w := by
    rw [← hw, ← Category.id_comp s, e, F.map_comp_apply, F.map_comp_apply, ha]
  obtain ⟨φ, hφ, -⟩ := hN.existsUnique_linearMap_restrict (a ≫ c) ha' (θ i)
  exact (h L s w hw i _ ha' φ hφ).symm.trans (h' L s w hw i _ ha' φ hφ)

include hf in
/-- Being the image can be checked on a descent family. -/
private theorem IsImage.of_restrict (hN : N.IsCartesian) {n : N.value y} {m : M.value y}
    (h : ∀ k, IsImage (y := F.map (f k) y) θ (N.restrict (f k) rfl n) (M.restrict (f k) rfl m)) :
    IsImage θ n m := by
  intro K g z hz i a ha φ hφ
  refine hf.eq_of_restrict_eq g hz fun k L s c w hw e ↦ ?_
  have haw : F.map (a ≫ s) (x i) = w := by rw [F.map_comp_apply, ha, hw]
  obtain ⟨ψ, hψ, -⟩ := hN.existsUnique_linearMap_restrict (a ≫ s) haw (θ i)
  refine (hN.map_restrict_eq a s ha hw haw hφ hψ _).symm.trans ?_
  have hcw : F.map c (F.map (f k) y) = w := by
    rw [← F.map_comp_apply, ← e, F.map_comp_apply, hz, hw]
  have hn {P : PointModule F} (v : P.value y) :
      (P.restrict s hw (P.restrict g hz v) : P.value w) =
        P.restrict c hcw (P.restrict (f k) rfl v) :=
    (P.restrict_restrict_of_comp_eq rfl hz hw (by simp [hz, hw]) v).trans
      (P.restrict_restrict_of_comp_eq e.symm rfl hcw (by simp [hz, hw]) v).symm
  rw [hn, hn]
  exact h k L c w _ i (a ≫ s) haw ψ hψ

omit κ C y f hf in
/-- Images exist at all points, if each `θ i` sends elements to their images and every point has a
descent family consisting of pullbacks of the points `x i`. -/
private theorem exists_isImage (hN : N.IsCartesian)
    (hx : ∀ ⦃B : PerfAlg.{u} p⦄ (y : F.obj B), ∃ (κ : Type w) (C : κ → PerfAlg.{u} p)
      (f : ∀ k, B ⟶ C k), M.IsDescentFamily y f ∧
        ∀ k, ∃ i, ∃ a : A i ⟶ C k, F.map a (x i) = F.map (f k) y)
    (hθ : ∀ i v, IsImage θ v (θ i v)) {y : F.obj B} (n : N.value y) : ∃ m, IsImage θ n m := by
  obtain ⟨κ, C, f, hf, hC⟩ := hx y
  have H (k : κ) : ∃ m, IsImage (y := F.map (f k) y) θ (N.restrict (f k) rfl n) m := by
    obtain ⟨i, a, ha⟩ := hC k
    exact exists_isImage_of_map_eq hN hθ a ha _
  choose s hs using H
  -- The images over the members of the family are compatible, because images are unique.
  obtain ⟨m, hm⟩ := hf.exists_restrict_eq (fun _ ↦ rfl) s fun k l E g₁ g₂ w h₁ h₂ e ↦ by
    obtain ⟨κ', C', f', hf', hC'⟩ := hx w
    have hk := (hs k).restrict g₁ h₁
    have hl := (hs l).restrict g₂ h₂
    have hw : F.map (f k ≫ g₁) y = w := by rw [F.map_comp_apply, h₁]
    rw [N.restrict_restrict_of_comp_eq rfl rfl _ hw] at hk
    rw [N.restrict_restrict_of_comp_eq e.symm rfl _ hw] at hl
    exact hk.eq hf' hN hC' hl
  exact ⟨m, .of_restrict hf hN fun k ↦ hm k ▸ hs k⟩

omit κ C y f hf in
/-- Morphisms from a Cartesian module to `M` agree if they agree at points `x i`, whose pullbacks
contain a descent family for `M` at every point. -/
private theorem IsCartesian.hom_ext_of_isDescentFamily (hN : N.IsCartesian)
    (hx : ∀ ⦃B : PerfAlg.{u} p⦄ (y : F.obj B), ∃ (κ : Type w) (C : κ → PerfAlg.{u} p)
      (f : ∀ k, B ⟶ C k), M.IsDescentFamily y f ∧
        ∀ k, ∃ i, ∃ a : A i ⟶ C k, F.map a (x i) = F.map (f k) y)
    {φ ψ : N ⟶ M} (h : ∀ i v, appAt φ (x i) v = appAt ψ (x i) v) : φ = ψ :=
  hom_ext fun _ y n ↦ by
    obtain ⟨κ, C, f, hf, hC⟩ := hx y
    exact (isImage_appAt (θ := fun i ↦ (appAt ψ (x i)).hom) hN φ h n).eq hf hN hC
      (isImage_appAt hN ψ (fun _ _ ↦ rfl) n)

omit κ C y f hf in
/-- **Morphisms from Cartesian modules glue along descent families.** Let `N` be a Cartesian module
on `F`, let `M` be a module on `F`, and let `x i` be points of `F` such that every point has a
descent family for `M` consisting of pullbacks of the points `x i`. Linear maps
`θ i : N_{x i} → M_{x i}` are the components of a unique morphism `N ⟶ M`, if their base changes
agree wherever the pullbacks of two of the points coincide. The condition says that a linear map
which extends `θ i` also extends `θ j`; there is a unique extension of `θ i`
(`TauCeti.PointModule.IsCartesian.existsUnique_linearMap_restrict`). -/
theorem IsCartesian.existsUnique_hom_of_isDescentFamily (hN : N.IsCartesian)
    (hx : ∀ ⦃B : PerfAlg.{u} p⦄ (y : F.obj B), ∃ (κ : Type w) (C : κ → PerfAlg.{u} p)
      (f : ∀ k, B ⟶ C k), M.IsDescentFamily y f ∧
        ∀ k, ∃ i, ∃ a : A i ⟶ C k, F.map a (x i) = F.map (f k) y)
    (θ : ∀ i, N.value (x i) →ₗ[(A i).obj] M.value (x i))
    (hθ : ∀ (i j : ι) (K : PerfAlg.{u} p) (a : A i ⟶ K) (b : A j ⟶ K)
      (z : F.obj K) (ha : F.map a (x i) = z) (hb : F.map b (x j) = z)
      (φ : N.value z →ₗ[K.obj] M.value z),
      (∀ v, φ (N.restrict a ha v) = M.restrict a ha (θ i v)) →
        ∀ v, φ (N.restrict b hb v) = M.restrict b hb (θ j v)) :
    ∃! φ : N ⟶ M, ∀ i v, appAt φ (x i) v = θ i v := by
  have hθ' (i : ι) (v : N.value (x i)) : IsImage θ v (θ i v) :=
    fun K g z hz j a ha φ hφ ↦ hθ j i K a g z ha hz φ hφ v
  have heq {B : PerfAlg.{u} p} {y : F.obj B} {n : N.value y} {m m' : M.value y}
      (h : IsImage θ n m) (h' : IsImage θ n m') : m = m' := by
    obtain ⟨κ, C, f, hf, hC⟩ := hx y
    exact h.eq hf hN hC h'
  choose l hl using fun (B : PerfAlg.{u} p) (y : F.obj B) (n : N.value y) ↦
    exists_isImage hN hx hθ' n
  refine existsUnique_of_exists_of_unique
    ⟨homMk (fun B y ↦ { toFun := l B y, map_add' := ?_, map_smul' := ?_ }) ?_, ?_⟩
    fun φ ψ hφ hψ ↦ hN.hom_ext_of_isDescentFamily hx fun i v ↦ (hφ i v).trans (hψ i v).symm
  · exact fun n n' ↦ heq (hl B y (n + n')) ((hl B y n).add (hl B y n'))
  · exact fun r n ↦ heq (hl B y (r • n)) ((hl B y n).smul r)
  · exact fun B C f y w h n ↦ heq (hl C w _) ((hl B y n).restrict f h)
  · exact fun i v ↦ (appAt_homMk _ _ _ _).trans (heq (hl _ _ v) (hθ' i v))

/-! ### v-covering families -/

omit κ C y f hf in
/-- The points `x i ∈ F(A i)` cover `F` for the v-topology: every point `y ∈ F(B)` is v-locally a
pullback of one of them, that is, there is a finite family of maps `f k : B ⟶ C k` which is jointly
a v-cover, such that `F(f k) y` is the image of some `x i` under a map `A i ⟶ C k`. -/
def IsVCovering {ι : Type*} {A : ι → PerfAlg.{u} p} (x : ∀ i, F.obj (A i)) : Prop :=
  ∀ ⦃B : PerfAlg.{u} p⦄ (y : F.obj B), ∃ (κ : Type) (_ : Finite κ) (C : κ → PerfAlg.{u} p)
    (f : ∀ k, B ⟶ C k), (RingHom.pi fun k ↦ (f k).hom.hom).IsVCover ∧
      ∀ k, ∃ i, ∃ a : A i ⟶ C k, F.map a (x i) = F.map (f k) y

omit κ C y f hf in
/-- Unfolds `TauCeti.PointModule.IsVCovering`. -/
theorem isVCovering_iff : IsVCovering x ↔
    ∀ ⦃B : PerfAlg.{u} p⦄ (y : F.obj B), ∃ (κ : Type) (_ : Finite κ) (C : κ → PerfAlg.{u} p)
      (f : ∀ k, B ⟶ C k), (RingHom.pi fun k ↦ (f k).hom.hom).IsVCover ∧
        ∀ k, ∃ i, ∃ a : A i ⟶ C k, F.map a (x i) = F.map (f k) y :=
  Iff.rfl

variable [Fact p.Prime]
  [hflat : ∀ (A : PerfAlg.{u} p) (x : F.obj A), Module.Flat A.obj (M.value x)]

omit κ C y f hf in
/-- A finite family of maps of perfect rings which is jointly a v-cover is a descent family for every
Cartesian module with flat values. -/
theorem IsCartesian.isDescentFamily_of_isVCover (hM : M.IsCartesian) (y : F.obj B) {κ : Type}
    [Finite κ] {C : κ → PerfAlg.{u} p} (f : ∀ k, B ⟶ C k)
    (hf : (RingHom.pi fun k ↦ (f k).hom.hom).IsVCover) : M.IsDescentFamily y f where
  exists_restrict_eq {z} hz s hs := by
    obtain rfl : z = fun k ↦ F.map (f k) y := funext fun k ↦ (hz k).symm
    exact (hM.existsUnique_restrict_eq y f hf s fun k l E g₁ g₂ h ↦
      hs k l E g₁ g₂ _ _ _ h).exists
  eq_of_restrict_eq {K} g z hz m m' H := by
    let := g.hom.hom.toAlgebra
    let (k : κ) : Algebra B.obj (C k).obj := (f k).hom.hom.toAlgebra
    -- The rings `K ⊗[B] C k` form a v-covering family of `K`.
    let D (k : κ) : PerfAlg.{u} p := ⟨.of (K.obj ⊗[B.obj] (C k).obj),
      B.property.tensorProduct K.property (C k).property⟩
    let d (k : κ) : K ⟶ D k := ObjectProperty.homMk (CommRingCat.ofHom
      (algebraMap K.obj (K.obj ⊗[B.obj] (C k).obj)))
    let c (k : κ) : C k ⟶ D k := ObjectProperty.homMk (CommRingCat.ofHom
      (Algebra.TensorProduct.includeRight : (C k).obj →ₐ[B.obj] K.obj ⊗[B.obj] _).toRingHom)
    have hc (k : κ) : g ≫ d k = f k ≫ c k := by
      ext b
      exact ((Algebra.TensorProduct.includeRight : (C k).obj →ₐ[B.obj]
        K.obj ⊗[B.obj] (C k).obj).commutes b).symm
    have hd : (RingHom.pi fun k ↦ (d k).hom.hom).IsVCover := by
      refine (RingHom.isVCover_iff_forall_hasValuativeLift _).mpr fun V _ _ _ φ ↦ ?_
      obtain ⟨k, hk⟩ := RingHom.hasValuativeLift_pi_iff.mp
        ((RingHom.isVCover_iff_forall_hasValuativeLift _).mp hf V (φ.comp g.hom.hom))
      exact RingHom.hasValuativeLift_pi_iff.mpr ⟨k, hk.tensorProduct⟩
    refine (hM.existsUnique_restrict_eq z d hd (fun k ↦ M.restrict (d k) rfl m') ?_).unique
      (fun k ↦ H k (D k) (d k) (c k) _ rfl (hc k)) fun k ↦ rfl
    intro k l E g₁ g₂ h
    exact (M.restrict_restrict_of_comp_eq rfl rfl _ (by simp) m').trans
      (M.restrict_restrict_of_comp_eq h.symm rfl _ (by simp) m').symm

variable (hx : IsVCovering x)

omit κ C y f hf in
include hx in
/-- Every point has a descent family consisting of pullbacks of a v-covering family of points. -/
private theorem IsVCovering.exists_isDescentFamily (hM : M.IsCartesian) (y : F.obj B) :
    ∃ (κ : Type) (C : κ → PerfAlg.{u} p) (f : ∀ k, B ⟶ C k), M.IsDescentFamily y f ∧
      ∀ k, ∃ i, ∃ a : A i ⟶ C k, F.map a (x i) = F.map (f k) y := by
  obtain ⟨κ, _, C, f, hf, hC⟩ := hx y
  exact ⟨κ, C, f, hM.isDescentFamily_of_isVCover y f hf, hC⟩

omit κ C y f hf in
include hx in
/-- Morphisms of Cartesian modules with flat target agree if they agree at the members of a
v-covering family of points. -/
theorem IsCartesian.hom_ext_of_isVCovering (hN : N.IsCartesian) (hM : M.IsCartesian)
    {φ ψ : N ⟶ M} (h : ∀ i v, appAt φ (x i) v = appAt ψ (x i) v) : φ = ψ :=
  hN.hom_ext_of_isDescentFamily (fun _ ↦ hx.exists_isDescentFamily hM) h

omit κ C y f hf in
include hx in
/-- **Morphisms of Cartesian modules glue along v-covering families of points.** Let `N` and `M` be
Cartesian modules on `F`, such that the values of `M` are flat, and let `x i` be a v-covering family
of points of `F`. Linear maps `θ i : N_{x i} → M_{x i}` are the components of a unique morphism
`N ⟶ M`, if their base changes agree over every perfect field over which the pullbacks of two of the
points coincide. -/
theorem IsCartesian.existsUnique_hom_of_isVCovering (hN : N.IsCartesian) (hM : M.IsCartesian)
    (θ : ∀ i, N.value (x i) →ₗ[(A i).obj] M.value (x i))
    (hθ : ∀ (i j : ι) (K : PerfAlg.{u} p) (_ : IsField K.obj) (a : A i ⟶ K) (b : A j ⟶ K)
      (z : F.obj K) (ha : F.map a (x i) = z) (hb : F.map b (x j) = z)
      (φ : N.value z →ₗ[K.obj] M.value z),
      (∀ v, φ (N.restrict a ha v) = M.restrict a ha (θ i v)) →
        ∀ v, φ (N.restrict b hb v) = M.restrict b hb (θ j v)) :
    ∃! φ : N ⟶ M, ∀ i v, appAt φ (x i) v = θ i v := by
  refine hN.existsUnique_hom_of_isDescentFamily (fun _ ↦ hx.exists_isDescentFamily hM) θ
    fun i j K a b z ha hb φ hφ v ↦ hM.eq_of_forall_isField fun L hL s ↦ ?_
  -- Perfect fields detect the elements of `M_z`, so the condition over `K` follows from the fields.
  have haw : F.map (a ≫ s) (x i) = F.map s z := by rw [F.map_comp_apply, ha]
  have hbw : F.map (b ≫ s) (x j) = F.map s z := by rw [F.map_comp_apply, hb]
  obtain ⟨ψ, hψ, -⟩ := hN.existsUnique_linearMap_restrict (a ≫ s) haw (θ i)
  refine (hN.map_restrict_eq a s ha rfl haw hφ hψ _).symm.trans ?_
  exact (congrArg ψ (N.restrict_restrict b s hb rfl v)).trans
    ((hθ i j L hL (a ≫ s) (b ≫ s) _ haw hbw ψ hψ v).trans (M.restrict_restrict b s hb rfl _).symm)

end Glue

end TauCeti.PointModule
'''
s=head+new+'\n'+mid+rest
s=s.replace('universe u\n','universe w u\n',1)
import re
s=re.sub(r'omit κ C y f hf in\n','',s)
open(f,'w').write(s)
