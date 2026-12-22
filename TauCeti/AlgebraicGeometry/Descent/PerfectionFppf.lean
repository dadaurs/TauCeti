/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.Sites.Descent.Precoverage
public import TauCeti.AlgebraicGeometry.Descent.FiniteLocallyFreeSheaf.Pseudofunctor
public import TauCeti.AlgebraicGeometry.Frobenius.PerfectionFlat
public import TauCeti.AlgebraicGeometry.Sites.VTopology
public import TauCeti.CategoryTheory.Sites.Descent.CompFunctor

/-!
# Effective descent on the perfection along flat covers

Let `p` be a prime, let `C_p` be the category of quasi-compact quasi-separated schemes over `𝔽_p`
(`AlgebraicGeometry.QCQSCharPScheme`) and let `F` be a pseudofunctor on schemes. Restricting `F`
along the perfection functor `C_p ⥤ Scheme` gives the pseudofunctor
`(QCQSCharPScheme.perfection p).op.toPseudofunctor.comp F` on `C_p`, whose fibre over `U` is the
fibre of `F` over the perfection `U^perf`. For `F` the pseudofunctor of finite locally free
modules this is `U ↦ Vect(U^perf)`.

We show that if `F` is a stack for the fpqc topology, then `U ↦ F(U^perf)` has effective descent
relative to every finite jointly surjective family of flat morphisms of `C_p`. The perfection
functor preserves the fibre products of `C_p`, so descent data for `U ↦ F(U^perf)` relative to a
family are descent data for `F` relative to the family of perfections
(`CategoryTheory.Pseudofunctor.isStackFor_toPseudofunctor_comp_iff`). The perfection of a flat
morphism is flat, the perfections of a jointly surjective family of flat morphisms are jointly
surjective, and every morphism between perfections of objects of `C_p` is quasi-compact. Hence the
perfections of a finite jointly surjective family of flat morphisms form an fpqc covering.

The morphisms are not assumed to be locally of finite presentation: the perfection of such a
morphism is not locally of finite presentation in general, and the argument goes through the
fpqc topology.

The same argument with open immersions in place of flat morphisms shows that `U ↦ F(U^perf)` is
a stack for the Zariski topology of `C_p` as soon as `F` is a Zariski stack.

## Main results

* `AlgebraicGeometry.Scheme.ofArrows_mem_fpqcTopology_of_finite`: a finite jointly surjective
  family of quasi-compact flat morphisms of schemes is an fpqc covering.
* `AlgebraicGeometry.QCQSCharPScheme.ofArrows_perfection_map_mem_fpqcTopology`: the perfections of
  a finite jointly surjective family of flat morphisms of `C_p` form an fpqc covering.
* `AlgebraicGeometry.QCQSCharPScheme.isStackFor_perfection_comp_ofArrows_of_flat`: for an fpqc
  stack `F`, the pseudofunctor `U ↦ F(U^perf)` has effective descent relative to every finite
  jointly surjective family of flat morphisms of `C_p`, and
  `AlgebraicGeometry.QCQSCharPScheme.isStackFor_perfection_comp_of_flat` is the version for a
  presieve containing such a family.
* `AlgebraicGeometry.QCQSCharPScheme.isStackFor_perfection_comp_vectPseudofunctor_ofArrows_of_flat`:
  the case of `U ↦ Vect(U^perf)`.
* `AlgebraicGeometry.QCQSCharPScheme.isStackFor_perfection_comp_bot`,
  `AlgebraicGeometry.QCQSCharPScheme.isStackFor_perfection_comp_ofArrows_sigmaι`: the value of
  `U ↦ F(U^perf)` on the empty scheme is a point, and its value on a finite coproduct is the
  product of its values on the members, both expressed as effective descent.
* `AlgebraicGeometry.QCQSCharPScheme.isStack_perfection_comp_zariskiTopology`: for a Zariski
  stack `F`, the pseudofunctor `U ↦ F(U^perf)` is a stack for the Zariski topology of `C_p`.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Lemma 3.4 (xii) and Theorem 4.1.
-/

public section

universe w v' u' u

open CategoryTheory Limits Opposite TauCeti.AlgebraicGeometry.Descent

namespace AlgebraicGeometry

/-- A finite jointly surjective family of quasi-compact flat morphisms of schemes generates a
covering sieve for the fpqc topology. -/
theorem Scheme.ofArrows_mem_fpqcTopology_of_finite {ι : Type w} [Finite ι] {S : Scheme.{u}}
    {X : ι → Scheme.{u}} (f : ∀ i, X i ⟶ S) [∀ i, Flat (f i)] [∀ i, QuasiCompact (f i)]
    (hs : ∀ y : S, ∃ i, y ∈ Set.range (f i)) :
    Sieve.ofArrows X f ∈ Scheme.fpqcTopology S := by
  let E : PreZeroHypercover.{w} S := ⟨ι, X, f⟩
  have hE : QuasiCompactCover E :=
    ⟨fun {U} hU ↦ .of_finite_of_isSpectralMap (fun i ↦ (f i).isSpectralMap) (fun y _ ↦ hs y)
      U.isOpen hU.isCompact⟩
  rw [Scheme.fpqcTopology_eq_propQCTopology]
  exact Precoverage.generate_mem_toGrothendieck
    ⟨(Scheme.presieve₀_mem_qcPrecoverage_iff (E := E)).2 hE,
      (Scheme.ofArrows_mem_precoverage_iff @Flat).2 ⟨hs, fun i ↦ inferInstance⟩⟩

namespace QCQSCharPScheme

variable {p : ℕ} [Fact p.Prime] {S : QCQSCharPScheme.{u} p}

/-- The perfection of a quasi-compact scheme over `𝔽_p` is quasi-compact. -/
instance (Y : QCQSCharPScheme.{u} p) : CompactSpace ↥((perfection p).obj Y) :=
  QuasiCompact.compactSpace_of_compactSpace (X := Y.obj.perfection p Y.natCast_eq_zero)
    (Y.obj.fromPerfection p Y.natCast_eq_zero)

/-- The perfection of a quasi-separated scheme over `𝔽_p` is quasi-separated. -/
instance (Y : QCQSCharPScheme.{u} p) : QuasiSeparatedSpace ↥((perfection p).obj Y) :=
  quasiSeparatedSpace_of_quasiSeparated (X := Y.obj.perfection p Y.natCast_eq_zero)
    (Y.obj.fromPerfection p Y.natCast_eq_zero)

/-- The perfection functor of `C_p` preserves flat morphisms. -/
instance {X Y : QCQSCharPScheme.{u} p} (f : X ⟶ Y) [Flat f.hom] :
    Flat ((perfection p).map f) :=
  inferInstanceAs (Flat (f.hom.perfection p X.natCast_eq_zero Y.natCast_eq_zero))

/-- The perfection functor of `C_p` preserves open immersions. -/
instance {X Y : QCQSCharPScheme.{u} p} (f : X ⟶ Y) [IsOpenImmersion f.hom] :
    IsOpenImmersion ((perfection p).map f) :=
  inferInstanceAs (IsOpenImmersion (f.hom.perfection p X.natCast_eq_zero Y.natCast_eq_zero))

section

variable {ι : Type w} {X : ι → QCQSCharPScheme.{u} p} {f : ∀ i, X i ⟶ S}

/-- The perfections of a jointly surjective family of flat morphisms of `C_p` are jointly
surjective. -/
theorem exists_mem_range_perfection_map (hf : ∀ i, Flat (f i).hom)
    (hs : ∀ y : S.obj, ∃ i, y ∈ Set.range (f i).hom) (y : ↥((perfection p).obj S)) :
    ∃ i, y ∈ Set.range ((perfection p).map (f i)) :=
  ((IsVSurjective.of_flat hf hs).perfection p (fun i ↦ (X i).natCast_eq_zero)
    S.natCast_eq_zero).exists_mem_range y

variable [Finite ι]

/-- The perfections of a finite jointly surjective family of flat morphisms of `C_p` generate a
covering sieve for the fpqc topology. -/
theorem ofArrows_perfection_map_mem_fpqcTopology (hf : ∀ i, Flat (f i).hom)
    (hs : ∀ y : S.obj, ∃ i, y ∈ Set.range (f i).hom) :
    Sieve.ofArrows _ (fun i ↦ (perfection p).map (f i)) ∈
      Scheme.fpqcTopology ((perfection p).obj S) :=
  Scheme.ofArrows_mem_fpqcTopology_of_finite _ (exists_mem_range_perfection_map hf hs)

/-- The image under the perfection functor of a presieve of `C_p` that contains a finite jointly
surjective family of flat morphisms generates a covering sieve for the fpqc topology. -/
theorem generate_map_perfection_mem_fpqcTopology {R : Presieve S} (hR : ∀ i, R (f i))
    (hf : ∀ i, Flat (f i).hom) (hs : ∀ y : S.obj, ∃ i, y ∈ Set.range (f i).hom) :
    Sieve.generate (R.map (perfection p)) ∈ Scheme.fpqcTopology ((perfection p).obj S) :=
  Scheme.fpqcTopology.superset_covering
    (Sieve.generate_mono fun _ _ ⟨i⟩ ↦ Presieve.map_map (hR i))
    (ofArrows_perfection_map_mem_fpqcTopology hf hs)

end

/-! ### Effective descent along flat covers -/

section IsStackFor

variable (F : Pseudofunctor (LocallyDiscrete Scheme.{u}ᵒᵖ) Cat.{v', u'})
  [F.IsStack Scheme.fpqcTopology]

/-- Let `F` be an fpqc stack on schemes. The pseudofunctor `U ↦ F(U^perf)` on `C_p` has effective
descent relative to every presieve that contains a finite jointly surjective family of flat
morphisms. -/
theorem isStackFor_perfection_comp_of_flat {ι : Type w} [Finite ι]
    {X : ι → QCQSCharPScheme.{u} p} (f : ∀ i, X i ⟶ S) {R : Presieve S} (hR : ∀ i, R (f i))
    (hf : ∀ i, Flat (f i).hom) (hs : ∀ y : S.obj, ∃ i, y ∈ Set.range (f i).hom) :
    ((perfection p).op.toPseudofunctor.comp F).IsStackFor R :=
  (Pseudofunctor.isStackFor_toPseudofunctor_comp_iff (perfection p) F R).2
    (F.isStackFor _ (generate_map_perfection_mem_fpqcTopology hR hf hs))

/-- **Effective descent along fppf covers.** Let `F` be an fpqc stack on schemes. The
pseudofunctor `U ↦ F(U^perf)` on `C_p` has effective descent relative to every finite jointly
surjective family of flat morphisms. No finiteness condition on the morphisms is needed. -/
theorem isStackFor_perfection_comp_ofArrows_of_flat {ι : Type w} [Finite ι]
    {X : ι → QCQSCharPScheme.{u} p} {f : ∀ i, X i ⟶ S} (hf : ∀ i, Flat (f i).hom)
    (hs : ∀ y : S.obj, ∃ i, y ∈ Set.range (f i).hom) :
    ((perfection p).op.toPseudofunctor.comp F).IsStackFor (Presieve.ofArrows X f) :=
  isStackFor_perfection_comp_of_flat F f (fun i ↦ .mk i) hf hs

/-- Let `F` be an fpqc stack on schemes. The pseudofunctor `U ↦ F(U^perf)` on `C_p` has effective
descent relative to a surjective flat morphism. -/
theorem isStackFor_perfection_comp_singleton_of_flat {X : QCQSCharPScheme.{u} p} (f : X ⟶ S)
    [Flat f.hom] [Surjective f.hom] :
    ((perfection p).op.toPseudofunctor.comp F).IsStackFor (Presieve.singleton f) :=
  isStackFor_perfection_comp_of_flat F (fun _ : PUnit.{1} ↦ f) (fun _ ↦ .mk)
    (fun _ ↦ inferInstance) fun y ↦ ⟨⟨⟩, f.hom.surjective y⟩

/-- Let `F` be an fpqc stack on schemes. The pseudofunctor `U ↦ F(U^perf)` on `C_p` has effective
descent relative to the empty family on an object with empty underlying space: its value on such
an object is a point. -/
theorem isStackFor_perfection_comp_bot [IsEmpty S.obj] :
    ((perfection p).op.toPseudofunctor.comp F).IsStackFor (⊥ : Presieve S) :=
  isStackFor_perfection_comp_of_flat F (S := S) (X := fun i : PEmpty.{1} ↦ i.elim)
    (fun i ↦ i.elim) (fun i ↦ i.elim) (fun i ↦ i.elim) fun y ↦ isEmptyElim y

/-- Let `F` be an fpqc stack on schemes. The pseudofunctor `U ↦ F(U^perf)` on `C_p` has effective
descent relative to the inclusions of the members of a finite family into their coproduct: its
value on a finite coproduct is the product of its values on the members. -/
theorem isStackFor_perfection_comp_ofArrows_sigmaι {ι : Type w} [Finite ι]
    (X : ι → QCQSCharPScheme.{u} p) :
    ((perfection p).op.toPseudofunctor.comp F).IsStackFor (Presieve.ofArrows X (sigmaι X)) :=
  isStackFor_perfection_comp_ofArrows_of_flat F (fun _ ↦ inferInstance)
    fun x ↦ ⟨_, (sigmaOpenCover fun i ↦ (X i).obj).covers x⟩

/-- **Effective descent of finite locally free modules on the perfection along fppf covers.** The
pseudofunctor `U ↦ Vect(U^perf)` on `C_p` has effective descent relative to every finite jointly
surjective family of flat morphisms. -/
theorem isStackFor_perfection_comp_vectPseudofunctor_ofArrows_of_flat {ι : Type w} [Finite ι]
    {X : ι → QCQSCharPScheme.{u} p} {f : ∀ i, X i ⟶ S} (hf : ∀ i, Flat (f i).hom)
    (hs : ∀ y : S.obj, ∃ i, y ∈ Set.range (f i).hom) :
    ((perfection p).op.toPseudofunctor.comp vectPseudofunctor).IsStackFor
      (Presieve.ofArrows X f) :=
  isStackFor_perfection_comp_ofArrows_of_flat vectPseudofunctor hf hs

end IsStackFor

/-! ### Zariski descent -/

section Zariski

/-- The image under the perfection functor of a Zariski covering of `C_p` generates a covering
sieve for the Zariski topology of schemes. The covering need not be finite. -/
theorem generate_map_perfection_mem_zariskiTopology {R : Presieve S}
    (hR : R ∈ zariskiPrecoverage p S) :
    Sieve.generate (R.map (perfection p)) ∈ Scheme.zariskiTopology ((perfection p).obj S) := by
  obtain ⟨ι, X, f, rfl⟩ := R.exists_eq_ofArrows
  obtain ⟨hs, ho⟩ := ofArrows_mem_zariskiPrecoverage_iff.1 hR
  rw [Presieve.map_ofArrows]
  exact Precoverage.generate_mem_toGrothendieck
    ((Scheme.ofArrows_mem_precoverage_iff @IsOpenImmersion).2
      ⟨exists_mem_range_perfection_map (fun i ↦ inferInstance) hs, fun i ↦ inferInstance⟩)

variable (F : Pseudofunctor (LocallyDiscrete Scheme.{u}ᵒᵖ) Cat.{v', u'})
  [F.IsStack Scheme.zariskiTopology]

/-- Let `F` be a Zariski stack on schemes. The pseudofunctor `U ↦ F(U^perf)` on `C_p` has
effective descent relative to every Zariski covering of `C_p`. -/
theorem isStackFor_perfection_comp_of_mem_zariskiPrecoverage {R : Presieve S}
    (hR : R ∈ zariskiPrecoverage p S) :
    ((perfection p).op.toPseudofunctor.comp F).IsStackFor R :=
  (Pseudofunctor.isStackFor_toPseudofunctor_comp_iff (perfection p) F R).2
    (F.isStackFor _ (generate_map_perfection_mem_zariskiTopology hR))

/-- Let `F` be a Zariski stack on schemes. The pseudofunctor `U ↦ F(U^perf)` is a stack for the
Zariski topology of `C_p`. -/
instance isStack_perfection_comp_zariskiTopology :
    ((perfection p).op.toPseudofunctor.comp F).IsStack (zariskiTopology p) :=
  .of_precoverage fun _ _ hR ↦ isStackFor_perfection_comp_of_mem_zariskiPrecoverage F hR

end Zariski

end QCQSCharPScheme

end AlgebraicGeometry
