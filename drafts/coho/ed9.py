s=open('Stmts3.lean').read()
rep={"## E1: proved in `Tri3.lean`, `Edge3.lean`; E2: proved in `Alg3.lean`":"## Units E1 (`Tri.lean`, `Tri3.lean`, `Edge3.lean`) and E2 (`Alg3.lean`) are proved",
"## E3. Geometry of":"## Unit E4. Geometry of",
"## Cech3. Explicit Čech":"## Unit E3. Explicit Čech",
"## E5. Affine base":"## Unit E6. Affine base",
"## E6. The excision statement for a bundle":"## Unit E5, definitions; `isExcisive_perfection` is unit E7",
"## E7. The long":"## Unit E5, theorems. The long","## E8. Derived":"## Unit E8. Derived"}
for k,v in rep.items():
    assert k in s,k
    s=s.replace(k,v)
s=s.replace("theorem kernelComparison_bijective",'''/-- two ways to `E`: the edge maps are compatible with the restriction from `Z` to `E` -/
theorem cohomologyEdge_resSquare (w : e ≫ f = q ≫ i) (P : Y.Modules) (n : ℕ)
    (x : Cohomology ((pushforward i).obj ((pullback i).obj P)) n) :
    cohomologyMap (squareIso w P).hom n (q.cohomologyPullback _ n (cohomologyEdge i _ n x)) =
      cohomologyEdge e _ n (cohomologyMap
        (((pullbackPushforwardAdjunction f).homEquiv _ _).symm (resSquare w P)) n
          (f.cohomologyPullback _ n x)) := sorry

theorem kernelComparison_bijective''',1)
i=s.index("/-- the triangle on `Y`, with one derived functor -/")
s=s[:i]+'''/-- vanishing of higher direct images passes to abelian sheaves -/
theorem isZero_rightDerived_push (f : X ⟶ Y) (M : X.Modules) (n : ℕ)
    (h : IsZero ((f.higherDirectImage n).obj M)) :
    IsZero (((push f).rightDerived n).obj ((ab X).obj M)) := sorry

/-- the natural transformation of right derived functors induced by `α` -/
def derivedNatTrans {C D : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
    [TauCeti.HasKInjectiveResolutions C] [Category* D] [Abelian D] [HasDerivedCategory D]
    {F G : C ⥤ D} [F.Additive] [G.Additive] (α : F ⟶ G) :
    F.rightDerivedFunctor ⟶ G.rightDerivedFunctor :=
  Functor.whiskerLeft (TauCeti.kInjectiveReplacement C)
    (Functor.whiskerRight (NatTrans.mapHomotopyCategory α (.up ℤ)) Qh)

theorem derivedNatTrans_commShift {C D : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
    [TauCeti.HasKInjectiveResolutions C] [Category* D] [Abelian D] [HasDerivedCategory D]
    {F G : C ⥤ D} [F.Additive] [G.Additive] (α : F ⟶ G) :
    NatTrans.CommShift (derivedNatTrans α) ℤ := sorry

'''+s[i:]
a=s.index("  Functor.whiskerLeft (TauCeti.kInjectiveReplacement (Ab X))"); b=s.index("/-- functoriality of the edge map -/")
s=s[:a]+'''  (derivedNatTrans ((sheafSections (Opens.grothendieckTopology X) AddCommGrpCat.{u}).map
    (homOfLE hV).op)).app ((singleFunctor _ 0).obj ((ab X).obj M))

'''+s[b:]
s=s.replace("\nend AlgebraicGeometry.Scheme.Modules\n",'''

/-- **[BS17, Lemma 4.6 (i)] in `D(Ab)`**: the fibre sequence for an abstract blowup square of
schemes of characteristic `p` and a vector bundle `P` on `Y_perf`; no finiteness hypothesis. -/
theorem excision_perfection (p : ℕ) [Fact p.Prime] (h : IsAbstractBlowupSquare e q f i)
    (hE : (p : Γ(E, ⊤)) = 0) (hX : (p : Γ(X, ⊤)) = 0) (hZ : (p : Γ(Z, ⊤)) = 0)
    (hY : (p : Γ(Y, ⊤)) = 0)
    (w : e.perfection p hE hX ≫ f.perfection p hX hY = q.perfection p hE hZ ≫ i.perfection p hZ hY)
    {P : (Y.perfection p hY).Modules} (hP : Scheme.Modules.isFiniteLocallyFree _ P)
    (V : (Y.perfection p hY).Opens) :
    ∃ δ, Triangle.mk
      (biprod.lift (RΓpullback (f.perfection p hX hY) V P) (RΓpullback (i.perfection p hZ hY) V P))
      (biprod.desc (RΓpullback (e.perfection p hE hX) (f.perfection p hX hY ⁻¹ᵁ V) _)
        (-(RΓpullback (q.perfection p hE hZ) (i.perfection p hZ hY ⁻¹ᵁ V) _ ≫
          RΓres (V' := q.perfection p hE hZ ⁻¹ᵁ i.perfection p hZ hY ⁻¹ᵁ V)
            (V := e.perfection p hE hX ⁻¹ᵁ f.perfection p hX hY ⁻¹ᵁ V)
            (by rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, w]) _ ≫
            RΓmap _ (squareIso w P).hom)))
      δ ∈ distTriang (DerivedCategory AddCommGrpCat.{u}) := sorry

end AlgebraicGeometry.Scheme.Modules
''')
open('Stmts3.lean','w').write(s)
