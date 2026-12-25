# R2 plan
Files: (a) RingTheory/Perfect/PointModule/Descent.lean: DescentDatum η M (α bundled), IsVLocallySurjective, D(x) = compatible families
over all lifts (C,g:A->C,y in F C over x), glue N from "local models" of all x (κ,B,f,y,N on coyoneda A, χ).
(b) AlgebraicGeometry/Frobenius/Perfect/PointModule/PullHom.lean: morphisms u^*E->v^*E' = natural families of linear maps on values,
φ ↦ (pullHom φ z).app ⊤ (then pullHom_pullHom gives cocycles for free).
(c) AlgebraicGeometry/Descent/Perfection/PointModule.lean: local model from isStack (comp pseudofunctor on PerfectQCQSScheme), main thm.
STATUS: Datum.lean (= part a) compiles (draft docs). Next: PullHom.lean (part b), then local model from the stack (part c).
Scratch build: c.sh Name [-o] compiles src/R2x/Name.lean (-o writes lib/ olean). Datum, PullHom compile. Main.lean = part c (Transition, sheafHom done;
next: DescentData for comp pseudofunctor, essSurj, local model). Gotchas: private structures must not occur in `variable`; use `by rw..; exact` for modulesPullHom lemmas (term proofs time out).
exists_sheaf (descent of sheaves via compFunctor + IsVSurjective.isEquivalence_toDescentData_vectPseudofunctor) compiles in Main. (P.isStack route: kernel timeout.) Next exists_pointModule, then LocalModel.
exists_pointModule compiles (ok/Main.lean); kernel 30s in one decl, to be optimised
Main refactored to plain schemes (fast except 2 decls: exists_sheaf 14s, hom_pointModuleValue 7s)
ok/Main.lean: all fast now (kernel slowness came from h.symm vs CommSq.w.symm inside DescentData.hom args: use CommSq arguments). exists_pointModule done.
Left: LocalModel from it (iso ψ_k = θ_k ≫ i_k), main theorem, then docs/split/names/tree.
exists_descended done; left LocalModel + main theorem
ALL PROVED (ok/*.lean, no sorry). Remaining: polish (docs, names, split), put into tree, CHANGES.md
Polished: BaseChange, AffV (Morphisms/Affine/VSurjective.lean), MPH (Descent/QuasicoherentSheaf/ModulesPullHom.lean), PullHom in src/R2x. Next Desc.lean (from Datum), Final.lean (from Main) with docs
Restructure: sheaf-level descent split off to Glu.lean -> Descent/Perfection/VStack/Gluing.lean (gluing morphisms over perfect qcqs T only);
Final.lean -> Descent/Perfection/PointModule.lean. Desc.lean -> RingTheory/Perfect/PointModule/DescentDatum.lean. BaseChange -> RingTheory/RingHom/VCover/BaseChange.lean
Final.lean: GluingData part done incl. exists_pullback_iso; remaining: local solutions + main theorem (port from ok/Main.lean)
Final.lean complete. Next: drop CompactSpace S, long lines, lint, install into tree, axioms check, CHANGES.md
INSTALLED in tree (7 files); build + axioms + lint next
