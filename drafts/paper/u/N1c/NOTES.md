# N1c notes
Design: pointModuleFunctor p Y gets a LaxMonoidal instance = (bigPresheafFunctor LaxMonoidal, new file Sites/Big/Monoidal.lean) ⋙ pushforward.
Generic file CategoryTheory/Monoidal/TensorPow/LaxMonoidalFunctor.lean: comparison (F X)^n ⟶ F(X^n) with naturality, comp, monoidal nat trans, addIso, mulIso.
PointModule/Tensor.lean, TensorPow.lean, ExteriorPower.lean follow. Drafts in this folder.
Drafts: Lax.lean (done), BigTensor.lean (done -> Sites/Big/Tensor.lean), Tensor.lean: LaxMonoidal instance compiles (direct, no big-site instance). run.sh <name> compiles with oleans in o/.
PMTensor.lean (-> RingTheory/Perfect/PointModule/Tensor.lean, elementwise tensor lemmas) done. Tensor.lean math complete (instance, isos, tensorIso, IsMonoidal of pullback iso); needs docs/polish. Next: TensorPow.lean, ExteriorPower.lean.
TensorPow.lean compiles completely (all statements of Stmts83 proven). Next ExteriorPower.lean, then docs/polish/lint, install, CHANGES.md.
BigExt.lean done (-> Sites/Big/ExteriorPower.lean). ExteriorPower.lean in progress
ExteriorPower.lean compiles. Now polishing Tensor.lean (docs), arg orders p E m x a as in Stmts83, install into tree
Installed all 7 files in tree (see git status); remaining: overlong lines, Check.lean/lint/axioms, CHANGES.md
DONE: helper file renamed to RingTheory/Perfect/PointModule/Elementwise.lean; all 7 files in tree, built, linted (lint.lean), Stmts83 derived and axioms ok (Check.lean), CHANGES.md updated.
DEFERRED: TensorPow/MonoidalFunctor.lean: mapTensorPowIso lemmas could be derived from tensorPowComparison; PointModule/Hom.lean could host appAt_comp and isIso_iff_bijective_appAt.
Review repair (LaxMonoidalFunctor: eqToHom lemma removed; Sites/Big/ExteriorPower proof shortened; tensor_hom_ext₃ -> tensor_tensor_hom_ext; ε/μ value lemmas simp; reference fixed): applied in tree by fix.py (do not rerun); check with lint.lean, Check.lean.
Repair DONE: built, lint ok, Check.lean ok.
