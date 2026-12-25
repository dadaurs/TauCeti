# N1a notes
Plan: files Frobenius/Perfect/Points.lean (perfectPoints, morphisms), PointModule/{Basic,Sections,Pullback,FullyFaithful}.lean.
Quasi-coherence is NOT needed anywhere (sections of PM over opens U glue on affine opens; f.f. as in Sites/Big/FullyFaithful).
Drafts in this folder with same names.
In tree (done): Points, PointModule/Basic, Modules/Sections/AffineGluing, Modules/Pullback/OpenImmersion. Scripts: c.sh X (compile draft), p.sh X (install+build).
Sections.lean draft: proofs done, needs header/docs. Next: Pullback, FullyFaithful (ext lemma through pullback to Spec A + pullback_hom_ext).
Pullback, Sections, RingTheory/Perfect/PointModule/Hom, Sites/Big/Pullback in tree (done). Now FullyFaithful.
DONE: all files in tree, built, linted; axioms ok. CHANGES.md updated.
DEFERRED (edits of existing files, not made): `Scheme.Hom.bijective_pullbackSectionsLE_of_opensRange_eq` could move into Modules/Pullback/Sections.lean and
prove `bijective_pullbackSectionsLE_ι`; `Modules.existsUnique_section_of_isAffineOpen` could move to Modules/Sections.lean, and
`existsUnique_gluing_affineOpens` (Scheme/Opens.lean) has the same proof for the structure sheaf; Sites/Big/Module.lean could absorb Sites/Big/Pullback.lean.
REPAIR round (long lines, reuse, namespaces): fix.py edits copies of the tree files in this folder; install with p.sh in order Points Basic Sections Pullback FullyFaithful.
REPAIR DONE: all findings applied, installed, built, linted (t.lean: linters clean on all nine modules, axioms ok), CHANGES.md updated.
