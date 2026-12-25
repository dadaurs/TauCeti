#!/bin/bash
# build.sh NAME : compile draft/NAME.lean (imports of the other drafts are renamed to G3NAME); oleans in out/
export PATH=$HOME/.elan/bin:$PATH; S=/tmp/claude-0/s/646376591868/scratchpad; U=$S/paper/u/G3
cd /home/user/TauCeti
sed -e 's/TauCeti.Algebra.Module.LinearMap.Semilinear.Surjective/G3Surjective/' \
 -e 's/TauCeti.Algebra.Module.ProjectiveLattice.DemazureChain.Snoc/G3Snoc/' \
 -e 's/TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Resolution.Truncation/G3Truncation/' \
 -e 's/TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Resolution.Projective/G3Projective/' \
 -e 's/TauCeti.AlgebraicGeometry.Frobenius.Perfect.PointModule.InvertibleSheaf/G3InvertibleSheaf/' $U/draft/$1.lean > $U/out/G3$1.lean
$S/leanslot lake env bash -c "LEAN_PATH=\$LEAN_PATH:$U/out lean -R $U/out -o $U/out/G3$1.olean -i $U/out/G3$1.ilean $U/out/G3$1.lean" 2>&1 | grep -v "NOTE from"
