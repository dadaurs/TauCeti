#!/bin/bash
# compile a draft file: build.sh NAME (NAME.lean in draft/); imports of other drafts are renamed
export PATH=$HOME/.elan/bin:$PATH; S=/tmp/claude-0/s/646376591868/scratchpad; U=$S/paper/u/P7c; mkdir -p $U/out
cd /home/user/TauCeti
sed -e 's/TauCeti.RingTheory.Perfect.PointModule.NoetherianCover/P7cNoetherianCover/' \
 -e 's/TauCeti.LinearAlgebra.TensorProduct.Cancel/P7cCancel/' -e 's/TauCeti.RingTheory.Perfect.PointModule.Separation/P7cSeparation/' \
 -e 's/TauCeti.AlgebraicGeometry.Frobenius.Perfect.NoetherianCover/P7cSchemeCover/' $U/draft/$1.lean > $U/out/P7c$1.lean
LP=$(lake env printenv LEAN_PATH)
LEAN_PATH=$LP:$U/out $S/leanslot lake env bash -c "LEAN_PATH=\$LEAN_PATH:$U/out lean -R $U/out -o $U/out/P7c$1.olean -i $U/out/P7c$1.ilean $U/out/P7c$1.lean" 2>&1 | grep -v "NOTE from"
