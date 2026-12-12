#!/usr/bin/env bash
# usage: depcc.sh LeanPool/K5MinorFreeChoosability/Basic.lean — compile a module of the
# planar-list-colouring dependency into its own build dir, from its root
d=/c/lean/ohba_nrw_deps/planar-list-colouring
f=$1; m=${f%.lean}; o=$d/.lake/build/lib/lean/$m
mkdir -p "$(dirname "$o")"
bash /c/lean/palomar-helpers/lean_locked.sh $d lake env lean "$f" -o "$o.olean" -i "$o.ilean"
