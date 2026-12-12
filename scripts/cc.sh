#!/usr/bin/env bash
# usage: cc.sh OhbaNRW/Foo.lean — compile one module into the build dir (no lake build)
f=$1; m=${f%.lean}; o=/c/lean/ohba_nrw/.lake/build/lib/lean/$m
mkdir -p "$(dirname "$o")"
bash /c/lean/palomar-helpers/lean_locked.sh /c/lean/ohba_nrw lake env lean "$f" -o "$o.olean" -i "$o.ilean"
