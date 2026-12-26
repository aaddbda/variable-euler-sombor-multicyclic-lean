#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export SOURCE_DATE_EPOCH=1798243200
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
mkdir "$tmp"/{bib,final}
cp Minimum.tex Upper.tex sources.bib "$tmp/bib/"
cp Upper.tex "$tmp/final/"
if ! (cd "$tmp/bib" && tectonic "$@" --keep-intermediates --reruns 1 Minimum.tex) >"$tmp/pass1" 2>&1; then
    cat "$tmp/pass1"
    exit 1
fi
test -s "$tmp/bib/Minimum.bbl"
cp "$tmp/bib/Minimum.bbl" "$tmp/final/References.tex"
sed 's/\\bibliographystyle{plain}\\bibliography{sources}/\\input{References}/' Minimum.tex >"$tmp/final/Minimum.tex"
(cd "$tmp/final" && tectonic "$@" --keep-intermediates --keep-logs Minimum.tex)
test -s "$tmp/final/Minimum.log"
if grep -Ei 'Overfull|Underfull|Warning:|undefined references|undefined citations|^!' "$tmp/final/Minimum.log"; then
    echo "Unresolved typesetting warning" >&2
    exit 1
fi
cp "$tmp/final/Minimum.pdf" .
echo "PDF rebuilt, no final TeX warnings or overfull boxes."
