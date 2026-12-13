#!/bin/sh
# Check the optimality certificates (library LplCerts) one module at a time.
# Each certificate module needs a few GB of memory while Lean's kernel checks it, and
# `lake build LplCerts` would check them in parallel; building them in turn keeps the peak to one.
# Parts inside a folder (LplCerts/Name/*.lean) are built before the file that imports them.
# Optional argument: only modules whose path starts with it, e.g. LplCerts/Syllogism
set -e
cd "$(dirname "$0")/.."
lake build Lpl
for f in $(ls LplCerts/*/*.lean 2>/dev/null | sort) $(ls LplCerts/*.lean | sort); do
  case "$f" in "${1:-LplCerts}"*) ;; *) continue ;; esac
  m=$(echo "${f%.lean}" | tr / .)
  echo "== $m"
  lake build "$m"
done
