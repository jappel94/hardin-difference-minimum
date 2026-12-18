#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 verify.py | diff -u expected.txt -
python3 audit.py
lake build
{ lake env lean Audit.lean; lake env lean Recurrence.lean; } | diff -u axioms.txt -
