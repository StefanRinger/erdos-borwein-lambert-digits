#!/usr/bin/env bash
# Build the public root, check freshness, and capture source/axiom evidence.
set -euo pipefail
task_root="$(cd "$(dirname "$0")/.." && pwd -P)"
cd "$task_root"
mkdir -p .local-verification
task_report="$(mktemp -d .local-verification/paper-build-XXXXXXXX)"
printf "Build report: %s\n" "$task_report"
date -u +%Y-%m-%dT%H:%M:%SZ > "$task_report/started_utc.txt"
lake exe cache get > "$task_report/cache.txt" 2>&1
python3 scripts/core-source-manifest.py --entry LambertDigits --entry LambertDigits.PaperAudit > "$task_report/source_before.json"
python3 scripts/core-trust-scan.py --entry LambertDigits --entry LambertDigits.PaperAudit > "$task_report/trust_before.json"
set +e
lake build > "$task_report/build.txt" 2>&1
task_exit=$?
set -e
printf "%s\n" "$task_exit" > "$task_report/build_exit.txt"
if [ "$task_exit" -ne 0 ]; then tail -100 "$task_report/build.txt"; exit "$task_exit"; fi
lake --log-level=error build --no-build > "$task_report/freshness.txt" 2>&1
python3 scripts/core-source-manifest.py --entry LambertDigits --entry LambertDigits.PaperAudit > "$task_report/source_after.json"
cmp "$task_report/source_before.json" "$task_report/source_after.json"
date -u +%Y-%m-%dT%H:%M:%SZ > "$task_report/finished_utc.txt"
python3 scripts/audit-paper-build.py "$task_report" --output "$task_report/audit"
tail -5 "$task_report/build.txt"
printf "PASS: complete build, freshness, unchanged inventory and axiom audit. See %s\n" "$task_report"
