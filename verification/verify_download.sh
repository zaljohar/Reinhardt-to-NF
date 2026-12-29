#!/usr/bin/env bash
# Only replay trusted, pinned bytes. Never execute a script from the download.
set -euo pipefail
export PATH="$(lean --print-prefix)/bin:$PATH" LEAN_ABORT_ON_PANIC=1
download=$(realpath "$1")
sha=$2
python3 verification/check_artifact.py "$download" "$sha"
work=$(mktemp -d)
cp "$download"/{Challenge,Control,Solution,endpoints,safe}.ndjson "$work/"
cp verification/{*.json,exports.sha256} "$work/"
cp "$download/coverage.log" "$work/"
bash verification/replay.sh "$work"
cmp "$work/replay-status.txt" "$download/replay-status.txt"
echo 'Downloaded proof exports passed fresh replay.'
