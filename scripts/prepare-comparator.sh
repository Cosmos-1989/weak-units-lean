#!/usr/bin/env bash
# Bubblewrap on a fresh GitHub-hosted Ubuntu runner.
set -euo pipefail
sudo apt-get update -qq
sudo apt-get install -y -qq bubblewrap
if ! bwrap --unshare-user --ro-bind / / -- true; then
  # Allow just bubblewrap to create its sandbox on the ephemeral runner.
  sudo apparmor_parser -r <<'PROFILE'
abi <abi/4.0>,
include <tunables/global>
profile weak-units-bwrap /usr/bin/bwrap flags=(unconfined) {
  userns,
}
PROFILE
fi
