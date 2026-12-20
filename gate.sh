#!/bin/bash
set -eu
cd "$(dirname "$0")"
export LEAN_NUM_THREADS=1
export PYTHONDONTWRITEBYTECODE=1
export GIT_OPTIONAL_LOCKS=0
python3 "${SWARM_TOOLS:-tools}/lean_gate.py" --root "$PWD" \
  --module Core.Descent --module Core.Range --module Core.Boost \
  --module Core.Compare --module Core.UpstreamCheck --module Solution \
  --theorem Th14.Stage71.descend --theorem Th14.Stage71.smallBlocks \
  --theorem Th14.Stage71.blockStep --theorem Th14.Stage71.markedStep \
  --theorem Th14.Stage71.fiveStep --theorem Th14.Stage71.boostRange \
  --theorem Th14.starRange --theorem Th14.markedEleven \
  --theorem Th14.Stage71.selectTwelve \
  --theorem Th14.freeFifteen --theorem Th14.Stage71.sixteen97 \
  --theorem Comparison.ramsey_iff --theorem Comparison.H_eq \
  --theorem Comparison.H_attained --theorem Comparison.complement \
  --theorem OrderBounds.fifteen --theorem OrderBounds.sixteen \
  --theorem OrderBounds.guaranteeFifteen --theorem OrderBounds.guaranteeSixteen \
  --theorem OrderBounds.transfer --theorem OrderBounds.nonemptyDomain \
  --theorem OrderBounds.zero --theorem OrderBounds.isolated \
  --theorem Erdos151.fifteen --theorem Erdos151.sixteen \
  --theorem Erdos151.guaranteeFifteen --theorem Erdos151.guaranteeSixteen \
  --theorem Erdos151.transfer
