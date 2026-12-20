# Conditional Cap-15 and Cap-16 Clique-Transversal Bounds for $K_4$-Free Graphs (Erdős Problem #151)

**Version 0.1.0.** [Erdős Problem #151](https://www.erdosproblems.com/151) (Erdős–Gallai–Tuza; `FormalConjectures/ErdosProblems/151.lean`) asks whether every finite simple graph $G$ on $n$ vertices has clique transversal number $\tau(G) \le n - H(n)$, where $\tau(G)$ is the minimum number of vertices meeting every inclusion-maximal clique of size at least $2$, and $H(n)$ is the largest integer $k$ such that every triangle-free graph on $n$ vertices contains an independent set of size $k$. Both the **order-70 case** and the **full Erdős #151 conjecture** remain **open**.

This repository provides a **Lean 4 kernel-verified conditional partial result** (57 Lean modules, 23 out-of-band axiom-audited theorems, standard axioms `propext`, `Classical.choice`, `Quot.sound` only, zero `sorry` / `admit` / `native_decide` / custom axioms) establishing cap-15 and cap-16 clique-transversal bounds for all finite simple **$K_4$-free** graphs, extending the order-71 / cap-14 Lean 4 library of Carlos Ibáñez Sánchez (*Casibus Perplexis*, v4.0.0, Apache-2.0, DOI [`10.5281/zenodo.25332928`](https://doi.org/10.5281/zenodo.25332928)).

## Verified Lean 4 Results (`Core/UpstreamCheck.lean`)

All numerical Ramsey upper bounds are carried explicitly as `Prop` hypotheses in the Lean theorem types using `Comparison.Ramsey n k` (`∀ G : SimpleGraph (Fin n), G.CliqueFree 3 → ∃ s, G.IsNIndepSet k s`, i.e., $R(3, k) \le n$). No numerical Ramsey bound is assumed as an axiom.

1. **Cap 15 for $n \ge 85$ (`OrderBounds.fifteen`):** Under $R(3,5) \le 14$, $R(3,7) \le 23$, $R(3,9) \le 36$, and $R(3,11) \le 50$, every finite simple $K_4$-free graph $G$ on $n \ge 85$ vertices satisfies
   $$\tau(G) \le n - \min(H(n), 15).$$
   If additionally $R(3,15) \le 87$, then $\tau(G) \le n - 15$ for all $n \ge 87$ (`OrderBounds.guaranteeFifteen`).
2. **Cap 16 for $n \ge 97$ (`OrderBounds.sixteen`):** Under $R(3,6) \le 18$, $R(3,8) \le 28$, $R(3,10) \le 42$, and $R(3,12) \le 59$, every finite simple $K_4$-free graph $G$ on $n \ge 97$ vertices satisfies
   $$\tau(G) \le n - \min(H(n), 16).$$
   If additionally $R(3,16) \le 98$, then $\tau(G) \le n - 16$ for all $n \ge 98$ (`OrderBounds.guaranteeSixteen`).
3. **Restricted transfer (`OrderBounds.transfer`):** Under all eight Ramsey hypotheses above and the explicit ceiling guard
   $$(85 \le n \land H(n) \le 15) \lor (97 \le n \land H(n) \le 16),$$
   every finite simple $K_4$-free graph $G$ on $n$ vertices satisfies $\tau(G) \le n - H(n)$.

```lean
theorem OrderBounds.fifteen (r5 : Ramsey 14 5) (r7 : Ramsey 23 7)
    (r9 : Ramsey 36 9) (r11 : Ramsey 50 11)
    (hn : 85 ≤ n) (G : SimpleGraph (Fin n)) (hg : G.CliqueFree 4) :
    G.cliqueTransversalNumber ≤ n - min (Erdos151.H n) 15

theorem OrderBounds.sixteen (r6 : Ramsey 18 6) (r8 : Ramsey 28 8)
    (r10 : Ramsey 42 10) (r12 : Ramsey 59 12)
    (hn : 97 ≤ n) (G : SimpleGraph (Fin n)) (hg : G.CliqueFree 4) :
    G.cliqueTransversalNumber ≤ n - min (Erdos151.H n) 16

theorem OrderBounds.guaranteeFifteen (r5 : Ramsey 14 5) (r7 : Ramsey 23 7)
    (r9 : Ramsey 36 9) (r11 : Ramsey 50 11) (r15 : Ramsey 87 15)
    (hn : 87 ≤ n) (G : SimpleGraph (Fin n)) (hg : G.CliqueFree 4) :
    G.cliqueTransversalNumber ≤ n - 15

theorem OrderBounds.guaranteeSixteen (r6 : Ramsey 18 6) (r8 : Ramsey 28 8)
    (r10 : Ramsey 42 10) (r12 : Ramsey 59 12) (r16 : Ramsey 98 16)
    (hn : 98 ≤ n) (G : SimpleGraph (Fin n)) (hg : G.CliqueFree 4) :
    G.cliqueTransversalNumber ≤ n - 16

theorem OrderBounds.transfer (r5 : Ramsey 14 5) (r6 : Ramsey 18 6)
    (r7 : Ramsey 23 7) (r8 : Ramsey 28 8)
    (r9 : Ramsey 36 9) (r10 : Ramsey 42 10)
    (r11 : Ramsey 50 11) (r12 : Ramsey 59 12)
    (scope : (85 ≤ n ∧ Erdos151.H n ≤ 15) ∨ (97 ≤ n ∧ Erdos151.H n ≤ 16))
    (G : SimpleGraph (Fin n)) (hg : G.CliqueFree 4) :
    G.cliqueTransversalNumber ≤ n - Erdos151.H n
```

Non-vacuity sanity theorems `OrderBounds.nonemptyDomain`, `OrderBounds.zero` ($H(0) = 0$), and `OrderBounds.isolated` ($\tau(\bot) = 0$) are also proved and audited in `Core/UpstreamCheck.lean`.

### Scope Honesty

- **Partial transfer, not a full upstream proof:** Only the definitions `SimpleGraph.cliqueTransversalNumber` (`Core/Clique.lean`) and `Erdos151.H` (`Core/Defs.lean`) are taken from `google-deepmind/formal-conjectures` at commit `ecc6eb8fff91580c0a16ad135adae1d1323b2c35`. `gate.sh` audits the partial implication targets directly and does not request a full upstream conjecture type comparison.
- **Explicit external Ramsey inputs:** The numerical Ramsey upper bounds ($R(3,5) \le 14$ through $R(3,12) \le 59$, plus $R(3,15) \le 87$ and $R(3,16) \le 98$) remain explicit hypotheses rather than formalized theorems.
- **Unformalized non-emptiness of `OrderBounds.transfer`'s ceiling guard:** `OrderBounds.fifteen`, `sixteen`, `guaranteeFifteen`, and `guaranteeSixteen` are non-vacuous across their entire order ranges (conditional on the Ramsey hypotheses). By contrast, `OrderBounds.transfer` requires the guard `(85 ≤ n ∧ Erdos151.H n ≤ 15) ∨ (97 ≤ n ∧ Erdos151.H n ≤ 16)` (which holds if and only if $R(3,16) \ge 86$ or $R(3,17) \ge 98$); non-emptiness of that guard is **not** formalized in this repository.
- **Open problems:** Order $n = 70$, general graphs containing $K_4$, and the full Erdős Problem #151 conjecture remain open.

## Proof Overview

See [`Proof.md`](Proof.md) for the mathematical derivation. In brief:

1. **Free-set / clique-transversal equivalence (`Core/Statement.lean`, `Core/Compare.lean`):** In a $K_4$-free graph, every inclusion-maximal clique of size $\ge 2$ is either a triangle or a *lone edge* (an edge in no triangle), so $\tau(G) = n - \beta(G)$.
2. **Two-vertex marked descent (`Core/PairCore.lean`, `Core/Pick71.lean`, `Core/Reserve71.lean`, `Core/Descent.lean`):** Parametrizing the minimal obstruction and two-block local $C_5$-coloring machinery gives base cases at $t \in \{5, 6\}$ and two-vertex descent steps $|U| \ge \max(R(3,t),\, s + 2t - 12 + m)$, yielding the odd chain $(5,14) \to (7,23) \to (9,36) \to (11,50)$ (up to 3 marks) and the even chain $(6,18) \to (8,28) \to (10,42) \to (12,59)$ (up to 5 locally colorable marks on at most 8 endpoints).
3. **Star deletion, rank/discharging, and 4-spoke cut contradiction (`Core/Range.lean`, `Core/Boost.lean`, `Core/Assembly.lean`, `Core/Stage71.lean`, `Core/New*.lean`, `Core/Alt*.lean`):** Applying the star inequality $|J| + \sigma \le 6$ at $(k, r) = (11, 50)$ with 3 marks ($4k - 9 = 35$ deletions, hence $n \ge 85$) and $(k, r) = (12, 59)$ with 5 marks ($4k - 10 = 38$ deletions, hence $n \ge 97$) transfers the parametrized linear-algebra / discharging / 4-spoke cut contradiction to cap 15 ($n \ge 85$) and cap 16 ($n \ge 97$).

## Prior Work & Attribution (Checked 20 December 2026)

This repository builds directly on and credits:

- **Carlos Ibáñez Sánchez (*Casibus Perplexis*):** *Clique transversals from order 71 in $K_4$-free graphs*, v4.0.0 (17 December 2026), Apache-2.0, DOI [`10.5281/zenodo.25332928`](https://doi.org/10.5281/zenodo.25332928), repository [`Ovidio1988/Erdos-151-Clique-Transversals`](https://github.com/Ovidio1988/Erdos-151-Clique-Transversals) — proves the order-71 / cap-14 bound $\tau(G) \le n - \min(H(n), 14)$ for $K_4$-free graphs under $R(3,6) \le 18$, $R(3,8) \le 28$, $R(3,10) \le 41$. Our Lean files adapt this library under Apache-2.0 with parametrized degree/order bounds, new descent steps, cap-15 and cap-16 assemblies, and Mathlib/`FormalConjectures` comparison modules (see [`NOTICE`](NOTICE)).
- **`google-deepmind/formal-conjectures`** (Apache-2.0, commit `ecc6eb8fff91580c0a16ad135adae1d1323b2c35`): source of `Core/Clique.lean` and the extracted definition `Erdos151.H` in `Core/Defs.lean`.
- **M. Kolodyazhny:** Ramsey Graph Repository record `3-15-73-1` (`graph.g6`), used solely by the standalone Python consistency checkers `check.py` and `crosscheck.py` (never imported by Lean).

A release-day search on 20 December 2026 across GitHub, arXiv, Zenodo, Palomar, `erdosproblemaday.com/problem/151`, and `google-deepmind/formal-conjectures` PRs found no competing public Lean 4 cap-15 or cap-16 proof for Erdős #151. Other public partial efforts on Erdős #151 address smaller vertex orders (such as $n \le 46$, $n \le 52$, $n \le 53$, and $n \le 59$ across GitHub, Zenodo, and `erdosproblemaday.com`), elementary variants (`formal-conjectures` PR #8345 for `sqrt_bound` and `cliqueFree_three`), and general complement characterizations (`formal-conjectures` PR #10443).

## Reproducing Verification

**Toolchain:** Lean `v4.34.1` (`lean-toolchain`), Mathlib at `d13f23b723b8a846827a245b89c10fc7d3f11612` (`lake-manifest.json`), and Python 3.10+ (standard library only).

Run the complete verification pipeline (Python checks, Mathlib cache fetch if needed, Lean build + `leanchecker` kernel replay of all 57 modules + 23-theorem out-of-band axiom audit, and 4/4 negative proof-sensitivity mutation controls):

```sh
bash verify.sh
```

Or run each step individually:

```sh
python3 -O check.py          # deletion budgets, small graphs (n ≤ 5), and graph.g6 check
python3 -O crosscheck.py     # independent complement-graph clique check on graph.g6
lake exe cache get           # fetch prebuilt Mathlib oleans (skip if .lake/packages is pre-staged)
export LEAN_NUM_THREADS=1
bash gate.sh                 # lake build + leanchecker replay + 23-theorem axiom audit
python3 negative.py          # 4/4 mutation controls (Range 85→84, Boost 97→96, Descent +8→+9, UpstreamCheck ≤15→≤16)
```

`check.py` and `crosscheck.py` are standalone finite consistency checks on the arithmetic budgets and the 73-vertex witness `graph.g6` (showing no independent 15-set on 73 vertices, hence $H(70) \le 14$ only); no output from Python is an input to Lean. `negative.py` checks proof sensitivity to tightened thresholds without claiming mathematical falsehood of any strengthened statement.

## License & Citation

Licensed under the **Apache License, Version 2.0** (see [`LICENSE`](LICENSE) and [`NOTICE`](NOTICE)). Citation metadata is provided in [`CITATION.cff`](CITATION.cff), and a draft registry descriptor (for human review) is provided in [`palomar/formalization.yaml`](palomar/formalization.yaml).
