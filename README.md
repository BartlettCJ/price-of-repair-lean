# The Price of Repair: the Lean 4 proofs

[![Build](https://github.com/BartlettCJ/price-of-repair-lean/actions/workflows/build.yml/badge.svg)](https://github.com/BartlettCJ/price-of-repair-lean/actions/workflows/build.yml)

This repository is the formal proof that accompanies the paper

> Chris Bartlett, *The Price of Repair: Exact Capacity of Reversible Memories under Repeated Faults*, working paper, version 1.025, 14 December 2026.
> DOI [10.5281/zenodo.25148860](https://doi.org/10.5281/zenodo.25148860).

Eighteen of the paper's twenty-one numbered results are proved here, fifteen as stated and three in an equivalent form; the other three have written proofs in the paper. The files are the `lean/` folder of the archive on the paper's Zenodo record. This README is the
archive's own, with this preface and the section on building from this repository added.

Lean 4.19.0 · mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b` · 14 December 2026

This project proves in Lean 4 eighteen of the twenty-one numbered results of *The Price of Repair: Exact Capacity of
Reversible Memories under Repeated Faults*, fifteen as stated and three in an equivalent form. The other three have
written proofs in the paper. [PaperProofs.lean](PaperProofs.lean) imports the whole project and prints the statement
and axiom dependencies of each declaration below.

| Result | Lean declaration | Relation to the paper |
|---|---|---|
| Theorem 1.1 | `Repair.paper_exact_capacity` | As stated, with one circuit and one fixed boundary reader per width |
| Corollary 1.2 | `Repair.least_positive_limit_budget` | As stated |
| Lemma 1.3 | `Repair.stores_iff_readable` | As stated |
| Lemma 2.1 | `Repair.Stores.common_support_bound` | As stated |
| Lemma 2.2 | `Repair.eventually_minNeighbourhood_ratio` | As stated, the error uniform over the size range |
| Proposition 2.3 | `Repair.first_cut_limsup` | As stated |
| Lemma 3.1 | `RepairPacking.simultaneous_trimming` | Equivalent form, for a finite list of radius offsets at once |
| Lemma 3.2 | `Sweep.eventually_address_margins` | Equivalent form, with uniform error tolerances |
| Lemma 4.1 | `Repair.paper_controlled_toggle` | As stated |
| Lemma 4.2 | `Sweep.tagSwap_damage`, `Sweep.doubleSwap_damage` | As stated, for the compiled gate lists |
| Lemma 4.3 | `RepairCircuits.cube_connected`, `RepairCircuits.isolate_address_swap` | As stated |
| Lemma 4.4 | `Sweep.implements_tagSwap`, `Sweep.implements_doubleSwap` | As stated |
| Lemma 4.5 | `FaultLayers.changing_one_level` | As stated |
| Lemma 5.1 | `Sweep.Shift.grade`, with `Sweep.tick` and `Sweep.cleanup` | As stated |
| Lemma 6.1 | `Sweep.free_loss_destination_swap`, `Sweep.FreeExchanges.executes` | As stated |
| Lemma 7.1 | `Sweep.place_counts` | Equivalent form, in integer counts before normalisation |
| Corollary 8.1 | | Written proof only |
| Theorem 9.1 | `Repair.paper_finite_one_hit` | As stated, with a fixed boundary reader |
| Proposition 9.2 | | Written proof only |
| Proposition 10.1 | `Repair.readable_at_known_cut`, `Repair.readableFixed_at_cut` | As stated |
| Proposition 10.2 | | Written proof only |

The sections below describe the proof of the capacity theorem, which the entry file
[SweepProofs.lean](SweepProofs.lean) also prints.

## Exact capacity for fixed fault and reset budgets

The [mathematical proof](SWEEP_PROOF.md) follows the parameters of the Lean construction. Start the formal check with [SweepProofs.lean](SweepProofs.lean). It imports the complete proof and prints the statements and axiom dependencies of the main results. [SweepExact.lean](SweepExact.lean) assembles the lower and upper bounds.

Let $M(n,b,r)$ be the largest number of messages storable indefinitely on $n$ wires with $b$ reset flags and at most $r$ hits per interval. Fix integers $r\ge 1$ and $b\ge 0$. The limit of $\log_2 M(n,b,r)/n$ is zero for $b\le r$. For $b>r$ it is

$$
1-h_2\left(\frac{1}{1+\alpha}\right),
\qquad
\sum_{i=0}^r {b\choose i}\alpha^{r-i}=2^b,\qquad \alpha>1.
$$

Here $h_2$ is binary entropy. The root is unique. A single circuit per width repeated unchanged in every interval achieves every strictly smaller positive rate at all sufficiently large widths. The maximum allows circuits that vary with the interval.

| Declaration in namespace `Repair` | Content |
|---|---|
| `all_reset_capacity` | The limit for every fixed positive fault budget and every fixed reset budget |
| `sweep_exact_capacity` | The positive branch for $b>r$ |
| `sweep_achievable` | The fixed circuit lower bound, including its quantifiers over widths |
| `eventually_rate_lt_sweepCapacity_add` | The upper bound for all admissible schedules |
| `sweepAlpha_spec` and `sweepAlpha_unique` | The polynomial equation and uniqueness above one |
| `exact_three_two` | Three reset flags and two hits, with $\alpha=(\sqrt{29}-3)/2$ |
| `sweep_two_one` | Agreement with the separate two-flag, one-hit proof, `exact_capacity` |

The three-flag value is approximately 0.00557218698 bits per wire. The two-flag value for one hit is approximately 0.08170416595. Lean expresses both rates exactly using natural logarithms divided by $\log 2$.

## Physical model

[Gates.lean](Gates.lean) defines NOT, CNOT and Toffoli gates on distinct physical wires. A trace can toggle any wire at any cut, including both endpoints. Repeated hits on the same wire or at the same cut are allowed. [Memory.lean](Memory.lean) gives each interval a fresh budget. Flags begin at zero. Only the retained wires survive the reset. Gate actions, the schedule, the reset operation and boundary readout are reliable. All wire values, including those of the controls, flags and borrowed bit, are vulnerable.

The support condition in [Memory.lean](Memory.lean) requires disjoint nonempty message supports at each boundary. [Readout.lean](Readout.lean) proves equivalence with encoding and correct boundary decoding for every reachable history. [Capacity.lean](Capacity.lean) and [CapacityLimit.lean](CapacityLimit.lean) define storage, rate, and the maximum over schedules. For $n\ge b$ the maximum is attained. When $b\le r$, exactly one message is possible at these widths.

## How the bounds meet

1. **First cut.** [SweepUpperCount.lean](SweepUpperCount.lean) separates a first-cut attack according to the number of flag flips. An adversary spending $i$ flips on the flags has $r-i$ left for the retained word. The flag patterns give disjoint contributions. [SweepUpperExpand.lean](SweepUpperExpand.lean) uses the cube inequality of [Iso.lean](Iso.lean) to force growth of small supports. [SweepUpper.lean](SweepUpper.lean) converts the resulting packing bound to a rate. [SweepUpperBase.lean](SweepUpperBase.lean) defines the polynomial, its root and the rate function.
2. **Slack at every level.** For $1<a<\alpha$ put $W_j(a)=\sum_{i=0}^j{b\choose i}a^{j-i}$. Then $a^{r-j}W_j(a)\le W_r(a)<2^b$. [SweepGrowthData.lean](SweepGrowthData.lean) constructs the trimmed message cells. Its `fromCentres_outer_card` counts all $2^b$ flag values in the outer region. [SweepGrowthRoom.lean](SweepGrowthRoom.lean) and [SweepGrowth.lean](SweepGrowth.lean) turn the strict inequalities into integer bounds uniform in the messages and levels. Auxiliary widths are fixed before the data width tends to infinity.
3. **One physical operation.** [SweepPhys.lean](SweepPhys.lean) proves that a tag transposition or a paired address exchange either acts ideally with no hits, or ends within a walk of length equal to the hit count from its input. Two address changes in one step are permitted only at the central weight. [SweepPhysLayout.lean](SweepPhysLayout.lean) includes the retained borrowed wire and proves the storage interface.
4. **Moving the supports.** [SweepFrames.lean](SweepFrames.lean) proves the neighbourhood inclusions between consecutive frames. [SweepGrade.lean](SweepGrade.lean) and [SweepStage.lean](SweepStage.lean) propagate them through intermediate permutations. [SweepFree.lean](SweepFree.lean) and [SweepPaths.lean](SweepPaths.lean) give paths for the losses and destinations, including the final transfer. [SweepRoute.lean](SweepRoute.lean) isolates a single address exchange and implements a matching. [SweepCount.lean](SweepCount.lean) proves that there are enough destinations.
5. **Closing the interval.** [SweepClock.lean](SweepClock.lean) proves the finite schedule. [SweepCircuit.lean](SweepCircuit.lean) concatenates the stages, empties the moving band and complements the clock register. Hits during the complement are included. `Sweep.Family.circuit` counts $m+b+k+\ell+q+1$ wires and supplies one fixed list. [Attainment.lean](Attainment.lean) transfers the result to every sufficiently large total width.

## Parameters of the checked construction

These are the parameters of Section 5 of the paper. Write $P=2^q$, $A_j=8(r+1-j)$, $B_j=A_0+8(j+1)$ and $E=B_r+8r+10$. The checked choices are

$$
D=2E+A_0+10,\quad T=PD,\quad k\text{ even},\quad k\ge 10T,\quad
L=k/2-T/2,\quad U=k-L.
$$

The centre at step $t$ is $L+E+t$. At $t=uP+i$ the delay of a group is $u$ plus one if its rank is below $i$. Central routing uses adjacent $y$ weights $8j+4$ and $8j+5$. The proof allows the $v$ and $y$ weights each to change by up to two per step and places no restriction on the new $z$. This enlarges the neighbourhood used for safety. The proofs of the room inequalities and of closure use these choices throughout.

[RepairProofs.lean](RepairProofs.lean) holds the separate two-flag, one-hit development, including a 32-wire **sufficiency** witness. The exact capacity theorem is asymptotic. The global minimum width for two messages and the length of an efficient implementing circuit are separate questions.

## Reproduction

The project has 88 proof modules and a Lake configuration. Use Lean 4.19.0 and the dependencies pinned in
`lake-manifest.json`. The mathlib revision is `c44e0c8ee63ca166450922a373c7409c5d26b00b`. With those dependencies
available, run the following in this directory.

```text
lake build
lake env lean PaperProofs.lean
lake env lean SweepProofs.lean
lake env lean RepairProofs.lean
```

`verification.txt` records the check: the compiler, the exit code and source hash of every file, and the output of
the three entry files, with each statement and its axiom dependencies. Every audited declaration depends only on
axioms among `propext`, `Classical.choice` and `Quot.sound`. The archive on the paper's Zenodo record lists the file digests in its `SHA256SUMS.txt`.

## Building from this repository

Install [elan](https://lean-lang.org), the Lean version manager. Then, in this folder:

```sh
lake exe cache get
lake build
lake env lean PaperProofs.lean
lake env lean SweepProofs.lean
lake env lean RepairProofs.lean
```

The first command fetches mathlib at the fixed commit, with its compiled files; this is a download of several
gigabytes. The second compiles the project. The last prints each statement and the axioms it depends on. GitHub runs
the same commands on every change to this repository.

## Licence

MIT; see `LICENSE`. Please cite the paper by its DOI; `CITATION.cff` gives the details.
