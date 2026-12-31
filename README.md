# Minimum-Evaluation Risk Certification under Interval Uncertainty: Algorithms and Complexity

This repository contains the algorithms and verification programs for Section 9 of the paper. All instances are synthetic. The inputs, reference outputs and source code are included. No network service is used by the computational runs.

## Start here

From the repository root, run the following with Python 3.12.

```sh
python3 run.py archived
```

This command verifies file checksums, checks 30,000 archived comparison records, reconstructs Table 2 from the original measurements and verifies all 460 rational certificates for Table 3. It uses the Python standard library alone.

For the executable experiments, use Linux x86-64 or Linux under WSL2, a C++20 compiler with GNU 128-bit integers and a long double significand of at least 64 bits, and Python 3.12. The computational checks were tested with GCC 14.2.0, Python 3.12.16, NumPy 2.3.5, and SciPy 1.17.0. SciPy provides the HiGHS solver. A virtual environment can be prepared as follows.

```sh
python3 -m venv .venv
. .venv/bin/activate
python -m pip install -r requirements.txt
python run.py check
```

The default check compiles the C++ drivers, runs a short version of Section 9.1, and executes the full Tables 3 and 4 suites. Results and logs go into a new subdirectory of `runs/` on each invocation. An empty directory can be selected with `--out PATH`. The command exits with an error if a required comparison fails. Keep Python assertions enabled. Set `CXX` to the compiler executable if it is not named `g++`.

| Command | Coverage |
|---|---|
| `python run.py archived` | No compilation. Reconstruct the original timing table and verify the optimization certificates. |
| `python run.py check` | 100 instances per C++ validation family, one scaling case at 1,000 scenarios per family, short tree checks, all of Sections 9.2 and 9.3. |
| `python run.py table2` | All 30,000 small comparisons and fresh timing measurements for every row through one million scenarios. |
| `python run.py gates` | Tie-heavy tests, every 97th small-domain case, 620,000 fuzz operations and the full instrumented tree audit. |
| `python run.py table3` | Dense LP, sparse LP and MILP, exact certificates, rounding and the separate 2,500-case overlap test. |
| `python run.py table4` | Block-span algorithm, embeddings, small hardness constructions and witness checks. No SciPy needed. |
| `python run.py full` | All computational stages, including fresh timings and the full additional C++ tests. |
| `python run.py lean` | Separate proof replay with Lean 4.35.0 and Lake installed. |

The full benchmark and exhaustive tests are substantially longer than the default check. Run the timing stage separately on an otherwise idle machine. The one-million-scenario experiments need substantially more memory than the small tests. The programs use one thread for each C++ timing run.

## Section 9.1 and Table 2

The C++ sources in `cpp/include` implement the interval envelope, one-tail descent, finite-level staircase and range-affine hull tree. The source of the experiment driver is `cpp/src/paper_tables.cpp`. Its three modes are `validate`, `scale` and `general`. It contains the generation parameters and seeds. The randomized validation driver uses seed 20261018. The timing drivers derive their seeds from the scenario count and instance index.

- `data/table2/` contains the original per-instance timing CSVs, machine information, validation CSV and archived logs. The historical run used GCC 13.3.0 on an Intel Xeon at 2.10 GHz.
- `checks/table2.py` reconstructs the published medians. The complete-profile time is the median across instances of the sum of the grid and search medians for each instance. The other three times use the finite three-level solver, the single-level factor solver and the general single-level solver, respectively. The table excludes interval generation, chain construction and the actual evaluations of the selected losses.
- `table2-archive.csv` is derived from the included original records. Fresh measurements go to `table2-local.csv`. Timing depends on hardware and load. The driver compares all non-timing fields against the archived output. The fixed seeds assume compatible C++ standard-library random distributions.
- On the small tests, the reference solver enumerates subsets in increasing cardinality until a feasible one is found. For the general family, five query/answer samples per trial produce 50,000 pairs and 501,655 individual tail-size comparisons.
- `data/evidence/` contains the original instrumented hull-tree results and separate replay logs. The original files are `hull_audit_summary.txt` and `g4_staircase.csv`. The newer audit is in `hull_rerun.log` with the replay environment in `environment.txt`. The exhaustive small-domain driver enumerates 354,498,144 cases and cross-checks 3,654,620. Its extra heuristic files are diagnostics. The manuscript uses the exact comparisons.
- The Lean directory contains the formal development for the simultaneous descent in Lemma A.3. The archived proof log is `data/table2/lean_check.log`. The proof concerns natural weights on tree positions. The C++ implementation and the full one-level algorithm are outside its scope.

## Section 9.2 and Table 3

The two dominance-width suites are generated with explicit seeds. The file `reference/table3.csv` contains the values of Table 3. The exact maximum LP gaps are 9/10 and 94/91.

| Suite | Seed | Cases | Width | Maximum LP gap | Maximum rounding gap | Suboptimal rounded sets |
|---|---:|---:|---:|---:|---:|---:|
| Initial | 2026123001 | 160 | 1–4 | 9/10 | 0 | 0 |
| Second | 2026123002 | 300 | 0–5 | 94/91 | 1 | 7 |

`checks/dominance.py` generates both suites, solves the dense and sparse relaxations, and solves the sparse model with integer chain totals. It checks returned query sets and the additive approximation bound. The second suite also computes the maximum antichain size by enumeration. Endpoints and tolerances in each JSONL row are integer numerators in units of 1/denominator. Sets use zero-based indices. The numerical tolerance for comparison and near-integer recognition is 1e-7. Different optimal LP solutions may produce different rounded sets. The archived witnesses remove that ambiguity when checking the reported statistics.

`checks/certificates.py` independently checks the recorded witnesses. For the covering LP with matrix A and requirements R, every nonnegative y gives the lower bound

    y'R - sum_i max(0, (A'y)_i - 1).

The checker reconstructs a fractional prefix solution and verifies that its cost equals this bound using exact fractions. For integer optimality it checks feasibility of the recorded set and rules out every set of cardinality one smaller. It also checks the chain cover, antichain, rounded set and summary values. The two certificate files give the chains, exact totals and dual multipliers for each instance. To check them without SciPy, run `python checks/certificates.py`.

`checks/overlap.py` retains a witness for each surviving minimum-load state. Its five deterministic families contain 500 trials each, with seed 20261106. Sorted tail sums and exhaustive subset search provide the independent reference.

## Section 9.3 and Table 4

`checks/constructions.py` coordinates the checks. It writes `table4.csv`, detailed realization records in `results.json`, and logs for the four-clause example and weighted instances.

| Programs | Tests |
|---|---|
| `test_filler_P.py` | Direct sorted-tail filler check, staircase optima, lead and check schedule. The three tests share one random stream seeded with 20261121, in this order. |
| `block_span.py` | Implements the block-span DP with checked prefix guesses. Seed 2026123003 gives 2,100 instances. Every fifth instance is also checked on every path with its true guesses, covering 4,896 paths with corner choices. |
| `test_U_yes.py`, `U_K4_*` | Five-label subsets, four satisfying selections, and exact elimination at cardinality 180 with a witness of size 179. The four-clause test is proof-guided. |
| `test_C_layout.py`, `grid.py` | Layout and encoding checks plus 750 comparisons of tiling counts with independent enumeration of local lattice equations. The counting seed is 2026123004. |
| `validate_c.py` | Time realization, coverage, dual balance and breakpoints for Appendix D. Seed 20261125 gives 48 instances. |
| `cpp/src/weighted.cpp` | All 60 two-bin and 27 three-bin source multisets. A partial selection exceeding capacity rules out every extension. The program accounts for these extensions in its subset counts. The search uses the linear interpolation of the capacity on the transition interval. All threshold-reaching witnesses are also checked at the breakpoint of rule (S2) of Appendix E. |

The filler, schedule, layout, creation, four-clause and realization tests use the archived construction code with additional checks. The block-span DP, lattice counting and exhaustive weighted checks are separate implementations. Their test populations follow the stated ranges. Finite tests complement the mathematical proofs.

## File integrity

`SHA256SUMS` covers all distributed files except the checksum list itself. The launcher verifies it before running. The `.gitattributes` file keeps line endings unchanged on checkout. All generated logs and executables remain outside the reference directories. The repository contains no precompiled binaries.
