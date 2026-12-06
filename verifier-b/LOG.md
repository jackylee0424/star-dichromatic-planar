## 2026-12-05 — independent verifier B

Implemented and ran the CLI, independent subset oracle, controls runner and pytest suite. All 12 controls passed. Work stayed in verifier-b. Neither sibling implementation nor search code was consulted. The target README named in the repository instructions was absent.

The plane drawing starts with an edge in each connected component. In any full plane embedding extending the partial drawing, each undrawn connected component lies in a single face, so that face must contain every attachment. Choose a remaining edge, pendant edge, or path with new interior and two distinct drawn endpoints. Any extending embedding places that path between facial corners in a common face. Trying every such placement is complete by induction on remaining edges. A pendant insertion traverses the bridge twice in the same facial walk. For each finished drawing check edge darts, a single cyclic rotation at each vertex, and Euler characteristic two per component. On failure, greedily remove dispensable edges and independently suppress degree-two vertices to check K5 or K3,3.

For the optimum, SCCs contribute additively. Within a nontrivial SCC, following successors until a repeat gives a cycle. Branching over the deletion of each of its vertices covers every feasible subset. Each branch shrinks the graph. Singleton SCCs may be kept because weights are nonnegative. The returned optimum passes a separate topological deletion check. For the LP, each arc has the cost of its tail. A shortest path from a start vertex plus a closing arc counts each cycle vertex once.

For the tight control use transitive orientations on the original K4 edges and a private two-edge return path per edge. Each cycle uses at least two original vertices, proving feasibility at one half on each original. Giving each triangle dual packing weight one third loads each original to one and each private vertex to one third, proving the LP optimum is two. The independent subset calculation gives integral optimum three. The lowered control has a triangle of cost one half.

SPEC conventions requiring coordination: zero-based vertices, infinity as "inf", maximizer key max_set (ties arbitrary), unavailable values and undefined zero-denominator GW gaps as null. Failed hypotheses, including insufficient digirth and infeasible LP, produce INVALID. The SPEC gives no canonical tie-break or certificate encoding. Compare optimizing sets by weight and acyclicity. Require nonnegative, nonzero integer GW weights as in the witness paragraph. No uniform runtime bound or timing family is specified.

Timing: median of seven in-process verify calls on a directed path in vertex order, with return arcs (i+2,i) for multiples of three i with i+2<n. Unit weights and constant LP point 1/3. At n=20,40,60: 0.72, 1.99, 4.72 milliseconds. Each optimum was checked against floor(n/3) for the FVS. This sparse family tests all stages but has only small SCCs. Embedding enumeration and cycle branching can both take exponential time; these timings give no bound on arbitrary 60-vertex cases. Use regular Python with assertions enabled for certificate checks.

## Follow-up — exact optimization on strongly connected planar controls

Replaced the SCC deletion recurrence with exact cycle constraint generation. BFS supplies initial cycles. A minimum-weight hitting set of the current cycles lower-bounds the true FVS optimum. Testing its complement either exhibits further unhit cycles or proves the relaxation optimum attainable. Each unsuccessful round adds a new constraint. Costs use a common integer denominator. The cover solver splits disjoint constraint families, removes dominated columns, constructs a feasible greedy incumbent and branches on every allowed vertex of a smallest reduced row. Greedy dual cycle prices respect each remaining vertex's capacity and bound the cost still required. Memoization only prunes a repeat residual problem reached at equal or higher cost. The independent topological deletion check still validates the returned set.

The new nested-square fixtures contain a directed Hamiltonian cycle and are checked by an independent frontier DP retaining topological orders of boundary subsets. The 20-vertex fractional-weight fixture was also checked over all 1,048,576 subsets. The 8-by-10 grid independently has 20 disjoint directed squares and a matching 20-vertex deletion construction, giving M=60. All 17 CLI controls and pytest cases passed. No sibling verifier, search code, or withheld instance was used. Verdict semantics stayed the same.

Serial median of seven calls per column, milliseconds, using python3 controls/time_hard.py from verifier-b. CLI includes interpreter startup, graph certificates, optimization, serialization and process exit.

| Fixture | Arcs | Digirth | M | Optimizer | Planarity | Frontier oracle | Full CLI |
|---|---:|---:|---:|---:|---:|---:|---:|
| cylinder20 | 33 | 6 | 77/3 | 0.33 | 0.24 | 2.91 | 38.38 |
| cylinder40 | 76 | 4 | 145/3 | 1.18 | 1.41 | 4.84 | 41.34 |
| cylinder56 | 104 | 6 | 53 | 2.45 | 1.79 | 7.44 | 44.53 |
| cylinder80 | 145 | 6 | 73 | 6.42 | 3.26 | 12.09 | 47.53 |
| grid80 | 142 | 4 | 60 | 5.38 | 3.05 | closed form | 48.32 |

These figures measure generated cases. The actual timeout's location and its runtime with this revision remain unverified. Both exact cover and the existing planarity backtracking can still be exponential. Run controls/build.py to regenerate the fixtures and independent expectations.
