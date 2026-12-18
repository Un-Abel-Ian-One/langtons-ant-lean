# Langton's ant, group readouts, and undecidability

A Lean 4 + Mathlib formalization that connects Langton's ant to the limits of what
computers can decide. Starting from the definition of the ant, it proves:

* the ant's walk is an element of the group of rigid motions of the grid;
* a highway's period maps to the identity of a quotient "readout" group G′;
* the classic highway (from a blank grid) really is permanent;
* **Bunimovich–Troubetzkoy**: from every finite configuration, the ant's path is unbounded
  (`unbounded`), and so every highway really moves (`highway_moves`);
* so **every** highway's cycle is a nonzero translation in the commutator subgroup [G, G], and
  every abelian readout of every highway is trivial (`cycle_abelian_trivial`); every highway's
  period is even (`period_even`);
* the ant can be run backwards (`stepEquiv`), so the grid a proof settles into is a lossless
  identity for the proof: different proofs always settle into different grids
  (`proof_identity_injective`); coarser than that, the route the ant takes is a proof type that
  determines the verdict (`route_determines_verdict`); the resolution checker's 2²¹ inputs have
  exactly 78 proof types (`card_proofTypes`); the proof's G′ tag depends only on its number of
  turns mod 4, and the resolution proofs have exactly 3 tags (`tag_mod_four`, `card_proofTags`);
  the number of turns is the number of true facts the checker consults, plus at most one
  correction (`turns_formula`); and a route's element of G is the ordered product of its
  pieces' elements, which in G′ depend only on each piece's number of turns
  (`finalHead_append`, `pi_finalHead_append`); collapsing a checker's redundant tests gives a
  canonical checker for each reading order, and the resolution checker is already collapsed, so
  78 is the canonical count for reading its bits in order (`collapse_canonical`,
  `resolution_canonical`); and collapsing each piece of a path to its G′ factor, one of 8
  symbols, keeps the verdict (`verdict_of_collapse2`); the shortest resolution refutation of
  the example formula has 3 steps, so every proof the checker accepts is a shortest one
  (`shortest_refutation`, `accepted_are_shortest`); every logical axiom collapses to the same
  trivial checker, but compiled from its syntax each has its own route fingerprint
  (`tautology_iff_memCollapse`, `axiom_profiles`); with modus ponens the axioms form a Hilbert
  system, which is sound, and its first lemma `A → A` has a kernel-checked derivation
  (`soundness`, `idDeriv_checks`, `provable_id`); and the ant checks derivations of `A → A`,
  where collapsing the checker leaves a single proof (`ant_checks_derivations`, `skel_collapse`);
  the deduction theorem holds, and yields new lemmas such as hypothetical syllogism and double
  negation (`deduction`, `hyp_syllogism`, `dn_elim`, `dn_intro`); a shortest-proof search
  (Knuth's generalisation of Dijkstra) optimises those proofs, for instance hypothetical
  syllogism from 161 lines to 15, and Lean checks the results (`syllogismOpt_checks`,
  `id_optimal`);
* the classic highway's walk through one period visits exactly half of G′: the 16 elements
  of the image of the even motions, a subgroup whose lift back to G is the even motions
  (`classic_visits`, `card_K'`, `comap_K'`);
* there is an exact, finitely checkable certificate for "the ant has settled";
* **if** the highway conjecture is true, then no computable way of encoding programs as
  ants, with any computable readout of the highway, can decide the halting problem;
* yet the ant can **check**: every Boolean function (for example a proof checker of a fixed
  size) is computed by an explicit ant layout, with the answer read off the direction of the
  final highway (`ant_computes`, `every_function`).
* so no additive readout of the starting grid with values in a finite abelian group (cell
  counts mod m, weighted sums, 𝔽₂-linear maps, …) predicts the highway's direction
  (`no_linear_readout`, `no_finite_abelian_readout`), a barrier for any proof of the highway
  conjecture.
* an ant reaches the classic highway **if and only if** it eventually becomes a "head", the
  state every checker ends in (`isHead_iff_classic`). So the classic form of the highway
  conjecture is equivalent to "every ant eventually ends like a checker" (`classicHC_iff_heads`).
* the highway conjecture is a Π₂ sentence of arithmetic (`highwayConjecture_pi2`): "the ant
  settles" is Σ₁ and semi-decidable, and only "the ant never settles" can lack a finite witness.

Everything is machine-checked. There is no `sorry`, and the axioms used are listed
below.

## What this does and does not claim

* It does **not** solve the highway conjecture (that the ant always settles onto a
  highway from any finite starting pattern). That is an open problem. The main theorem
  is *conditional* on it.
* It does **not** show that every mathematical statement can be proved or decided by a
  computer. It shows the opposite, through the ant. The underlying impossibility is
  the classical undecidability of the halting problem (Turing), already formalized in
  Mathlib. What is new here is the connection to Langton's ant through the groups G and
  G′, checked in Lean from the definition of the ant upwards.
* Several of the ideas are known informally (see [Prior work](#prior-work)). That the ant can
  compute Boolean circuits is due to Gajardo, Moreira and Goles. That the conjecture would make
  every question about finite configurations decidable has been remarked before. What is new
  is the machine-checked development: as far as we know, this is the first formalization of
  Langton's ant in any proof assistant. It includes a rigorous, finitely checkable highway
  certificate, a verified compiler from decision trees to ant layouts (in the spirit of Myreen
  and Carneiro's verified circuits for the Game of Life), and the readout of the answer from
  the direction of the final highway.

## The mathematics in brief

**The ant, algebraically** (`Lpl/Ant.lean`). Cell colours are 𝔽₂ (`ZMod 2`), so flipping
a colour is adding 1. Headings are ℤ/4 (`ZMod 4`), so turning is ±1. Positions are ℤ².
Rotations are given by cosine/sine tables, and the group law reduces to the
angle-addition formulas.

**The walk is a group element** (`Lpl/Highway.lean`). Each step is a rigid motion in
G = ℤ² ⋊ ℤ/4, and depends only on the bit the ant reads. Words of bits map
homomorphically into G (`wordMotion_append`). After n steps, the ant's position and
heading are its start moved by the group element of the bits it read (`frame_run`).
On a highway with period p, every period moves the ant by the same element g, so k
periods move it by gᵏ (`frame_highway`).

**The readout group** (`Lpl/Readout.lean`). For the classic highway,
g = translation by (−2, 2), computed in the ant's own frame. G′ = G / ⟨⟨g⟩⟩ is the
quotient by the normal closure of g, with quotient map π. Then π(g) = 1, every
homomorphism killing g factors uniquely through G′ (`readout_universal`), and on a
highway the readout π(walk) stops changing after each period (`readout_closes`).
g is a commutator in G, so every homomorphism from G into an *abelian* group sends it
to the identity (`abelian_readout_trivial`). G′ has exactly 32 elements (`card_Gprime`,
in `Lpl/ParitySubgroup.lean`).

**An example: lifting the identity of G′ back to a highway** (`Lpl/Seed.lean`). A
21-cell starting pattern that is a highway from step 0 (`seed_highway`), with cycle
exactly g (`seed_cycle`). In G its walk after k periods is gᵏ ≠ 1 (`seed_walk_ne_one`),
but its readout in G′ is the identity at every period (`seed_readout`). The same
highway observed from a different phase has a *conjugate* cycle (`seedShifted_cycle`),
which is why G′ must be built from the *normal* closure of g. These theorems are checked
by Lean's kernel directly.

**The highway certificate** (`Lpl/Certificate.lean`, `Lpl/Completeness.lean`). A finite
check at step T: the ant, one period later, faces the same way, is a shifted copy of
itself on the half-plane ahead, and during that period reads only cells in that
half-plane. Soundness (`cert_sound`) is proved via a locality lemma. Completeness
(`cert_complete`) is proved via a conserved quantity: the colour difference between
the ant and itself one period later never changes. Together:
`hasHighway_iff_cert` says an ant settles **if and only if** some certificate holds.
Completeness does not rely on the Bunimovich–Troubetzkoy theorem: bounded loops are
also caught, because flipping a cell twice is no change in 𝔽₂.

**The classic highway is permanent** (`Lpl/ClassicHighway.lean`). From a blank grid,
from step 9977 on, the ant's bits repeat with period 104 forever (`classic_highway`).

**Undecidability** (`Lpl/Undecidable.lean`, `Lpl/DeepTheorem.lean`).

* `no_encoding_of_conjecture`: if the conjecture holds, "the ant settles" cannot track
  halting, because it would always say yes.
* `settling_undecidable`: if some encoding does track halting, then no algorithm can
  tell which encoded ants settle.
* `no_computable_readout` (the main theorem): if the conjecture holds, then for **any**
  computable encoding of programs as ants, and **any** readout computable from a
  highway certificate, the readout does not answer every halting question correctly.

The idea is known informally: if the conjecture holds, any question about a finite
configuration can be answered by running the ant until the highway appears (Gajardo, Moreira
and Goles, Section 1.2; see [Prior work](#prior-work)). The contribution here is the formal
version, for any computable encoding and any computable readout.

The proof searches all candidate certificates. Under the conjecture the search always
stops (completeness), and checking a candidate is computable, so the procedure would
decide the halting problem, which Mathlib proves impossible. The computability
bookkeeping is in `Lpl/CompInt.lean` (integer arithmetic is primitive recursive) and
`Lpl/CompAnt.lean` (a list-based ant, proved to behave exactly like the original, is
primitive recursive).

## The ant as a proof checker

Checking a given proof is decidable, unlike deciding whether a statement has a proof, so
nothing above rules out an ant that *checks* proofs. These files build one. The input is
written into the grid as switch cells, and the verdict is the direction of the highway the
ant finally runs away on.

* **One bit** (`Lpl/Checker1.lean`, `checker1_spec`): a single cell in the path of the
  seed's highway turns it south-east when black. Otherwise it continues south-west.
* **Composition** (`Lpl/Checker2.lean`, `tree2_spec`, `tree2_computes`): a two-level
  decision tree. The final shift is `(a ? +2 : −2, b ? +2 : −2)`, so the direction spells
  out both input bits, and the ant computes any function of two bits. One switch is a
  copy of another slid 40 periods along the highway. This works because a highway
  repeats exactly (the locality lemma).
* **A satisfiability checker** (`Lpl/Checker3.lean`, `checker3_spec`): for the formula
  `(a ∨ b) ∧ (¬a ∨ c) ∧ (¬b ∨ ¬c)`, for every assignment, the ant ends on a highway that
  runs north-west **if and only if** the assignment satisfies the formula. The layout
  (6 switch cells) was produced by `tools/compiler.py`, and the Lean file by
  `tools/gen_lean.py`. The Lean proofs do not depend on these tools being correct: all
  8 inputs are checked in Lean.

All four verdicts are the same highway pointing different ways, so their cycle elements
are conjugate, and the readout map π sends every one of them to the identity of G′.
G′ records *that* the computation finished, while the direction (information in G about
which lift the runaway chose) carries the answer.

**Towards a general compiler** (`Lpl/Symmetry.lean`, `Lpl/Anywhere.lean`). The ant's dynamics
commutes with every rigid motion in G (`run_move`), so G is the symmetry group of the
dynamics, and a gadget proved once works in every position and orientation. Cells the ant
never visits do not affect it (`run_addBlack`). For every `k`, `k` periods of clean road are
safe (`seed_straight`). Highway certificates depend only on the half-plane ahead, so they
transfer from a model to the real grid (`cert_transfer`). Combining these:
`switch_anywhere` proves that for **every** distance `k`, the one-bit switch moved `k` periods
along the highway still turns it south-east forever. Only one model run is computed, and
everything involving `k` is symbolic.

**A gadget library in normal form** (`Lpl/Gadgets.lean`). `IsHead g s` says that on the
half-plane ahead, `s` looks exactly like the seed moved by `g ∈ G`. Certificates survive
every rigid motion (`cert_move`), so a head at any `g` is a highway forever (`IsHead.highway`),
and heads move with G (`IsHead.move`). `turn_anywhere` turns finite facts about one model run
into a theorem for every distance. Its instances `turnL_anywhere` and `turnR_anywhere` show
that the left-turn (SW → SE) and right-turn (SW → NW) switches, placed `k` periods along,
produce heads at `⟨3, (-35, -48) + k • (-2, -2)⟩` and `⟨1, (-39, -22) + k • (-2, -2)⟩`. A path
through a decision tree is then a product of group elements, one per gadget.

**Heads with extra cells** (`Lpl/Paths.lean`), the building blocks for paths through a
decision tree. In a real layout the half-plane ahead also holds the switch cells of later
gadgets and of other branches. `IsHeadE g E s` allows such extra cells `E`. The building
blocks are `straightE` (road, if the extras avoid it), `turnE` (a turn, if the extras avoid
the collision and nothing behind the old line reaches the new half-plane), `IsHeadE.move`
(symmetry), and `IsHeadE.highway` (if the extras avoid the final road forever, the ant runs
away forever). All use only the standard axioms.

**Merging routes** (`Lpl/KnownRegion.lean`, `Lpl/Merge.lean`, `tools/merge_gadget.py`). A
decision tree repeats everything below a node once per route into it, so its layout grows
exponentially; a branching program lets routes that reach the same state continue as one. The
ant can do that: the **conveyor** merges. A highway heading south-east that hits an old
highway trail at a right angle is carried back along the trail and leaves heading north-west,
and roads that hit the trail at different points leave on the very same walk, only at different
times. Only one route is ever travelled, so the damage a ride does to the trail never matters.
The exit runs back across the entry line, so the gadget is stated on a **known region** instead
of a half-plane: `Known U M s` says that on `U` the state looks like the model `M`.
`Known.gadget` carries this through a run, given two finite facts about the model (it reads
only `U`; it ends agreeing with a new model); `Known.highway` and `Known.move` are the final
highway and the symmetry. **`merge`**, **`merge_at`**: eight roads, from neighbours to roads 80
cells apart, become the same head on the exit's corridor, anywhere and in any orientation;
**`merge_highway`**: and run away on a highway. The framework uses only the standard axioms;
`merge` adds the finite facts about its eight model runs (`merge_reads`, `merge_lands`).

**Local gadgets and a merged route** (`Lpl/LocalGadgets.lean`, `Lpl/MergeRoute.lean`). To chain
gadgets, each is stated locally: `Known.local` says that if the model run stays inside a known
region and away from extra cells, then afterwards the state is known on that region, minus the
model's *debris* (the cells whose colour it changed). `turnL_at`, `turnR_at` and `merge_local`
are the turns and the merge in this form, anywhere and in any orientation, with no new finite
facts. A route's correctness then comes down to finite set conditions: each gadget's zone lies
in the known region and off earlier debris. **`merged_route`**: roads `0` and `16` merge on the
trail, a right turn sends the merged head north-east, and from either road the ant becomes the
**same** head, all debris behind it (**`merged_route_highway`**: and runs away). The set
conditions are the finite facts `route_facts`.

**The switch** (`Lpl/Switch.lean`): a node of a branching program. The input bit is the colour
of one cell in front of a head going south-west. Bit 1 (black) is the left turn; for bit 0
(white) the highway runs on for `K` periods to a second left-turn cell and leaves on a parallel
lane. **`road_at`** is the straight road, locally, for every length (from `seed_periods`, standard
axioms only), with its debris behind the new head (`road_debris_behind`). **`switch_at`**: for
every `K ≥ 1`, at any rigid motion, either bit turns the head into that bit's head, known on the
region minus what the switch leaves behind. **`switch_head`**, **`switch_highway`**: from the bare
switch layout both edges are clean heads and run away. These add no finite facts beyond the
left turn's (`modelL_head`, `modelL_reads`, and the reach bound `modelL_aC`).

**Routes, and two connected nodes** (`Lpl/Route.lean`, `Lpl/NodeChain.lean`,
`tools/node_chain.py`). A route is a list of pieces (roads, turns, merges), each placed where the
head before it stands. **`route_known`**: one Boolean check (`routeOK`: every cell a piece's model
visits avoids the junk of all earlier pieces and the layout cells still to come) gives the
route's final head, known everywhere off the junk; **`route_strip`**, **`route_highway`**: if no junk
lies on the final head's road, the ant is that head on its whole road and runs away. A **node**
is a conveyor trail, three right turns and a switch; its two edges arrive at a translated node
on its roads 0 and 16. **`chain_reads`**: for all four inputs of two connected nodes, the ant
ends as node B's output head for B's bit, whichever edge it left node A on;
**`chain_highway`**: and runs away. The route checks and layout equalities are computed facts
(`chain_ok`, `chain_endOK`, `chain_cells`, `chain_end`).

**Lane changes** (`Lpl/Lanes.lean`, `Lpl/LaneChain.lean`, `tools/node_chain.py --lanes`). Edges run
south-east on lanes `x + y = const`. A step up (left turn, `u` periods north-east, right turn)
moves a head `74 + 4u` lanes up and `100` along; a step down (right turn, `d` periods south-west,
left turn) `100 + 4d` lanes down and `74` along. **`edge_end`**: an edge of a road, a step up, a
road, a step down and a road changes the lane by `-26 + 4(u - d)` and goes `174 + 4(s₀ + s + n)`
along, for all parameters; so one shape reaches every lane difference `≡ 2 (mod 4)`, up or down.
**`edgePlan`** computes the edge from a switch output to a merge road, and **`edgePlan_end`**
proves it ends there (both standard axioms only). **`lanes_reads`**, **`lanes_highway`**: two nodes
54 lanes apart, connected by planned edges, read both bits for all four inputs. The two edges of
a switch run 32 lanes apart; the bit-0 edge starts its lane change 60 periods later so that
neither meets the other's turn cells. Of the lane changes from `-186` to `134`, all but `-34`,
`-30` and `-26` work this way (the bit-1 edge would end within a few lanes of the bit-0 edge's
start).

**Branching programs with several nodes per level** (`Lpl/Program.lean`, `Lpl/Parity3.lean`,
`tools/bp_layout.py`). A layered program (node `i` of level `l` reads a bit and goes to one of
two nodes of the next level; the last level goes to sinks) is compiled to a layout: node `i` of
level `l` at lane `2l + 500i`, and in each channel between two levels every edge gets its own up
column, its own down column (all after the up columns) and its own track lane (all above the
channel's sources and targets), so a turn cell is near another edge's road only where roads
cross, at a fixed distance. A sink is a trail and two right turns, after which the ant runs away
on the sink's own lane. **`Program.reads`**, **`Program.highway`**: if the computed check for an
input passes (a route check with the layout's other cells in chunks, each with a bounding box),
the ant ends as the head of the sink `p.eval xs` on its whole road, and runs away.
**Checking by components** (`Lpl/Compose.lean`, `Lpl/Components.lean`). A check per input costs
`2ⁿ` route checks. Instead, every input's route is a chain of components, one per stage: a node
entered on one of its merge roads, reading one bit, with the edge it leaves on; finally a sink.
**`route_known_ext`** uses a checked route as one gadget inside a larger state. The catalogue of
all components is checked once (`catalogueCheck`): each component's own route check; its cells
belong to its object; its visited cells avoid every other object and the junk of every
component of an earlier stage (components of one stage are never on one route, so crossing edges
need no check); a sink's road is clear; the objects are disjoint. That is polynomially many
checks. **`Program.reads_all`**, **`Program.highway_all`**: if it passes, then for every input the
ant ends as the head of the sink `p.eval xs` and runs away (an induction over the stages).
**`parity3_reads`**: the compiled width-2 program for `x₀ ⊕ x₁ ⊕ x₂` (5,083 cells; crossing edges
between levels 1 and 2; 18 components, 7 objects) ends at the sink for the parity, for every
input, from one computed check (`parity3_catalogueP`). The tool runs the same checks
(`--components`) and also the plain ant on every input.

**Computing the check faster** (`Lpl/PieceTable.lean`). Each distinct piece's model (a turn, a
merge road, a road of some length) is run once, in a table, and the table versions of the checks
equal the originals (`catalogueCheckT_eq`). Each piece of a component gets one box for the cells
it visits, and each earlier junk set and each object part (a trail, a node's turn cells, an
edge's turn cells) one box, all in lane and along coordinates, where roads and trails are thin
strips; a cell is compared only with the sets whose box meets its piece's box
(`catalogueCheck_of_P`: if this check passes, so does the catalogue check). For parity, 26
distinct pieces stand for 261 piece occurrences, and the check takes under 5 minutes instead of
40.

**Read-many programs** (`Lpl/ReadMany.lean`, `tools/bp_layout.py --muxs`). Each node names the
variable it reads (`Program.vars`; by default node `i` of level `l` reads bit `l`): a variable may
be read by several nodes at any levels, as programs for logarithmic-space problems need. The
catalogue already holds both bits of every node, so its check does not change; only the input
decides which components a route uses. **`readMany_reads`**: the program for
`(if s then b else a) ⊕ s`, which reads `s` at levels 0 and 2 and reads `a` and `b` in one level,
ends at the sink for its value for every input (one computed check, `readMany_catalogueP`).

**In-degree above 4: join levels** (`Lpl/Joins.lean`, `Lpl/And3.lean`, `tools/bp_layout.py --and=N`).
A node's conveyor has four merge roads, so a node takes at most four incoming edges (the
catalogue check's `wellFormed` asks for it). **`withJoins`** inserts join levels where a node has
more: a join is an ordinary node whose two edges go to the same node, so its bit does not matter;
it takes up to four incoming edges and sends two on, so every join level halves the in-degree,
and the layout and its theorems apply unchanged. **`dropLevel_eval`**: deleting a level whose nodes
send both bits to the same node changes nothing the program computes; **`eval_congr`**: programs
with the same levels and variables compute the same (both standard axioms only). So a program
with joins needs only structural checks to compute the same as the original, not a check per
input. **`and3_reads`**: `x₀ ∧ x₁ ∧ x₂` as a full binary tree (seven edges into the sink "0"), with
one join level, for every input. The tool checks deeper chains of joins as well: `x₀ ∧ … ∧ x₃`
(in-degree 15, two join levels; all 16 inputs, also by running the plain ant) and `x₀ ∧ … ∧ x₄`
(in-degree 31, three join levels; all 188 components).

**Derivations as bits** (`Lpl/DerivEncoding.lean`, `Lpl/DerivComplete.lean`, standard axioms only).
The way to the polynomial checker: a derivation encoded so that every comparison `checkDeriv`
needs is a comparison of two fixed-width fields after a few pointer lookups. Formulas form a
**node table** (a DAG: a 3-bit kind and two `w`-bit fields per node, children first); each line
has a formula pointer, a tag (K, S, CP or modus ponens) and three fields (the substituted nodes,
or the premises' lines). **`encCheck`** asks that children lie below their node and that each line
is justified by a fixed chain of lookups (K: the line's node is `a → x` and `x` is `b → a`;
modus ponens from lines `i, j`: the node of line `j` is `→` with the pointers of line `i` and of
this line). **`encCheck_checkDeriv`**: what it accepts decodes to a derivation `checkDeriv` accepts.
**`encCheck_complete`**: every derivation `checkDeriv` accepts that fits the sizes has an encoding
`encCheck` accepts and that decodes back to it (each formula stored once, so every equality is
a pointer equality). **`encCheckFor φ`** also asks that the last line hold a given formula `φ` (a
fixed chain of lookups along `φ`): **`encCheckFor_provable`** and **`encCheckFor_complete`**. The
classic derivation of `A → A` is 133 bits (`idBits_checkFor`, by the kernel).

**A branching program for derivations** (`Lpl/Auto.lean`, `Lpl/RegProg.lean`, `Lpl/EncProg.lean`,
standard axioms only). Three layers. A **layered automaton** (states `0 … W-1`; at each step the
state chooses which bit to read and where to go) is a layered read-many branching program, one
level per step (**`Auto.eval_toProgram`**). A **register language** compiles to automata: two
registers and a guard, and commands that read a `k`-bit field at an address computed from the
registers and act on its value (load it, set the guard from it, or check it against a register
or a constant under the guard); a state packs the registers, the guard and the field read so
far, so the width is `2V³ + 1` for register values below `V` (**`RegProg.eval_toProgram`**).
**`encCheckFor φ`** is a register program: the table node by node; each line's K, S, CP or
modus ponens checks under a guard on its tag, re-deriving pointers from the line's own pointer so
that two registers suffice; and the target, each subformula of `φ` checked at the end of its
path from the last line's node. **`encProgram_eval`**: for `w ≥ 3`, the branching program
`encProgram φ` (width `2 · 2^(3w) + 1`, a level per bit read) ends in the sink 1 exactly on the
encodings of derivations of `φ`. For the sizes of the `A → A` example it has 1,641 levels of
1,025 nodes, and run on the encoding it accepts it (and rejects a corrupted one).
**`encProgram_width`**, **`encProgram_levels`** (`Lpl/EncSize.lean`): every level has
`2 · 2^(3w) + 1` nodes, and there are at most `(w + 1)(4M + 76N + size φ · (depth φ + 4)) + 1`
levels; so the program is polynomial in `2^w`, the number of lines and the size of `φ`.

**Every well-formed program, with no computation on the program** (`Lpl/Move.lean` …
`Lpl/Assembly.lean`). **`Program.reads_wf`**, **`Program.highway_wf`**: for every well-formed
program (every edge's target exists, no node has more than four in-edges) and every input, the
ant ends as the head of the sink the program computes, on that head's whole road, and runs away
on a highway. Beyond the standard axioms it uses about twenty fixed facts about the gadgets,
computed once: the turns and merges, the node in its own frame (its own route check for each
entry road and bit, its cells and junk avoiding the half-strips behind its entries and ahead of
its exits, its box), and the sink in its frame; none depends on the program. The rest is
proved: routes move with `G` (`routeOK_move`); the route check splits into its parts' checks and
separations (`routeOK_append`); every piece's visited cells and junk lie in boxes in lane and
along, for roads of every length (`road_zone_box`, `road_junk_box`); every edge passes its own
check for all its lengths (`edge_routeOK`) and ends at its target (`edge_end_ok`); and the
compiler's placement keeps everything else apart, by linear arithmetic: the edges of a channel
(`channel_edges_apart`: different sources, different merge roads, tracks 64 lanes apart), edges
and nodes (`edge_avoids_nodes`, `edge_own_node`), node parts (`nodePart_clear_edges`: the last
road into a node leaves its junk behind an entry), sinks and their final roads
(`sink_road_clear`). **`sound_of_wellFormed`** assembles them into the facts the composition over
stages needs (`Program.Sound`), which before needed a computed check of each program's catalogue.

**Any in-degree: join trees** (`Lpl/JoinTree.lean`, `Lpl/JoinProofs.lean`, standard axioms only).
**`joinTree`** inserts join levels wherever a node has more than four incoming edges: the edges
into each target are ranked, and the edge of rank `r` goes to join `r / 4` of its target, which
sends both bits on to the target; the join levels are split again until no node has more than
four. **`joinTree_wellFormed`**, **`joinTree_eval`**: for every program whose successors exist, the
program with join trees is well formed and computes the same; so **`reads_joinTree`**: the ant
runs every such program, whatever its in-degree.

**Langton's ant checks derivations** (`Lpl/Final.lean`). The branching program for derivations of
`φ` with join trees (`antProgram φ`) is a layout for the ant. **`Dims.ant_checks`**: for every size
(fields of `w ≥ 3` bits, any numbers of table nodes and lines), every formula `φ` and every input,
the ant started on the layout with the input's switch cells set ends as the head of sink 1 if the
input encodes a derivation of `φ` and of sink 0 otherwise, on that head's whole road, and then runs
away on a highway (`ant_highway`); the two heads differ (`sinkHeads_ne`). In terms of where the ant
ends (`antEnd`, its state after the run): **`Dims.ant_decides`**, it ends on the head cell of sink 1
exactly when the input encodes a derivation of `φ` (the two head cells differ,
`sinkOut_pos_ne`); **`Dims.ant_sound_pos`**, if it ends there, `φ` is provable;
**`ant_complete_pos`**, every derivation of `φ` has an input, its encoding, on which it ends there.
(`ant_sound`, `ant_complete` state the same through the program's value and the road.) Beyond the standard axioms these use only the fixed,
computed facts about the gadgets; nothing about the program, the formula or the input is computed.
**`Dims.antProgram_size`** (`Lpl/JoinSize.lean`, standard axioms only): the layout has levels of at
most `4 · 8^w + 2` nodes and at most `(3w + 3)((w + 1)(4M + 76N + size φ · (depth φ + 4)) + 1)`
levels, so it is polynomial in `2^w`, the numbers of table nodes and lines, and the size of `φ`
(join trees at most double the width, `joinTree_width`, and add at most `k` levels per level when
the width is below `2^(k-1)`, `joinTree_levels_le`).

**The ant accepts the prover's proofs** (`Lpl/ProverAnt.lean`). Every derivation fits a width,
`fitW` (`fits_fitW`). So **`ant_accepts_proof`**: whatever `proverG` returns for `φ`, the ant ends
on the head of sink 1 on its encoding; **`ant_accepts_tautology`**: for every tautology built from
`→` and `¬`, the prover returns a proof and the ant accepts it; and **`provable_iff_ant`**,
**`tautology_iff_ant`**: for such formulas, `φ` is provable, and is a tautology, exactly when some
layout of width at least 3 has an input on which the ant ends on the head of sink 1. These use the
same fixed gadget facts as `ant_decides`, and no others.

**The path theorem** (`Lpl/PathThm.lean`). A path is a list of gadgets (straight `k`, left
turn, right turn). `path_correct`: if the starting layout satisfies the invariant (`Inv.init`)
and the layout conditions `PathOK` hold along the path, then the ant ends on a highway whose
direction is given by `pathElt`, the **product in G of the path's gadget elements**. The
invariant tracks a head at `g`, its extra cells, the remaining switch cells, and a "junk"
bound on everything left behind the line. The conditions mention only group elements and
cell sets, never intermediate states. As a check that they can be met, `one_bit_via_paths`
re-derives the one-bit checker from the general theorem. Beyond the standard axioms,
`path_correct` depends only on the finite facts about the two turn gadgets' model runs.

**Staircases** (`Lpl/Stair.lean`). A staircase alternates south-west and south-east legs:
a south-west head turns left, a south-east head turns right. In the coordinates
`aC = ⟨q, (-2,-2)⟩` and `bC = ⟨q, (2,-2)⟩`, the debris a staircase leaves behind satisfies a
simple invariant (`OwnSW`, `OwnSE`). It is preserved by every move and keeps the debris off
every future road. `stair_pathOK` reduces the path conditions to `StairOK`, which constrains
only the layout's static switch cells. `stair_correct`: under `StairOK`, the ant ends on a
highway heading **south-west after an even number of turns and south-east after an odd
number**. Because the turn parity is the verdict, any Boolean function can be laid out as a
decision tree of staircases, given cells for both `x = 0` and `x = 1`. `one_bit_via_stairs`
checks the conditions on a concrete layout.

**Decision trees: the general checker theorem** (`Lpl/Trees.lean`). A `DTree` node drives `d`
periods to a switch for a literal "`x v = pol`". The ant turns if the literal holds and drives
on otherwise. The input is written into the grid as the switch cells of the true literals.
Every road, collision and final ray lies in a known box in the `(aC, bC)` coordinates, so the
staircase conditions reduce to integer inequalities: `stairCheck`, proved sound by
`stairCheck_sound`. **`DTree.correct`**: if the test passes for an input, the ant ends on a
highway, south-west after an even number of turns and south-east after an odd number.
**`phi3_checker`**: the satisfiability checker for `(a ∨ b) ∧ (¬a ∨ c) ∧ (¬b ∨ ¬c)`, laid out
as a parity tree with five switch cells. It is verified for all 8 inputs through the general
theorem, by arithmetic on cell coordinates. Its only computational facts are about the two
gadget models, each simulated once. No input requires simulating the ant.

**From any Boolean function to a layout** (`Lpl/Spacing.lean`). `compileL` compiles an ordinary
decision tree into a parity tree of switches. Reading `v` turns when `x v = true`, and a leaf
with the wrong turn parity gets a forced turn on a constant input bit whose cell is always
black. Distances follow a **tick layout**: each switch lands on the next multiple of a large
gap (1024) in its direction of travel, so every switch cell has its own position, far from
every other branch's road. `compileL_parity` proves **logical correctness for every tree**:
the turn parity equals the tree's value on every input (standard axioms only).
`two_var_checker` (the arithmetic test checked by Lean's kernel) and `three_var_checker`
(evaluated by `native_decide`: integer arithmetic on cell coordinates, no ant steps) cover
**every Boolean function of two and of three variables**: on every input, the ant ends
south-east exactly when the function is true. A Python simulation of the real ant on spaced
layouts (runs of up to 400,000 steps) agrees.

Earlier checkers (Checker1–3) were explicit, finite constructions verified by simulating
every input. Status of the general compiler: `DTree.correct` proves every decision-tree layout correct for each input that passes the arithmetic test `stairCheck`. **The general theorem is proved** (`Lpl/SpacingProof.lean`, `Lpl/SpacingProof2.lean`). Every
switch cell of a compiled tree of any size lies in a predicted zone (`compileL_cells_zone`).
An induction that tracks which black cells lie outside each subtree, and why they are safe
(`ExtOK`), shows that every compiled tree passes the arithmetic test on every input
(`compileL_check`, standard axioms only). Together with the logical half and the checker theorem:

> **`ant_computes`**: for every decision tree `t`, hence every Boolean function, and every
> input `x`, the ant on the compiled layout with `x` written into the grid ends on a highway
> heading south-east **if and only if** `t` is true on `x`.

Beyond the standard axioms, it depends only on finite facts about the two gadget models,
each simulated once. No input, and no tree, requires simulating the ant.

> **`every_function`** (`Lpl/EveryFunction.lean`): for every `n`, every
> `f : (Fin n → Bool) → Bool` and every input `b`, the ant on `layoutOf n f`, with `b`
> written into the grid, ends on a highway heading south-east **if and only if** `f b = true`.

The layout uses the truth-table tree of `f` (`BTree.ofFun`, proved correct by
`BTree.eval_ofFun`). The input encoding `encodeInput` writes the `n` bits as variables
`0, …, n-1` and sets one extra constant bit, whose switch cell is always black.

**Example: the ant checks resolution proofs** (`Lpl/ResolutionChecker.lean`). For the
unsatisfiable formula `F = (x ∨ y) ∧ (x ∨ ¬y) ∧ (¬x ∨ y) ∧ (¬x ∨ ¬y)`, a 3-step resolution
refutation is encoded in 21 bits. The checker is sound (`accepts_sound`: if it accepts, no
assignment satisfies `F`). By `every_function`, on each of the 2²¹ inputs the ant runs
south-east exactly when the input is a valid refutation (`ant_checks_resolution`), so a
south-east verdict guarantees `F` is unsatisfiable (`ant_verdict_sound`). The refutation
"x, ¬x, ⊥" is accepted (`ant_accepts_refutation`), and a near miss with the wrong pivot is
rejected. The layout has about two million switch cells, but nothing needs to be built or
simulated: the theorem covers it symbolically.

**A compact checker you can run** (`Lpl/CompactChecker.lean`, `tools/run_checker.py`). Only 4
of the 2²¹ inputs are valid refutations, so the truth table can be pruned: the decision tree
`resTree` reads the proof one bit at a time and rejects as soon as no valid refutation starts
with the bits read so far. It has 77 branch nodes, and the compiled layout has 116 switch cells.
`resTree_correct` checks that the pruned tree agrees with `Res.checker` on all 2²¹ inputs, and
then `ant_checks_resolution_compact` and `ant_verdict_sound_compact` give the same verdicts as
above, for this layout. `tools/ExportLayout.lean` exports the cells straight from the compiler,
and `tools/run_checker.py` writes a proof into the grid and runs the ant:

```sh
python3 tools/run_checker.py                                  # refutation and wrong pivot
python3 tools/run_checker.py --proof 000100101011010011010 --png route.png
```

The refutation is accepted (the ant is on a south-east highway, past every switch cell, by
step 1,500,000), and the wrong pivot is rejected (south-west, by step 1,650,000). Each run takes
a few seconds. As an independent check, the simulation agrees with the checker on 190 inputs: the
4 valid refutations, every single-bit change of each, all zeros, all ones and 100 random inputs.

## A barrier for the highway conjecture

`Lpl/Barrier.lean`. Colours live in 𝔽₂, so finite grids form a vector space over 𝔽₂, added by
symmetric difference. **`no_linear_readout`**: there is no map `ψ` from grids to 𝔽₂, linear for
symmetric difference, and no constant `k`, such that every grid whose ant ends on a period-104
highway runs south-east exactly when `ψ(grid) + k = 1`. The proof uses the four grids of the
two-input AND layout: they add up to zero (`andGrid_sum`, checked by the kernel), so any linear
`ψ` sums to `0` over them, but their verdicts (AND) sum to `1`. The same applies to any readout
through an abelian group followed by a homomorphism to 𝔽₂.

**Every finite abelian group** (`Lpl/Barrier2.lean`). More generally, let `A` be any finite
abelian group, `ψ` any map from grids to `A` that adds up over disjoint sets of cells (so `ψ`
of a grid is a sum of weights in `A`, one per black cell), and `P` any property of elements of
`A`. **`no_finite_abelian_readout`**: it is false that every grid whose ant ends on a
period-104 highway runs south-east exactly when `P(ψ(grid))`. This rules out the number of
black cells mod `m`, weighted counts, coordinate sums mod `m`, and so on, together with any
rule for turning the value into a verdict. The proof uses the ant's OR of `n = |A|` bits. The
compiler lays it out as one switch cell per bit, at distinct positions away from the seed
(`orComb_cells`, `orGrid`). By pigeonhole, two of the `n + 1` grids "first `k` bits on" have the
same value, so some block of bits adds `0` to `ψ`. The input with exactly that block on then
has the same value as the all-zero input, but OR separates them. `no_linear_readout'`
recovers the 𝔽₂ theorem as a special case. Finiteness cannot be dropped: grids embed additively
into the free abelian group on the cells, and any verdict is a property of that embedding.

This is the input-side counterpart of `abelian_readout_trivial`, which says that abelian
quotients of `G` cannot see a highway's cycle. Because the ant computes every Boolean function,
a proof of the conjecture cannot follow the highway's direction through a counting or parity
invariant of the starting grid. It must allow the direction to depend on the grid in
arbitrarily complicated ways.

**What the barrier cannot do** (`Lpl/ReadoutLimits.lean`, standard axioms only). The barrier is a
proof by contradiction through pigeonhole: two grids with the same readout and different
answers. So it needs a question with two answers. `ReadoutDecides Q` says that an additive readout
through a finite abelian group decides `Q` for every state. **`readoutDecides_const`**: a question
with one answer is decided by the zero readout into `ZMod 1`; **`two_answers_of_not_readoutDecides`**:
if no readout decides `Q`, both answers occur. Under the conjecture every ant settles, so
**`readoutDecides_settling`**: settling is decided by a readout, and
**`not_conjecture_of_settling_barrier`**: a readout barrier for settling would disprove the
conjecture. The barriers limit how the conjecture can be proved; they cannot supply the
contradiction a proof of it needs. The same holds for the single-axiom barrier
`no_finite_readout` below.

The same file draws **the boundary** in one theorem. Encoding a question into ants, read off as
"the ant settles", only works for a question with a "no" answer somewhere, and under the
conjecture every ant says "yes" (`no_encoding_two_answers`). So, side by side with
`no_encoding_of_conjecture` for halting, no encoding of derivability from Ulrich's u4 works under
the conjecture, because `p → p` does not follow from u4 (`no_u4_encoding_of_conjecture`,
`u4_encoding_refutes_conjecture`). **`conjecture_boundary`**: the conjecture implies that settling
is decided by a finite readout and that neither halting nor u4-derivability can be encoded as
settling. Every implication runs from the conjecture: a barrier for settling, a working encoding,
or any question with two answers carried by settling would each refute it, and none of them can
prove it.

## The conjecture restated: every ant becomes a head

`Lpl/HeadIff.lean`, standard axioms only. A **head** at `g ∈ G` (`IsHead g s`) is a state
that, on the half-plane ahead of the ant, looks exactly like the seed moved by `g`. Every
checker above ends in one, and its verdict is the direction `g` points. `IsHead.highway`
already said that a head stays on the classic highway forever. **`isHead_iff_classic`** proves
the converse: an ant ends on a period-104 highway with the seed's word (the classic highway
that appears from a blank grid) **if and only if** at some step it is a head at some `g`.

The proof of the hard direction places a copy of the seed, moved by `g`, at the ant's position
and heading. The two are highways with the same word, so they read the same bits forever
(`readBit_eq_of_word`), walk side by side, and flip the same cells. So the difference between
their grids never changes (`twin_run`, the conserved difference from `Lpl/Completeness.lean`).
After enough periods, every cell that was black at the start is behind both ants. There the
difference is zero, so on the half-plane ahead the ant's grid equals the moved seed's grid.

**`classicHC_iff_heads`**: the classic highway conjecture (`ClassicHC`: every finite
configuration ends on the classic highway) holds **if and only if** every finite configuration
eventually becomes a head, that is, ends the way the checkers end. This restates the conjecture
in terms of G and the gadgets. It does not prove it. `ClassicHC` asks for the classic highway
specifically. It implies the usual conjecture, which allows any highway, and the two are equal
if the classic highway is the only one that finite configurations reach, as every simulation
so far suggests.

## The logical form of the conjecture

`Lpl/Pi2.lean`, standard axioms only. The certificate check is primitive recursive
(`prim_lcert`), and certificates are complete (`cert_complete`). So:

* **"The ant settles" is Σ₁** (`hasHighway_iff_settles`). It holds exactly when some number
  `k` passes the primitive recursive test `settles l k`, which decodes `k` as a certificate
  `(T, P, m)` and checks it. A configuration that settles always has a finite witness that can
  be checked.
* **"The ant never settles" is Π₁** (`never_settles_iff`). Every `k` fails the test.
* **Settling is semi-decidable** (`settles_re`). The set of configurations whose ant settles is
  recursively enumerable (Mathlib's `REPred`).
* **The conjecture is Π₂** (`highwayConjecture_pi2`). There is a primitive recursive
  `R : ℕ → ℕ → Bool` with: the highway conjecture holds if and only if `∀ n, ∃ k, R n k`. Here
  `n` codes a finite configuration and `k` a certificate.

The conjecture is therefore exactly as hard to state as statements like "this program halts on
every input". Π₂ statements can, in principle, be independent of the usual axioms (Goodstein's
theorem and the Paris–Harrington theorem are classical examples for Peano arithmetic). Nothing
here suggests that the conjecture is. The asymmetry is what matters. Every configuration that
settles can be shown to settle by a finite check, so the only statements about single
configurations that could lack a finite witness are those saying an ant never settles. A
counterexample to the conjecture would be one of those.

## Bunimovich–Troubetzkoy: the path is unbounded

`Lpl/Unbounded.lean`, standard axioms only. **`unbounded`**: from every starting state, for
every `R`, the ant eventually leaves the square `[-R, R]²`. Equivalently, it visits infinitely
many cells (`positions_infinite`). This is the theorem of Bunimovich and Troubetzkoy (1992),
also known as the Cohen–Kong theorem: the only general fact proved about the ant from finite
configurations.

The proof:

1. **Parity** (`par_run`). Each step turns a quarter-turn and moves one cell, so
   `x + y + heading` (mod 2) is constant. Every visit to a given cell arrives along the same
   axis.
2. **If the path were bounded**, some cells would be visited infinitely often, and after some
   time only those. Take such a cell `c` with the largest `x + y`.
3. Eventually the ant can neither arrive at `c` from the north or east nor leave it to the north
   or east, since those neighbours have larger `x + y`. So it always arrives moving the same
   way (north, or always east, by parity) and leaves moving south or west. That forces the same
   colour at `c` on every visit.
4. But each visit flips `c`'s colour, and nothing else changes it in between. Contradiction.

**`highway_moves`**: as a corollary, every highway has a nonzero displacement over four periods
(after which it faces the same way again). So no highway is a closed loop, which earlier
results in this project had to treat as a separate case.

The model only has finitely many black cells, so the theorem is stated for finite
configurations. The argument itself never uses finiteness.

## Every highway's cycle lies in [G, G]

`Lpl/HighwayCycle.lean`, standard axioms only. On a highway, each period moves the ant by the
same cycle element of G. Bunimovich–Troubetzkoy pins that element down for **every** highway,
not just the classic one:

* **`cycle_rot_zero`**: the cycle has no rotation. If it turned by a quarter- or half-turn, then
  four periods would compose to a motion with no translation (`pow_four_trans`), the ant would
  return to the same place every four periods, and its path would be bounded.
* **`cycle_trans_ne_zero`**: the cycle's translation is not zero.
* **`cycle_trans_even`**: the translation `(a, b)` has `a + b` even, by the parity invariant
  `x + y + heading` (mod 2).
* **`cycle_abelian_trivial`** and **`cycle_mem_commutator`**: the translations with even
  coordinate sum are generated by two commutators, `⟨0, (1, 1)⟩` and `⟨0, (-1, 1)⟩`. So every
  highway's cycle lies in the commutator subgroup [G, G], and every homomorphism from G to an
  abelian group sends it to 1.
* **`period_even`**: every highway's period is even.

This generalises `abelian_readout_trivial` from the classic highway to all highways, including
any highways not yet discovered. Every abelian readout sees every highway's period as the
identity, so abelian readouts cannot tell highways apart. Telling them apart, for example by
direction as the checkers do, needs a non-abelian readout such as G′.

## The classic highway fills the even half of G′

`Lpl/ParitySubgroup.lean`, standard axioms only.

* **The parity homomorphism.** `χ : G → ℤ/2`, `χ(r, (a, b)) = r + a + b (mod 2)`, is a
  homomorphism. Each step turns by an odd amount and moves by a vector with odd coordinate
  sum, so every walk lies in its kernel `K`, the **even motions**, a subgroup of index 2
  (`walk_mem_K`).
* **G′ made concrete.** The normal closure of the classic cycle is exactly the group of
  translations by the lattice `{(a, b) | a even, a + b ≡ 0 (mod 4)}` (`N_eq_TL`). So equality
  in G′ can be decided from a key in `ℤ/4 × ℤ/2 × ℤ/4` (`pi_eq_iff_kappa`), and G′ has exactly
  32 elements (`card_Gprime`).
* **The even half.** `K′ = π(K)` has exactly 16 elements (`card_K'`), and its lift back to G
  is exactly `K` (`comap_K'`), because `N ≤ K`.
* **`classic_visits`**: for any ant on the classic highway, the walk through one period,
  read in G′, visits **every** element of `K′` and nothing else. The subset of G′ traced out
  by the highway is a whole subgroup, half of G′, and its lift to G is the subgroup of even
  motions. The 104 prefixes of the highway's word are checked by Lean's kernel.

* **The odd half.** The other 16 elements of G′ are exactly the images of the odd motions
  (`odd_half`, `card_odd_half`). They form a coset, not a subgroup, since the identity is even
  (`one_not_odd`). No walk ever reaches them; a bare quarter-turn and a unit sideways shift are
  examples of odd motions (`quarter_turn_odd`, `unit_shift_odd`).
* **Absolute frames.** Measured from the origin facing north, the ant's frame is its starting
  frame times its walk (`frameMotion_run`), so it stays in the half it started in for ever
  (`frame_half`). `χ` of the frame is exactly the parity invariant `x + y + heading` from the
  Bunimovich–Troubetzkoy proof (`chiAdd_frame`). The seed starts at the origin facing west, an
  odd frame, so its ant lives in the odd half for ever (`seed_frames_odd`), while its walk,
  measured from its own start, stays in the even half.

So the highway does not wander through some irregular part of G′. Parity splits G′ into two
halves of 16. Every walk stays in the even half, the classic highway covers all of it in every
period, and the ant's absolute frame stays in whichever half its starting parity picks.

## The ant loses no information: a lossless identity for proofs

`Lpl/Reversible.lean` and `Lpl/ProofIdentity.lean`, standard axioms only.

* **The ant can be run backwards** (`unstep`, `unstep_step`, `step_unstep`). From the state
  after a step, the previous state is recovered exactly: the ant came from the cell behind it,
  that cell's old colour is its current colour flipped, and the old heading follows from that
  colour. So each step is a bijection of states (`stepEquiv`), running for `n` steps is
  one-to-one (`run_injective`), and `n` steps back undo `n` steps forward (`unrun_run`).
* **Stopping when you like loses nothing** (`settled_injective`). For any rule choosing when to
  stop, such as "when the highway starts", the stopping time together with the grid at that
  time determines the starting grid.
* **Different proofs give different grids** (`proofGrid_injective`). In the compact resolution
  checker, each of the 21 bits owns a switch cell that no other bit shares and that is not in
  the seed (`own_cells`, checked by the kernel).
* **`proof_identity_injective`**: together, different proofs always end in different grids,
  whatever the stopping rule. The settled grid is a lossless identity for the proof. It is not
  a compression or a hash: it carries all the information of the proof, rearranged by the ant.

## Proof types: the route the ant takes

`Lpl/ProofTypes.lean`, standard axioms only. In every compiled layout the ant follows a
staircase. The **route** of an input is that staircase: the distances between the ant's turns
and the switch cells it turns at. It is a natural **proof type**.

* **`route_determines_verdict`**: for **every** compiled layout, inputs with the same route get
  the same verdict, because the verdict is the parity of the number of turns
  (`eval_eq_route`, `verdict_factors`).
* This gives a hierarchy of ways to tell proofs apart, from finest to coarsest:
  identity (every proof distinct, `proof_identity_injective`) → route (proof type) → verdict.
* For the compact resolution checker both steps are strict, by examples checked by the kernel:
  two different proofs that go wrong at the same place share a route
  (`route_coarser_than_identity`), and two rejected proofs that go wrong at different places
  have different routes (`verdict_coarser_than_route`).

In the resolution checker the route records where a proof first goes wrong, or, for a valid
proof, which of the 4 refutations it is.

**Exactly 78 proof types** (`Lpl/ProofTypeCount.lean`, standard axioms only). Checking all 2²¹
inputs is out of reach for Lean's kernel, so the count is structural:

* **`route_of_decisions`**: for **every** compiled layout, the route depends only on the answers
  the decision tree reads before reaching a leaf. Inputs that reach the same leaf take the same
  route, and every input reaches one of the tree's leaves (`decisions_mem_leafPaths`).
* The resolution checker's tree has 78 leaves. A representative proof reaches each one, and
  their 78 routes are all different (`rep_decisions`, `rep_routes_nodup`, checked by the kernel).
* **`card_proofTypes`**: so the 2²¹ possible proofs have exactly 78 proof types.
* **`accepted_types`**, **`rejected_by_step`**: 4 types are accepted, one for each valid
  refutation, and the 74 rejected types split 18, 28 and 28 by the resolution step at which the
  proof first goes wrong.

## The G′ tag of a proof

`Lpl/ProofTag.lean`, standard axioms only. The correctness proof follows the ant to a final head
whose motion is determined by the route (`finalHead`, via `pathElt_stair`). Its image in G′ is
the proof's **G′ tag**.

* **Straight stretches vanish in G′.** A stretch of `d` periods moves by `d • (-2, -2)`, which
  lies in `N`. Only turns leave a trace: a left turn adds `(1, 1)` to the position's key and a
  right turn adds `(0, 3)`, whatever the distances (`pkey_left`, `pkey_right`).
* **`tag_of_length`**, **`tag_mod_four`**: for **every** compiled layout, the tag depends only
  on the number of turns, and only on that number mod 4. The four tags are listed in
  `tag_values`; 0 turns (mod 4) gives the identity (`tag_zero`).
* **`verdict_of_tag`**: the tag determines the verdict, through its rotation.

So a proof's classifications form a chain, from finest to coarsest:

> identity → route (78 types) → number of turns → G′ tag → verdict.

For the resolution checker (`resolution_tags`, `card_proofTags`): the 78 proof types use 7
different numbers of turns (0, 2, 4, 6, 8 and 10 for rejected proofs, 9 for accepted ones), and
the 2²¹ proofs have exactly 3 G′ tags. All 4 accepted types share one tag. The 74 rejected types
split between the other two, by whether their number of turns is 0 or 2 mod 4.

**G itself separates every proof type** (`proofHead_eq_iff`, `card_proofHeads`). Before passing
to G′, the final head motion in G is different for each of the 78 proof types: two resolution
proofs end at the same head exactly when they have the same route. So G is exactly as fine as
the route, while G′ collapses the 78 types to 3. Separating them inside a finite quotient of G
needs a large one. By computation, the smallest rotation-preserving quotient G/Λ that does it
has 1,924 elements, and which quotient is smallest depends on the layout's coordinates, not on
the proofs.

## What each part of a checker contributes: the turn-count formula

`Lpl/TurnCount.lean`, standard axioms only. In every compiled layout the ant turns for two
reasons only: at the switch cell of each **true fact the checker consults** (each variable read
on the decision path whose value is `true`), and at most once more at the end, on the constant
bit, as a **correction** when the parity of those turns does not already match the verdict.

* **`turns_formula`**: the number of turns on the route is the number of `true` answers on the
  decision path (`BTree.trueFacts`), plus 1 exactly when the verdict differs from their parity.
  `turns_le`: so it is that count or one more.
* Example (`refutation_turns`): the valid refutation consults 9 true facts, its 9 one-bits, and
  needs no correction, so its route has 9 turns.

So an atomic piece of a checker affects the rest of the path only through the true facts it
consults. When their number is odd it swaps the direction (south-west and south-east) of every
later leg, and it adds to the turn count, which G′ reads mod 4. For example, compiled on its
own and reading `B` first, `B ⇒ A` has three route shapes (a computation, not yet a theorem):
when `B` is false the ant never reaches `A`'s cell and turns once, as a correction (vacuous
truth); when both hold it turns at `B`, at `A`, and once more (truth by evidence); and when `B`
holds without `A` it turns at `B` and once more (refutation). The two kinds of truth get
different G′ tags.

## Composition in G: a route's element is the product of its pieces

`Lpl/Composition.lean`, standard axioms only. A route is a list of gadgets, straight stretches
and turns, and its element of G is their ordered product.

* **`gadgetsElt_eq_prod`**, **`gadgetsElt_append`**: the element of a list of gadgets is the
  product of their elements, so joining pieces multiplies their elements, in order.
* **`straight_add`**: consecutive straight stretches merge, so where a split falls inside a
  straight stretch does not matter.
* **`stairElt_append`**, **`finalHead_append`**: splitting a route into two consecutive pieces
  factors its element. The second piece starts in the direction the first one ends in
  (`dirAfter`), which is how an odd number of turns in one piece changes the next.
* **`pi_straight`**, **`pi_stairElt_length`**, **`pi_finalHead_append`**: in G′ every straight
  stretch vanishes, so a piece's factor depends only on its starting direction and its number
  of turns (`pieceTag`), not on its distances or its position in the layout. In G′ each
  component of a checker contributes a factor independent of its context, and the whole route's
  image is the product of these factors.

In G the factors do depend on the distances, which carry where each turn happens. That is why G
tells all 78 resolution proof types apart while G′ sees only 3.

## Collapsing a checker's logic

`Lpl/Collapse.lean`, standard axioms only. A test whose two branches do the same thing cannot
affect the verdict. On the ant's path it is a switch cell where turning or not makes no
difference to the answer. `BTree.collapse` removes every such test, bottom-up.

* **`eval_collapse`**: collapsing preserves the verdict on every input. **`collapse_idem`**:
  collapsing again changes nothing. **`leafCount_collapse_le`**: it never adds leaves, so never
  adds proof types.
* **`collapse_canonical`**: for a fixed reading order (variables tested in increasing order on
  every branch), two checkers that agree on every input collapse to the **same** tree. After
  collapsing, the tree and its number of leaves belong to the logic, not to how the checker was
  built (`canonical`, proved by induction on the two trees together).
* **`resTree_collapsed`**, **`resolution_canonical`**: the compact resolution checker is already
  collapsed, and every checker for the same function that reads the bits in order 0, 1, …, 20
  collapses to it and has at least its 78 leaves. So 78 is the canonical number of proof types
  for that reading order.
* **`order_matters`**: the reading order does change the collapsed tree. For the multiplexer
  "if `a` then `b` else `c`", reading `a` first gives 4 leaves, and reading `c` first gives 6.
  For the resolution checker, a computation (not a theorem) finds 76 leaves when the bits are
  read in reverse, and between 56 and 80 over 3,000 random orders. An order-free count would be
  the minimum over all reading orders.

## Collapsing a path to its G′ factors

`Lpl/Collapse2.lean`, standard axioms only. Split a route into consecutive pieces, one per
component of a checker for instance, and replace each piece by its G′ factor (`collapse2`).

* **`pi_stairElt_flatten`**, **`tag_eq_collapse2`**: however the route is split, the collapsed
  pieces multiply, in order, to the route's G′ tag.
* **`pieceTag_mod_four`**: four turns in a row cancel in G′ (`four_turns`), so a piece's factor
  depends only on its entry direction and its number of turns mod 4. There are just 8 collapsed
  components (`pieceTag_values`).
* **`collapse2_mod`**: a whole path collapses to the list of its pieces' turn counts mod 4.
* **`verdict_of_collapse2`**: the collapsed path still determines the verdict, for every compiled
  checker and every way of splitting its route.

This is the coarsest collapse that keeps the answer: each component of a checker becomes one of
8 symbols (entry direction, turns mod 4), and the verdict is read off their product. Everything
about where the turns happen, which is what tells proof types apart, is discarded.

## The shortest refutation of the example formula

`Lpl/ShortestProof.lean`, standard axioms only. The collapses above optimize the **checker**,
not the proof being checked. Whether a proof is itself optimal is a separate question. For the
example formula `F = (x ∨ y) ∧ (x ∨ ¬y) ∧ (¬x ∨ y) ∧ (¬x ∨ ¬y)` it is settled here:

* **`three_steps_suffice`**: resolving on `y` twice and then on `x` refutes `F` in 3 steps.
* **`no_short_refutation`**: no list of fewer than 3 resolution steps is accepted, whatever
  indices and pivots it uses. Indices range over all natural numbers; a step pointing past the
  end of the clause list makes the run invalid (`run_cons_some`), and the finitely many
  remaining cases are checked by the kernel.
* **`shortest_refutation`**: so the shortest refutation of `F` has exactly 3 steps, and
  **`accepted_are_shortest`**: every proof the 21-bit checker accepts is a shortest one.

In general, finding a shortest resolution refutation is computationally hard, so there is no
efficient way to reduce an arbitrary proof to a shortest one. For a fixed small formula, as
here, checking every shorter candidate settles it.

## What axioms look like to the ant

`Lpl/Axioms.lean`, standard axioms only. Propositional formulas (variables, ¬, ∧, ∨, →) are
compiled into checkers **following their syntax**, by short-circuit evaluation: read the
formula left to right and stop as soon as the answer is known (`Form.toTree`, proved correct by
`checker_eval`).

* **`tautology_iff_memCollapse`**: a formula is a tautology exactly when its checker collapses to
  the single leaf "true". (`memCollapse` is collapse with memory: along each branch it remembers
  the answers already read, so a variable read twice, as in `A → (B → A)`, is resolved.) So
  semantically **every axiom looks the same**: the trivial checker that always says yes.
* What tells axioms apart is **how** they are true. Each assignment sends the ant along a route
  that records which facts the formula consulted, and its number of turns is the number of true
  facts consulted, plus a correction. **`axiom_profiles`** gives the turn counts of each
  formula's distinct routes, and **`profiles_distinct`** shows they are all different, though all
  six are tautologies (`axioms_are_tautologies`):

| formula | routes | turns on each route |
|---|---|---|
| K: `A → (B → A)` | 3 | 1, 1, 3 |
| S: `(A → (B → C)) → ((A → B) → (A → C))` | 4 | 1, 3, 3, 7 |
| DN: `¬¬A → A` | 2 | 1, 3 |
| EM: `A ∨ ¬A` | 2 | 1, 1 |
| CP: `(¬B → ¬A) → (A → B)` | 4 | 1, 1, 1, 3 |
| MP: `(A ∧ (A → B)) → B` | 3 | 1, 3, 5 |

Excluded middle is the flattest: both its routes consult a single true fact. S is the deepest:
when `A`, `B` and `C` are all true it consults 7 true facts before it is settled. K's 1-turn
routes are its vacuous truths: when `A` is false the ant never reads `B`. The fingerprint
belongs to the formula **as written**, with its evaluation order; a logically equivalent formula
can have a different one.

## A Hilbert system, and the first lemma `A → A`

`Lpl/Hilbert.lean`, standard axioms only. The axioms become **schemas**: any formulas may be
substituted for `A`, `B`, `C` (`Form.subst`). With the single rule **modus ponens** (from `P`
and `P → Q`, conclude `Q`), the schemas K, S and CP form Łukasiewicz's standard system for `→`
and `¬` (`Provable`).

* **`soundness`**: every provable formula is a tautology, so every lemma, like every axiom,
  collapses to the trivial checker "true" (`provable_collapses`).
* **`checkDeriv`**: a Boolean derivation checker. A derivation is a list of lines, each a formula
  with its justification: an axiom instance (which schema, and what is substituted) or modus
  ponens from two earlier lines. **`checkDeriv_sound`**: every line of a checked derivation is
  provable.
* **The first lemma.** The classic 5-line derivation of `A → A`:
  1. `(A → ((A → A) → A)) → ((A → (A → A)) → (A → A))` (S, with `A`, `A → A`, `A`)
  2. `A → ((A → A) → A)` (K, with `A`, `A → A`)
  3. `(A → (A → A)) → (A → A)` (modus ponens, 2 and 1)
  4. `A → (A → A)` (K, with `A`, `A`)
  5. `A → A` (modus ponens, 4 and 3)

  **`idDeriv_checks`**: the derivation checker accepts it (checked by the kernel), so
  `A → A` is provable (`provable_A_imp_A`). **`provable_id`**: and `⊢ P → P` for every formula
  `P`, by the same five steps.
* **`id_fingerprint`**: as a statement, `A → A` has the route fingerprint `[1, 3]`, the same as
  `¬¬A → A`. The two statements look alike to the ant, though their proofs differ.

## The ant checks derivations: the proof of `A → A` gets a route

`Lpl/DerivChecker.lean`. Derivations of any size are not a fixed-size Boolean function, so this
checker fixes the **shape** of the classic derivation of `A → A` and encodes the choices within
it: lines 1, 2 and 4 are axiom instances, each encoded in 5 bits (the schema, 2 bits, and what
is substituted for `A`, `B`, `C`, either `A` or `A → A`), and lines 3 and 5 are modus ponens as in
the classic derivation. That gives 15 bits, 32,768 candidate derivations.

* `skelChecker` accepts a candidate exactly when the derivation checker accepts it and it ends in
  `A → A`. **`skelChecker_sound`**: an accepted candidate really derives `A → A`.
* **`ant_checks_derivations`**: compiled through its pruned decision tree, the checker runs on the
  ant: on every candidate, the highway runs south-east exactly when the candidate is a
  derivation of `A → A`. That the pruned tree computes the checker on all 32,768 inputs
  (`skelTree_check`) is evaluated by `native_decide`; checking it in Lean's kernel exhausted the
  memory of the 8 GB machine this was developed on.
* **`skel_types`**: exactly 4 candidates are accepted, and the 32,768 candidates have exactly 21
  proof types.
* **`skel_collapse`**: the 4 accepted candidates differ only in what is substituted for `C` in
  the two K lines, which K never uses. Collapsing the checker removes those tests: 14 proof types
  remain, and the 4 accepting leaves become **one**. Up to choices that cannot matter, this shape
  has a unique proof of `A → A`.
* **`id_route`**: the classic derivation consults 3 true facts and takes 3 turns, while the
  statement `A → A` has the fingerprint `[1, 3]`. The proof and the statement are different
  objects to the ant.

## The deduction theorem, and new lemmas

`Lpl/Deduction.lean`, standard axioms only.

* **`Derives Γ f`**: `f` can be derived from the assumptions `Γ`, using instances of K, S and CP
  and modus ponens. With no assumptions it is provability (`derives_empty_iff`); more
  assumptions never hurt (`Derives.weaken`).
* **`deduction`**: if `Q` can be derived from `Γ` together with `P`, then `P → Q` can be derived
  from `Γ` alone, and conversely (`deduction_iff`). The proof is the classic induction over
  derivations: an axiom or assumption `Q` gives `P → Q` by K, the assumption `P` itself gives
  `P → P` (`provable_id`), and modus ponens is carried through by S.
* New lemmas, for all formulas `A`, `B`, `C`, each found by reasoning from assumptions and then
  discharging them with the deduction theorem:
  * **`hyp_syllogism`**: `⊢ (A → B) → ((B → C) → (A → C))`;
  * **`dn_elim`**: `⊢ ¬¬A → A`, from K and two instances of CP;
  * **`dn_intro`**: `⊢ A → ¬¬A`, from `dn_elim` and CP.

  By soundness each is a tautology (`new_lemmas_tautologies`).

## Towards completeness: four more lemmas

`Lpl/HilbertLemmas.lean`, standard axioms only. Soundness says every provable formula is a
tautology. The converse, **completeness**, is proved in the next section: every tautology built from `→` and
`¬` is provable. Kalmár's proof of it needs seven lemmas. `dn_elim`, `dn_intro` and the axiom
CP are three; here are the other four, for all formulas `A`, `B`:

* **`neg_imp_any`**: `⊢ ¬A → (A → B)`: a contradiction implies anything;
* **`contrapose`**: `⊢ (A → B) → (¬B → ¬A)`: contraposition, the converse direction of CP;
* **`imp_neg_imp`**: `⊢ A → (¬B → ¬(A → B))`: a true `A` and a false `B` make `A → B` false;
* **`imp_cases`**: `⊢ (A → B) → ((¬A → B) → B)`: proof by cases on `A`.

Each is found by reasoning from assumptions and discharging them with the deduction theorem,
and by soundness each is a tautology (`kalmar_lemmas_tautologies`).

## Completeness: provable = tautology

`Lpl/Kalmar.lean`, standard axioms only, following Kalmár's proof (see E. Mendelson,
*Introduction to Mathematical Logic*, §1.4). `Form.ImpNeg f` says `f` uses only variables, `¬`
and `→`. Under a truth assignment `x`, `f.signed x` is `f` if `f` is true and `¬f` if it is false;
the **literal** of a variable is the variable signed this way, `p` or `¬p`.

* **`kalmar`** (Kalmár's lemma): from any assumptions that include the literals of `f`'s
  variables, `f.signed x` can be derived. Each row of the truth table becomes a derivation. The
  proof is an induction on `f`, and the four lemmas above, with `dn_intro` and K, are exactly
  its cases.
* **`eliminate`**: a variable can be dropped from the assumptions when the conclusion follows
  from it and from its negation (proof by cases, `imp_cases`).
* **`completeness`**: so a tautology, derivable from the literals of every row, is derivable
  from none of them: it is provable. With soundness:

  **`provable_iff_tautology`**: for a formula built from `→` and `¬`, `Provable f` holds
  exactly when `f` is true under every assignment.
* **`Provable.subst`**: substituting formulas into a provable formula keeps it provable, so
  (**`completeness_subst`**) every substitution instance of such a tautology is provable, even
  when the substituted formulas use `∧` and `∨`. For example **`peirce`**:
  `⊢ ((A → B) → A) → A` for all formulas `A`, `B`, with no derivation written by hand.

Formulas whose own connectives include `∧` or `∨`, such as `A ∨ ¬A`, are outside the system's
language, and the axioms K, S and CP say nothing about them. The next section brings them in.

## `∧` and `∨` by translation: provable = tautology = collapses to "true"

`Lpl/Translate.lean`, standard axioms only. `∧` and `∨` become abbreviations: `A ∧ B` is
`¬(A → ¬B)` and `A ∨ B` is `¬A → B`, and `Form.tr` translates every connective of a formula. No
axioms are added, so `Provable`, the derivation checker and the optimality certificates are
unchanged.

* **`Form.eval_tr`**: a formula and its translation are true under the same assignments;
  **`Form.tr_of_impNeg`**: formulas built from `→` and `¬` are left as they are.
* **`provable_tr_iff`**: for **every** formula `f`, the translation of `f` is provable exactly
  when `f` is a tautology.
* **`provable_tr_iff_collapse`**: with `tautology_iff_memCollapse`, three descriptions of the
  same formulas agree, for every formula `f`:

  > `f` is provable (translated) ↔ `f` is a tautology ↔ the ant's checker for `f` collapses
  > to the single leaf "true".

* **`six_axioms_provable`**: all six formulas of the fingerprint table, excluded middle and
  `(A ∧ (A → B)) → B` included, are provable once translated; **`excluded_middle`**: `⊢ A ∨ ¬A`
  for every formula `A`.

## Strong completeness: derivable = follows, for any assumptions

`Lpl/StrongCompleteness.lean` and `Lpl/Compactness.lean`, standard axioms only. `Entails Γ f`
(`Γ ⊨ f`): every assignment that makes all of `Γ` true makes `f` true. Completeness is the case
of no assumptions; here `Γ` is any set of formulas, finite or infinite.

* **`strong_soundness`**: `Γ ⊢ f` implies `Γ ⊨ f`.
* **Finitely many assumptions** (`derives_iff_entails_finite`). Fold the assumptions into one
  formula `g₁ → (g₂ → … → f)`. If `f` follows from them, this formula is a tautology, so it is
  provable by completeness, and modus ponens with each `gᵢ` recovers `f`.
* **The compactness theorem** (`compactness_sat`): if every finite part of `Γ` can be made true,
  one assignment makes all of `Γ` true. The proof is topological. Assignments are the points of
  the Cantor space `ℕ → Bool`, which is compact by Tychonoff's theorem; a formula reads only
  finitely many variables, so the assignments making it true form a closed set
  (`Form.continuous_eval`); and closed sets in a compact space with the finite intersection
  property have a common point. **`compactness`**: so what follows from `Γ` follows from
  finitely many formulas of `Γ`.
* **`derives_iff_entails`**: together, for **every** set of assumptions `Γ` and every formula
  `f`, translated: `Γ ⊢ f ↔ Γ ⊨ f`. **`derives_iff_entails_impNeg`**: for formulas built from `→`
  and `¬`, as they stand.

This is the strongest form of completeness for propositional logic: the derivations of the
three-axiom Hilbert system capture exactly the semantic consequences of any set of assumptions.

## Independence: none of the three axioms can be dropped

`Lpl/Independence.lean`, standard axioms only. `ProvableWithout k f`: `f` can be proved from
instances of the two schemas other than `k`. **`K_independent`**, **`S_independent`**,
**`CP_independent`**: each schema is not provable without itself, though it is provable in the
full system (`schema_provable`).

The method replaces truth tables by other tables (E. Mendelson, *Introduction to Mathematical
Logic*, §1.4). A `TruthTable` has a set of values, tables for `→` and `¬`, and some values
marked **designated**, the analogue of "true". **`TruthTable.designated`**: if two schemas are
designated under every assignment and modus ponens keeps designated values designated, then
everything provable from those two is designated. So a table under which the third schema
takes an undesignated value shows that it is independent.

* **CP**: ordinary truth values, but `¬x` is always false. K and S do not mention `¬`, so they
  remain tautologies, while CP becomes `A → B`, false when `A` is true and `B` is false.
* **K** and **S**: three values `0, 1, 2`, with `0` designated (`tableK`, `tableS`; the tables
  are in the file). K fails at `A = 2, B = 0`, and S at `A = 2, B = 0, C = 2`.
* **`two_values_not_enough_K`**, **`two_values_not_enough_S`**: three values are the fewest
  possible. Under any two-valued table in which the other two schemas are designated and modus
  ponens keeps designated values designated, K (respectively S) is designated as well. All 256
  two-valued tables are checked by the kernel.

The tables were found by a computer search over all tables with two and three values.

## Shortest proofs: search and certificates

`tools/proof_search.py` and `Lpl/ProofSearch.lean`, standard axioms only.

**The search.** Allowing any formulas makes the space of proofs infinite, so a search runs over
a **menu** of building blocks, the formulas substituted into the axiom schemas. Given a menu,
everything derivable lies in a finite universe: the axiom instances and their right-hand sides,
since modus ponens only ever produces the conclusion of an implication already present. Over
that universe the tool runs Knuth's generalisation of Dijkstra's algorithm (D. E. Knuth, *A
generalization of Dijkstra's algorithm*, Information Processing Letters 6, 1977). A proof is a
tree, not a path, because modus ponens joins two sub-proofs, so a step costs 1 plus the costs of
its premises. The result is a proof of minimum size among those built from the menu.

Menus can be harvested from the proof the deduction theorem produces mechanically, so the search
**optimises** that proof:

| lemma | deduction-theorem proof | shortest over its building blocks |
|---|---|---|
| `A → A` (menu `A`, `A → A`) | | 5 lines |
| `¬¬A → A` | 26 lines | 20 lines |
| `A → ¬¬A` | 28 lines | 22 lines |
| `(A → B) → ((B → C) → (A → C))` | 161 lines | 15 lines |
| `¬A → (A → B)` | 71 lines | 7 lines |

```sh
python3 tools/proof_search.py syllogism --lean     # the proof, and its Lean derivation
```

**Composed menus.** The deduction theorem's proofs of the lemmas towards completeness
(`Lpl/HilbertLemmas.lean`) inline the proofs of the lemmas they use, and every discharged
assumption wraps every line again, so their menus grow fast: 148 building blocks for
contraposition, 461 for `A → (¬B → ¬(A → B))`, 8,788 for proof by cases. A **composed** proof
uses instead the *optimised* proofs of the lemmas it uses, each as a single line that the
deduction theorem lifts with one K step, and its own menu is harvested from that (the tool's
problems `contrapose_c`, `imp_neg_imp_c`, `imp_cases_c`):

| lemma | deduction theorem (menu) | composed proof (menu) | shortest over its building blocks |
|---|---|---|---|
| `(A → B) → (¬B → ¬A)` | 365 lines (148) | 117 lines (45) | 70 lines |
| `A → (¬B → ¬(A → B))` | 1,133 lines (461) | 110 lines (45) | 88 lines |
| `(A → B) → ((¬A → B) → B)` | 21,968 lines (8,788) | 323 lines (117) | 185 lines |

Over the deduction theorem's own menu, the search finds contraposition in 71 lines; the other
two menus are too large to search.

Composed proofs also give short proofs of laws that completeness only shows to be provable
(`Lpl/ClassicalLaws.lean`; problems `peirce_c`, `clavius_c`, `peirce_chain_c`). Peirce's law
assumes `(A → B) → A` and, with `Z = ¬(A → A)`, combines contraposition, the syllogism and
`¬A → (A → B)` into `¬A → Z`; CP turns that into `(A → A) → A`. The law of Clavius
(consequentia mirabilis) gets `¬A → Z` from S and `¬A → (A → Z)`. The third law chains the
syllogism and Peirce's law:

| law | composed proof (menu) | shortest over its building blocks |
|---|---|---|
| Peirce: `((A → B) → A) → A` | 146 lines (60) | 120 lines |
| Clavius: `(¬A → A) → A` | 39 lines (16) | 25 lines |
| `((A → B) → C) → ((C → A) → A)` | 204 lines (82) | 144 lines |

**Lean checks the results.** `dnElimOpt_checks`, `dnIntroOpt_checks`, `syllogismOpt_checks` and
`negImpAnyOpt_checks` (`Lpl/ProofSearch.lean`), and `contraposeOpt_checks`,
`impNegImpOpt_checks` and `impCasesOpt_checks` (`Lpl/LemmaProofs.lean`), and `peirceOpt_checks`,
`claviusOpt_checks` and `peirceChainOpt_checks` (`Lpl/ClassicalLaws.lean`): the derivation
checker accepts the optimised proofs.

**Optimality certificates.** `MenuTree menu f n` is a proof tree of size `n` for `f` built from
the menu. **`cert_lower_bound`**: a cost table over a universe closed under conclusions, giving
every axiom instance cost at most 1 and satisfying Knuth's inequality
`cost q ≤ cost p + cost (p → q) + 1`, bounds the size of every such proof tree from below; the
conditions (`CostCert`) are a finite check. **`id_optimal`**: the tool's 26-formula table for
`A → A` passes the check, so every proof of `A → A` from the menu `A, A → A` has size at least
5, and the classic proof has size 5.

**Graph certificates** (`Lpl/DagCert.lean`). Writing every formula of a certificate out in full
exhausts the memory of a small machine: just reading a 2,271-formula table into Lean took about
2.4 GB. So a certificate stores formulas the way the search does, as a **shared graph**: each
node is a variable, `¬` of an earlier node, or an implication between two earlier nodes, and
every subformula appears once. The nodes are kept strictly increasing in a key (size, kind,
children), which proves that no formula appears twice (`denote_inj`). The graph is packed 64
bits per node into a few large numbers, which Lean's kernel reads with fast arithmetic on large
numbers. In a graph certificate every formula without a node costs the cap, the largest cost,
so every formula cheaper than the target, every axiom instance included, must be a node:
**`dag_lower_bound`**. For the syllogism that is 754,792 nodes, 18 MB, and 2 h 20 min of checking.

**Sparse certificates** (`Lpl/SparseCert.lean`) turn this around: a formula without a node has
value **1**, the smallest size of any proof tree, and only formulas whose larger value matters
are nodes. A value above 1 must then be justified against every way the formula can be derived,
and that is made finite by **`MenuTree.onSpine`**: a formula with a proof tree from the menu lies
on the right spine of an axiom instance (`x₁ → (x₂ → … → f)`), since modus ponens only ever
moves one step down a spine. So for a node `q` the steps `p, p → q ⊢ q` come in a few shapes
(`q` a menu formula; `q = b → a`, `a → c`, `(a → b) → (a → c)` or `a → b`, for menu formulas
`a, b, c`; or `p → q` on the spine of a menu formula), and each is checked against Knuth's
inequality. Every value is at least 1, so a step with `val q ≤ val p + 2` passes whatever the
value of `p → q`, and needs no node for it. The nodes the other checks need are found in a hash
table and confirmed by the check, so the lookup needs no proof. **`sparse_lower_bound`**: these conditions bound every proof tree
from below. The theorems are word for word those of graph certificates; the tool chooses the
values greedily, then lowers every value as far as the steps that use it allow, until nothing
changes (`--sparse-lean`, `--sparse-dir`), and runs every check in Python first.

| certificate | graph certificate | sparse certificate | checked in |
|---|---|---|---|
| **`dnElim_optimal`**: `¬¬A → A`, size ≥ 21 | 5,439 nodes | 736 nodes | 15 s |
| **`dnIntro_optimal`**: `A → ¬¬A`, size ≥ 23 | 6,897 nodes | 983 nodes | 19 s |
| **`negImpAny_optimal`**: `¬A → (A → B)`, size ≥ 7 | 66,939 nodes (12 min) | 166 nodes | 5 s |
| **`syllogism_optimal`**: `(A → B) → ((B → C) → (A → C))`, size ≥ 15 | 754,792 nodes (2 h 20 min) | 46,864 nodes | 27 min |
| **`contrapose_optimal`**: `(A → B) → (¬B → ¬A)`, size ≥ 71 | 276,426 nodes (1 h) | 48,159 nodes | 26 min |
| **`impNegImp_optimal`**: `A → (¬B → ¬(A → B))`, size ≥ 89 | 276,426 nodes | 47,407 nodes | 25 min |
| **`impCases_optimal`**: `(A → B) → ((¬A → B) → B)`, size ≥ 209 | | 917,826 nodes | 24 h |
| **`clavius_optimal`**: `(¬A → A) → A`, size ≥ 25 | | 2,201 nodes | 46 s |
| **`peirce_optimal`**: `((A → B) → A) → A`, size ≥ 121 | | 120,541 nodes | 77 min |
| **`peirceChain_optimal`**: `((A → B) → C) → ((C → A) → A)`, size ≥ 145 | | 299,230 nodes | 6 h |

Each bound is the size of the search's proof, which is therefore optimal over its building
blocks (several of the proofs use a line twice, so their sizes exceed their line counts:
`¬¬A → A`, `A → ¬¬A`, contraposition and `A → (¬B → ¬(A → B))` by one, Peirce's law and its
chain by one, proof by cases by 24). All are in `LplCerts/`, standard axioms only.

**Large certificates.** Proof by cases needs a much larger certificate than the other lemmas:
its target size, 209, gives 912,028 formulas values above 1. Two things make it checkable on a
machine with 8 GB of memory. The tree layout (`Lpl/SparseTree.lean`) stores the packed numbers
at the leaves of a binary tree, so a lookup takes 11 to 13 steps down the tree instead of a walk
through hundreds of list cells; how the tables are stored needs no proof, since every answer is
checked. And the node checks are cut into files by the amount of work in them rather
than by the number of nodes, because the memory Lean's kernel needs for one check grows with its
work: 294 files, each needing at most about 6 GB. Checked on two machines at once, the
certificate took 12 hours.

"Shortest" here is relative to the menu. Over all formulas the search space is infinite, and
finding shortest proofs is computationally hard in general; the next section removes the menu
for the smaller lemmas.

**Over all axiom instances: condensed detachment** (`Lpl/Condensed.lean`, `tools/condensed.py`,
standard axioms only). `PTree f n` is a proof tree of `f` of size `n` in which **any** formulas
may be substituted into the axioms. A proof tree has a *shape* (which schema at each leaf, and
how the leaves are combined), and among the formulas proved by trees of one shape there is a
most general one, of which all the others are instances (Meredith's condensed detachment): a
step with major premise `a` and minor premise `b` unifies `a` with `b → X`, after renaming `b`
apart, and proves `X` under the unifier.

* **`unifyF_complete`**: unification (with occurs check, run with fuel) never fails when a
  unifier exists, and every unifier factors through the one it returns. **`dstep_lift`**, the
  lifting lemma: if instances of `a` and `b` are `p → q` and `p`, then `q` is an instance of the
  detachment `D(a, b)`. **`isInst_iff`**: matching decides "is an instance of".
* **Closure certificates** (`CDCert`): the most general theorems of each proof size, sorted, and
  for every pair of them a hint naming a listed formula, of size at most the pair's combined
  size, that their detachment is an instance of. **`CDCert.Valid.covers`**: every formula with a
  proof tree of size `n` is an instance of a listed formula of size at most `n`, so
  (**`lower_bound`**) a formula that is an instance of none below size `N` has no proof tree
  smaller than `N`, whatever formulas its axiom instances use.
* The tool computes the lists by saturation, dropping formulas that are instances of ones kept
  at the same or a smaller size. The certificate in `LplCerts/Condensed/` covers proof sizes up
  to 17: 8,114 most general theorems and 46,761 pairs, checked in about 25 minutes, in parts of
  at most 150 pairs each (the kernel's memory grows with the work in one check). A proof term,
  checked by evaluation, gives each upper bound.

| lemma | shortest over its building blocks | shortest over all instances |
|---|---|---|
| `A → A` | 5 | **5** (`id_shortest`) |
| `¬A → (A → B)` | 7 | **7** (`negImpAny_shortest`) |
| `(A → B) → ((B → C) → (A → C))` | 15 | **15** (`syllogism_shortest`) |
| `¬¬A → A` | 21 | **17** (`dnElim_shortest`) |
| `A → ¬¬A` | 23 | **19** (`dnIntro_shortest`) |
| `(¬A → A) → A` | 25 | **19** (`clavius_shortest`) |
| `(A → B) → (¬B → ¬A)` | ≥ 71 | **≥ 25** (`contrapose_ge`) |
| `A → (¬B → ¬(A → B))` | ≥ 89 | **≥ 25** (`impNegImp_ge`) |
| `(A → B) → ((¬A → B) → B)` | ≥ 209 | **≥ 25** (`impCases_ge`) |
| `((A → B) → A) → A` | ≥ 121 | **≥ 25** (`peirce_ge`) |
| `((A → B) → C) → ((C → A) → A)` | ≥ 145 | **≥ 25** (`peirceChain_ge`) |

Each `_shortest` theorem says both things: a proof tree of that size exists, and none is
smaller. So the menu matters: the shortest proof of `¬¬A → A` (17 lines) uses the instance
`(¬A → ¬(A → ¬¬A)) → ((A → ¬¬A) → A)` of CP, with `A → ¬¬A` substituted for `A`, a formula that
is not among the deduction theorem's building blocks nor part of any of them.

The lower bounds of 25 come from a second certificate, `LplCerts/Condensed23/`, covering proof
sizes up to 23: 197,480 most general theorems and 1,318,101 pairs, in 511 job files and a 25 MB
data file (the generator packs codes of variable length, `--per-leaf=32`, and cuts the tables into
parts, `--split=512`). Checking it took about 9½ hours on two machines, one module at a time, with
at most about 7 GB per module. Nothing shorter than 25 proves any of these five over all axiom
instances; what their shortest proofs are, between 25 and the bounds over the building blocks, is
open.

**An open problem: Ulrich's u4** (`Lpl/Ulrich.lean`, standard axioms only). The shortest single
axioms for positive implication (`→` alone, rules substitution and modus ponens) known are
Meredith's, of 17 symbols. Ulrich reduced the question whether a shorter one exists to four
formulas of 15 symbols; Fitelson and Peltier (*J. Automated Reasoning* 70, 2026) refuted three
and left `u4 = ((x → y) → z) → ((y → (z → u)) → (y → u))` open. Condensed detachment from u4
alone (`tools/condensed.py` with u4 as its only axiom) finds exactly **one** new most general
theorem at every proof size up to 41, each u4 applied to the one before: a single chain, which
never reaches `A → A`. B. Yoo's preprint (Zenodo 21987699, August 2026) proves that this is the
whole story; `Lpl/Ulrich.lean` redoes the proof in this project's terms, about shapes and sizes of
formulas only. Write `C a b r = (a → (b → r)) → (a → r)`; a formula is **Good** if it is an
instance of u4 or `C a b r` for a pair with `R a b`, where `R a (C p a c)` and
`R a b → R (b → r) (a → r)`.

* **`interlock`**: if `R a b`, neither of `a`, `b` is the other one followed by `→ W`.
  **`no_major`**: so `a → (b → r)` with `R a b` is never Good, and a Good major premise of
  modus ponens is always an instance of u4.
* **`Good.mp`**, **`Good.subst`**, **`Derivable.good`**: everything derivable from u4 is Good.
  **`not_good_id`**: no `Q → Q` is Good.
* **`not_single_axiom`**: u4 is a theorem (`u4_provable`), and so is `A → A`, but `A → A` does
  not follow from u4. Checked in under 2 seconds.

With Fitelson and Peltier's reduction this settles the question: the shortest single axioms for
positive implication have 17 symbols.

**A new result: F17 is not a single axiom** (`Lpl/F17.lean`, standard axioms only). For classical
logic in `→` and `⊥` with condensed detachment, Meredith's single axioms have 19 symbols. The
archive accompanying *New Short(est) Single Axioms for Classical Logic* (Fitelson, Walsh and
OpenAI Codex, release of 17 October 2026) lists one 17-symbol candidate as unresolved:
`F17 = ((((p → q) → ⊥) → r) → s) → ((s → p) → (t → p))`. It is a tautology (`f17_taut`), but it
derives neither `p → p`, nor `⊥ → p`, nor `p → (q → p)` (`not_derivable_id`, `not_derivable_efq`,
`not_derivable_k`), so it is not a single axiom (`not_single_axiom`). Checked in 6 seconds.

How it was found. Small non-deterministic matrices do not refute F17 (`tools/nmatrix_sat.py`, a
SAT encoding run with the CaDiCaL that ships with Lean: none with up to 6 values), so the
invariant is not of the finite-model kind. `tools/given_clause.py` saturates by formula size: every
theorem of F17 with a derivation whose formulas have at most 33 symbols is an instance of one of
523 most general theorems, and none is `p → p`. `tools/core_grammar.py` showed that all 523 are
built from **six cores** (F17 itself and five others, of 9 to 25 symbols) by two operations,
**prefix** `F ↦ a → F` and **wrap** `F ↦ (F → s) → (t → s)`; all 869,000 detachments between
them stay in that grammar. The Lean file proves it in general:

* `G` is the set of instances of the six cores, closed under prefix and wrap. **`G.two`**: every
  formula in `G` has at least two antecedents along its right spine, so `p → p` is not in `G`.
* **`G.mp`**: `G` is closed under modus ponens, by induction on size. A prefixed or wrapped major
  premise is immediate. For a core, the minor premise is split by how it is in `G`: F17 applied to
  cores 1, 2 and 4 gives cores 3, 6 and 5, and every other case makes a formula a proper part of
  itself.
* **`Derivable.good`**: everything F17 derives by substitution and modus ponens is in `G`.

With the screen of the other 17-symbol candidates in that archive, Meredith's 19-symbol single
axioms in `→` and `⊥` are the shortest.

**The ant checks derivations from a single axiom** (`Lpl/SingleAxiomAnt.lean`). A derivation
from one axiom is encoded with the node table of the derivation checker above and lines of a new
kind: an instance of the axiom (one pointer per axiom variable) or modus ponens. The instance
check chases every position of the axiom's pattern from the line's node, comparing pointers, so a
repeated variable gets the same formula each time. **`encCheckFor_derivable`** (standard axioms):
what the check accepts is a derivation. The check is a register program, so the generic compiler
turns it into an ant layout: **`single_ant_decides`**, the ant ends on the head of sink 1 exactly
when its input encodes a derivation of `φ` from the axiom. For Ulrich's u4: **`u4_ant_accepts`**,
the ant accepts a 299-bit encoding of the three-line derivation of the next formula in u4's chain,
and **`u4_ant_never_id`**, joining the ant to `Lpl/Ulrich.lean`: whatever the width and the input,
the ant never accepts a derivation of `p → p` from u4. The ant theorems rest on the gadget facts,
like every layout theorem (see "Trust and axioms").

**A finite-readout barrier, as for the highway** (`Lpl/U4Barrier.lean`, standard axioms only).
The ant's barrier `no_finite_abelian_readout` says that no readout of the starting grid through a
finite abelian group decides the highway's direction. The same kind of barrier holds for
derivability: **`no_finite_readout`**, for any finite set `V`, any readout `ψ` of formulas in `V`
for which `ψ (X → Y)` depends only on `ψ X` and `ψ Y` (every finite matrix under a fixed
valuation is one), and any property `P` of `V`, it is false that a formula follows from u4
exactly when `P (ψ F)`. The proof is the ant's pigeonhole argument. u4's theorems include the
chain `C (A k) (B k) s` (`chain_derivable`), with `(A (k+1), B (k+1)) = (B k → s, A k → s)`. Two
levels `m ≠ n` get the same readout, so the mixed formula `C (A m) (B n) s` reads like a theorem,
but it is not one: u4's invariant relates `A i` to `B j` only when `i = j` (`R_chain`,
`mixed_not_derivable`). So the ant can check a given derivation from u4, but no finite summary of
a formula decides whether it has one. (Whether some finite *matrix*, which ranges over all
valuations, separates u4's theorems from `p → p` is a different question, and open: searches,
ours included, find none of small size.)

## A verified prover

Standard axioms only. Completeness says a derivation of every tautology exists; here a program
**builds** it, and a theorem says the program always works.

* **Derivations from assumptions as data** (`Lpl/HypDeriv.lean`): a checker `checkFrom Γ`, proved
  sound (`checkFrom_sound`). What it accepts with no assumptions, the original checker
  `checkDeriv`, and so the ant, accepts too.
* **The deduction theorem as a program** (`Lpl/DeduceProg.lean`): **`deduce P d`** turns a
  derivation from `P :: Γ` into one from `Γ`, each line `f` becoming `P → f` in a block of five
  lines (**`deduce_checks`**).
* **A toolkit** (`Lpl/DerivBuild.lean`): substitution into checked derivations
  (`checkDeriv_subst`), pasting derivations together, and `Proves Γ d f` with modus ponens,
  deduction and instances of the stored lemma proofs, so later code never handles line numbers.
* **Kalmár's lemma as a program** (`Lpl/KalmarProg.lean`): **`kalmarD x f`** turns row `x` of
  `f`'s truth table into a derivation of `f` or `¬f` from the literals (`kalmarD_proves`).
* **The prover** (`Lpl/Prover.lean`): **`prove f`** splits on each variable in turn, discharges
  its literal with `deduce`, and joins the two cases with proof by cases. **`prover f`** returns
  the derivation in `checkDeriv`'s format. **`prover_sound`**: whatever it returns is a
  derivation of `f` that `checkDeriv` accepts; **`prover_isSome_iff`**: for formulas built from
  `→` and `¬`, it returns one exactly when `f` is provable. It decides provability and hands over
  a checkable proof whenever the answer is yes.
* **Shorter proofs** (`Lpl/ProverShort.lean`, `Lpl/ProverGoal.lean`). **`proverS`** uses the
  economical deduction (only lines that depend on the assumption go through S) and drops
  repeated and unused lines. **`proverG`** also works backwards from the goal, as a person
  would: assume the premise of an implication, use an assumption, or instantiate a stored lemma
  proof (including those of `Lpl/ClassicalLaws.lean`) and prove its premises; it returns the
  shortest of its candidates. Neither search is proved correct: each checks its result with
  `checkDeriv` and falls back to `prover`, so **`proverS_sound`**, **`proverG_sound`** and the
  `isSome_iff` theorems hold just as for `prover`.

Derivation lengths, in lines:

| formula | `prover` | `proverS` | `proverG` |
|---|---|---|---|
| `A → A` | 247 | 5 | 5 |
| `¬¬A → A` | 362 | 21 | 20 |
| `(A → B) → ((B → C) → (A → C))` | 77,007 | 742 | 15 |
| `(A → B) → (¬B → ¬A)` | 6,382 | 475 | 70 |
| `(A → B) → ((¬A → B) → B)` | 7,357 | 542 | 185 |
| `((A → B) → A) → A` | 7,607 | 287 | 120 |
| `((A → B) → C) → ((C → A) → A)` | 87,882 | 564 | 144 |

## First-order logic: a Hilbert system and its checker

`Lpl/FOL.lean` (standard axioms only) goes beyond propositional logic. The language has relation
symbols of any arity, no function symbols and no equality. Variables are **de Bruijn indices**: in
`∀ φ`, index 0 of `φ` is the bound variable. No variable is ever captured, so the side conditions
of the usual quantifier axioms become plain renamings (`Formula.rename`).

* **Semantics**: a structure (`Str`) is a type with a relation for each symbol; `Realize` is truth
  under an assignment of the variables; `Valid` is truth in every structure under every
  assignment.
* **The system** (`Provable`, Mendelson's in de Bruijn form): instances of the propositional
  schemas K, S, CP with first-order formulas substituted (`propAx`, reusing `schema`);
  **∀-elimination** `∀ φ → φ[y]` (`allEAx`); **∀ over →** `∀ (φ↑ → ψ) → (φ → ∀ ψ)`, where `φ↑`
  shifts `φ`'s variables so that it does not mention the bound one (`allDAx`); **modus ponens**;
  and **generalization**, from `φ` infer `∀ φ`.
* **`soundness`**: every provable formula is valid.
* **The checker** (`checkDeriv`): as in the propositional case, with lines justified by the new
  axioms or by generalization of an earlier line. **`checkDeriv_sound`**: every line of a checked
  derivation is provable; **`provable_iff_deriv`**: a formula is provable exactly when it is the
  last line of a checked derivation.
* **Examples**: `∀x P x → ∀x P x` (`allId_checks`, 4 lines) and the quantifier swap
  `∀x ∀y R x y → ∀y ∀x R x y` (`swap_checks`, 13 lines), both checked by the kernel;
  `not_provable_upgrade`: `P x → ∀x P x` is not provable, since it fails in a two-element
  structure.

**First-order derivations as bits** (`Lpl/FOLEncoding.lean`, standard axioms only). As for
propositional derivations, a first-order derivation is encoded in fixed-width fields, so that its
checker `encCheck` is a fixed sequence of pointer lookups and field comparisons. The node table has
atoms (a relation symbol and a pointer to an argument list), argument list cells, `¬`, `→` and `∀`.
The quantifier axioms need "this formula is that one renamed", and the renaming depends on how
many `∀` it is under. So the encoding adds a **claim table**: claim `c` says that node `b` is node
`a` renamed by `ρ` under `k` binders (`ρ` shifts up, or instantiates with `y`). Each claim is
checked locally, against earlier claims for the children (at depth `k + 1` under `∀`). An
argument list cell's variable `v` must become `v` if `v < k` and `ρ (v - k) + k` otherwise
(`upk_eq`). **`claim_sound`**: every checked claim is true of the decoded formulas.
**`encCheck_checkDeriv`**: the decoded derivation passes the first-order `checkDeriv`;
**`encCheckFor_provable`**, **`encCheckFor_valid`**: what the check for `φ` accepts proves `φ`,
so `φ` is valid. Example: `∀x P x → ∀x P x` in 265 bits (8 nodes, 7 claims, 4 lines), accepted
by the kernel (`allIdBits_checkFor`); with the instantiation claims changed to `y = 1`, rejected
(`allIdBad_rejected`).

**Every first-order derivation has an accepted encoding** (`Lpl/FOLComplete.lean`, standard
axioms only). The table stores every formula and argument list the derivation mentions, each
once, children before parents. The claims are generated for each quantifier line, children before
parents (`genF`). One lemma reads any field of any record back (`field_read`).
**`encCheckFor_complete`**: a derivation of `φ` that the first-order `checkDeriv` accepts, within
the sizes (`Fits`), has an encoding that the check for `φ` accepts. Every derivation fits a width,
`fitW`, so **`provable_iff_enc`**: `φ` is provable exactly when some encoding passes the check
for `φ`. Run on the examples, the construction gives the 265 bits above for `∀x P x → ∀x P x` and
1,262 bits (24 nodes, 21 claims) for the quantifier swap.

**Langton's ant checks first-order derivations** (`Lpl/CmdAnt.lean`, `Lpl/FOLProg.lean`,
`Lpl/FOLAnt.lean`). Nothing in the ant's half of the propositional checker depended on what the
register program checks, so `Lpl/CmdAnt.lean` states it for **any** register program whose
commands fit: on the layout `cmdProgram V cs`, the ant ends on the head of sink 1 exactly when the
program succeeds on the input (`cmd_decides`), and then runs away on a highway (`cmd_highway`).
`Lpl/FOLProg.lean` writes the first-order checker as such a program (`encCmds`) and proves that it
succeeds exactly when `encCheckFor φ` holds (`encCmds_block`). The renaming of a variable needs
four numbers but the program has two registers, so it is checked in four guarded cases
(`renVar_iff`). Hence, for every size, every first-order `φ` and every input,
**`fol_ant_decides`**: the ant ends on the head of sink 1 exactly when the input encodes a
derivation of `φ`; **`fol_ant_sound`**: then `φ` is provable and valid; **`fol_ant_complete`** and
**`provable_iff_ant`**: `φ` is provable exactly when some layout of width at least 3 has an input
on which the ant ends there (example: `swap_ant`, the quantifier swap). Beyond the standard
axioms these use only the same fixed gadget facts as the propositional checker.

**And the first-order layout has polynomial size** (`Lpl/CmdSize.lean`, `Lpl/FOLSize.lean`,
standard axioms only). `RegProg.cmdProgram_size`: the layout of any register program whose fields
are at most `w` bits wide has levels of at most `4 · 8^w + 2` nodes and at most
`(3w + 3)((w + 1) · |cs| + 1)` levels. The first-order checker has 6 commands per table node, 134
per claim, 129 per line, and at most `size φ · (depth φ + 4)` for the target (`encCmds_length`, an
atom counting its argument list), so **`FDims.antSize`**: at most
`(3w + 3)((w + 1)(6M + 134C + 129N + size φ · (depth φ + 4)) + 1)` levels of at most `4 · 8^w + 2`
nodes, polynomial in `2^w` (which bounds the numbers of nodes, claims and lines) and the size of
`φ`.

**Monadic first-order logic is decidable** (`Lpl/Monadic.lean`, standard axioms only). In the
monadic fragment every atom has one argument (`Formula.monadic`). An element's *type* is which of
the formula's `k` relation symbols it satisfies, `k` bits, and the formula cannot tell elements of
the same type apart: **`transfer`**, a map onto a list of elements that keeps the relation symbols
keeps truth (`evalF`, with `∀` ranging over the list). **`decideM`** evaluates `φ` for every
nonempty set of types and every assignment of its free variables, and **`decideM_iff`**: for
monadic `φ`, `decideM φ = true` exactly when `φ` is valid. **`small_countermodel`**: a monadic
formula that is not valid fails in a structure with at most `2^k` elements (Löwenheim's finite
model property). By soundness, every provable monadic formula passes (`provable_decideM`), and
what fails is not provable (`not_provable_of_decideM`). Examples, by the kernel: `∀x P x → ∃x P x`
and `∀x (P x → Q x) → (∀x P x → ∀x Q x)` are valid; `∃x P x → ∀x P x` is not provable. The other
direction, valid ⇒ provable, is the completeness theorem below.

**The completeness theorem** (`Lpl/FOLTaut.lean`, `Lpl/FOLCompleteness.lean`, standard axioms
only). **`completeness`**: every valid first-order formula is provable; with soundness,
**`provable_iff_valid`**. The proof is Henkin's, with de Bruijn variables standing in for the new
constants.

* **Tautologies are provable** (`taut_provable`): read the atoms and `∀`-formulas of a formula as
  propositional letters; if the result is a tautology, the propositional completeness theorem
  (`Lpl/Kalmar.lean`) proves its skeleton, and every propositional proof gives a first-order one
  (`provable_ofForm`). This turns the propositional bookkeeping into truth-table checks.
* **Renaming** (`Provable.rename`): provability is closed under renaming the free variables; so a
  variable that is not free anywhere can be generalized (`gen_fresh`).
* **The Henkin set** (`Delta`): from `¬φ` with `φ` unprovable, go through all formulas (Lean derives
  an enumeration, `Encodable`), adding each formula if that stays consistent and its negation
  otherwise, with a witness `¬ψ[c]` for `¬∀ψ`. Every stage is a finite list, so a variable `c` above
  all the free variables so far is fresh, and the witness keeps the set consistent
  (`cons_witness`). The union is consistent, complete, closed and has witnesses.
* **The term model** (`termModel`): the variables, with the atoms in the set. **`truth`**: a
  formula holds there exactly when it is in the set. The set contains `¬φ`, so `φ` is not valid.

**Consequences** (`Lpl/FOLValid.lean`). **`valid_iff_ant`**: a first-order formula is valid exactly
when some ant layout has an input on which the ant ends on the head of sink 1, the first-order
version of `tautology_iff_ant`. **`decideM_iff_provable`**: for monadic formulas the decision
procedure says `true` exactly when the formula is provable, so monadic provability is decidable;
**`monadic_iff_ant`**: and exactly when an ant accepts it. Example: `allImp_provable`, a proof
found by deciding.

**First-order proof search** (`tools/fo_search.py`). A formula goes in; a derivation for the
checker of `Lpl/FOL.lean` comes out, checked by a copy of `checkDeriv`, and the kernel can check
it too. Two searches run, and the shorter proof is kept:

* **Backward chaining**: to prove `A → B`, assume `A`; to prove `∀A`, prove `A` over the lifted
  hypotheses and generalize; otherwise use a hypothesis, or one whose instance
  `A₁ → … → Aₘ → goal` has premises proved the same way; `¬A` by refuting `A`; a contradiction from
  `X` and an instance `A₁ → … → Aₘ → ¬X`; an atom, last, by reductio. A hypothesis also says what
  follows from it at once: `¬(A → B)` gives `A` and `¬B`, `¬¬A` gives `A`.
* **An analytic tableau**, complete: it refutes the negation of what is left of the goal. `¬¬A`
  adds `A`, `¬(A → B)` adds `A` and `¬B`, `A → B` splits; `∀A` is instantiated with the branch's
  variables in rounds, under a budget raised step by step; `¬∀A` lifts the whole branch and adds
  `¬A`, so with de Bruijn variables the new variable 0 is the witness and nothing has to be
  renamed; a split with a branch that closes at once is preferred, and becomes modus ponens. By
  the completeness theorem it succeeds on every valid formula, given time; on others it
  may run forever, as it must (Church).

A closed branch `G₁, …, Gₙ` becomes a proof of `G₁ → (… → (Gₙ → ⊥))`, `⊥ = ¬(p → p)` for a fixed
closed atom, and each tableau rule a few derived rules under hypotheses (modus ponens, reductio,
generalization through `∀` over `→`, as `all_chain`). To keep this short, each subtree works with
exactly the hypotheses it uses (its parent adds the others, 2 lines each in front); modus ponens
under one hypothesis is a single S step; and the fixed propositional lemmas (`A → A`, ex falso,
reductio, double negation) are the shortest proofs over all axiom instances, found by
`tools/condensed.py`. Derivation lengths, in lines:

| formula | first version | now |
|---|---|---|
| `(∀x ∀y R(x,y)) → ∀y ∀x R(x,y)` | 1,186 | 13 (the proof by hand in `Lpl/FOL.lean` has 13) |
| `(∀x (P(x) → Q(x))) → (∀x P(x)) → ∀x Q(x)` | 2,271 | 58 |
| `(∀x P(x)) → ∃x P(x)` | 819 | 115 |
| `∃x (P(x) → ∀y P(y))` (drinker) | 1,137 | 135 |
| `(∃x ∀y R(x,y)) → ∀y ∃x R(x,y)` | 1,630 | 234 |
| `¬∃x ∀y (R(y,x) ↔ ¬R(y,y))` (barber) | 2,287 | 173 |
| `((∃x P(x)) → ∃x Q(x)) → ∃x (P(x) → Q(x))` | 2,815 | 445 |

A third route splits a proof into a **first-order skeleton and propositional tautologies**:
`∀` instances become facts (one axiom each) and witnesses lemmas (proved the same way one level
down, then generalized), and what remains at each level is one tautology over the atoms and
`∀`-formulas, proved and then shortened by the shortest-proof search over its own building blocks
(`tools/proof_search.py`). It wins for the barber (239 lines before, 173 now): its first-order
part is one instance and one generalization, and its tautologies are small enough to search. For
the other examples the tautologies are small, three or four letters, but have no short proofs
over the available building blocks; for example `(p → ¬(q → r)) → (p → q)` comes out at 116
lines, and the search does not reach the larger ones.

("First version": the tool as first committed.) The last examples are classical: `∃` is `¬∀¬`,
and their proofs need reductio and double negation, which cost 11 to 45 lines each in this
system; the shortest proofs over all axiom instances of `(A → ¬(B → B)) → ¬A` and
`¬(A → B) → A` are longer than 21 (`tools/condensed.py`), and modus ponens under `k` hypotheses
costs about `10k` lines.

**Search, optimise, verify, explain.** One command runs the whole pipeline: the search finds
proofs by the three routes and keeps the shortest, a copy of `checkDeriv` checks it, `--module`
writes it as a Lean module (checked by the kernel in chunks of 100 lines, `checkDeriv_append`,
each chunk its own theorem), `--build` has the kernel check it, and `--explain` prints a proof for
people that follows the route that won. A backward-chaining proof reads as a direct argument:
assumptions, arbitrary elements, which hypothesis gives each step, at which elements and from
what. A tableau reads as a proof by contradiction, with witnesses and cases. Either way elements
are named when first mentioned (so the two cases of a split reuse the same names), `∃`, `∧` and
`↔` are shown as such, and unused steps are left out. The module carries it in its header. For
example:

```
Assume ∀x (P(x) → Q(x)).
Assume ∃x P(x).
∃x Q(x): suppose ∀x ¬Q(x).
  ∃x P(x) contradicts ∀x ¬P(x), which holds:
    Let a be arbitrary.
    ¬P(a): suppose P(a).
      By ∀x ¬Q(x) at a: ¬Q(a); but Q(a), a contradiction.
        Q(a): by ∀x (P(x) → Q(x)) at a, from P(a).
This proves (∀x (P(x) → Q(x))) → (∃x P(x)) → ∃x Q(x).
```

The proof for people and the derivation are two proofs of the same formula: the derivation
(407 lines here) is the one the kernel checks. The proof behind the text is always translated
and checked too, so every proof for people is backed by a checked derivation of the same shape.

**Test problems.** All 18 of the Pelletier problems tried (F. J. Pelletier, *Seventy-five problems
for testing automatic theorem provers*, J. Automated Reasoning 2, 1986; numbers 19–25, 27, 30–32,
35, 36 and 39–42, 44: those without equality or function symbols) are proved, with derivations of
126 to about 3,500 lines, in 1 second to 3 minutes each. P23, P35 and P41 are in
`LplCerts/FOSearch/` (`searchP23_checks`, `searchP35_checks`, `searchP41_checks`; 9 s, 38 s and
2 minutes for the kernel). Of the harder ones, P34 (Andrews' challenge), P38 and P45 are proved
too (11,951, 3,913 and 4,005 lines, in under 2 minutes each). P46 and P47 (Schubert's
steamroller) are not: each round of the search instantiates every universal hypothesis at every
element, and P46 needs three rounds, where the tableau passes 2 million nodes; P47 runs out of
time (15 minutes). Choosing instances by what they could close would be the next step.

**A proof found by the search.** Given only the statement, the search proves that a reflexive
Euclidean relation is an equivalence relation, `(∀x R(x,x)) → (∀x ∀y ∀z ((R(x,y) ∧ R(x,z)) →
R(y,z))) → ((∀x ∀y (R(x,y) → R(y,x))) ∧ ∀x ∀y ∀z ((R(x,y) ∧ R(y,z)) → R(x,z)))`. Its proof for
people, in `LplCerts/FOSearch/Equiv.lean`, is the usual argument: for symmetry, from `R(a,b)` and
`R(a,a)` Euclideanness gives `R(b,a)`; for transitivity, from `R(a,b)` and `R(a,a)` it gives
`R(b,a)`, and then from `R(b,a)` and `R(b,c)` it gives `R(a,c)`.
The derivation has 1,327 lines (backward chaining; the tableau's was 3,772); the kernel accepts
it (`searchEquiv_checks`) in about 2.5 minutes on the 8 GB Raspberry Pi, with a peak of 4.4 GB. `LplCerts/FOSearch/`: the quantifier swap, the
drinker, the barber, `(∃x ∀y R(x,y)) → ∀y ∃x R(x,y)` and the example above, each with its proof
for people, found by the search and checked by the kernel (`searchSwap_checks`,
`searchDrinker_checks`, `searchBarber_checks`, `searchExAll_checks`, `searchExImp_checks`; 6 to 22
seconds each).

```sh
python3 tools/fo_search.py '(exists x. forall y. R(x,y)) -> forall y. exists x. R(x,y)'
python3 tools/fo_search.py --examples
python3 tools/fo_search.py --explain --lean NAME --module LplCerts/FOSearch/NAME.lean --build 'FORMULA'
```

**Σ₁-completeness** (`Lpl/Sigma1.lean`, standard axioms only). Arithmetic written in this
logic, which has relations but no function symbols or built-in equality: `E` (=), `Z` (zero), `S`
(successor), `A` (+), `M` (·), `L` (≤). The theory `Qp` is a finite list of 30 axioms true in ℕ
(`std_realize`): Robinson's Q written with relations, equality and congruence, and four facts about
`≤`. **Δ₀** formulas use only bounded quantifiers `∀ x ≤ y`; **Σ₁** formulas are Δ₀ formulas behind
`∃`s. The proof is semantic: in every model of `Qp` the numerals form a copy of ℕ (`E_num`,
`A_num`, `M_num`, `L_num`), everything below a numeral is a numeral (`L_num_below`), so Δ₀
formulas mean the same as in ℕ (`delta0_absolute`) and true Σ₁ formulas stay true (`sigma1_up`).
With the completeness theorem: **`sigma1_complete`**, every true Σ₁ sentence is provable from `Qp`.

* **`pi1_principle`**: if `Qp` does not prove a Σ₁ sentence `σ`, then `¬σ` is true in ℕ. A Π₁
  statement ("every `n` passes a check") that cannot be refuted is true. This is why the Riemann
  hypothesis, which is equivalent to a Π₁ statement, cannot be unprovable and false: if false, a
  counterexample is a finite check, and the check is a proof of its negation. The highway
  conjecture is Π₂ (`highwayConjecture_pi2`), so no such argument applies to it.
* **`sigma1_ant`**: for every true Σ₁ sentence there is an input on which the ant, running the
  first-order checker, accepts a proof of it from `Qp`. Example: `twoSq`, "some nonzero `x` has
  `x · x = x + x`", with `twoSq_provable` and `twoSq_ant`.

## Experiments (Python, in `tools/`)

These are explorations, not proofs. Most concern the highway conjecture, which remains open.
(`tools/proof_search.py`, the shortest-proof search, is described in its own section above.)

* `trail_crossing.py`, `conveyor_experiments.py`, `conveyor_map.py`: a highway that hits an old
  highway trail at a right angle is carried quickly back to the trail's start and leaves in the
  opposite direction (a **conveyor**). Over hundreds of phases and depths, the ride is a fixed
  half-turn element of G, and its class in G′ depends only on the hit position modulo the
  trail's period. The ride damages the trail, and a second highway hitting the damaged trail
  is not conveyed. Half-turns square to the identity, so a reusable out-and-back conveyor loop
  would close up after two laps, which Bunimovich–Troubetzkoy rules out.
* `line_walk.py`: on a diagonal line of black cells the ant alternates right and left turns, a
  pure translation every two steps: a period-2 highway. With a finite line it does this for
  exactly `2L` steps, then becomes chaotic for exactly 2,635 steps (independent of `L`), then
  settles onto the usual 104-step highway.
* `zigzag_design.py`: on fresh cells the ant reads the original colours, so any sequence of
  north-east and north-west diagonal steps can be designed in advance (one black cell per step).
  Two consecutive steps always move exactly one diagonal square, because the ant always turns.
  When the prepared pattern runs out, the ant becomes chaotic and then settles onto the
  104-step highway.
* `flip_survey.py`: for each of the 1,376 cells the classic ant first visits before its highway
  starts, start instead from a grid with just that cell black. All 1,376 variants settle onto a
  highway within 200,000 steps, in all four directions. The settling step ranges from 310 to
  106,258 (median 9,929; the unperturbed ant settles at step 9,977). By locality
  (`run_addBlack`), flipping a cell the ant has not yet visited changes nothing before its first
  visit, so first visits are exactly the moments where a prepared pattern can steer the ant.

## Trust and axioms

Every theorem uses only Lean's three standard axioms (`propext`, `Classical.choice`,
`Quot.sound`), **except** those in `Lpl/ClassicHighway.lean`, the checker files
(`Lpl/Checker1.lean`, `Lpl/Checker2.lean`, `Lpl/Checker3.lean`), and the finite facts about
single model runs in `Lpl/Anywhere.lean`, `Lpl/Gadgets.lean`, `Lpl/Merge.lean` and
`Lpl/MergeRoute.lean`, the route checks in `Lpl/NodeChain.lean`, `Lpl/LaneChain.lean`,
`Lpl/Parity3.lean`, `Lpl/ReadMany.lean` and `Lpl/And3.lean`, the gadget-reach bounds in
`Lpl/Stair.lean` and `Lpl/Trees.lean`, the arithmetic check `layout3_check` in
`Lpl/Spacing.lean`, the check `resTree_check` over all 2²¹ inputs in `Lpl/CompactChecker.lean`,
and the check `skelTree_check` over all 2¹⁵ derivation candidates in `Lpl/DerivChecker.lean`. The
general lemmas in those files
use only the standard axioms. These replay thousands
to tens of thousands of ant steps, or evaluate millions of cases, which is too slow for
Lean's kernel on modest hardware, so they use `native_decide`, which also trusts Lean's compiler. Each such
check appears by name in `#print axioms`. Theorems built on the gadget facts inherit them: the
checker theorems (`ant_computes`, `every_function`, `ant_checks_resolution` and the compact
version) and the barrier theorems (`no_linear_readout`, `no_finite_abelian_readout`). The rest
use only the standard axioms, in particular the main undecidability theorem
(`no_computable_readout`), the geometric layout proof (`compileL_check`), the head iff
(`isHead_iff_classic`) and the Π₂ form (`highwayConjecture_pi2`). To check any theorem
yourself:

```lean
import Lpl
#print axioms Ant.no_computable_readout
```

## Building

Requires [elan](https://github.com/leanprover/elan). The project pins Lean
`v4.36.0` and Mathlib `v4.36.0`.

```sh
lake exe cache get   # download prebuilt Mathlib (several GB)
lake build           # check every proof in the main library, Lpl
```

The optimality certificates for shortest proofs are a separate library, `LplCerts`, because
they are large: each needs several GB of memory while Lean's kernel checks it. They are not
part of the default build. `tools/check_certs.sh` checks them one at a time (`lake build
LplCerts` would check them in parallel). Most take minutes; proof by cases takes about a day on
one machine and the Peirce chain about 6 hours, with a peak of about 6 GB.

`Explore.lean` contains `#eval` experiments (the highway's 104-bit cycle word, its group
element, and so on). Run it with `lake env lean Explore.lean`.

## Prior work

On the ant:

* C. G. Langton, *Studying artificial life with cellular automata*, Physica D 22 (1986):
  introduces the ant.
* L. A. Bunimovich and S. E. Troubetzkoy, *Recurrence properties of Lorentz lattice gas
  cellular automata*, J. Stat. Phys. (1992): every trajectory is unbounded. (The same fact is
  often credited as the Cohen–Kong theorem.) Formalized here as `unbounded`.
* A. Gajardo, A. Moreira and E. Goles, *Complexity of Langton's ant*, Discrete Applied
  Mathematics 117 (2002), [arXiv:nlin/0306022](https://arxiv.org/abs/nlin/0306022): the ant
  computes any Boolean circuit (gates in which the ant's path depends on input cells, and the
  output is whether it passes output cells), so predicting it is P-hard. Universality is shown
  from infinite, finitely described configurations. Our `every_function` is the same
  phenomenon, built differently: gadgets made of highway collisions, with the answer read from
  the direction of the final highway, and correctness proved in Lean. Their Section 1.2 also
  remarks that if the highway conjecture holds, every problem about finite configurations is
  decidable (run the ant until the highway appears): the informal idea behind
  `no_computable_readout`.
* D. Maldonado, A. Gajardo, B. Hellouin de Menibus and A. Moreira, *Nontrivial turmites are
  Turing-universal* (2017), [arXiv:1702.05547](https://arxiv.org/abs/1702.05547): universality
  for generalised ants, again from configurations that are not finite. As far as we know,
  universality from finite configurations remains open.
* A. Gajardo, V. H. Lutfalla and M. Rao, *Ants on the highway* (2024),
  [arXiv:2409.10124](https://arxiv.org/abs/2409.10124), and V. H. Lutfalla, *Sideways on the
  highways* (2025), [arXiv:2505.05426](https://arxiv.org/abs/2505.05426): for generalised ants,
  some rules have many or infinitely many distinct highways, and a generalised highway
  conjecture fails. This is why `ClassicHC` (the classic highway specifically) may be stronger
  than the conjecture itself.
* K. R. Etse, *How long can the escaping ant be confined?*, MFCS 2026,
  [arXiv:2606.26677](https://arxiv.org/abs/2606.26677): bounds on how long the ant can stay in
  a finite region.
* The emergence of the period-104 highway after about 10,000 steps is well known from
  simulation. We did not find a published rigorous proof that it is permanent, or a published
  sound and complete highway certificate. Researchers on generalised ants may use similar
  arguments internally.

On formal verification:

* M. O. Myreen and M. Carneiro, *GOL in GOL in HOL: Verified Circuits in Conway's Game of
  Life*, ITP 2025, [arXiv:2504.00263](https://arxiv.org/abs/2504.00263): a verified compiler
  of circuits into the Game of Life, in HOL4. The closest precedent for the verified layout
  compiler here, which does the same kind of thing for Langton's ant.
* We found no earlier formalization of Langton's ant in Lean, Coq/Rocq or Isabelle. That is a
  search result, not a guarantee; pointers to earlier work are welcome.
* The undecidability of the halting problem used here is from Mathlib's computability
  library (`ComputablePred.halting_problem`).

## How this was made

Developed with the assistance of Claude (Anthropic), working interactively. All proofs
are checked by Lean; human review by people experienced with Lean and Mathlib is
welcome.

## Authorship

This work is published under the pseudonym Un-Abel-Ian-One. The author has kept a
private statement of authorship, with a random nonce, whose SHA-256 hash is:

```
8b448055868f8e27ccacb4423d6668c175b87ff8775e441047ab67eb22f417e3
```

The author can reveal that file at any time to show that they wrote this repository.
The hash was published with the repository's first public version.

## License

[PolyForm Noncommercial License 1.0.0](https://polyformproject.org/licenses/noncommercial/1.0.0).
See [`LICENSE.md`](LICENSE.md).

In short: free to use, study, modify and share for any **noncommercial** purpose,
including personal research and use by educational institutions and public research
organizations. Commercial use is not permitted without separate permission from the
licensor. The license text is authoritative; this summary is not.
