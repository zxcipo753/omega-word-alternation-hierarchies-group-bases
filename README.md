# Alternation Hierarchies on Infinite Words over Group Bases

**Qian Peng** (corresponding author, [qianpeng@student.unimelb.edu.au](mailto:qianpeng@student.unimelb.edu.au)) and **Peiwei Wu**  
December 31, 2026 · Release 1.0.0

[Read the manuscript](main.pdf) · [LaTeX source](main.tex) · [Finite checks](verify.py) · [Citation metadata](CITATION.cff)

## The decision problem

A marked position splits a stream into a finite prefix and an infinite suffix. Group predicates can read the product on a finite interval. The infinite suffix has no terminal group value. At level zero the stream languages are the two constants. At level $k$ the positive class $P_k$ consists of finite unions of marked products with gaps from $B_{k-1}$, and $B_k$ is the Boolean closure of $P_k$.

Given Büchi automata for a language $K$ and obstacles $L_1,\ldots,L_d$, covering asks for finitely many languages at the chosen level whose union contains $K$ and each of which misses some obstacle. A single obstacle gives separation. Using the complement of $K$ as that obstacle gives membership.

**Theorem 1** constructs a finite family of positive tests for the input level and labeling. Inclusion and equality of truth vectors decide realizability in the compact word space for every finite rooted tree of comparisons and agreements. The family works for all choices of regions recognized by the labels. A successful covering query returns a cover.

| Basis supplied to the algorithm | Result for every input level $k\ge 1$ |
| --- | --- |
| Explicit finite joint table | Unconditional covering, separation, membership and finite-tree realizability |
| Length residues (MOD) | The same four decisions, with a computable sufficient modulus |
| All finite abelian groups, all finite $p$-groups, or all finite groups | The same four decisions, uniformly in the prime $p$ for $p$-groups |
| A quotient-closed Boolean group basis with the neutral-element test | The same four decisions relative to that test |
| All finite solvable groups | Equivalent in decidability to the open prosolvable closure problem |

The neutral-element test asks whether every admissible coordinate maps **some** word of a given regular language to the identity. The word may depend on the coordinate. Theorem 4 gives two counterexamples to replacing this test by basis membership alone. One uses selected prime-cyclic coordinates on two letters. The other allows every assignment to a decidable pseudovariety of metabelian groups.

## The solvable case

**Theorem 2** proves the equivalence of seven algorithmic problems.

1. The neutral-element test on regular languages.
2. Uniform covering for both stream hierarchies.
3. Positive level-one stream separation.
4. Boolean level-one stream membership.
5. Positive level-one stream membership.
6. Extending finite partial injections to permutations generating a finite solvable group.
7. Computing generators of the prosolvable closure of a finitely generated subgroup of a finite-rank free group, as in [MathOverflow 156761](https://mathoverflow.net/questions/156761).

Items 4 and 5 suffice even on binary deterministic safety languages and their complements, respectively. **Theorem 3** decides the integral matrix criterion for all abelian refinements of a fixed finite solvable quotient. The quotient remains universally quantified in the density problem. The examples in Section 13 rule out a fixed cutoff on derived length and leave open the possibility of an input-dependent bound.

## Reading the proof

Sections 2–5 derive the stream algorithm and its stopping criterion. Sections 6–10 prove the finite comparison theorem, including the case where a low-index edge forgets the cut between two slots. Section 11 computes the test for the unconditional bases. Sections 12–14 give the equivalence, matrix criterion and counterexamples. Section 15 describes the scope of the checks. The proofs include the finite tree argument and the free-group reductions.

Two companion manuscripts provide background on [finite words over group bases](https://doi.org/10.5281/zenodo.25776891) and [infinite words with order and letter predicates](https://doi.org/10.5281/zenodo.25777864). Their decision theorems are not assumptions of this paper.

## Reproducing the finite checks

From the repository directory, run the following command with Python 3 and assertions enabled.

```sh
python3 -I -B -W error verify.py
```

The script uses the standard library and reads no input files. The 16 test functions include two runs of the joint-exit test with different marker budgets. A successful run ends with `PASS: finite checks only` and exits with status zero.

| Functions in `verify.py` | Finite calculations |
| --- | --- |
| `test_types`, `test_finite_algebras` | Compare gap types under splitting and on lassos. Check insertion, neutral powers, ordered factors and failures of unrestricted absorption. |
| `test_linked`, `test_covering` | Compare linked pairs with periodic runs for two-state automata. Enumerate joint truth cells for selected covering examples at fixed precision. |
| `test_phase_failure`, `test_joint_exits` | Move a cut with neutral product and nonneutral factors. Check four exits from a single level-three source in two finite type monoids. |
| `test_grids`, `test_paths_and_cover` | Check small template products, restrictions and ideal decreases. Compare repeated paths with common cells for all pairs of nonempty sets of three-bit vectors. |
| `test_extension`, `test_binary_programs`, `test_path_products` | Check coset collisions with varying reverse images, composed binary instructions, signed edge counts and free cancellation on small graphs. |
| `test_linear_obstruction`, `test_laurent_refinements`, `test_derived_depth` | Evaluate affine word maps, lift characters over the two-element quotient and check the four-point group example. |
| `test_diagonal`, `test_full_basis` | Test a finite prime issuance schedule and the scalar and translation calculations in sample metabelian groups. |

The proofs of compactness, termination and the halting reductions are analytic. The script checks bounded instances. It does not implement the unbounded certificate enumeration or decide prosolvable closure.

## Building and checking the release

The bibliography is part of the LaTeX source. With Tectonic installed, the manuscript builds with one command.

```sh
tectonic main.tex
```

Check the distributed files before rebuilding. PDF generation timestamps may change the file hash.

```sh
shasum -a 256 -c SHA256SUMS.txt
```

The [license](LICENSE) applies CC BY 4.0 to the manuscript and documentation and the MIT License to the program.
