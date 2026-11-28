# Odd cycles in graphs with a common canonical double cover

A canonical double cover can erase the distinction between two different graphs. Russell Mizzi conjectured that when this happens, certain cycles must appear in the original graphs. This repository gives a Lean-checked proof of both assertions in the finite-graph setting of Section 7 of his paper. [Original conjecture, arXiv:2603.27559v4](https://arxiv.org/html/2603.27559v4#S7)

Read the [three-page proof](Odd-cycles.pdf) or inspect the [Lean formalization](Mizzi.lean). The [LaTeX source](Odd-cycles.tex) is also included.

## The result

Write $C_k$ for a simple cycle of length $k$. Consider finite, simple, connected, non-bipartite graphs.

1. If two nonisomorphic graphs have isomorphic canonical double covers, then for some odd $k \geq 3$, one graph contains two vertex-disjoint copies of $C_k$ and the other contains a copy of $C_{2k}$.
2. Suppose a graph has only the identity automorphism, and its canonical double cover has an automorphism beyond the identity and the exchange of its two layers. Then the graph contains **vertex-disjoint** copies of $C_k$ and $C_{2k}$ for some odd $k \geq 3$. Disjointness strengthens the second assertion of the conjecture.

The proof finds an odd cycle in a graph of permutation orbits. Tracing one lap acts as a reflection on the starting orbit. A fixed point closes a cycle after one lap. A pair of exchanged points closes a cycle after two.

## Reproduce the check

With Elan installed, open a terminal in this directory and run the commands below. The bundled `lean-toolchain` file selects Lean 4.14.0. The proof imports only `Std`. [Elan installation instructions](https://github.com/leanprover/elan#installation)

```sh
lean --version
lean --trust=0 -DwarningAsError=true Mizzi.lean
```

The check should exit successfully and report `[propext, Classical.choice, Quot.sound]` for each public theorem. The same proof command runs in the repository's **Verify Lean proof** workflow.

## What to review

The public statements are at the end of the Lean file. Start with [`Mizzi.common_double_cover`](Mizzi.lean#L1615) and [`Mizzi.unstable_asymmetric_disjoint`](Mizzi.lean#L1629). The first starts from an isomorphism of canonical double covers. The second starts from an unexpected automorphism of a single cover. Both conclusions concern simple cycles in the base graphs.

**Provenance.** Russell Mizzi posed the conjecture. Independent mathematical review is welcome. 
