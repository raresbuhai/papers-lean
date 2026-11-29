# BMW26: Efficient recovery of latent coordinate structure from sparse observations of the hypercube

Buhai, Mazzali, Wrzos-Kaminska. *Efficient recovery of latent coordinate structure from sparse
observations of the hypercube*. [arXiv:2610.11741](https://arxiv.org/abs/2610.11741). Numbers
refer to the arXiv version (v1).

The results are [BMW26, Theorem 1.2] (the main result), Theorem 4.1 (the sum-of-squares FKN
theorem) and Lemma 5.1 (spectral concentration of the percolated hypercube), stated in
[Challenge.lean](Challenge.lean) with the definitions of [Model.lean](Model.lean) and proved in
[Solution.lean](Solution.lean), with only the standard axioms; `lake comparator` checks them (see
[Checking a paper](../README.md#checking-a-paper)).

The formal proof follows the paper's argument in outline, though some of its steps take a
different route (see [below](#how-the-proof-is-implemented)).

## The statements

| Result | Lean name | Content |
| --- | --- | --- |
| Theorem 1.2 | `hypercube_recovery` | For every `c` there are `C` and a polynomial-time algorithm that, given a sample of `Q_d(p)` with `p ≥ C log d / d` whose vertices have been renamed, recovers the hidden vectors of all but `2^d / d^c` vertices, up to an automorphism of `Q_d`, with probability `1 - o_d(1)`. |
| Theorem 4.1 | `sos_fkn` | For every polynomial `q` of degree at most `2` in place of `δ`, the constraints `∑ᵢ ⟨f, χᵢ⟩² ≥ 1 - q`, `q ≥ 0`, `f(x)² = 1` prove `∑ᵢ ⟨f, χᵢ⟩⁴ ≥ 1 - K q` in degree `4` and width `1`, by a proof of size at most `K^(d + 1) (1 + ‖q‖₁)`. |
| Lemma 5.1 | `spectral_concentration` | For every `ε > 0` and `C₁, C₂`, if `p ≥ C log d / d`, then with probability at least `1 - 1/d^C₁` some set `R` of at most `2^d / d^C₂` vertices has `\|gᵀ(L' - pL)g\| ≤ ε p gᵀLg + d² ∑_{x ∈ R} (g x - ḡ)²` for every `g`. |

* **The model** ([Model.lean](Model.lean)): `Q_d(p)` keeps each edge of the hypercube
  independently with probability `p`; the vertices of the sample are renamed by a bijection that
  may be any function of the sample, and the algorithm sees only the renamed graph (its adjacency
  table), not `p`.
* **Algorithms** are multitape Turing machines with coins, running in time `O((N + 2)^k)` on inputs
  of length `N` (`BMW26.RunsInTime`, as in [BKS23](../BKS23) and [BBKS24](../BBKS24)); the
  probability is over the sample and the coins.
* **Recovery** (`BMW26.Recovers`) is up to one automorphism of `Q_d` (a permutation of the
  coordinates and a sign flip of each), and `1/d^O(1)` is `d^(-c)` for every `c`, with `C` and the
  algorithm depending on `c`.
* **Theorem 4.1** is stated with the sum-of-squares proofs of
  [sos-lean](https://github.com/raresbuhai/sos-lean) (`SoS.Derives`), in the variables `f(x)` and
  `δ`. The paper's "`δ` only appears in degree-1 monomials" is stated as what it is used for: `δ`
  can be replaced by any polynomial `q` of degree at most `2` (Lemma 6.3 substitutes
  `δ = (⟨f, Lf⟩ - 2)/2`), and `q = δ` is the theorem itself; the literal reading, about the
  monomials of the terms of the proof, is not stated. The proof has width `1` (every term uses at
  most one inequality), and the statement bounds its size, which the paper does not: at most
  `K^(d + 1) (1 + ‖q‖₁)`, that is `poly(n) (1 + ‖q‖₁)` with `n = 2^d`, where `‖·‖₁` is the sum of
  the absolute values of the coefficients. The size is what approximate soundness pays for
  (`SoS.Derives.neg_le_apply`), so the theorem applies to pseudo-expectations that satisfy the
  constraints only approximately, as those of a solver do.
* **Lemma 5.1** is stated with quadratic forms (`BMW26.lapForm`), for every `ε > 0` and all real
  `C₁, C₂`.

The module doc of [Challenge.lean](Challenge.lean) explains each choice.

## How the proof is implemented

### The algorithm

The algorithm ([Alg/Algorithm.lean](Alg/Algorithm.lean)) solves the degree-`4` sum-of-squares
program of Section 6 (Boolean, balance and cut constraints, with the edge density estimated from
the number of edges and the slack `δ = d^-(c+7)`) with the solver of
[sos-lean](https://github.com/raresbuhai/sos-lean), and rounds its second moments
`M_{uv} = Ẽ[f_u f_v]` without the Ma–Shi–Steurer rounding:

* the program minimizes `∑_{u,v} Ẽ[f_u f_v]²`; the uniform mixture of the coordinate cuts has value
  `n²/d`, so with level-one mass at least `1 - ε'`, `‖M - (1/d) ∑ᵢ χ̂ᵢ χ̂ᵢᵀ‖_F² ≤ 2n²ε'/d + γ`
  ([Round/Moments.lean](Round/Moments.lean));
* for each observed edge `(u, u')` in direction `i`, the sign vector of `M_u - M_{u'}` is close to
  `±χ̂ᵢ`; a greedy clustering of these vectors keeps one per direction
  ([Round/Function.lean](Round/Function.lean), [Round/Correct.lean](Round/Correct.lean)).

The algorithm does not use its coins. Its running time is proved with cslib-frontier's polynomial
time calculus ([Alg/PolyTime.lean](Alg/PolyTime.lean)).

### The sum-of-squares certificate

[SoS/Main.lean](SoS/Main.lean) proves Lemmas 6.3–6.9 in the form the rounding needs: on a good
sample, the program proves that the level-one Fourier mass is at least `1 - O(δ + τ₀ + ξ)`. The
spectral comparisons enter as quadratic forms with a *diagonal* error `∑ₓ D(x) g(x)²`, which is a
constant on `±1`-valued `g`; a nonnegative quadratic form is a sum of squares (positive
semidefinite matrices factor as `BᵀB`). Polynomial identities are checked at every real point
(`MvPolynomial.funext`). [SoS/FKN.lean](SoS/FKN.lean) proves Theorem 4.1 as one sum-of-squares
identity, with the constant `6`; it uses that `ℓ² - 1` has no Fourier mass on level `1`, in place
of a separate bound on `f̂(∅)`. The proof has size at most `2^(40(d + 4))`;
[Paper/FKN.lean](Paper/FKN.lean) renames its variables to those of the statement
(`SoS.Derives.subst`) and adds `10 (∑ᵢ ⟨f, χᵢ⟩² - (1 - q))` and `(K - 10) q`, with `K = 2^200`, the
one constant of the statement, which also bounds the size. The certificate of
[SoS/Main.lean](SoS/Main.lean) has size at most `2^(200(d + 4))`, and the solver's accuracy
`2^-(n² + 10)` makes the error of approximate soundness negligible
([Assembly.lean](Assembly.lean)).

### Spectral concentration

[Spec/](Spec/) proves Lemma 5.1, in two forms: with a diagonal error of small trace
([Spec/Main.lean](Spec/Main.lean), used by the main theorem), and in the paper's form
([Spec/Paper.lean](Spec/Paper.lean)). The ingredients:

* few vertices of atypical degree (Lemma 5.2, Bernstein's inequality and Markov);
* Lemmas 5.6 and 5.8 on the low-degree functions, by second moments and Markov in place of the
  matrix Bernstein inequality: their space has dimension `k` with `k² ≪ 2^d`;
* Lemma 5.9, by second moments in place of Bernstein's inequality with bounded dependence;
* Lemma 5.3, with the edge isoperimetry of the hypercube, the count of connected sets through
  closed walks, and a union bound; Lemma 5.4 from it with the converse expander mixing lemma of
  Bilu and Linial ([Spec/BiluLinial.lean](Spec/BiluLinial.lean));
* the low- and high-degree parts are put together by Cauchy–Schwarz (in place of a Schur
  complement), on `g` minus its mean for the paper's form.

Bernstein's inequality is Tau Ceti's (`TauCeti.Probability.Moments.Bernstein`);
independent coins on a probability space are in [Prob/Coins.lean](Prob/Coins.lean), and
[Prob/Percolation.lean](Prob/Percolation.lean) reads `Q_d(p)`, its half-cubes and its edge counts
on them.

### Assembly

[Assembly.lean](Assembly.lean) puts the parts together: a sample is good (spectral closeness of
`Q_d(p)` and of its `2d` half-cubes, edge counts per direction) with probability at least
`1 - 4/d`, and on a good sample the algorithm succeeds for every renaming and every coin string.
The pseudo-expectation of the solver is moved to the hypercube's variables by the renaming, where
the certificate applies. [Paper/FKN.lean](Paper/FKN.lean) and [Paper/Spectral.lean](Paper/Spectral.lean)
derive the statements of Theorem 4.1 and Lemma 5.1.

## Map of the files

| Files | Content |
| --- | --- |
| [Model.lean](Model.lean), [Challenge.lean](Challenge.lean) | The model `Q_d(p)`, recovery, randomized algorithms, quadratic forms, and the statements. |
| [Cube/Basic.lean](Cube/Basic.lean) | Flips, characters, Fourier expansion and Parseval, energies and Laplacians of weighted subgraphs of the hypercube. |
| [Alg/](Alg/) | The program as an input of the solver, the algorithm and its correctness relative to the solver, its running time. |
| [Round/](Round/) | The rounding as a function on lists, the second moments, and its correctness. |
| [SoS/Basic.lean](SoS/Basic.lean), [SoS/FKN.lean](SoS/FKN.lean), [SoS/Main.lean](SoS/Main.lean) | Polynomials of the analysis, Theorem 4.1, Lemmas 6.3–6.9. |
| [Spec/](Spec/) | Lemma 5.1: `Defs`, `BadSet` (5.2), `Discrepancy` (5.3), `BiluLinial` (5.4, 5.5), `LowDegree` (5.6, 5.8), `BadFourier` (5.9), `Deterministic` and `Main` (diagonal form), `Paper` (the paper's form). |
| [Prob/Coins.lean](Prob/Coins.lean), [Prob/Percolation.lean](Prob/Percolation.lean) | Independent coins: second moments, Bernstein, Markov; `Q_d(p)` as coins, half-cubes, edge counts. |
| [Assembly.lean](Assembly.lean), [Paper/](Paper/) | Theorem 1.2, Theorem 4.1 and Lemma 5.1 from the parts. |
| [Solution.lean](Solution.lean) | The three results, checked by `lake comparator` ([comparator.json](comparator.json)). |

*Formalized with Claude (Anthropic).*
