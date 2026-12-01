# GOE Statistics for Lévy Matrices

This Lean 4 development proves both parts of Theorems 2.4 and 2.5 of “GOE Statistics for Lévy Matrices” by Amol Aggarwal, Patrick Lopatto, and Horng-Tzer Yau. The results establish eigenvector delocalization and fixed-energy convergence of local eigenvalue statistics to those of the Gaussian orthogonal ensemble (GOE) for real symmetric random matrices with infinite-variance entries. [Public preprint](https://arxiv.org/abs/1806.07363v3) [Journal article](https://doi.org/10.4171/jems/1089)

## Results and scope

- `LevyProbe.alpha12` proves both conclusions on any compact interval $K\subset\mathbb R\setminus\{0\}$ for $1<\alpha<2$.
- `LevyProbe.alpha02` proves both conclusions on $[-c(\alpha),c(\alpha)]$ for $0<\alpha<2$ outside a single countable exceptional set with no accumulation point in $(0,2)$. The positive radius depends only on $\alpha$.

Delocalization bounds the probability that **any** real unit eigenvector with eigenvalue in the window has a coordinate with absolute value larger than $N^{\delta-1/2}$. For each $\delta,D>0$, the bound is $CN^{-D}$ uniformly over positive sizes, with $C$ allowed to depend on the fixed entry law and statement parameters. Universality holds at every fixed energy in the respective window. The advertised scope excludes the discussion of complex Hermitian ensembles, fixed-index gap statistics, weaker moment assumptions, and physical predictions about localization and mobility edges. [Statements](Challenge.lean) [Proofs](Solution.lean)

## Mathematical encodings

- **Entry law.** `EntryLaw` represents the joint law of $(Z,J)$ in Definition 2.1, including the specified symmetric stable law of $Z$, symmetry of $J$ and of $Z+J$, finite $\mathbb E[J^2]$, and the two-sided bounds on $\mathbb P(|Z+J|\ge t)$. The coupling permits dependence between $Z$ and $J$. Each size uses the product law of $N^{-1/\alpha}(Z+J)$ over upper-triangular indices, with the other entries filled by symmetry. The eigenvector event includes every unit vector in a repeated eigenspace.
- **Fixed-energy statistics.** The $k$-point correlation measure sums the pushforwards of the matrix law over ordered tuples of distinct eigenvalue indices, with eigenvalues counted with multiplicity. For each positive $k$ and each fixed smooth compactly supported test, the limit compares the unfolded integrals with scales $N\rho_\alpha(E)$ at $E$ and $N\rho_{\rm sc}(0)$ at zero for the GOE. The statement includes positivity of the density at the chosen energy. GOE upper entries have variance $2/N$ on the diagonal and $1/N$ off it. When a symmetrized eigenvalue density exists, its probability-normalized marginal contributes
  $$
  \frac{(N)_k}{N^k}\int F(a)\,\frac{p_N^{(k)}\bigl(E+a/(N\rho)\bigr)}{\rho^k}\,da,
  $$
  with the center and density of the respective ensemble. Here $(N)_k=N(N-1)\cdots(N-k+1)$. The correlation-measure definition applies to the admissible entry laws without requiring an eigenvalue density.
- **Limiting density.** For $\operatorname{Im}z>0$, the two Laplace integrals in Section 2 define $\varphi_{\alpha,z}$ and $\psi_{\alpha,z}$. Lean selects the unique fixed point $y(z)$ of $\varphi_{\alpha,z}$ in the closed sector $y=r e^{i\theta}$ with $r\ge0$ and $|\theta|\le\pi\alpha/4$. It defines $m_\alpha(z)=i\psi_{\alpha,z}(y(z))$ and $\rho_\alpha(E)=\lim_{\eta\downarrow0}\operatorname{Im}m_\alpha(E+i\eta)/\pi$. The definitions use zero to totalize cases without a unique sector root or a finite boundary limit. Existence on the relevant domains and positivity at the energies in the theorems are proved.

The public version formulates universality with probability-normalized correlation densities in (2.6) and characterizes the fixed point in the open right half-plane. The formalized statements follow the contributor's expanded manuscript, which gives the explicitly unfolded measure and the sector characterization above. It calls the ensembles in the main statements $\alpha$-Lévy matrices, using the entry class already specified in public Definition 2.1, and makes entry-law dependence of constants explicit. Some intermediate estimates in the expanded manuscript use different exponent ranges. [Public preprint, Section 2](https://arxiv.org/pdf/1806.07363v3)

## References in the Lean sources

- **Labels.** A declaration that formalizes a statement of the paper begins its docstring with that statement's TeX label in the contributor's expanded manuscript, for example `alpha12` (Theorem 2.4), `alpha02` (Theorem 2.5) and `momentassumption` (Definition 2.1). The labels are stable identifiers. Section and appendix numbers cited without another source refer to the paper, whose sections and appendices are numbered as in arXiv v3. Some individual lemma and equation numbers differ from that version.
- **Abbreviations.** Each abbreviation below refers to the version listed.
  - **LSY:** B. Landon, P. Sosoe and H.-T. Yau, *Fixed energy universality of Dyson Brownian motion*, [arXiv:1609.09011v4](https://arxiv.org/abs/1609.09011v4). In files whose module docstring says so, equation, section and appendix numbers given without a source refer to this version.
  - **BHY:** P. Bourgade, J. Huang and H.-T. Yau, *Eigenvector statistics of sparse random matrices*, [arXiv:1609.09022v3](https://arxiv.org/abs/1609.09022v3).
  - **BG:** C. Bordenave and A. Guionnet, *Delocalization at small energy for heavy-tailed random matrices*, [arXiv:1603.08845v1](https://arxiv.org/abs/1603.08845v1).
  - **BEYY:** P. Bourgade, L. Erdős, H.-T. Yau and J. Yin, *Fixed energy universality for generalized Wigner matrices*, [arXiv:1407.5606v3](https://arxiv.org/abs/1407.5606v3).

## Sources and credits

The proofs establish the required forms of the fixed-energy Gaussian-flow comparison of Landon–Sosoe–Yau, the Gaussian-perturbed resolvent estimates of Bourgade–Huang–Yau, and the small-energy estimates of Bordenave–Guionnet. The limiting-law analysis uses Ben Arous–Guionnet and the Poisson weighted infinite tree from Bordenave–Caputo–Chafaï. The Gaussian comparison uses Biane's semicircle subordination. [Landon–Sosoe–Yau v4](https://arxiv.org/abs/1609.09011v4) [Bourgade–Huang–Yau v3](https://arxiv.org/abs/1609.09022v3) [Bordenave–Guionnet v1](https://arxiv.org/abs/1603.08845v1) [Ben Arous–Guionnet](https://arxiv.org/abs/0707.2159v1) [Biane](https://doi.org/10.1512/iumj.1997.46.1467) [Bordenave–Caputo–Chafaï](https://arxiv.org/abs/0903.3528v5)

The Lean development relies on Mathlib and Tau Ceti. Jun Yin's Rigidity development supplies the Gaussian ensemble joint-density proof, and a finite scalar subordination proof is adapted from his RBM1D development. The Pfaffian arguments use a proof pattern from Patrick Lopatto's GinOE development. The formalization is distributed under the Apache License 2.0, with upstream attribution retained in the relevant source files. [Rigidity](https://github.com/JYin80/Lean-Rigidity_arXiv-1007.4652/tree/bc7cca1390a9e92d199f987942aa04fe6a7bd3e4) [RBM1D](https://github.com/JYin80/Lean-RBM1d_arxiv-2501.01718/tree/89e0161eccb8792a158bb31c67ace33aaf67c89c) [GinOE](https://github.com/lopatto/ginoe-clt-public/tree/1a366f8c390b57b15af88bf5d12b320785c866f5/GinoeClt/Algebra) [License](LICENSE)

Patrick Lopatto is the human formalization author and maintainer. OpenAI Codex contributed substantially to proof development, mathematical source comparisons, and validation. Review included separate agent examination of the statements and encodings and Lean verification. The two main proofs use `propext`, `Classical.choice`, and `Quot.sound`.

## Build

Use Elan from the repository root. The toolchain and Lake manifest pin Lean, Mathlib, Tau Ceti and their dependencies. The cache command retrieves Mathlib artifacts for those pins.

```sh
lake exe cache get
lake build Challenge
lake build Solution
lake build StatementChecks
lake build
```

`Challenge` provides the comparator statement file with two deliberate theorem holes. `Solution` proves both statements using the matching complete definitions in `CanonicalDefinitions`. `StatementChecks` fixes the expected theorem types against the proved Solution. Palomar runs the protected comparison and independent kernel verification on the submitted commit.
