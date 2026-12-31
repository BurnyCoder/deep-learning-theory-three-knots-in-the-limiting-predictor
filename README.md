# Three knots in the limiting predictor

With four training points, a two-layer ReLU network can have a limiting predictor with **three slope changes on a single closed training interval**. Two occur at the endpoints $-12/5$ and $3/4$. The third occurs at $5/12$, strictly inside the interval. The construction uses global minimizers of a regularized mean-field free energy.

[Original paper](paper/ThreeKnots.pdf) · [First audit](audit/ThreeKnotsAudit.pdf) · [Second review](report/ThreeKnotsReview.pdf) · [Main Lean theorem](LimitCheck.lean#L255) · [Literature search](screen/README.md)

![The limiting predictor changes slope at both ends of the shaded middle training interval and once in its interior. Orange circles mark the four training labels.](paper/predictor.png)

**Libor Burian also known as Burny** asked ChatGPT to work on this problem. ChatGPT generated the proof and Lean formalization and conducted both audits. External peer review and priority remain unconfirmed.

## What the example establishes

Shevchenko, Kungurtsev and Mondelli [asked in 2022](https://jmlr.org/papers/volume23/21-1365/21-1365.pdf#page=41) whether their three-knot count is tight. The answer depends on which functions are counted.

- **Exact limit.** The count is attained under the [closed-interval definition](https://jmlr.org/papers/volume23/21-1365/21-1365.pdf#page=14). The theorem [`LimitCheck.real_parameters`](LimitCheck.lean#L255) proves existence of minimizers, convergence for every choice of such minimizers and the exact set of nondifferentiability points.
- **Moving approximations.** The splines in [Theorem 2](https://jmlr.org/papers/volume23/21-1365/21-1365.pdf#page=15) may change with the outer parameters. A small translation can move an endpoint knot out of a cell while the approximation error still vanishes. [`LimitCheck.two_from_three`](LimitCheck.lean#L295) gives two knots at most per closed cell on a finite grid, assuming the original family, inner prediction limits and a positive error tolerance tending to zero. [`LimitCheck.two_for_the_example`](LimitCheck.lean#L321) applies this to the same four points. Whether two is optimal for the general approximation problem remains open in this work.
- **Model assumptions.** The paper's [global inequality (3.8)](https://jmlr.org/papers/volume23/21-1365/21-1365.pdf#page=9) is incompatible with a finite saturation plateau. The proof uses an explicit bounded, rounded truncation with a consistent error estimate. It fixes positive weight decay and allows inverse temperature and cutoff to diverge at independent rates. Finite-width training dynamics and the vanishing-weight-decay regime are outside the result.

The [second review](report/ThreeKnotsReview.pdf) explains these distinctions and gives a separate geometric check and variational proof. The Lean files use the original Gibbs argument.

## The construction

For each fixed $\lambda>0$, set $y_i=f_*(x_i)+4\lambda q_i$. The labels
do not change as temperature and smoothing vary. Here is one concrete dataset.

| $x_i$ | $f_*(x_i)$ | $q_i$ | $y_i$ for $\lambda=1/100$ |
| ---: | ---: | ---: | ---: |
| $-4$ | $69/65$ | $-13/8$ | $2591/2600$ |
| $-12/5$ | $21/25$ | $205/72$ | $1717/1800$ |
| $3/4$ | $4/39$ | $-88/65$ | $236/4875$ |
| $2$ | $19/39$ | $63/65$ | $2564/4875$ |

Writing $[z]_+=\max(z,0)$, the limiting predictor is

$$
f_*(x)=\frac13\left(-\frac{[-5x-12]_+}{13}+\frac{[3-4x]_+}{5}+\frac{[12x-5]_+}{13}\right).
$$

Its successive slopes are $-9/65,-4/15,8/195,4/13$. The complete knot
set is $\{-12/5,5/12,3/4\}$. This conclusion applies to the actual functions
on the real line, including their one-sided slopes across the training inputs.

The neuron is $\phi_p(x)=a[wx+b]_+$ for $p=(a,w,b)$. The regularizer charges
$c(p)=(a^2+w^2+b^2)/2$, including the bias. There is no unpenalized affine
component. For a measure of neurons with predictor $f$ and mean cost $m$,
the objective at zero temperature is

$$
\mathcal J(f,m)=\frac18\sum_{i=0}^3(f(x_i)-y_i)^2+\lambda m .
$$

The choice of labels makes the gap above the proposed solution equal to

$$
\mathcal J(f,m)-\mathcal J(f_*,1)=\frac18\sum_i(f(x_i)-f_*(x_i))^2+\lambda\left(m-\sum_i q_i f(x_i)\right).
$$

The second term is nonnegative by a bound that holds for every neuron.
Equality forces the predictor to be recoverable from just its first three
training values. The proof extends this recovery to limits using compactness
on the unit sphere.

## Reproduce the checks

Use Lean 4.19.0 (Elan reads `lean-toolchain`), Git, Bash and Python 3. Start from a fresh clone. From this directory run

```bash
sha256sum -c SHA256SUMS
lake exe cache get
lake env bash verify-all.sh
```

The checksum command is optional and requires GNU coreutils or an equivalent. The first dependency setup requires network access. The Lake manifest pins mathlib v4.19.0 at `c44e0c8ee63ca166450922a373c7409c5d26b00b` and the remaining package revisions. The audit used source archives at the pinned versions with local Lake path overrides and the official mathlib cache for the required imports. The ordinary network checkout step was not exercised. The repository has no local path overrides or compiled project modules.

The inherited `lake build` default target covers the original module only. The included script compiles all three proof files from source at trust level zero with warnings treated as errors. It then runs `ReplayAll.lean`, which imports only the original dependencies and replays all three projects in order in the standard kernel. It rejects project axioms and partial declarations. Only non-theorem, non-axiom compiler artifacts with suffix `._cstage1` or `._cstage2` are excluded and named in the log. It takes the union of the axiom dependencies of all theorem constants in each module and requires a subset of `propext`, `Classical.choice` and `Quot.sound`. A return code of zero indicates success. Run the checksum test before rerunning, since logs may change order.

The two exact arithmetic checks can also run separately. Run `python3 sectors.py` with the Python standard library and `python3 recompute.py` with SymPy 1.14.0. Keep assertions enabled. Compare the output with [sectors.log](results/sectors.log) and [algebra.log](results/first-audit/algebra.log). The order of the two left-hinge contacts in the printed set may vary. The script checks set equality.

### Second implementation

An additional check used [Lean4Lean](https://github.com/digama0/lean4lean) at revision `f8cd3d35aef16051be87af9a13721ed1863ea1a0` with the matching Lean 4.19.0 toolchain. To repeat it, run from this directory after setting up the mathlib cache. Use an empty sibling folder for the checker.

```bash
git clone https://github.com/digama0/lean4lean.git ../lean4lean-audit
git -C ../lean4lean-audit checkout --detach f8cd3d35aef16051be87af9a13721ed1863ea1a0
(cd ../lean4lean-audit && lake build lean4lean)
lake env bash verify-all.sh "$PWD/../lean4lean-audit/.lake/build/bin/lean4lean"
```

The checker starts from each module's imports and rechecks the local declarations. Each imported project module is also checked in its own run. It is a second implementation derived from the Lean C++ kernel and can share bugs with it. Both checks trust imported mathlib dependencies. For background see [Lean proof validation](https://lean-lang.org/doc/reference/latest/ValidatingProofs/).

## What to inspect

| File | Focus |
| --- | --- |
| [`ThreeKnots.lean`](ThreeKnots.lean) | Original proof, unedited. Inspect `risk`, `freeEnergy`, `Admissible`, `Minimizes`, `smoothCap` and `iterated_three_knots`. |
| [`KnotAudit.lean`](KnotAudit.lean) | First audit. Inspect `any_prediction`, `improve_grid` and `improve_family`. |
| [`LimitCheck.lean`](LimitCheck.lean) | Second review. Inspect `incompatible`, `explicit_formula`, `derivative_check`, `real_parameters`, `two_from_three` and `two_for_the_example`. |
| [`sectors.py`](sectors.py) | Standalone rational check based on the unit circle. Run `python3 sectors.py` without optimization. No Lean or SymPy imports. |
| [`results/`](results/) | Compilation, axiom and kernel logs, three verbose Lean4Lean logs, and rational calculation output. |
| [`screen/`](screen/) | References, search coverage, record titles and limitations. |

The pair `q` in `LimitCheck.lean` is (inverse temperature β, cutoff m). The separate real input is the smoothing parameter τ. Values below the model's parameter range are clamped for totality. In the intended range β ≥ 1, τ ≥ 1, m ≥ 2 nothing changes. The product of two at-top filters means both β and m eventually exceed every fixed bound, independently of their relative rates. The clause asserting existence of the families precedes the universal result for all minimizers. For `two_for_the_example`, use B > 4 to reproduce the five prediction intervals on [−B,B]. The theorem is stated more generally.

The [kernel replay log](results/replay.log) records 294 checked theorem constants across the three modules (234 + 30 + 30), including generated auxiliaries. The alternative proofs in the second review are mathematical cross-checks given in prose. The determinant in the sector calculation has the opposite sign from the previous audit because its columns are ordered A,C,B by increasing threshold.

## Rebuild the documents

The two TeX documents include their figures as vector PDFs. With TeX Live installed, run the following from the repository root.

```bash
(cd paper && pdflatex -halt-on-error ThreeKnots.tex && pdflatex -halt-on-error ThreeKnots.tex)
(cd audit && pdflatex -halt-on-error ThreeKnotsAudit.tex && pdflatex -halt-on-error ThreeKnotsAudit.tex)
```

To regenerate the figure PDFs, run `python3 figures.py` in `paper/` and `python3 figure.py` in `audit/` with ReportLab installed. The README image is a PNG rendering of [predictor.pdf](paper/predictor.pdf).

To regenerate the second review, run `python3 make_review.py` in `report/` with ReportLab 4.4.10. The script uses DejaVu Sans, Sans Mono and Serif from `/usr/share/fonts/truetype/dejavu`. Set `DEJAVU_DIR` if they are installed elsewhere. Rebuilding documents or logs can change checksums.

## Original packages

The [archives](archives/) preserve the [initial proof](archives/ThreeKnotsProject.zip), [first audit](archives/KnotAuditProject.zip) and [second review](archives/ThreeKnotsReview.zip) as distributed, including their original instructions. The root file [SHA256SUMS](SHA256SUMS) covers the combined repository, including all three ZIPs.
