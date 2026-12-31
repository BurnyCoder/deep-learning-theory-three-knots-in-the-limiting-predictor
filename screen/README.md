# Priority check on 28 December 2026

## What would count as prior resolution?

An earlier exact construction or theorem implying simultaneous endpoint and interior knots for the limiting regularized mean-field predictor, or an earlier proof reducing the count in the moving approximation statement. Equivalent formulations require comparison of the penalty on biases, the absence of a free affine skip, and the predictor selected at low temperature. The precise same four numbers would not be required.

## Closest papers examined

- [Shevchenko, Kungurtsev and Mondelli (2022)](https://jmlr.org/papers/volume23/21-1365/21-1365.pdf). The key locations are the objective on pp. 7–8, smoothing on p. 9, closed intervals on p. 11, condition A1 on p. 13, Definition 4.2 on p. 14, Theorem 2 on p. 15, the open question on p. 41 and Lemma A.4 on p. 49. Figures illustrating the allowed geometry are distinct from a proof that a data set produces it.
- [Liang, Jacobs and Montúfar (2026)](https://arxiv.org/abs/2607.03613). Lemma 3 discusses the inner limit. Theorem 4 applies to pointwise limiting predictors. Proposition 7 concerns two symmetric data points. Appendix H, Corollary 20 and the discussion immediately after it recover the three-knot restriction in one dimension. No explicit attainment example was located there. Appendix A.1 is relevant to the cap convention. The paper's separate question about existence of general limits for arbitrary data remains outside this example.
- [Kim, Mishkin and Pilanci (2025)](https://arxiv.org/pdf/2411.07729#page=40). Proposition E.4 engineers a dual optimum for a univariate interpolation problem with no free skip and penalized biases. Its goal is a multiplicity of optimal interpolators. This is close prior art for designing a data set from a certificate. No proof selecting the three specified kinds of knots via a positive-temperature limit was found there.
- [Del Grande, Brune and Carioni (2026)](https://arxiv.org/abs/2603.17785). Section 3 and the experiments in Section 5 are important antecedents for using dual regions and the unit circle. The audit makes no priority claim for the sector method.
- [Boursier and Flammarion (2023)](https://arxiv.org/abs/2303.01353) and [Joshi, Vardi and Srebro (2024)](https://arxiv.org/abs/2307.15396). Their relevant minimum-norm interpolation analyses allow a free affine component. Boursier and Flammarion also discuss the no-skip representation cost. A statement about representation cost alone does not establish a Gibbs-limit example.
- [Global Minimizers of ℓᵖ-Regularized Objectives Yield the Sparsest ReLU Neural Networks](https://arxiv.org/abs/2505.21791) studies a different penalty. [Implicit Bias of Mirror Flow for Shallow Neural Networks in Univariate Regression](https://arxiv.org/abs/2410.03988) concerns another learning regime.

## Search coverage

Web and arXiv searches used the paper titles, authors, training intervals, three knots, two knots, tangent changes, sharpness, upper bounds, penalized biases, no skip connection, limiting predictor, kink locations, exact examples and the title of the constructed example. Related sources were checked even when the titles did not explicitly mention sharpness.

The two SciSpace searches in `scispace.tsv` returned 30 ranked records each with 51 distinct URLs across them. Multiple publications or versions of a paper can have different URLs. These were discovery records screened by relevance, not 60 papers read in full. The questions were

1. Can a mean-field wide univariate ReLU regression predictor have three knots between consecutive training inputs when minimizing regularized square loss?
2. What are sharp bounds on the number of linear spline knots between neighboring input points for minimum-norm univariate ReLU networks with penalized biases and no skip connection?

`citations.tsv` records forward searches in OpenAlex for [the original work](https://api.openalex.org/works?filter=cites:W3209632558&per_page=150) and [the 2026 follow-up](https://api.openalex.org/works?filter=cites:W7167633404&per_page=150). The original work's record showed 18 citations, but three versions of the query returned the same 17 identifiable records. These 17 matched the earlier review's citation list. The aggregate year counts point to a difference in 2023. No claim is made about the missing entry. The three citing records of the 2026 follow-up were checked in PDF text for knot language and citation context. None supplied an earlier resolution. Direct Semantic Scholar requests were rate limited and the Elicit connector returned an argument error. Neither produced additional usable evidence.

No prior resolution was identified in the material checked. The search is incomplete. An earlier result under different terminology, an unindexed publication, or an unpublished solution remains possible. An independent research group has not reviewed the claim.

