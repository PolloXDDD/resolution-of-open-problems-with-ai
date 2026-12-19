# Literature audit, 2026-12-19 UTC

**Question.** Is the number of cuts needed to separate all disjoint clique
and stable set pairs polynomially bounded on perfect graphs? This is the
support-cover question. Extension complexity, deterministic communication
complexity and efficient recognition of an order are different targets.

## Primary comparisons

* [Yannakakis (1991)](https://doi.org/10.1016/0022-0000(91)90024-Y).
  Origin of the framework. The precise open variant used here is stated in
  the introductions of Lagoutte–Trunck and Bousquet et al. below.
* [Bousquet, Lagoutte and Thomassé (2014)](https://arxiv.org/abs/1301.2474),
  especially Section 3 and Lemma 7. Uses common closed neighborhoods of
  clique vertices and unions of open neighborhoods of stable vertices.
  Those elementary witnesses are prior art. Theorem 6 excludes a fixed
  induced split graph. Our ordering test instead examines the placement of
  induced paths, with the order supplied. We do not solve recognition.
* [Göös (2015)](https://doi.org/10.1109/FOCS.2015.69) and
  [Pabbaraju (2026), v2, Corollary 1.1](https://arxiv.org/abs/2608.02533v2).
  The former rules out polynomial bounds for unrestricted graphs.
  The latter gives an optimal general lower bound for co-nondeterministic
  communication. The corollary does not assert that its graphs are perfect.
* [Lagoutte and Trunck (2016)](https://arxiv.org/abs/1312.2730), abstract
  and Theorem 4.3. Quadratic separation under the no-balanced-skew-partition
  hypothesis. Their question on arbitrary perfect graphs is our target.
* [Bousquet, Lagoutte, Maffray and Pastor (2018)](https://arxiv.org/abs/1703.07106),
  Introduction and Section 3. Structural decompositions give additive bounds
  by combining solutions on smaller graphs. Their Theorem 3.2 controls
  later degrees. Here the test on an order has no degree threshold, and
  the tree proof uses small local families on three regions at one node.
* [Chudnovsky and Seymour (2021)](https://arxiv.org/abs/1912.08349).
  Other sufficient conditions from excluding induced subgraphs.
* [Aprile and Faenza](https://arxiv.org/abs/1811.08529), Introduction.
  Related extended formulations. A cut family alone does not supply a
  nonnegative factorization.
* [Chvátal (1984)](https://doi.org/10.1016/S0304-0208(08)72923-2).
  Source of the perfect order obstruction. Only the implication between
  ordering conditions is needed in the formal argument.

## Search trail and limits

Queried the arXiv API by submission date for “clique-stable set”,
“clique vs independent set”, “clique versus independent set”, “CS-separator”,
“perfect graphs” combined with “extension complexity”, “communication
complexity”, “separation property” or “nonnegative rank”, and a broader
perfect-graphs query including “extension”, “separator”, “communication”
or “polytope”. Inspected relevant PDFs including the October 2026 revision
of Pabbaraju. Searched OpenAlex works for “clique-stable set separation”,
“perfect graphs” with “CS-separator”, and “perfectly orderable” with
“CS-separator”, “communication complexity” or “extension complexity”.
Checked bibliographic metadata with Crossref. Some further requests timed
out or were rate limited, including a dedicated arXiv perfect-order query.
The services returned recent papers but their title, abstract and full-text
coverage varies. No resolution for all perfect graphs or exact match to the
two constructions was found. This is a bounded search, not a priority
certificate. Check non-indexed proceedings, theses and recent preprints
before making any priority claim. No outside referee has reviewed this work.

## Related width methods

[Belmonte and Vatshelle (2013)](https://doi.org/10.1016/j.tcs.2013.01.011)
is a relevant comparison for neighborhood compression using induced
matchings. The argument from a minimal hitting set to private neighbors
is elementary and is not claimed as new. In Section 3 of this paper
the matching test applies only to cross nonedges between an early stable
set and a late clique. The extra step encodes the stable witness and all
late clique witnesses as an unordered subset, recovering the left region
without sending a rank. Search terms included “mim-width” with “clique
versus independent set” and “clique-stable set” in OpenAlex. Priority
remains unconfirmed.
