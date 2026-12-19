# Research log

## 2026-12-19 · 001 · First session

* Initialized an empty repository. Selected polynomial CS-separation for
  perfect graphs after checking the unrestricted counterexamples and the
  [recent literature](problems/001-clique-stable-set/literature/README.md).
* Tested an order sweep and a recursive decomposition. A naive product
  loses control of the count. Two witnesses recover the change of rule in
  the order. A single tree node suffices to compose three local cuts.
* Found the nine-cell rook graph obstruction experimentally. Proved a
  necessary condition on the first non-clique prefix and checked perfection
  with a finite Lean certificate. The ordering route has a genuine limit.
* Built the Lean project and paper. [The first CI run](https://github.com/PolloXDDD/resolution-of-open-problems-with-ai/actions/runs/50438078919)
  verified the first 24 named theorems and accompanying experiments.
* Extended the order argument to a bounded induced matching condition via
  private non-neighbors. The ordered position of the stable witness lets
  one subset encode the cut. Added a second decoder test. Rebuilt all
  project modules and the expanded manuscript in a clean checkout.
* The main problem remains open. The [checkpoint](problems/001-clique-stable-set/checkpoints/2026-12-19.md)
  records the verified revision, limitations and next research directions.
  The next unused project ID is 002.
