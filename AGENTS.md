# Working in this research archive

Read PROBLEMS.md, RESEARCH_LOG.md and the project's README, STATUS, literature
and latest checkpoint before editing. Check git status and preserve all prior work.
Use a fresh, increasing three-digit ID and a descriptive slug for a new question.
Never recycle IDs. Keep earlier papers and failed approaches recoverable. Add
a dated correction or a superseding checkpoint when a claim changes.

* Record the original quantifiers, model, reference and precise unresolved gap.
  Check the recent literature, including disproofs and equivalent names.
* Work in problems/NNN-slug. Give each investigation its own pinned Lean
  toolchain, Mathlib manifest, experiments, notes, checkpoint and English
  LaTeX paper. See templates/README.md. Keep shared utilities independent of
  any project's local Lake build.
* Keep open problems as propositions. Separate hypotheses from proved facts.
  No proof holes, extra axioms, unsafe proofs, third-party shortcuts or
  assumptions equivalent to the target. Audit public results with
  `#print axioms`. Review every hypothesis and match statements against the
  paper, including empty inputs and size bounds.
* Run scripts/verify.sh on the project and repeat in a clean checkout.
  Preserve inputs, raw deterministic results and verification records. Do
  not use a finite search as evidence of a universal proof. Disclose AI
  contributions, uncertainty about priority and any gaps in verification.
* Update STATUS, PROBLEMS.md and RESEARCH_LOG.md. Commit distinct steps with
  descriptive messages. Publish only within the user's authorization.
* Mark a problem resolved only after an exact proof, a successful clean build,
  an audit, a mathematical review and a finished paper. Then archive the
  evidence, allocate a new ID and start the next substantive question.
  When still open, document the obstruction and next test before switching.
