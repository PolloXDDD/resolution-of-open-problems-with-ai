# Start a project

Copy this checklist into a new directory under `problems`. Register the ID in
PROBLEMS.md before publishing. Use one row per problem and link to the paper.

| Path | Contents |
|---|---|
| README.md | Original question, model, significance, build command |
| STATUS.md | Date, proven results, limits, remaining conjecture |
| literature/ | Queries, sources, comparison with closest results |
| lean/ | lean-toolchain, lakefile.toml, lake-manifest.json, library, Audit.lean |
| experiments/ | run.py producing canonical results.json on stdout, protocol |
| research-notes/ | Proof ideas, negative evidence, independent checks |
| checkpoints/ | Versioned commands, audit, review, restart instructions |
| paper/ | main.tex, references.bib, main.pdf, AI disclosure |

Keep common scripts at the root. If the project needs new dependencies,
document and test them with earlier projects before changing CI.
