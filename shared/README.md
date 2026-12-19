# Shared components

Shared build entry point: [scripts/verify.sh](../scripts/verify.sh).
Each project currently owns its Lean modules. Promote code here when a
second project needs it. Pin any shared Lean package and recheck all consumers
before changing its version.
