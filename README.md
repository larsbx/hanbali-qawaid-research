# Hanbali legal maxims and exception invariants

## First theorem: an unchecked exception inventory prevents a positive result

A candidate maxim can be proposed after all applicable exceptions have been reviewed and found absent, provided the reviewed scope's exception inventory is certified. An explicit applicable exception overrides a candidate application; an unknown exception remains unknown. `HanbaliQawaid.lean` proves the incomplete-inventory and explicit-exception boundaries and checks finite adversarial examples.

This uses the [shared Hanbali formal kernel](https://github.com/larsbx/hanbali-formal-kernel) guard and coverage types and reuses the existing Islamic Deontic Algebra's `Usul.Qawaid.Held` and `suspended_inert` theorem for suspensive evidence. The exception evaluator is a conditional workflow model, not a catalog of true legal exceptions or a total order over juristic maxims.

## Source intake

- Ibn Rajab al-Ḥanbalī's *al-Qawāʿid* is the initial target. Reuse the pinned upstream corpus registry entry `ibn_rajab.taqrir_qawaid` / `openiti-rajab-shamela21730`. Record editions, exact rule/exception locators, text identities and candidate formal readings before asserting correspondence.
- Existing [IDA](https://github.com/larsbx/usul-al-fiqh-deontic-circuits) `Usul.Qawaid` and `Usul.Sadi` are reusable prior formal work. Keep readings by distinct authors distinguishable; do not attribute an inherited theorem to Ibn Rajab absent textual evidence.

## Open proof obligations

1. Define stable identifiers for maxim, chapter, rule scope, exception, and exception evidence.
2. Formalize one small source-pinned maxim with a reviewed exception catalog and proof of applicability in its finite scope.
3. Separate generic qawāʿid from narrower ḍawābiṭ; model competing maxims and unresolved precedence as data.
4. Prove domain-specific invariants for ownership, liability or mixed states, then prove soundness of each verified exception rule.
5. Test missing exception records, contested challenger evidence, unrelated scope, overlapping exceptions and forged inventory claims; establish an independent source-to-code audit.

## Verification

Lean 4.34.1; run `lake build` to check the domain module and its closed examples. The module reports its theorem axiom dependencies. An applicability candidate is neither a juristically admitted proposition nor a final ruling.

## QAW-01: conditional inventory replay

Use `evaluate`, not the low-level `assess`, at the catalogue boundary.
The expected catalogue is an external input independent of the observation list.
The shared kernel checks ordered, duplicate-free ID equality and a nonzero version.
The wrapper also requires matching versions, a populated maxim key, nonempty
exception IDs and a blocked competing maxim. Missing or contested evidence
cannot certify absence. A checked positive exception anywhere in a ready
inventory overrides unknown rows. Evidence IDs are opaque handles, not hashes;
neither authenticity nor completeness against history is established. Replacing
both catalogue and observations consistently is outside this conditional theorem.

[Coordinator extraction](https://github.com/larsbx/hanbali-formalization/commit/c2948158fe267f7ebb2f3ff6169c28e00ab3eb6c)
anchors the Q127 locator and records blob at upstream
`6df5be0b5d12bd36a0696a9052fc90b9b08e28e9`. Its nine cases, including four
disputes, are **not** nine exceptions. The pilot has no established inventory
and withholds. Profile 1, catalogue version 1 and all observation examples
are synthetic test inputs only. Still needed: machine correspondence for
exception IDs and evidence, primary witness bytes, competing-maxim precedence
and independent replay. Leave disputed readings and authentication on the
[final docket](https://github.com/larsbx/hanbali-formalization/issues/2).
