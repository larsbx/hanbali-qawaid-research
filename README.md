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
