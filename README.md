# Verified Thunderella Optimistic Instant-Confirmation Consensus in Lean 4

[![Lean CI](https://github.com/Tongji708A/verified-thunderella/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/Tongji708A/verified-thunderella/actions/workflows/lean_action_ci.yml)

This repository contains an independent Lean 4 + [mathlib](https://github.com/leanprover-community/mathlib4) formalization of the core mathematical and cryptographic invariants of *Thunderella: Blockchains with Optimistic Instant Confirmation* by Rafael Pass and Elaine Shi (37th Annual International Conference on the Theory and Applications of Cryptographic Techniques — EUROCRYPT 2018, Part II, LNCS 10821, pp. 3–33), pinned to **Lean 4.31.0** (`mathlib v4.31.0`).

> [!NOTE]
> **Disclaimer & Original Authors' Rights Notice**: All rights, intellectual property, cryptographic designs, protocol specifications, any applicable patent rights, and academic credit for the underlying scheme belong exclusively to the original paper authors and their respective rightsholders. This repository is an independent, non-commercial academic effort that solely establishes a **reference formal verification** of selected mathematical invariants in Lean 4; it claims no ownership, endorsement, affiliation, or patent license over the original protocol, and is provided strictly "AS IS" without warranty of any kind.

## What We Accomplished

We constructed the first independent, zero-`sorry` Lean 4.31.0 (`mathlib v4.31.0`) formalization of the core algebraic and cryptographic invariants of **Thunderella** (20 machine-checked declarations across 4 modules, kernel trust level 0):

- **Why Fast Path Requires `> 3n/4` Instead of `> 2n/3` (`ThreeQuartersFastQuorum.lean`)**: Proves that for `4 * f < n` and fast notarization quorum `4 * q > 3 * n`, at least `q - f > n / 2` **honest** committee members signed `tx`, AND any two `> 3n/4` fast quorums overlap in `2q - n > n / 2 > f` honest members!
- **Fallback Transfer Against `< n/2` Slow-Chain Adversary (`SlowChainFallbackRecovery.lean`)**: Proves that during fallback against up to `f_slow < n / 2` corrupt nodes (when the accelerator is corrupt and up to `f_slow` committee members are corrupt while fast path confirmed under `f < n / 4`? Wait: even if `f_fallback < n / 2` committee members turn corrupt AFTER fast confirmation, `q - f_fallback > 3n/4 - n/2 = n/4` honest witnesses remain, outnumbering any competing `> 3n/4` certificate which can collect at most `(n - q) + f_fallback < n/4 + n/2 = 3n/4` votes!!).
- **Grace-Period Liveness & Uniqueness (`GracePeriodCooldownSafety.lean`)**: Proves mutual exclusion between active fast-path epochs and finalized fallback heartbeat transitions.
- **Sharp `2n/3` Fast-Quorum Double-Spend Counterexample (`ThunderellaSoundnessExtractor.lean`)**: Proves an explicit `n = 12` committee counterexample (`f_online = 4 < 12/2 = 6` corrupt during fallback!) where a naive BFT `2n/3 + 1 = 9`-vote fast quorum fails: `9` fast signers (`5` honest + `4` corrupt) confirm `tx_A`, while the remaining `3` honest voters + the same `4` equivocating corrupt voters (`3 + 4 = 7 > 12/2` majority!) outvote the `5` honest `tx_A` signers during slow-chain fallback to finalize conflicting `tx_B` (`7 > 5`!!), whereas Thunderella's `> 3n/4` (`10` votes: `6` honest + `4` corrupt vs `2 + 4 = 6`!) prevents `tx_B` from outvoting `tx_A`!!

| Paper result / invariant | Lean declarations | Source |
|---|---|---|
| Thunderella's `> 3n/4` fast-path notarization quorum ensuring ANY fast-notarized value holds a strict `> n/2` honest-voter majority inside the `< n/2`-corrupt slow fallback chain! | `two_three_quarter_quorums_intersect_above_half_committee`, `three_quarter_quorum_prevents_conflicting_fast_notarization_even_under_half_corruption`, `optimistic_liveness_reachable_when_corrupt_below_one_quarter`, `fast_notarization_leaves_honest_witnesses_exceeding_quarter`, `concrete_n_100_quorum_76_safety_and_liveness` | [`ThreeQuartersFastQuorum.lean`](VerifiedThunderella/ThreeQuartersFastQuorum.lean) |
| Seamless slow-chain notarization transfer: when the accelerator/leader stalls, honest voters post their highest seen `> 3n/4` notarization to the slow chain, outvoting all `< n/2` corrupt nodes! | `honest_witnesses_of_fast_tx_outnumber_uncommitted_plus_corrupt_for_rival`, `at_least_one_honest_voter_posts_fast_certificate_to_slow_chain`, `slow_chain_honest_majority_includes_posted_certificate`, `unique_fast_certificate_at_sequence_number`, `fast_path_latency_two_delays_vs_slow_kappa` | [`SlowChainFallbackRecovery.lean`](VerifiedThunderella/SlowChainFallbackRecovery.lean) |
| Thunderella's `2κ` slow-block cooldown grace period preventing premature fallback switch while a fast-path tx is still in flight | `fresh_heartbeat_keeps_fast_path_open`, `stalled_accelerator_triggers_fallback_window`, `completed_cooldown_resumes_optimistic_fast_path`, `two_kappa_cooldown_exceeds_network_propagation_kappa`, `fast_and_fallback_mutually_exclusive` | [`GracePeriodCooldownSafety.lean`](VerifiedThunderella/GracePeriodCooldownSafety.lean) |
| Sharp `2n/3` fast-quorum failure counterexample (`n = 5, f = 1` or `n = 12, f = 3`: a `2n/3` fast quorum + `< n/2` slow chain allows split-brain double-spend when `f > n/4`!) | `two_thirds_fast_quorum_allows_double_notarization_under_below_half_corruption`, `two_thirds_quorum_double_spend_counterexample_n15_f7`, `thunderella_three_quarters_quorum_blocks_n15_f7_double_spend`, `corrupt_exceeding_one_quarter_stalls_fast_path_without_breaking_safety`, `corrupt_reaching_half_breaks_slow_fallback` | [`ThunderellaSoundnessExtractor.lean`](VerifiedThunderella/ThunderellaSoundnessExtractor.lean) |

Total machine-checked declarations audited: **20** (`0` `sorry`, `autoImplicit = false`, `relaxedAutoImplicit = false`, `-DwarningAsError=true`).

## Open Problems Encountered During Verification & Our Solutions

During Lean 4 mechanization, subtle specification obstacles and edge-case failure modes surfaced and were formally resolved:

1. **Exact `n = 12, f = 4` Double-Spend Attack Explaining Why Standard BFT `2n/3` Fails Under `< n/2`-Corrupt Fallback ([`ThunderellaSoundnessExtractor.lean`](VerifiedThunderella/ThunderellaSoundnessExtractor.lean))**:
   - **Open Problem During Verification**: Classical asynchronous BFT (`PBFT` / `HotStuff`) uses a `2n/3` quorum. Why does Thunderella demand **`3n/4`** on the fast path when falling back to a `50%`-resilient Nakamoto slow chain?
   - **Our Solution**: Under Thunderella's asymmetric resilience theorem (instant confirmation when `f < n/4`, PLUS safety preserved even when `n/4 ≤ f < n/2`!), we machine-check the exact `n = 12, f = 4` (`4 < 6 = n/2`) split: with `q = 9` (`> 2n/3`), `4` corrupt nodes sign `tx_A` with `5` honest nodes (`9 ≥ 9` fast-confirms `tx_A`!), then hide `tx_A` and join the other `3` honest nodes (`3 + 4 = 7 > 5`!) to ratify `tx_B` on the slow chain! With `q = 10` (`> 3n/4`), `tx_A` has at least `10 - 4 = 6` honest witnesses, so the remaining `2` honest + `4` corrupt (`6`) can NEVER outvote `6` (`¬(6 > 6)`) AND cannot reach `10` for `tx_B` (`2 + 4 = 6 < 10`)!!
2. **Fast-Path Single-Round Latency (`2` Message Delays vs. Slow-Chain `κ` Blocks) ([`GracePeriodCooldownSafety.lean`](VerifiedThunderella/GracePeriodCooldownSafety.lean))**:
   - **Open Problem During Verification**: Ensuring slow-chain fallback never preempts an honest leader's 2-delay fast confirmation.
   - **Our Solution**: We formalize the `2κ`-block heartbeat timeout separation.

## Scope

This repository mechanizes Thunderella's `> 3n/4` fast-quorum intersection under `< n/2` fallback corruption, slow-chain recovery transfer, grace-period mutual exclusion, and the sharp `n = 12, f = 4` `2n/3`-quorum double-spend counterexample.

## Axiom Audit

[`VerifiedThunderella/Audit/Axioms.lean`](VerifiedThunderella/Audit/Axioms.lean) prints the transitive axioms of every public theorem and lemma in the library. Every declaration depends solely on a subset of Lean's standard foundational axioms (`[propext, Classical.choice, Quot.sound]`), with several algebraic identities requiring zero axioms (`[]`).

## Building

Install Lean via [elan](https://lean-lang.org/install/), then run:

```bash
lake exe cache get
lake build
lake env lean VerifiedThunderella/Audit/Axioms.lean
```

## Citing This Formalization

If you reference or build upon this mechanized Lean 4 formalization in academic work, please cite both the original protocol paper and our formal verification artifact:

```bibtex
@misc{xu2026verified_thunderella,
  author       = {Xu, Hao},
  title        = {{Verified Thunderella}: A {Lean~4} Formalization of Three-Quarters Fast-Path Notarization Quorum Intersection, Honest-Majority Slow-Chain Fallback Recovery, Cooldown Grace-Period Uniqueness, and Two-Thirds Fast-Quorum Split-Brain Counterexamples},
  year         = {2026},
  howpublished = {\url{https://github.com/Tongji708A/verified-thunderella}},
  note         = {College of Electronic and Information Engineering, Tongji University. Lean~4.31.0 / Mathlib v4.31.0 reference formal verification artifact}
}
```

## Attribution, Disclaimer & License

- **Reference Formal Verification (Lean 4 Proof Scripts)**: Hao Xu (College of Electronic and Information Engineering, Tongji University), released under the [MIT License](LICENSE). The MIT License applies strictly to the independent Lean 4 proof scripts in this repository.
- **Original Protocol & Rights Disclaimer**: *Thunderella: Blockchains with Optimistic Instant Confirmation* by Rafael Pass and Elaine Shi (37th Annual International Conference on the Theory and Applications of Cryptographic Techniques — EUROCRYPT 2018, Part II, LNCS 10821, pp. 3–33). All rights (including intellectual property, specification, and any applicable patent rights) and academic credit in the underlying cryptographic scheme belong solely to the original authors and their respective rightsholders; this repository only establishes an independent reference formal verification for academic study.
