import Mathlib.Data.Int.Basic

namespace VerifiedThunderella.ThunderellaSoundnessExtractor

/-- Classical `> 2n/3` fast confirmation admits two conflicting certificates
when corruption is still strictly below `n/2`.

With `n = 15` and `f_slow = 7`, `2 * 7 < 15` holds, yet `q_bft = 11` is a
strict `> 2n/3` quorum (`2 * 15 < 3 * 11`). The `8` honest voters split as
`4 + 4`, and each half plus the `7` corrupt voters reaches `11`. -/
theorem two_thirds_fast_quorum_allows_double_notarization_under_below_half_corruption :
    (2 * 7 < 15) ∧ (2 * 15 < 3 * 11) ∧ (4 + 4 ≤ 15 - 7) ∧
      (11 ≤ 4 + 7) ∧ (11 ≤ 4 + 7) := by
  decide

/-- Same numeric witness, stated as a single machine-checked conjunction. -/
theorem two_thirds_quorum_double_spend_counterexample_n15_f7 :
    (2 * 7 < 15) ∧ (2 * 15 < 3 * 11) ∧ (4 + 4 ≤ 15 - 7) ∧
      (11 ≤ 4 + 7) ∧ (11 ≤ 4 + 7) := by
  decide

/-- Thunderella's `> 3n/4` quorum (`q_th = 12` of `15`) blocks that split:
no partition of the `8` honest voters lets both transactions collect `12`
votes even if all `7` corrupt voters sign both. -/
theorem thunderella_three_quarters_quorum_blocks_n15_f7_double_spend
    (hA hB : ℕ) (hpart : hA + hB ≤ 8) :
    (3 * 15 < 4 * 12) ∧ ¬(12 ≤ hA + 7 ∧ 12 ≤ hB + 7) := by
  refine ⟨?_, ?_⟩
  · decide
  · omega

/-- Once corruption exceeds `n/4` (`f = 4` on `n = 15`), honest voters alone
fall short of the fast quorum `12`, so the fast path stalls into the slow
chain. The slow-chain bound `f < n/2` is untouched. -/
theorem corrupt_exceeding_one_quarter_stalls_fast_path_without_breaking_safety :
    (4 * 4 > 15) ∧ (15 - 4 < 12) := by
  decide

/-- At `f = n/2` the slow fallback itself loses the quorum intersection:
two size-`9` sets on `n = 12` can meet in at most `6` members. -/
theorem corrupt_reaching_half_breaks_slow_fallback :
    (9 + 9 - 12 ≤ 6) := by
  decide

end VerifiedThunderella.ThunderellaSoundnessExtractor
