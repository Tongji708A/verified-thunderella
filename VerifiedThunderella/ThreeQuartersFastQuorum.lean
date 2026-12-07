import Mathlib.Data.Int.Basic

namespace VerifiedThunderella.ThreeQuartersFastQuorum

/-- Two `> 3n/4` quorums intersect in strictly more than `n/2` committee members. -/
theorem two_three_quarter_quorums_intersect_above_half_committee
    (n qA qB : ℕ) (hqA : qA ≤ n) (hqB : qB ≤ n)
    (hA : 3 * n < 4 * qA) (hB : 3 * n < 4 * qB) :
    n < 2 * (qA + qB - n) := by
  have hqa : qA ≤ n := hqA
  have hqb : qB ≤ n := hqB
  omega

/-- Fast-path notarizations stay consistent for corruption up to just below `n/2`. -/
theorem three_quarter_quorum_prevents_conflicting_fast_notarization_even_under_half_corruption
    (n qA qB f_slow : ℕ)
    (hA : 3 * n < 4 * qA) (hB : 3 * n < 4 * qB) (hf : 2 * f_slow < n) :
    f_slow < (qA + qB) - n := by
  have ha : 3 * n < 4 * qA := hA
  have hb : 3 * n < 4 * qB := hB
  have hfs : 2 * f_slow < n := hf
  omega

/-- Honest voters alone form a `> 3n/4` fast quorum when corruption is below `n/4`. -/
theorem optimistic_liveness_reachable_when_corrupt_below_one_quarter
    (n f_fast : ℕ) (hf : 4 * f_fast < n) :
    3 * n < 4 * (n - f_fast) := by
  have hff : 4 * f_fast < n := hf
  omega

/-- A fast notarization is held by strictly more than `n/4` honest committee members. -/
theorem fast_notarization_leaves_honest_witnesses_exceeding_quarter
    (n q f_slow : ℕ) (hq : 3 * n < 4 * q) (hf : 2 * f_slow < n) :
    n < 4 * (q - f_slow) := by
  have hquorum : 3 * n < 4 * q := hq
  have hfs : 2 * f_slow < n := hf
  omega

/-- Concrete committee: `n = 100`, fast quorum `76`, optimistic `f = 24`, fallback `f = 49`. -/
theorem concrete_n_100_quorum_76_safety_and_liveness :
    (3 * 100 < 4 * 76) ∧ (76 ≤ 100 - 24) ∧ (49 < 76 + 76 - 100) := by
  decide

end VerifiedThunderella.ThreeQuartersFastQuorum
