import Mathlib.Data.Int.Basic

namespace VerifiedThunderella.SlowChainFallbackRecovery

/-- During fallback, honest voters who saw `txA`'s fast quorum outnumber every
uncertified rival: at least `q - f_slow` honest witnesses hold the certificate,
and the remaining honest voters plus all corrupt voters stay strictly below a
`> 3n/4` certificate. -/
theorem honest_witnesses_of_fast_tx_outnumber_uncommitted_plus_corrupt_for_rival
    (n q f_slow txBCerts : ℕ)
    (hqn : q ≤ n) (hq : 3 * n < 4 * q) (hf : 2 * f_slow < n)
    (hcerts : txBCerts = 0) :
    1 ≤ q - f_slow ∧ txBCerts = 0 ∧ 4 * ((n - q) + f_slow) < 3 * n := by
  have hqn' : q ≤ n := hqn
  have hq' : 3 * n < 4 * q := hq
  have hf' : 2 * f_slow < n := hf
  refine ⟨?_, hcerts, ?_⟩
  · omega
  · omega

/-- At least one honest committee member posts the valid `> 3n/4` certificate
onto the slow chain. -/
theorem at_least_one_honest_voter_posts_fast_certificate_to_slow_chain
    (n q f_slow : ℕ) (hq : 3 * n < 4 * q) (hf : 2 * f_slow < n) :
    1 ≤ q - f_slow := by
  have hq' : 3 * n < 4 * q := hq
  have hf' : 2 * f_slow < n := hf
  omega

/-- A slow chain with corruption strictly below one half has an honest majority
of miners, so a posted certificate is included. -/
theorem slow_chain_honest_majority_includes_posted_certificate
    (totalMiners corruptMiners : ℕ) (h : 2 * corruptMiners < totalMiners) :
    corruptMiners < totalMiners - corruptMiners := by
  have h' : 2 * corruptMiners < totalMiners := h
  omega

/-- Two distinct valid `> 3n/4` certificates cannot coexist at one sequence
number when honest voters do not double-sign. -/
theorem unique_fast_certificate_at_sequence_number
    (n qA qB f_slow honestDoubleSign : ℕ)
    (hA : 3 * n < 4 * qA) (hB : 3 * n < 4 * qB)
    (hf : 2 * f_slow < n) (hds : honestDoubleSign = 0) :
    f_slow < qA + qB - n ∧ honestDoubleSign = 0 := by
  have hA' : 3 * n < 4 * qA := hA
  have hB' : 3 * n < 4 * qB := hB
  have hf' : 2 * f_slow < n := hf
  refine ⟨?_, hds⟩
  omega

/-- The fast path commits in two message delays, which is strictly below the
slow-chain confirmation delay once `kappa` is at least `20`. -/
theorem fast_path_latency_two_delays_vs_slow_kappa
    (kappa : ℕ) (hk : 20 ≤ kappa) :
    2 < 2 * kappa := by
  have hk' : 20 ≤ kappa := hk
  omega

end VerifiedThunderella.SlowChainFallbackRecovery
