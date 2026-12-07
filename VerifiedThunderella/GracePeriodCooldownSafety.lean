import Mathlib.Data.Int.Basic

namespace VerifiedThunderella.GracePeriodCooldownSafety

/-- Optimistic fast path is closed while the slow chain has advanced past the
last accelerator heartbeat by more than `timeout` blocks and the `2κ` cooldown
has not yet elapsed. -/
def inFallback (lastHeartbeat curSlowHeight timeout cooldownEnd : ℕ) : Bool :=
  (lastHeartbeat + timeout < curSlowHeight) && (curSlowHeight < cooldownEnd)

/-- A heartbeat no older than `timeout` slow-chain blocks keeps the fast path open. -/
theorem fresh_heartbeat_keeps_fast_path_open
    (lastHeartbeat curSlowHeight timeout cooldownEnd : ℕ)
    (hFresh : curSlowHeight ≤ lastHeartbeat + timeout) :
    inFallback lastHeartbeat curSlowHeight timeout cooldownEnd = false := by
  unfold inFallback
  simp
  intro h
  omega

/-- A stalled accelerator whose heartbeat is older than `timeout`, while the
slow height is still below `cooldownEnd`, opens the fallback window. -/
theorem stalled_accelerator_triggers_fallback_window
    (lastHeartbeat curSlowHeight timeout cooldownEnd : ℕ)
    (hStale : lastHeartbeat + timeout < curSlowHeight)
    (hGrace : curSlowHeight < cooldownEnd) :
    inFallback lastHeartbeat curSlowHeight timeout cooldownEnd = true := by
  unfold inFallback
  simp
  omega

/-- Once the slow chain reaches the cooldown end, the optimistic fast path resumes. -/
theorem completed_cooldown_resumes_optimistic_fast_path
    (lastHeartbeat curSlowHeight timeout cooldownEnd : ℕ)
    (hDone : cooldownEnd ≤ curSlowHeight) :
    inFallback lastHeartbeat curSlowHeight timeout cooldownEnd = false := by
  unfold inFallback
  simp
  intro _
  omega

/-- The `2κ`-block cooldown is strictly longer than one network-propagation delay `κ`. -/
theorem two_kappa_cooldown_exceeds_network_propagation_kappa
    (kappa : ℕ) (hk : 1 ≤ kappa) :
    kappa < 2 * kappa := by
  omega

/-- A height cannot be both inside and outside the fallback window. -/
theorem fast_and_fallback_mutually_exclusive
    (h c t e : ℕ) :
    ¬ (inFallback h c t e = true ∧ inFallback h c t e = false) := by
  simp

end VerifiedThunderella.GracePeriodCooldownSafety
