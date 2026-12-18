module

public import Mathlib.Data.Nat.Prime.Infinite

@[expose] public section

namespace LeanLab

/-- Smoke theorem verifying Lean 4 + Mathlib4 toolchain works end-to-end. -/
theorem exists_prime_ge (n : ℕ) : ∃ p, n ≤ p ∧ Nat.Prime p :=
  Nat.exists_infinite_primes n

end LeanLab
