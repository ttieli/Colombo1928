import Colombo1928.EvenDistance

/-!
# Colombo's 1928 determinant conjecture

This file assembles the odd- and even-exponent branches into the complete theorem.
-/

noncomputable section

open Matrix

namespace Colombo1928

/-- For an even size `n ≥ 2`, distinct real nodes, and every exponent `d ≥ n - 1`, the
pairwise-difference power matrix `((λᵢ - λⱼ)^d)` is nonsingular. -/
theorem colombo1928 {n d : ℕ} (h_n : 2 ≤ n) (h_n_even : Even n)
    (nodes : Fin n → ℝ) (h_nodes : Function.Injective nodes) (h_range : n - 1 ≤ d) :
    (diffPowMatrix nodes d).det ≠ 0 := by
  rcases Nat.even_or_odd d with h_d_even | h_d_odd
  · exact evenExponent_evenSize_nonsingular h_n h_n_even h_d_even h_range nodes h_nodes
  · exact odd_nonsingular h_n h_n_even h_d_odd h_range nodes h_nodes

end Colombo1928
