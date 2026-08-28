import Colombo1928.OddBranch

namespace Colombo1928.Tests

example {n : ℕ} (h_n : 1 ≤ n) (nodes : Fin n → ℝ)
    (h_nodes : Function.Injective nodes) :
    (diffPowMatrix nodes (n - 1)).det ≠ 0 := by
  exact threshold_nonsingular h_n nodes h_nodes

example {n d : ℕ} (h_n : 2 ≤ n) (h_even : Even n) (h_odd : Odd d)
    (h_range : n - 1 ≤ d) (nodes : Fin n → ℝ)
    (h_nodes : Function.Injective nodes) :
    (diffPowMatrix nodes d).det ≠ 0 := by
  exact odd_nonsingular h_n h_even h_odd h_range nodes h_nodes

end Colombo1928.Tests
