import Colombo1928.Vandermonde

namespace Colombo1928.Tests

example {n d : ℕ} (nodes : Fin n → ℝ) (h_nodes : Function.Injective nodes)
    (h_size : n ≤ d + 1) :
    LinearIndependent ℝ (fun i ↦ purePowerCoeffs d (nodes i)) := by
  exact purePowerCoeffs_linearIndependent nodes h_nodes h_size

example {n d : ℕ} (nodes : Fin n → ℝ) (h_nodes : Function.Injective nodes)
    (h_size : n ≤ d + 1) (weights : Fin n → ℝ) (h_weights : weights ≠ 0) :
    (∑ i, weights i • purePowerCoeffs d (nodes i)) ≠ 0 := by
  exact purePowerCoeffs_sum_ne_zero nodes h_nodes h_size weights h_weights

end Colombo1928.Tests
