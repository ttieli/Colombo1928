import Colombo1928.EvenDistance

open Matrix

namespace Colombo1928.Tests

example {n d : ℕ} (h_n : 2 ≤ n) (h_n_odd : Odd n) (h_d_even : Even d)
    (h_range : n - 1 ≤ d) (nodes : Fin n → ℝ)
    (h_nodes : Function.Injective nodes) :
    (diffPowMatrix nodes d).det ≠ 0 := by
  exact evenExponent_oddSize_nonsingular h_n h_n_odd h_d_even h_range nodes h_nodes

example {d : ℕ} (h_d : 0 < d) (nodes : Fin 2 → ℝ)
    (h_nodes : Function.Injective nodes) :
    (diffPowMatrix nodes d).det ≠ 0 := by
  exact size_two_nonsingular h_d nodes h_nodes

example {m e : ℕ} (h_m : 3 ≤ m) (h_m_odd : Odd m) (h_e_odd : Odd e)
    (h_range : m ≤ e) (nodes : Fin m → ℝ) (h_nodes : StrictMono nodes)
    (weights : Fin m → ℝ) (h_weights : weights ≠ 0)
    (h_kernel : diffPowMatrix nodes e *ᵥ weights = 0) :
    StrictlyAlternating weights := by
  exact oddSize_skew_kernel_strictlyAlternating h_m h_m_odd h_e_odd h_range
    nodes h_nodes weights h_weights h_kernel

example {n d : ℕ} (h_n : 2 ≤ n) (h_n_even : Even n) (h_d_even : Even d)
    (h_range : n - 1 ≤ d) (nodes : Fin n → ℝ)
    (h_nodes : Function.Injective nodes) :
    (diffPowMatrix nodes d).det ≠ 0 := by
  exact evenExponent_evenSize_nonsingular h_n h_n_even h_d_even h_range nodes h_nodes

end Colombo1928.Tests
