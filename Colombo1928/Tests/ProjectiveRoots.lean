import Colombo1928.ProjectiveRoots

open Matrix Polynomial

namespace Colombo1928.Tests

example {n d : ℕ} (nodes weights : Fin n → ℝ) (x : ℝ) :
    (powerSumPolynomial nodes d weights).eval x =
      ∑ i, weights i * (x - nodes i) ^ d := by
  exact powerSumPolynomial_eval nodes weights d x

example {n d : ℕ} (nodes : Fin n → ℝ) (h_nodes : Function.Injective nodes)
    (h_size : n ≤ d + 1) (weights : Fin n → ℝ) (h_weights : weights ≠ 0) :
    powerSumPolynomial nodes d weights ≠ 0 := by
  exact powerSumPolynomial_ne_zero nodes h_nodes h_size weights h_weights

example {n d : ℕ} (nodes weights : Fin n → ℝ)
    (h_nodes : Function.Injective nodes)
    (h_kernel : diffPowMatrix nodes d *ᵥ weights = 0) :
    nodePolynomial nodes ∣ powerSumPolynomial nodes d weights := by
  exact nodePolynomial_dvd_powerSum_of_mulVec_eq_zero nodes weights h_nodes h_kernel

example {n d : ℕ} (nodes weights : Fin n → ℝ) :
    (powerSumPolynomial nodes d weights).natDegree ≤ d := by
  exact powerSumPolynomial_natDegree_le nodes d weights

example {n : ℕ} (nodes : Fin n → ℝ) :
    (nodePolynomial nodes).natDegree = n := by
  exact nodePolynomial_natDegree nodes

example (p : ℝ[X]) (h_nonzero : p ≠ 0) (h_odd : Odd p.natDegree) :
    ∃ x : ℝ, p.eval x = 0 := by
  exact exists_real_root_of_natDegree_odd p h_nonzero h_odd

example {n : ℕ} (nodes : Fin n → ℝ) :
    (nodePolynomial nodes).roots.card = n := by
  exact nodePolynomial_roots_card nodes

example {n d : ℕ} (nodes weights : Fin n → ℝ)
    (h_nodes : Function.Injective nodes) (h_size : n ≤ d + 1)
    (h_weights : weights ≠ 0) (h_kernel : diffPowMatrix nodes d *ᵥ weights = 0)
    (h_gap : Odd (d - n)) :
    n + 1 ≤ projectiveRootCount d (powerSumPolynomial nodes d weights) := by
  exact projectiveRootCount_powerSum_ge_succ nodes weights h_nodes h_size h_weights h_kernel h_gap

example {n d : ℕ} (nodes weights : Fin n → ℝ)
    (h_nodes : Function.Injective nodes) (h_size : n ≤ d + 1)
    (h_weights : weights ≠ 0) (h_kernel : diffPowMatrix nodes d *ᵥ weights = 0) :
    n ≤ projectiveRootCount d (powerSumPolynomial nodes d weights) := by
  exact projectiveRootCount_powerSum_ge_nodes nodes weights h_nodes h_size h_weights h_kernel

end Colombo1928.Tests
