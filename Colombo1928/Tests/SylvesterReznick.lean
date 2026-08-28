import Colombo1928.SylvesterReznick

open Polynomial

namespace Colombo1928.Tests

example (d : ℕ) (p : ℝ[X]) (h_nonzero : p ≠ 0) (h_degree : p.natDegree ≤ d) :
    (p.reflect d).natDegree = d - p.natTrailingDegree := by
  exact natDegree_reflect_eq_of_ne_zero p d h_nonzero h_degree

example (d : ℕ) (p : ℝ[X]) (h_nonzero : p ≠ 0) (h_degree : p.natDegree ≤ d) :
    projectiveRootCount d (p.reflect d) = projectiveRootCount d p := by
  exact projectiveRootCount_reflect p d h_nonzero h_degree

example {r d : ℕ} (h_r : 2 ≤ r) (h_size : r ≤ d + 1)
    (nodes weights : Fin r → ℝ) (h_nodes : Function.Injective nodes)
    (h_weights : ∀ i, weights i ≠ 0) :
    projectiveRootCount d (powerSumPolynomial nodes d weights) ≤ r := by
  exact sylvesterReznick h_r h_size nodes weights h_nodes h_weights

end Colombo1928.Tests
