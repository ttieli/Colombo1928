import Colombo1928.Basic
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Vandermonde independence for pure powers

`purePowerCoeffs d t` is the normalized coefficient vector of `(X + tY)^d`: its `k`th
coordinate is `t^k`.  Restricting the first `n` coordinates gives the ordinary square
Vandermonde matrix, so distinct directions are independent whenever `n ≤ d + 1`.
-/

noncomputable section

open scoped BigOperators

namespace Colombo1928

/-- Normalized coefficients of the binary form `(X + tY)^d`. -/
def purePowerCoeffs (d : ℕ) (t : ℝ) : Fin (d + 1) → ℝ :=
  fun k ↦ t ^ (k : ℕ)

@[simp]
theorem purePowerCoeffs_apply (d : ℕ) (t : ℝ) (k : Fin (d + 1)) :
    purePowerCoeffs d t k = t ^ (k : ℕ) :=
  rfl

/-- Distinct points on the real rational normal curve are independent up to its dimension. -/
theorem purePowerCoeffs_linearIndependent {n d : ℕ} (nodes : Fin n → ℝ)
    (h_nodes : Function.Injective nodes) (h_size : n ≤ d + 1) :
    LinearIndependent ℝ (fun i ↦ purePowerCoeffs d (nodes i)) := by
  rw [Fintype.linearIndependent_iff]
  intro weights h_sum
  have h_weights : weights = 0 :=
    Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero h_nodes fun k ↦ by
      let kd : Fin (d + 1) := ⟨k, lt_of_lt_of_le k.isLt h_size⟩
      have h_coord := congrFun h_sum kd
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, purePowerCoeffs_apply,
        Pi.zero_apply, kd]
        using h_coord
  exact fun i ↦ congrFun h_weights i

theorem purePowerCoeffs_sum_ne_zero {n d : ℕ} (nodes : Fin n → ℝ)
    (h_nodes : Function.Injective nodes) (h_size : n ≤ d + 1)
    (weights : Fin n → ℝ) (h_weights : weights ≠ 0) :
    (∑ i, weights i • purePowerCoeffs d (nodes i)) ≠ 0 := by
  intro h_sum
  apply h_weights
  funext i
  exact Fintype.linearIndependent_iff.mp
    (purePowerCoeffs_linearIndependent nodes h_nodes h_size) weights h_sum i

end Colombo1928
