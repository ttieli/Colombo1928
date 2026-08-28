import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Tactic

/-!
# Colombo's pairwise-difference matrix

This file fixes the object studied throughout the formalization.  The exponent is a natural
number, so the diagonal uses Lean's ordinary convention for natural powers.  Every theorem in
the nonsingular range has positive exponent and therefore has zero diagonal.
-/

noncomputable section

open Matrix

namespace Colombo1928

/-- The `n × n` matrix whose `(r,s)` entry is `(λ r - λ s)^d`. -/
def diffPowMatrix {n : ℕ} (nodes : Fin n → ℝ) (d : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun r s ↦ (nodes r - nodes s) ^ d

@[simp]
theorem diffPowMatrix_apply {n : ℕ} (nodes : Fin n → ℝ) (d : ℕ) (r s : Fin n) :
    diffPowMatrix nodes d r s = (nodes r - nodes s) ^ d :=
  rfl

@[simp]
theorem diffPowMatrix_add_const {n : ℕ} (nodes : Fin n → ℝ) (a : ℝ) (d : ℕ) :
    diffPowMatrix (fun i ↦ nodes i + a) d = diffPowMatrix nodes d := by
  ext r s
  simp only [diffPowMatrix_apply]
  congr 1
  ring

@[simp]
theorem diffPowMatrix_diagonal {n d : ℕ} (nodes : Fin n → ℝ) (hd : 0 < d) (i : Fin n) :
    diffPowMatrix nodes d i i = 0 := by
  simp [diffPowMatrix, hd.ne']

theorem diffPowMatrix_transpose {n d : ℕ} (nodes : Fin n → ℝ) :
    (diffPowMatrix nodes d)ᵀ = (-1 : ℝ) ^ d • diffPowMatrix nodes d := by
  ext r s
  simp only [transpose_apply, diffPowMatrix_apply, Matrix.smul_apply, smul_eq_mul]
  rw [← neg_sub, neg_pow]

theorem diffPowMatrix_isSymm_of_even {n d : ℕ} (nodes : Fin n → ℝ) (hd : Even d) :
    IsSymm (diffPowMatrix nodes d) := by
  unfold Matrix.IsSymm
  rw [diffPowMatrix_transpose, hd.neg_one_pow]
  simp

theorem diffPowMatrix_transpose_eq_neg_of_odd {n d : ℕ} (nodes : Fin n → ℝ) (hd : Odd d) :
    (diffPowMatrix nodes d)ᵀ = -diffPowMatrix nodes d := by
  rw [diffPowMatrix_transpose, hd.neg_one_pow]
  simp

end Colombo1928

-- Re-verify cache test
