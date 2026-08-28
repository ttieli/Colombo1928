import Colombo1928.Vandermonde
import Mathlib.Data.Fin.Rev

/-!
# The normalized apolar pairing

The coefficient vector `p : Fin (d + 1) → ℝ` represents
`∑ k, choose d k * p k * X^(d-k) * Y^k`.  Reversal of the second coefficient
index is therefore the standard degree-`d` apolar contraction.
-/

noncomputable section

open scoped BigOperators

namespace Colombo1928

/-- The standard normalized apolar pairing on real binary forms of degree `d`. -/
def apolarPairing (d : ℕ) (p q : Fin (d + 1) → ℝ) : ℝ :=
  ∑ k : Fin (d + 1),
    (-1 : ℝ) ^ (k : ℕ) * (Nat.choose d k : ℝ) * p k * q k.rev

/-- Evaluation of a normalized coefficient vector at `(x,1)`. -/
def normalizedEval (d : ℕ) (p : Fin (d + 1) → ℝ) (x : ℝ) : ℝ :=
  ∑ k : Fin (d + 1), (Nat.choose d k : ℝ) * p k.rev * x ^ (k : ℕ)

/-- Apolar contraction against a pure power is ordinary evaluation at the dual point. -/
theorem apolar_purePower_eq_eval (d : ℕ) (t : ℝ) (p : Fin (d + 1) → ℝ) :
    apolarPairing d (purePowerCoeffs d t) p = normalizedEval d p (-t) := by
  unfold apolarPairing normalizedEval
  apply Finset.sum_congr rfl
  intro k _
  simp only [purePowerCoeffs_apply]
  rw [neg_pow]
  ring

/-- The apolar Gram entry of two pure powers is the corresponding power of their difference. -/
theorem apolar_purePower_purePower (d : ℕ) (u v : ℝ) :
    apolarPairing d (purePowerCoeffs d u) (purePowerCoeffs d v) = (v - u) ^ d := by
  rw [apolar_purePower_eq_eval]
  simp only [normalizedEval, purePowerCoeffs_apply, Fin.val_rev]
  have h_exp (k : Fin (d + 1)) : d + 1 - ((k : ℕ) + 1) = d - (k : ℕ) := by
    omega
  simp_rw [h_exp]
  rw [Fin.sum_univ_eq_sum_range
    (fun k ↦ (Nat.choose d k : ℝ) * v ^ (d - k) * (-u) ^ k) (d + 1)]
  have h_reorder :
      (∑ i ∈ Finset.range (d + 1),
        (Nat.choose d i : ℝ) * v ^ (d - i) * (-u) ^ i) =
      ∑ i ∈ Finset.range (d + 1),
        (-u) ^ i * v ^ (d - i) * (Nat.choose d i : ℝ) := by
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [h_reorder]
  rw [← add_pow]
  congr 1
  ring

end Colombo1928
