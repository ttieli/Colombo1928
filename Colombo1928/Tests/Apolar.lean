import Colombo1928.Apolar

namespace Colombo1928.Tests

example (d : ℕ) (u v : ℝ) :
    apolarPairing d (purePowerCoeffs d u) (purePowerCoeffs d v) = (v - u) ^ d := by
  exact apolar_purePower_purePower d u v

example (d : ℕ) (t : ℝ) (coeffs : Fin (d + 1) → ℝ) :
    apolarPairing d (purePowerCoeffs d t) coeffs = normalizedEval d coeffs (-t) := by
  exact apolar_purePower_eq_eval d t coeffs

end Colombo1928.Tests
