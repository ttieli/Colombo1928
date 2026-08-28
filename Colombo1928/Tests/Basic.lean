import Colombo1928.Basic

open Matrix

namespace Colombo1928.Tests

example : diffPowMatrix (fun i : Fin 2 => (i : ℝ)) 1 =
    !![0, -1; 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [diffPowMatrix]

example (nodes : Fin 3 → ℝ) (a : ℝ) (d : ℕ) :
    diffPowMatrix (fun i ↦ nodes i + a) d = diffPowMatrix nodes d := by
  exact diffPowMatrix_add_const nodes a d

end Colombo1928.Tests
