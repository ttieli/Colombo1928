import Colombo1928.Main

open Matrix

namespace Colombo1928.Tests

example : diffPowMatrix (fun i : Fin 2 => (i : ℝ)) 1 =
    !![0, -1; 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [diffPowMatrix]

example :
    (diffPowMatrix (fun i : Fin 2 => (i : ℝ)) 1).det ≠ 0 := by
  simpa using colombo1928
    (n := 2) (d := 1)
    (by omega)
    (by decide)
    (fun i : Fin 2 => (i : ℝ))
    (by intro i j h; change (i : ℝ) = (j : ℝ) at h; exact Fin.ext (by exact_mod_cast h))
    (by omega)

example :
    (diffPowMatrix (fun i : Fin 4 => (i : ℝ)) 3).det ≠ 0 := by
  simpa using colombo1928
    (n := 4) (d := 3)
    (by omega)
    (by decide)
    (fun i : Fin 4 => (i : ℝ))
    (by intro i j h; change (i : ℝ) = (j : ℝ) at h; exact Fin.ext (by exact_mod_cast h))
    (by omega)

example :
    (diffPowMatrix (fun i : Fin 4 => (i : ℝ)) 4).det ≠ 0 := by
  simpa using colombo1928
    (n := 4) (d := 4)
    (by omega)
    (by decide)
    (fun i : Fin 4 => (i : ℝ))
    (by intro i j h; change (i : ℝ) = (j : ℝ) at h; exact Fin.ext (by exact_mod_cast h))
    (by omega)

example :
    (diffPowMatrix (fun i : Fin 6 => (i : ℝ)) 8).det ≠ 0 := by
  simpa using colombo1928
    (n := 6) (d := 8)
    (by omega)
    (by decide)
    (fun i : Fin 6 => (i : ℝ))
    (by intro i j h; change (i : ℝ) = (j : ℝ) at h; exact Fin.ext (by exact_mod_cast h))
    (by omega)

example :
    (diffPowMatrix (fun i : Fin 8 => (i : ℝ)) 9).det ≠ 0 := by
  simpa using colombo1928
    (n := 8) (d := 9)
    (by omega)
    (by decide)
    (fun i : Fin 8 => (i : ℝ))
    (by intro i j h; change (i : ℝ) = (j : ℝ) at h; exact Fin.ext (by exact_mod_cast h))
    (by omega)

end Colombo1928.Tests
