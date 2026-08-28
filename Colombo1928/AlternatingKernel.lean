import Colombo1928.OddBranch
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Instances.Matrix

/-!
# Alternation in odd skew difference matrices

For an odd number of ordered real nodes and an odd exponent in the nonsingular range,
the skew pairwise-difference matrix has a one-dimensional kernel.  This file proves that
every nonzero kernel vector changes sign at every adjacent index.
-/

noncomputable section

open Matrix

namespace Colombo1928

/-- A real vector changes sign at every pair of adjacent indices. -/
def StrictlyAlternating {m : ℕ} (v : Fin m → ℝ) : Prop :=
  ∀ (i : Fin m) (hi : (i : ℕ) + 1 < m), v i * v ⟨(i : ℕ) + 1, hi⟩ < 0

/-- The leading even principal block of an odd skew difference matrix. -/
def oddSkewLeading {k : ℕ} (nodes : Fin (2 * k + 1) → ℝ) (e : ℕ) :
    Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ :=
  diffPowMatrix (fun i ↦ nodes i.castSucc) e

/-- The last column above the diagonal of an odd skew difference matrix. -/
def oddSkewBorder {k : ℕ} (nodes : Fin (2 * k + 1) → ℝ) (e : ℕ) :
    Fin (2 * k) → ℝ :=
  fun i ↦ (nodes i.castSucc - nodes (Fin.last (2 * k))) ^ e

/-- The kernel vector normalized to have last coordinate `1`. -/
def normalizedOddSkewKernel {k : ℕ} (nodes : Fin (2 * k + 1) → ℝ) (e : ℕ) :
    Fin (2 * k + 1) → ℝ :=
  Fin.lastCases 1 (fun i ↦
    -((oddSkewLeading nodes e)⁻¹ *ᵥ oddSkewBorder nodes e) i)

@[simp]
theorem normalizedOddSkewKernel_last {k : ℕ} (nodes : Fin (2 * k + 1) → ℝ) (e : ℕ) :
    normalizedOddSkewKernel nodes e (Fin.last (2 * k)) = 1 := by
  simp [normalizedOddSkewKernel]

@[simp]
theorem normalizedOddSkewKernel_castSucc {k : ℕ}
    (nodes : Fin (2 * k + 1) → ℝ) (e : ℕ) (i : Fin (2 * k)) :
    normalizedOddSkewKernel nodes e i.castSucc =
      -((oddSkewLeading nodes e)⁻¹ *ᵥ oddSkewBorder nodes e) i := by
  simp [normalizedOddSkewKernel]

theorem oddSkewLeading_det_ne_zero {k e : ℕ} (h_k : 1 ≤ k)
    (h_e_odd : Odd e) (h_range : 2 * k + 1 ≤ e)
    (nodes : Fin (2 * k + 1) → ℝ) (h_nodes : Function.Injective nodes) :
    (oddSkewLeading nodes e).det ≠ 0 := by
  apply odd_nonsingular (n := 2 * k) (d := e)
  · omega
  · exact ⟨k, by omega⟩
  · exact h_e_odd
  · omega
  · intro i j hij
    have hval := congrArg (fun x : Fin (2 * k + 1) ↦ x.val) (h_nodes hij)
    exact Fin.ext hval

theorem dotProduct_mulVec_self_eq_zero_of_transpose_eq_neg {m : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (hA : Aᵀ = -A) (x : Fin m → ℝ) :
    x ⬝ᵥ (A *ᵥ x) = 0 := by
  classical
  have hneg : x ⬝ᵥ (A *ᵥ x) = -(x ⬝ᵥ (A *ᵥ x)) := by
    simp only [Matrix.mulVec, dotProduct]
    calc
      (∑ i, x i * ∑ j, A i j * x j) = ∑ i, ∑ j, x i * A i j * x j := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = ∑ j, ∑ i, x i * A i j * x j := Finset.sum_comm
      _ = ∑ j, ∑ i, -(x j * A j i * x i) := by
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro i _
        have hij := congrFun (congrFun hA j) i
        simp only [transpose_apply, Matrix.neg_apply] at hij
        rw [hij]
        ring
      _ = -(∑ j, ∑ i, x j * A j i * x i) := by
        simp only [Finset.sum_neg_distrib]
      _ = -(∑ i, x i * ∑ j, A i j * x j) := by
        congr 1
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
  linarith

theorem normalizedOddSkewKernel_mulVec_eq_zero {k e : ℕ} (h_k : 1 ≤ k)
    (h_e_odd : Odd e) (h_range : 2 * k + 1 ≤ e)
    (nodes : Fin (2 * k + 1) → ℝ) (h_nodes : Function.Injective nodes) :
    diffPowMatrix nodes e *ᵥ normalizedOddSkewKernel nodes e = 0 := by
  classical
  let B := oddSkewLeading nodes e
  let c := oddSkewBorder nodes e
  let z := normalizedOddSkewKernel nodes e
  have hB_det : B.det ≠ 0 := by
    simpa [B] using oddSkewLeading_det_ne_zero h_k h_e_odd h_range nodes h_nodes
  have hB_unit : IsUnit B.det := isUnit_iff_ne_zero.mpr hB_det
  have h_head : ∀ i : Fin (2 * k), (diffPowMatrix nodes e *ᵥ z) i.castSucc = 0 := by
    intro i
    have h_inv : B *ᵥ (B⁻¹ *ᵥ c) = c := by
      rw [Matrix.mulVec_mulVec, B.mul_nonsing_inv hB_unit, Matrix.one_mulVec]
    have hi := congrFun h_inv i
    change (∑ j : Fin (2 * k + 1),
      (nodes i.castSucc - nodes j) ^ e * z j) = 0
    rw [Fin.sum_univ_castSucc]
    simp only [z, normalizedOddSkewKernel_castSucc, normalizedOddSkewKernel_last,
      mul_one]
    change (∑ j : Fin (2 * k), B i j * (-(B⁻¹ *ᵥ c) j)) + c i = 0
    have hzero := congrArg (fun x : ℝ ↦ -x + c i) hi
    simpa [Matrix.mulVec, dotProduct] using hzero
  funext i
  cases i using Fin.lastCases with
  | cast i => exact h_head i
  | last =>
      let S := diffPowMatrix nodes e
      have hS_skew : Sᵀ = -S := by
        dsimp [S]
        exact diffPowMatrix_transpose_eq_neg_of_odd nodes h_e_odd
      have h_quad : z ⬝ᵥ (S *ᵥ z) = 0 :=
        dotProduct_mulVec_self_eq_zero_of_transpose_eq_neg S hS_skew z
      rw [show S = diffPowMatrix nodes e by rfl] at h_quad
      unfold dotProduct at h_quad
      rw [Fin.sum_univ_castSucc] at h_quad
      simp only [h_head, mul_zero, Finset.sum_const_zero, zero_add, z,
        normalizedOddSkewKernel_last, one_mul] at h_quad
      exact h_quad

theorem normalizedOddSkewKernel_ne_zero_at {k e : ℕ} (h_k : 1 ≤ k)
    (h_e_odd : Odd e) (h_range : 2 * k + 1 ≤ e)
    (nodes : Fin (2 * k + 1) → ℝ) (h_nodes : Function.Injective nodes)
    (i : Fin (2 * k + 1)) :
    normalizedOddSkewKernel nodes e i ≠ 0 := by
  classical
  let z := normalizedOddSkewKernel nodes e
  by_cases h_last : i = Fin.last (2 * k)
  · subst i
    simp
  · intro hzi
    let reducedNodes : Fin (2 * k) → ℝ := fun j ↦ nodes (i.succAbove j)
    let reducedWeights : Fin (2 * k) → ℝ := fun j ↦ z (i.succAbove j)
    have h_reduced_nodes : Function.Injective reducedNodes := by
      intro a b hab
      exact i.succAbove_right_injective (h_nodes hab)
    have h_reduced_det : (diffPowMatrix reducedNodes e).det ≠ 0 := by
      exact odd_nonsingular (n := 2 * k) (d := e) (by omega) ⟨k, by omega⟩ h_e_odd
        (by omega) reducedNodes h_reduced_nodes
    have h_full := normalizedOddSkewKernel_mulVec_eq_zero h_k h_e_odd h_range nodes h_nodes
    have h_reduced_kernel : diffPowMatrix reducedNodes e *ᵥ reducedWeights = 0 := by
      funext r
      have hr := congrFun h_full (i.succAbove r)
      simp only [Matrix.mulVec, dotProduct, diffPowMatrix_apply] at hr ⊢
      rw [Fin.sum_univ_succAbove _ i] at hr
      simp only [hzi, mul_zero, zero_add] at hr
      simpa [reducedNodes, reducedWeights, z] using hr
    have h_weights_zero : reducedWeights = 0 :=
      Matrix.eq_zero_of_mulVec_eq_zero h_reduced_det h_reduced_kernel
    let jLast : Fin (2 * k) := ⟨2 * k - 1, by omega⟩
    have hi_ne_last : i ≠ Fin.last (2 * k) := h_last
    have hi_lt_last : i < Fin.last (2 * k) := Fin.lt_last_iff_ne_last.mpr hi_ne_last
    have hi_le_cast : i ≤ jLast.castSucc := by
      apply Fin.le_iff_val_le_val.mpr
      change (i : ℕ) ≤ 2 * k - 1
      omega
    have h_maps_last : i.succAbove jLast = Fin.last (2 * k) := by
      rw [Fin.succAbove_of_le_castSucc _ _ hi_le_cast]
      · apply Fin.ext
        change 2 * k - 1 + 1 = 2 * k
        omega
    have hj := congrFun h_weights_zero jLast
    simp only [Pi.zero_apply, reducedWeights, z, h_maps_last,
      normalizedOddSkewKernel_last] at hj
    exact one_ne_zero hj

/-- Reflection of a cyclic index about `i`. -/
def cyclicReflect {m : ℕ} (h_m : 0 < m) (i j : Fin m) : Fin m :=
  ⟨(2 * (i : ℕ) + m - (j : ℕ)) % m, Nat.mod_lt _ h_m⟩

theorem cyclicReflect_involutive {m : ℕ} (h_m : 0 < m) (i j : Fin m) :
    cyclicReflect h_m i (cyclicReflect h_m i j) = j := by
  apply Fin.ext
  let a := 2 * (i : ℕ) + m - (j : ℕ)
  let r := a % m
  have hja : (j : ℕ) ≤ 2 * (i : ℕ) + m := by omega
  have hra : r ≤ 2 * (i : ℕ) + m := by
    have hrlt : r < m := Nat.mod_lt _ h_m
    omega
  have hrmod : r ≡ 2 * (i : ℕ) + m - (j : ℕ) [MOD m] := by
    exact Nat.mod_modEq a m
  have hmod : 2 * (i : ℕ) + m - r ≡ (j : ℕ) [MOD m] := by
    have := hrmod.sub_left hra (Nat.sub_le _ _)
    simpa [Nat.sub_sub_self hja] using this
  change (2 * (i : ℕ) + m - r) % m = (j : ℕ)
  have hjmod : (j : ℕ) % m = (j : ℕ) := Nat.mod_eq_of_lt j.isLt
  rw [← hjmod]
  exact hmod

/-- The cyclic trigonometric summand used for the model odd skew matrix. -/
def cyclicSineTerm (m e : ℕ) (i : Fin m) (j : ℕ) : ℝ :=
  (-1 : ℝ) ^ j * Real.sin (Real.pi * ((i : ℝ) - (j : ℝ)) / (m : ℝ)) ^ e

theorem cyclicSineTerm_periodic {m e : ℕ} (h_m : 0 < m) (h_m_odd : Odd m)
    (h_e_odd : Odd e) (i : Fin m) :
    Function.Periodic (cyclicSineTerm m e i) m := by
  intro j
  have h_m_real : (m : ℝ) ≠ 0 := by exact_mod_cast h_m.ne'
  have h_angle :
      Real.pi * ((i : ℝ) - ((j + m : ℕ) : ℝ)) / (m : ℝ) =
        Real.pi * ((i : ℝ) - (j : ℝ)) / (m : ℝ) - Real.pi := by
    push_cast
    field_simp
    ring
  unfold cyclicSineTerm
  rw [pow_add, h_m_odd.neg_one_pow, h_angle, Real.sin_sub_pi,
    h_e_odd.neg_pow]
  ring

theorem cyclicSineTerm_reflect_neg {m e : ℕ} (h_m : 0 < m) (h_m_odd : Odd m)
    (h_e_odd : Odd e) (i j : Fin m) :
    cyclicSineTerm m e i (cyclicReflect h_m i j) =
      -cyclicSineTerm m e i j := by
  let a := 2 * (i : ℕ) + m - (j : ℕ)
  have hja : (j : ℕ) ≤ 2 * (i : ℕ) + m := by omega
  have hperiodic := cyclicSineTerm_periodic h_m h_m_odd h_e_odd i
  have hmod := hperiodic.map_mod_nat a
  change cyclicSineTerm m e i (a % m) = -cyclicSineTerm m e i (j : ℕ)
  rw [hmod]
  have hsum : a + (j : ℕ) = 2 * (i : ℕ) + m := by
    dsimp [a]
    omega
  have ha_weight : (-1 : ℝ) ^ a = -((-1 : ℝ) ^ (j : ℕ)) := by
    rcases Nat.even_or_odd (j : ℕ) with hj_even | hj_odd
    · have ha_odd : Odd a := by
        obtain ⟨q, hq⟩ := hj_even
        obtain ⟨r, hr⟩ := h_m_odd
        refine ⟨(i : ℕ) + r - q, ?_⟩
        omega
      rw [hj_even.neg_one_pow, ha_odd.neg_one_pow]
    · have ha_even : Even a := by
        obtain ⟨q, hq⟩ := hj_odd
        obtain ⟨r, hr⟩ := h_m_odd
        refine ⟨(i : ℕ) + r - q, ?_⟩
        omega
      rw [hj_odd.neg_one_pow, ha_even.neg_one_pow]
      norm_num
  have h_m_real : (m : ℝ) ≠ 0 := by exact_mod_cast h_m.ne'
  have h_angle :
      Real.pi * ((i : ℝ) - (a : ℝ)) / (m : ℝ) =
        -(Real.pi * ((i : ℝ) - (j : ℝ)) / (m : ℝ)) - Real.pi := by
    have h_cast_sum : (a : ℝ) + (j : ℝ) = 2 * (i : ℝ) + (m : ℝ) := by
      exact_mod_cast hsum
    have h_cast_a : (a : ℝ) = 2 * (i : ℝ) + (m : ℝ) - (j : ℝ) := by
      linarith
    rw [h_cast_a]
    field_simp [h_m_real]
    ring_nf
  have h_sine :
      Real.sin (Real.pi * ((i : ℝ) - (a : ℝ)) / (m : ℝ)) =
        Real.sin (Real.pi * ((i : ℝ) - (j : ℝ)) / (m : ℝ)) := by
    rw [h_angle]
    rw [show -(Real.pi * ((i : ℝ) - (j : ℝ)) / (m : ℝ)) - Real.pi =
        -(Real.pi * ((i : ℝ) - (j : ℝ)) / (m : ℝ) + Real.pi) by ring]
    rw [Real.sin_neg, Real.sin_add_pi]
    ring
  unfold cyclicSineTerm
  rw [ha_weight, h_sine]
  ring

theorem sum_cyclicSineTerm_eq_zero {m e : ℕ} (h_m : 0 < m) (h_m_odd : Odd m)
    (h_e_odd : Odd e) (i : Fin m) :
    ∑ j : Fin m, cyclicSineTerm m e i j = 0 := by
  let reflect : Fin m → Fin m := cyclicReflect h_m i
  have h_involutive : Function.Involutive reflect := by
    intro j
    exact cyclicReflect_involutive h_m i j
  let perm : Equiv.Perm (Fin m) := h_involutive.toPerm
  have h_perm :
      (∑ j : Fin m, cyclicSineTerm m e i (reflect j)) =
        ∑ j : Fin m, cyclicSineTerm m e i j := by
    exact Equiv.sum_comp perm (fun j : Fin m ↦ cyclicSineTerm m e i j)
  have h_neg :
      (∑ j : Fin m, cyclicSineTerm m e i (reflect j)) =
        -(∑ j : Fin m, cyclicSineTerm m e i j) := by
    simp_rw [reflect, cyclicSineTerm_reflect_neg h_m h_m_odd h_e_odd]
    simp only [Finset.sum_neg_distrib]
  linarith

/-- Equally spaced angles in the open tangent branch, centered at zero. -/
def specialOddAngle (k : ℕ) (j : Fin (2 * k + 1)) : ℝ :=
  Real.pi * ((j : ℝ) - (k : ℝ)) / (2 * k + 1 : ℝ)

/-- The tangent model of an ordered odd node tuple. -/
def specialOddNodes (k : ℕ) (j : Fin (2 * k + 1)) : ℝ :=
  Real.tan (specialOddAngle k j)

/-- An explicit alternating kernel vector for the tangent model. -/
def specialOddKernel (k e : ℕ) (j : Fin (2 * k + 1)) : ℝ :=
  (-1 : ℝ) ^ (j : ℕ) * Real.cos (specialOddAngle k j) ^ e

theorem specialOddAngle_mem_Ioo (k : ℕ) (j : Fin (2 * k + 1)) :
    specialOddAngle k j ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
  have h_den : 0 < (2 * k + 1 : ℝ) := by positivity
  have hj_nonneg : 0 ≤ (j : ℝ) := by positivity
  have hj_lt : (j : ℝ) < (2 * k + 1 : ℕ) := by exact_mod_cast j.isLt
  have hj_le : (j : ℝ) ≤ 2 * (k : ℝ) := by
    have hj_nat : (j : ℕ) ≤ 2 * k := by omega
    exact_mod_cast hj_nat
  constructor
  · unfold specialOddAngle
    apply (lt_div_iff₀ h_den).2
    nlinarith [Real.pi_pos]
  · unfold specialOddAngle
    apply (div_lt_iff₀ h_den).2
    nlinarith [Real.pi_pos]

theorem specialOddAngle_strictMono (k : ℕ) : StrictMono (specialOddAngle k) := by
  intro i j hij
  have h_den : 0 < (2 * k + 1 : ℝ) := by positivity
  have hij_real : (i : ℝ) < (j : ℝ) := by exact_mod_cast hij
  have h_factor : 0 < Real.pi / (2 * k + 1 : ℝ) := div_pos Real.pi_pos h_den
  have h_sub : (i : ℝ) - (k : ℝ) < (j : ℝ) - (k : ℝ) := sub_lt_sub_right hij_real _
  have h_mul := mul_lt_mul_of_pos_left h_sub h_factor
  unfold specialOddAngle
  convert h_mul using 1 <;> ring

theorem specialOddNodes_strictMono (k : ℕ) : StrictMono (specialOddNodes k) := by
  intro i j hij
  exact Real.strictMonoOn_tan (specialOddAngle_mem_Ioo k i)
    (specialOddAngle_mem_Ioo k j) (specialOddAngle_strictMono k hij)

theorem specialOddNodes_injective (k : ℕ) : Function.Injective (specialOddNodes k) :=
  (specialOddNodes_strictMono k).injective

theorem specialOddAngle_sub (k : ℕ) (i j : Fin (2 * k + 1)) :
    specialOddAngle k i - specialOddAngle k j =
      Real.pi * ((i : ℝ) - (j : ℝ)) / (2 * k + 1 : ℝ) := by
  unfold specialOddAngle
  ring

theorem tan_sub_eq_sin_sub_div (x y : ℝ) (hx : Real.cos x ≠ 0)
    (hy : Real.cos y ≠ 0) :
    Real.tan x - Real.tan y = Real.sin (x - y) / (Real.cos x * Real.cos y) := by
  rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos, Real.sin_sub]
  field_simp [hx, hy]

theorem specialOddKernel_term (k e : ℕ) (i j : Fin (2 * k + 1)) :
    (specialOddNodes k i - specialOddNodes k j) ^ e * specialOddKernel k e j =
      cyclicSineTerm (2 * k + 1) e i j /
        Real.cos (specialOddAngle k i) ^ e := by
  have hci_pos := Real.cos_pos_of_mem_Ioo (specialOddAngle_mem_Ioo k i)
  have hcj_pos := Real.cos_pos_of_mem_Ioo (specialOddAngle_mem_Ioo k j)
  have hci : Real.cos (specialOddAngle k i) ≠ 0 := ne_of_gt hci_pos
  have hcj : Real.cos (specialOddAngle k j) ≠ 0 := ne_of_gt hcj_pos
  have h_angle : specialOddAngle k i - specialOddAngle k j =
      Real.pi * ((i : ℝ) - (j : ℝ)) / ((2 * k + 1 : ℕ) : ℝ) := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using
      specialOddAngle_sub k i j
  unfold specialOddNodes specialOddKernel cyclicSineTerm
  rw [tan_sub_eq_sin_sub_div _ _ hci hcj]
  rw [h_angle]
  rw [div_pow]
  field_simp [hci, hcj]
  ring

theorem specialOddKernel_mulVec_eq_zero (k e : ℕ) (h_e_odd : Odd e) :
    diffPowMatrix (specialOddNodes k) e *ᵥ specialOddKernel k e = 0 := by
  funext i
  simp only [Matrix.mulVec, dotProduct, diffPowMatrix_apply, Pi.zero_apply]
  simp_rw [specialOddKernel_term k e i]
  rw [← Finset.sum_div]
  rw [sum_cyclicSineTerm_eq_zero (by omega) ⟨k, by omega⟩ h_e_odd i]
  simp

theorem specialOddKernel_ne_zero_at (k e : ℕ) (j : Fin (2 * k + 1)) :
    specialOddKernel k e j ≠ 0 := by
  have hcos := Real.cos_pos_of_mem_Ioo (specialOddAngle_mem_Ioo k j)
  unfold specialOddKernel
  exact mul_ne_zero (pow_ne_zero _ (by norm_num : (-1 : ℝ) ≠ 0))
    (pow_ne_zero _ (ne_of_gt hcos))

theorem specialOddKernel_strictlyAlternating (k e : ℕ) :
    StrictlyAlternating (specialOddKernel k e) := by
  intro i hi
  let j : Fin (2 * k + 1) := ⟨(i : ℕ) + 1, hi⟩
  have hj : (j : ℕ) = (i : ℕ) + 1 := rfl
  have hci := Real.cos_pos_of_mem_Ioo (specialOddAngle_mem_Ioo k i)
  have hcj := Real.cos_pos_of_mem_Ioo (specialOddAngle_mem_Ioo k j)
  have hpow_i : 0 < Real.cos (specialOddAngle k i) ^ e := pow_pos hci _
  have hpow_j : 0 < Real.cos (specialOddAngle k j) ^ e := pow_pos hcj _
  change specialOddKernel k e i * specialOddKernel k e j < 0
  unfold specialOddKernel
  rw [hj, pow_succ]
  have hsign :
      (-1 : ℝ) ^ (i : ℕ) * ((-1 : ℝ) ^ (i : ℕ) * -1) = -1 := by
    rw [← mul_assoc, ← mul_pow]
    norm_num
  calc
    ((-1 : ℝ) ^ (i : ℕ) * Real.cos (specialOddAngle k i) ^ e) *
        (((-1 : ℝ) ^ (i : ℕ) * -1) * Real.cos (specialOddAngle k j) ^ e) =
      ((-1 : ℝ) ^ (i : ℕ) * ((-1 : ℝ) ^ (i : ℕ) * -1)) *
        (Real.cos (specialOddAngle k i) ^ e * Real.cos (specialOddAngle k j) ^ e) := by
          ring
    _ = -(Real.cos (specialOddAngle k i) ^ e *
        Real.cos (specialOddAngle k j) ^ e) := by rw [hsign]; ring
    _ < 0 := neg_neg_of_pos (mul_pos hpow_i hpow_j)

/-- Every kernel vector is determined by its last coordinate. -/
theorem kernel_eq_last_smul_normalizedOddSkewKernel {k e : ℕ} (h_k : 1 ≤ k)
    (h_e_odd : Odd e) (h_range : 2 * k + 1 ≤ e)
    (nodes : Fin (2 * k + 1) → ℝ) (h_nodes : Function.Injective nodes)
    (w : Fin (2 * k + 1) → ℝ) (hw : diffPowMatrix nodes e *ᵥ w = 0) :
    w = w (Fin.last (2 * k)) • normalizedOddSkewKernel nodes e := by
  classical
  let z := normalizedOddSkewKernel nodes e
  let scalar := w (Fin.last (2 * k))
  let v := w - scalar • z
  have hz := normalizedOddSkewKernel_mulVec_eq_zero h_k h_e_odd h_range nodes h_nodes
  have hv_kernel : diffPowMatrix nodes e *ᵥ v = 0 := by
    dsimp [v]
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hw, hz]
    simp
  have hv_last : v (Fin.last (2 * k)) = 0 := by
    simp [v, scalar, z]
  have hB_det := oddSkewLeading_det_ne_zero h_k h_e_odd h_range nodes h_nodes
  have hv_head : oddSkewLeading nodes e *ᵥ (fun i ↦ v i.castSucc) = 0 := by
    funext i
    have hi := congrFun hv_kernel i.castSucc
    simp only [Matrix.mulVec, dotProduct, diffPowMatrix_apply, Pi.zero_apply] at hi ⊢
    rw [Fin.sum_univ_castSucc] at hi
    simp only [hv_last, mul_zero, add_zero] at hi
    simpa [oddSkewLeading, diffPowMatrix_apply] using hi
  have hv_head_zero : (fun i : Fin (2 * k) ↦ v i.castSucc) = 0 :=
    Matrix.eq_zero_of_mulVec_eq_zero hB_det hv_head
  have hv_zero : v = 0 := by
    funext i
    cases i using Fin.lastCases with
    | last => exact hv_last
    | cast i => exact congrFun hv_head_zero i
  exact sub_eq_zero.mp hv_zero

theorem normalizedSpecialOddSkewKernel_strictlyAlternating {k e : ℕ} (h_k : 1 ≤ k)
    (h_e_odd : Odd e) (h_range : 2 * k + 1 ≤ e) :
    StrictlyAlternating (normalizedOddSkewKernel (specialOddNodes k) e) := by
  let w := specialOddKernel k e
  let z := normalizedOddSkewKernel (specialOddNodes k) e
  let last : Fin (2 * k + 1) := Fin.last (2 * k)
  let scalar := w last
  have hw_kernel := specialOddKernel_mulVec_eq_zero k e h_e_odd
  have hw_eq : w = scalar • z := by
    exact kernel_eq_last_smul_normalizedOddSkewKernel h_k h_e_odd h_range
      (specialOddNodes k) (specialOddNodes_injective k) w hw_kernel
  have hscalar : scalar ≠ 0 := specialOddKernel_ne_zero_at k e last
  intro i hi
  let j : Fin (2 * k + 1) := ⟨(i : ℕ) + 1, hi⟩
  have hw_alt := specialOddKernel_strictlyAlternating k e i hi
  have hwi := congrFun hw_eq i
  have hwj := congrFun hw_eq j
  simp only [Pi.smul_apply, smul_eq_mul] at hwi hwj
  change w i * w j < 0 at hw_alt
  change z i * z j < 0
  rw [hwi, hwj] at hw_alt
  nlinarith [sq_pos_of_ne_zero hscalar]

/-- The straight-line deformation from the tangent model to any ordered odd node tuple. -/
def oddNodePath (k : ℕ) (nodes : Fin (2 * k + 1) → ℝ)
    (t : Set.Icc (0 : ℝ) 1) (i : Fin (2 * k + 1)) : ℝ :=
  (1 - (t : ℝ)) * specialOddNodes k i + (t : ℝ) * nodes i

@[simp]
theorem oddNodePath_zero (k : ℕ) (nodes : Fin (2 * k + 1) → ℝ) :
    oddNodePath k nodes ⟨0, by constructor <;> norm_num⟩ = specialOddNodes k := by
  funext i
  simp [oddNodePath]

@[simp]
theorem oddNodePath_one (k : ℕ) (nodes : Fin (2 * k + 1) → ℝ) :
    oddNodePath k nodes ⟨1, by constructor <;> norm_num⟩ = nodes := by
  funext i
  simp [oddNodePath]

theorem oddNodePath_strictMono {k : ℕ} {nodes : Fin (2 * k + 1) → ℝ}
    (h_nodes : StrictMono nodes) (t : Set.Icc (0 : ℝ) 1) :
    StrictMono (oddNodePath k nodes t) := by
  intro i j hij
  have hs := specialOddNodes_strictMono k hij
  have hn := h_nodes hij
  have ht0 : 0 ≤ (t : ℝ) := t.property.1
  have ht1 : (t : ℝ) ≤ 1 := t.property.2
  by_cases ht_zero : (t : ℝ) = 0
  · simp [oddNodePath, ht_zero, hs]
  · have ht_pos : 0 < (t : ℝ) := lt_of_le_of_ne ht0 (Ne.symm ht_zero)
    have hleft : 0 ≤ (1 - (t : ℝ)) *
        (specialOddNodes k j - specialOddNodes k i) :=
      mul_nonneg (sub_nonneg.mpr ht1) (sub_nonneg.mpr hs.le)
    have hright : 0 < (t : ℝ) * (nodes j - nodes i) :=
      mul_pos ht_pos (sub_pos.mpr hn)
    unfold oddNodePath
    nlinarith

theorem oddNodePath_injective {k : ℕ} {nodes : Fin (2 * k + 1) → ℝ}
    (h_nodes : StrictMono nodes) (t : Set.Icc (0 : ℝ) 1) :
    Function.Injective (oddNodePath k nodes t) :=
  (oddNodePath_strictMono h_nodes t).injective

theorem continuous_oddNodePath_apply (k : ℕ) (nodes : Fin (2 * k + 1) → ℝ)
    (i : Fin (2 * k + 1)) :
    Continuous (fun t : Set.Icc (0 : ℝ) 1 ↦ oddNodePath k nodes t i) := by
  unfold oddNodePath
  fun_prop

theorem continuous_normalizedOddSkewKernel_path {k e : ℕ} (h_k : 1 ≤ k)
    (h_e_odd : Odd e) (h_range : 2 * k + 1 ≤ e)
    (nodes : Fin (2 * k + 1) → ℝ) (h_nodes : StrictMono nodes)
    (i : Fin (2 * k + 1)) :
    Continuous (fun t : Set.Icc (0 : ℝ) 1 ↦
      normalizedOddSkewKernel (oddNodePath k nodes t) e i) := by
  classical
  let B : Set.Icc (0 : ℝ) 1 → Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ :=
    fun t ↦ oddSkewLeading (oddNodePath k nodes t) e
  have hB : Continuous B := by
    apply continuous_pi
    intro r
    apply continuous_pi
    intro s
    exact ((continuous_oddNodePath_apply k nodes r.castSucc).sub
      (continuous_oddNodePath_apply k nodes s.castSucc)).pow e
  have hB_det : ∀ t, (B t).det ≠ 0 := by
    intro t
    exact oddSkewLeading_det_ne_zero h_k h_e_odd h_range
      (oddNodePath k nodes t) (oddNodePath_injective h_nodes t)
  have hB_inv : Continuous (fun t ↦ (B t)⁻¹) := by
    rw [continuous_iff_continuousAt]
    intro t
    have h_inv_det : ContinuousAt Ring.inverse (B t).det := by
      simpa only [Ring.inverse_eq_inv'] using continuousAt_inv₀ (hB_det t)
    exact (continuousAt_matrix_inv (B t) h_inv_det).comp hB.continuousAt
  cases i using Fin.lastCases with
  | last =>
      simpa only [normalizedOddSkewKernel_last] using
        (continuous_const : Continuous (fun _ : Set.Icc (0 : ℝ) 1 ↦ (1 : ℝ)))
  | cast i =>
      simp only [normalizedOddSkewKernel_castSucc]
      apply Continuous.neg
      simp only [Matrix.mulVec, dotProduct]
      apply continuous_finsetSum Finset.univ
      intro j _
      have hentry : Continuous (fun t ↦ (B t)⁻¹ i j) :=
        (continuous_apply j).comp ((continuous_apply i).comp hB_inv)
      have hborder : Continuous (fun t ↦ oddSkewBorder (oddNodePath k nodes t) e j) := by
        exact ((continuous_oddNodePath_apply k nodes j.castSucc).sub
          (continuous_oddNodePath_apply k nodes (Fin.last (2 * k)))).pow e
      exact hentry.mul hborder

theorem normalizedOddSkewKernel_strictlyAlternating_of_strictMono {k e : ℕ}
    (h_k : 1 ≤ k) (h_e_odd : Odd e) (h_range : 2 * k + 1 ≤ e)
    (nodes : Fin (2 * k + 1) → ℝ) (h_nodes : StrictMono nodes) :
    StrictlyAlternating (normalizedOddSkewKernel nodes e) := by
  intro i hi
  let j : Fin (2 * k + 1) := ⟨(i : ℕ) + 1, hi⟩
  let t0 : Set.Icc (0 : ℝ) 1 := ⟨0, by constructor <;> norm_num⟩
  let t1 : Set.Icc (0 : ℝ) 1 := ⟨1, by constructor <;> norm_num⟩
  let f : Set.Icc (0 : ℝ) 1 → ℝ := fun t ↦
    normalizedOddSkewKernel (oddNodePath k nodes t) e i *
      normalizedOddSkewKernel (oddNodePath k nodes t) e j
  have hf : Continuous f :=
    (continuous_normalizedOddSkewKernel_path h_k h_e_odd h_range nodes h_nodes i).mul
      (continuous_normalizedOddSkewKernel_path h_k h_e_odd h_range nodes h_nodes j)
  have hstart : f t0 < 0 := by
    have hs := normalizedSpecialOddSkewKernel_strictlyAlternating h_k h_e_odd h_range i hi
    change normalizedOddSkewKernel (oddNodePath k nodes t0) e i *
      normalizedOddSkewKernel (oddNodePath k nodes t0) e j < 0
    rw [show oddNodePath k nodes t0 = specialOddNodes k by
      simpa [t0] using oddNodePath_zero k nodes]
    exact hs
  by_contra h_target
  have htarget_nonneg : 0 ≤ normalizedOddSkewKernel nodes e i *
      normalizedOddSkewKernel nodes e j := le_of_not_gt h_target
  have htarget_ne : normalizedOddSkewKernel nodes e i *
      normalizedOddSkewKernel nodes e j ≠ 0 :=
    mul_ne_zero
      (normalizedOddSkewKernel_ne_zero_at h_k h_e_odd h_range nodes
        h_nodes.injective i)
      (normalizedOddSkewKernel_ne_zero_at h_k h_e_odd h_range nodes
        h_nodes.injective j)
  have hend_nonneg : 0 ≤ f t1 := by
    change 0 ≤ normalizedOddSkewKernel (oddNodePath k nodes t1) e i *
      normalizedOddSkewKernel (oddNodePath k nodes t1) e j
    rw [show oddNodePath k nodes t1 = nodes by
      simpa [t1] using oddNodePath_one k nodes]
    exact htarget_nonneg
  have hend_ne : f t1 ≠ 0 := by
    change normalizedOddSkewKernel (oddNodePath k nodes t1) e i *
      normalizedOddSkewKernel (oddNodePath k nodes t1) e j ≠ 0
    rw [show oddNodePath k nodes t1 = nodes by
      simpa [t1] using oddNodePath_one k nodes]
    exact htarget_ne
  have hend_pos : 0 < f t1 := lt_of_le_of_ne hend_nonneg (Ne.symm hend_ne)
  have hzero_interval : (0 : ℝ) ∈ Set.Icc (f t0) (f t1) :=
    ⟨hstart.le, hend_pos.le⟩
  obtain ⟨t, ht⟩ := (intermediate_value_univ t0 t1 hf) hzero_interval
  have hpath_ne : f t ≠ 0 := by
    apply mul_ne_zero
    · exact normalizedOddSkewKernel_ne_zero_at h_k h_e_odd h_range
        (oddNodePath k nodes t) (oddNodePath_injective h_nodes t) i
    · exact normalizedOddSkewKernel_ne_zero_at h_k h_e_odd h_range
        (oddNodePath k nodes t) (oddNodePath_injective h_nodes t) j
  exact hpath_ne ht

/-- Every nonzero kernel vector of an ordered odd skew difference matrix alternates in sign. -/
theorem oddSize_skew_kernel_strictlyAlternating {m e : ℕ} (h_m : 3 ≤ m)
    (h_m_odd : Odd m) (h_e_odd : Odd e) (h_range : m ≤ e)
    (nodes : Fin m → ℝ) (h_nodes : StrictMono nodes)
    (weights : Fin m → ℝ) (h_weights : weights ≠ 0)
    (h_kernel : diffPowMatrix nodes e *ᵥ weights = 0) :
    StrictlyAlternating weights := by
  obtain ⟨k, rfl⟩ := h_m_odd
  have h_k : 1 ≤ k := by omega
  let z := normalizedOddSkewKernel nodes e
  let scalar := weights (Fin.last (2 * k))
  have hweights_eq : weights = scalar • z :=
    kernel_eq_last_smul_normalizedOddSkewKernel h_k h_e_odd h_range nodes
      h_nodes.injective weights h_kernel
  have hscalar : scalar ≠ 0 := by
    intro hs
    apply h_weights
    rw [hweights_eq, hs]
    simp
  have hz_alt := normalizedOddSkewKernel_strictlyAlternating_of_strictMono
    h_k h_e_odd h_range nodes h_nodes
  intro i hi
  let j : Fin (2 * k + 1) := ⟨(i : ℕ) + 1, hi⟩
  have hwi := congrFun hweights_eq i
  have hwj := congrFun hweights_eq j
  simp only [Pi.smul_apply, smul_eq_mul] at hwi hwj
  have hz := hz_alt i hi
  change weights i * weights j < 0
  rw [hwi, hwj]
  nlinarith [sq_pos_of_ne_zero hscalar]

end Colombo1928
