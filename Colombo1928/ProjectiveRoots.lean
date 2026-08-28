import Colombo1928.Apolar
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Shifted-power polynomials and their forced roots

The matrix kernel equation is encoded by the polynomial
`∑ i, weights i • (X - C (nodes i))^d`.  This file proves three facts without any external
mathematical assumption: its evaluation is the matrix row sum, it is nonzero in the
Vandermonde range, and a kernel vector forces the full node polynomial to divide it.
-/

noncomputable section

open Matrix Polynomial
open scoped BigOperators

namespace Colombo1928

/-- The top normalized coefficients of a polynomial of degree at most `d`. -/
def normalizedTopCoeffs (d : ℕ) : ℝ[X] →ₗ[ℝ] (Fin (d + 1) → ℝ) where
  toFun p k := p.coeff (d - (k : ℕ)) * ((Nat.choose d k : ℝ)⁻¹)
  map_add' p q := by
    ext k
    simp only [coeff_add, Pi.add_apply]
    ring
  map_smul' a p := by
    ext k
    simp only [coeff_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

@[simp]
theorem normalizedTopCoeffs_purePower (d : ℕ) (t : ℝ) :
    normalizedTopCoeffs d ((X + C t) ^ d) = purePowerCoeffs d t := by
  ext k
  change ((X + C t) ^ d).coeff (d - (k : ℕ)) * ((Nat.choose d k : ℝ)⁻¹) =
    t ^ (k : ℕ)
  rw [coeff_X_add_C_pow]
  have hk : (k : ℕ) ≤ d := Nat.le_of_lt_succ k.isLt
  rw [Nat.sub_sub_self hk, Nat.choose_symm hk]
  have h_choose_nat : Nat.choose d (k : ℕ) ≠ 0 := Nat.choose_ne_zero hk
  have h_choose_real : (Nat.choose d (k : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast h_choose_nat
  field_simp

@[simp]
theorem normalizedTopCoeffs_shiftedPower (d : ℕ) (t : ℝ) :
    normalizedTopCoeffs d ((X - C t) ^ d) = purePowerCoeffs d (-t) := by
  simpa [sub_eq_add_neg] using normalizedTopCoeffs_purePower d (-t)

/-- The polynomial produced by a putative kernel vector. -/
def powerSumPolynomial {n : ℕ} (nodes : Fin n → ℝ) (d : ℕ) (weights : Fin n → ℝ) : ℝ[X] :=
  ∑ i, weights i • (X - C (nodes i)) ^ d

theorem powerSumPolynomial_natDegree_le {n : ℕ} (nodes : Fin n → ℝ) (d : ℕ)
    (weights : Fin n → ℝ) :
    (powerSumPolynomial nodes d weights).natDegree ≤ d := by
  unfold powerSumPolynomial
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i _
  refine (Polynomial.natDegree_smul_le _ _).trans ?_
  simp

@[simp]
theorem powerSumPolynomial_eval {n : ℕ} (nodes weights : Fin n → ℝ) (d : ℕ) (x : ℝ) :
    (powerSumPolynomial nodes d weights).eval x =
      ∑ i, weights i * (x - nodes i) ^ d := by
  simp [powerSumPolynomial, Polynomial.eval_finsetSum]

theorem powerSumPolynomial_ne_zero {n d : ℕ} (nodes : Fin n → ℝ)
    (h_nodes : Function.Injective nodes) (h_size : n ≤ d + 1)
    (weights : Fin n → ℝ) (h_weights : weights ≠ 0) :
    powerSumPolynomial nodes d weights ≠ 0 := by
  intro h_poly
  have h_coeffs := congrArg (normalizedTopCoeffs d) h_poly
  have h_sum : (∑ i, weights i • purePowerCoeffs d (-nodes i)) = 0 := by
    simpa [powerSumPolynomial] using h_coeffs
  have h_neg_nodes : Function.Injective (fun i ↦ -nodes i) :=
    fun _ _ h ↦ h_nodes (neg_injective h)
  exact purePowerCoeffs_sum_ne_zero (fun i ↦ -nodes i) h_neg_nodes h_size weights h_weights h_sum

/-- The monic polynomial with the prescribed nodes as its simple roots. -/
def nodePolynomial {n : ℕ} (nodes : Fin n → ℝ) : ℝ[X] :=
  ∏ i, (X - C (nodes i))

theorem nodePolynomial_monic {n : ℕ} (nodes : Fin n → ℝ) :
    (nodePolynomial nodes).Monic := by
  unfold nodePolynomial
  exact Polynomial.monic_prod_of_monic Finset.univ _ fun i _ ↦
    Polynomial.monic_X_sub_C (nodes i)

@[simp]
theorem nodePolynomial_natDegree {n : ℕ} (nodes : Fin n → ℝ) :
    (nodePolynomial nodes).natDegree = n := by
  unfold nodePolynomial
  rw [Polynomial.natDegree_prod_of_monic]
  · simp
  · intro i _
    exact Polynomial.monic_X_sub_C (nodes i)

@[simp]
theorem nodePolynomial_roots_card {n : ℕ} (nodes : Fin n → ℝ) :
    (nodePolynomial nodes).roots.card = n := by
  classical
  unfold nodePolynomial
  rw [Polynomial.roots_prod]
  · simp
  · simpa [nodePolynomial] using (nodePolynomial_monic nodes).ne_zero

/-- Number of real projective roots of a degree-`d` binary form represented in one affine chart.
Finite roots are counted with multiplicity; `d - natDegree p` is the multiplicity at infinity. -/
def projectiveRootCount (d : ℕ) (p : ℝ[X]) : ℕ :=
  p.roots.card + (d - p.natDegree)

/-- Every nonzero real polynomial of odd degree has a real root. -/
theorem exists_real_root_of_natDegree_odd (p : ℝ[X]) (h_nonzero : p ≠ 0)
    (h_odd : Odd p.natDegree) :
    ∃ x : ℝ, p.eval x = 0 := by
  have h_natDegree_pos : 0 < p.natDegree := h_odd.pos
  have h_degree_pos : 0 < p.degree := Polynomial.natDegree_pos_iff_degree_pos.mp h_natDegree_pos
  have h_leading_ne : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr h_nonzero
  let q : ℝ[X] := p.comp (-X)
  have h_q_degree_pos : 0 < q.degree := by
    simpa [q] using h_degree_pos
  rcases lt_or_gt_of_ne h_leading_ne with h_leading_neg | h_leading_pos
  · have h_p_top : Filter.Tendsto p.eval Filter.atTop Filter.atBot :=
      p.tendsto_atBot_of_leadingCoeff_nonpos h_degree_pos h_leading_neg.le
    have h_q_leading_pos : 0 ≤ q.leadingCoeff := by
      simp [q, Polynomial.comp_neg_X_leadingCoeff_eq, h_odd.neg_one_pow, h_leading_neg.le]
    have h_q_top : Filter.Tendsto q.eval Filter.atTop Filter.atTop :=
      q.tendsto_atTop_of_leadingCoeff_nonneg h_q_degree_pos h_q_leading_pos
    have h_p_bot : Filter.Tendsto p.eval Filter.atBot Filter.atTop := by
      have h_comp := h_q_top.comp Filter.tendsto_neg_atBot_atTop
      simpa [q, Function.comp_def] using h_comp
    have h_nonpos : p.eval ≤ᶠ[Filter.atTop] (fun _ : ℝ ↦ 0) :=
      h_p_top.eventually_le_atBot 0
    have h_nonneg : (fun _ : ℝ ↦ 0) ≤ᶠ[Filter.atBot] p.eval :=
      h_p_bot.eventually_ge_atTop 0
    exact intermediate_value_univ₂_eventually₂ p.continuous_aeval continuous_const
      h_nonpos h_nonneg
  · have h_p_top : Filter.Tendsto p.eval Filter.atTop Filter.atTop :=
      p.tendsto_atTop_of_leadingCoeff_nonneg h_degree_pos h_leading_pos.le
    have h_q_leading_neg : q.leadingCoeff ≤ 0 := by
      simp [q, Polynomial.comp_neg_X_leadingCoeff_eq, h_odd.neg_one_pow, h_leading_pos.le]
    have h_q_top : Filter.Tendsto q.eval Filter.atTop Filter.atBot :=
      q.tendsto_atBot_of_leadingCoeff_nonpos h_q_degree_pos h_q_leading_neg
    have h_p_bot : Filter.Tendsto p.eval Filter.atBot Filter.atBot := by
      have h_comp := h_q_top.comp Filter.tendsto_neg_atBot_atTop
      simpa [q, Function.comp_def] using h_comp
    have h_nonpos : p.eval ≤ᶠ[Filter.atBot] (fun _ : ℝ ↦ 0) :=
      h_p_bot.eventually_le_atBot 0
    have h_nonneg : (fun _ : ℝ ↦ 0) ≤ᶠ[Filter.atTop] p.eval :=
      h_p_top.eventually_ge_atTop 0
    exact intermediate_value_univ₂_eventually₂ p.continuous_aeval continuous_const
      h_nonpos h_nonneg

theorem powerSumPolynomial_eval_node_of_mulVec_eq_zero {n d : ℕ}
    (nodes weights : Fin n → ℝ) (h_kernel : diffPowMatrix nodes d *ᵥ weights = 0)
    (i : Fin n) :
    (powerSumPolynomial nodes d weights).eval (nodes i) = 0 := by
  rw [powerSumPolynomial_eval]
  have h_row := congrFun h_kernel i
  simpa [Matrix.mulVec, dotProduct, diffPowMatrix, mul_comm] using h_row

theorem nodePolynomial_dvd_powerSum_of_mulVec_eq_zero {n d : ℕ}
    (nodes weights : Fin n → ℝ) (h_nodes : Function.Injective nodes)
    (h_kernel : diffPowMatrix nodes d *ᵥ weights = 0) :
    nodePolynomial nodes ∣ powerSumPolynomial nodes d weights := by
  unfold nodePolynomial
  apply Fintype.prod_dvd_of_coprime (Polynomial.pairwise_coprime_X_sub_C h_nodes)
  intro i
  rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
  exact powerSumPolynomial_eval_node_of_mulVec_eq_zero nodes weights h_kernel i

theorem projectiveRootCount_powerSum_ge_nodes {n d : ℕ} (nodes weights : Fin n → ℝ)
    (h_nodes : Function.Injective nodes) (h_size : n ≤ d + 1)
    (h_weights : weights ≠ 0) (h_kernel : diffPowMatrix nodes d *ᵥ weights = 0) :
    n ≤ projectiveRootCount d (powerSumPolynomial nodes d weights) := by
  let p := powerSumPolynomial nodes d weights
  let q := nodePolynomial nodes
  have h_p_nonzero : p ≠ 0 :=
    powerSumPolynomial_ne_zero nodes h_nodes h_size weights h_weights
  have h_q_nonzero : q ≠ 0 := by
    simpa [q] using (nodePolynomial_monic nodes).ne_zero
  have h_dvd : q ∣ p :=
    nodePolynomial_dvd_powerSum_of_mulVec_eq_zero nodes weights h_nodes h_kernel
  obtain ⟨quotient, h_factor⟩ := h_dvd
  have h_quotient_nonzero : quotient ≠ 0 := by
    intro hzero
    apply h_p_nonzero
    simp [h_factor, hzero]
  have h_roots : p.roots.card = n + quotient.roots.card := by
    rw [h_factor, Polynomial.roots_mul (mul_ne_zero h_q_nonzero h_quotient_nonzero),
      Multiset.card_add]
    simp [q]
  change n ≤ p.roots.card + (d - p.natDegree)
  rw [h_roots]
  omega

/-- A kernel polynomial in the higher odd-gap range has at least one more projective real root
than the number of prescribed nodes.  Repeated roots are counted with multiplicity. -/
theorem projectiveRootCount_powerSum_ge_succ {n d : ℕ} (nodes weights : Fin n → ℝ)
    (h_nodes : Function.Injective nodes) (h_size : n ≤ d + 1)
    (h_weights : weights ≠ 0) (h_kernel : diffPowMatrix nodes d *ᵥ weights = 0)
    (h_gap : Odd (d - n)) :
    n + 1 ≤ projectiveRootCount d (powerSumPolynomial nodes d weights) := by
  let p := powerSumPolynomial nodes d weights
  let q := nodePolynomial nodes
  have h_p_nonzero : p ≠ 0 :=
    powerSumPolynomial_ne_zero nodes h_nodes h_size weights h_weights
  have h_q_nonzero : q ≠ 0 := by
    simpa [q] using (nodePolynomial_monic nodes).ne_zero
  have h_dvd : q ∣ p :=
    nodePolynomial_dvd_powerSum_of_mulVec_eq_zero nodes weights h_nodes h_kernel
  obtain ⟨quotient, h_factor⟩ := h_dvd
  have h_quotient_nonzero : quotient ≠ 0 := by
    intro hzero
    apply h_p_nonzero
    simp [h_factor, hzero]
  have h_roots : p.roots.card = n + quotient.roots.card := by
    rw [h_factor, Polynomial.roots_mul (mul_ne_zero h_q_nonzero h_quotient_nonzero),
      Multiset.card_add]
    simp [q]
  by_cases h_degree : p.natDegree = d
  · have h_quotient_degree : quotient.natDegree = d - n := by
      have h_mul_degree : p.natDegree = q.natDegree + quotient.natDegree := by
        rw [h_factor, Polynomial.natDegree_mul h_q_nonzero h_quotient_nonzero]
      rw [h_degree] at h_mul_degree
      simp [q] at h_mul_degree
      omega
    have h_quotient_odd : Odd quotient.natDegree := by
      simpa [h_quotient_degree] using h_gap
    obtain ⟨root, h_root⟩ :=
      exists_real_root_of_natDegree_odd quotient h_quotient_nonzero h_quotient_odd
    have h_mem : root ∈ quotient.roots := by
      rw [Polynomial.mem_roots h_quotient_nonzero, Polynomial.IsRoot.def]
      exact h_root
    have h_card_pos : 1 ≤ quotient.roots.card := by
      have : 0 < quotient.roots.card :=
        Multiset.card_pos_iff_exists_mem.mpr ⟨root, h_mem⟩
      omega
    change n + 1 ≤ p.roots.card + (d - p.natDegree)
    rw [h_roots, h_degree]
    simp
    omega
  · have h_degree_lt : p.natDegree < d :=
      lt_of_le_of_ne (powerSumPolynomial_natDegree_le nodes d weights) h_degree
    have h_infinity : 1 ≤ d - p.natDegree := by omega
    change n + 1 ≤ p.roots.card + (d - p.natDegree)
    rw [h_roots]
    omega

end Colombo1928
