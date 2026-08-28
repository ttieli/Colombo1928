import Colombo1928.SylvesterReznick
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# The threshold and odd-exponent branch

The first theorem closes the boundary `d = n - 1` using only Vandermonde independence and
degree.  The higher odd range is added below after the projective root-count theorem.
-/

noncomputable section

open Matrix Polynomial

namespace Colombo1928

theorem two_le_nonzeroSupport_of_mulVec_eq_zero {n d : ℕ} (h_n : 2 ≤ n)
    (nodes : Fin n → ℝ) (h_nodes : Function.Injective nodes)
    (weights : Fin n → ℝ) (h_weights : weights ≠ 0)
    (h_kernel : diffPowMatrix nodes d *ᵥ weights = 0) :
    2 ≤ (Finset.univ.filter fun i ↦ weights i ≠ 0).card := by
  classical
  let support : Finset (Fin n) := Finset.univ.filter fun i ↦ weights i ≠ 0
  change 2 ≤ support.card
  have h_exists : ∃ j, weights j ≠ 0 := by
    by_contra h
    push Not at h
    apply h_weights
    funext i
    exact h i
  obtain ⟨j, h_wj⟩ := h_exists
  have h_j_mem : j ∈ support := by simp [support, h_wj]
  by_contra h_card
  have h_card_le : support.card ≤ 1 := by omega
  have h_card_pos : 0 < support.card := Finset.card_pos.mpr ⟨j, h_j_mem⟩
  have h_card_one : support.card = 1 := by omega
  obtain ⟨j', h_support⟩ := Finset.card_eq_one.mp h_card_one
  have h_j_eq : j = j' := by
    have : j ∈ ({j'} : Finset (Fin n)) := by simpa [h_support] using h_j_mem
    simpa using this
  subst j'
  obtain ⟨i, h_i_ne⟩ := Fintype.exists_ne_of_one_lt_card (α := Fin n)
    (by simpa only [Fintype.card_fin] using (show 1 < n by omega)) j
  have h_sum :
      (∑ k : Fin n, (nodes i - nodes k) ^ d * weights k) =
        (nodes i - nodes j) ^ d * weights j := by
    apply Finset.sum_eq_single j
    · intro k _ h_k_ne
      have h_k_not_mem : k ∉ support := by simp [h_support, h_k_ne]
      have h_wk : weights k = 0 := by
        by_contra h_wk
        exact h_k_not_mem (by simp [support, h_wk])
      simp [h_wk]
    · simp
  have h_row := congrFun h_kernel i
  have h_zero : (nodes i - nodes j) ^ d * weights j = 0 := by
    simpa [Matrix.mulVec, dotProduct, diffPowMatrix, h_sum] using h_row
  exact (mul_ne_zero (pow_ne_zero d (sub_ne_zero.mpr (h_nodes.ne h_i_ne))) h_wj) h_zero

theorem projectiveRootCount_powerSum_le_support {n d : ℕ} (nodes weights : Fin n → ℝ)
    (h_nodes : Function.Injective nodes)
    (h_size : n ≤ d + 1)
    (h_support_two : 2 ≤ (Finset.univ.filter fun i ↦ weights i ≠ 0).card) :
    projectiveRootCount d (powerSumPolynomial nodes d weights) ≤
      (Finset.univ.filter fun i ↦ weights i ≠ 0).card := by
  classical
  let support : Finset (Fin n) := Finset.univ.filter fun i ↦ weights i ≠ 0
  let indexType := {i : Fin n // i ∈ support}
  let r : ℕ := support.card
  let reindex : Fin r ≃ indexType := support.equivFin.symm
  let reducedNodes : Fin r → ℝ := fun i ↦ nodes (reindex i).1
  let reducedWeights : Fin r → ℝ := fun i ↦ weights (reindex i).1
  have h_r_two : 2 ≤ r := by simpa [r, support] using h_support_two
  have h_r_n : r ≤ n := by
    dsimp [r, support]
    exact (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (by simp)
  have h_r_size : r ≤ d + 1 := h_r_n.trans h_size
  have h_reduced_nodes : Function.Injective reducedNodes := by
    intro i j hij
    apply reindex.injective
    apply Subtype.ext
    exact h_nodes hij
  have h_reduced_weights (i : Fin r) : reducedWeights i ≠ 0 := by
    change weights (reindex i).1 ≠ 0
    have h_mem := (reindex i).2
    change (reindex i).1 ∈ Finset.univ.filter (fun j ↦ weights j ≠ 0) at h_mem
    exact (Finset.mem_filter.mp h_mem).2
  have h_polynomial :
      powerSumPolynomial reducedNodes d reducedWeights =
        powerSumPolynomial nodes d weights := by
    unfold powerSumPolynomial
    let term : Fin n → ℝ[X] := fun i ↦ weights i • (X - C (nodes i)) ^ d
    calc
      (∑ i : Fin r, reducedWeights i • (X - C (reducedNodes i)) ^ d) =
          ∑ i : indexType, term i.1 := by
            simpa [term, reducedNodes, reducedWeights] using
              (Equiv.sum_comp reindex (fun i : indexType ↦ term i.1))
      _ = ∑ i ∈ support, term i := by
            exact (Finset.sum_subtype support (fun _ ↦ Iff.rfl) term).symm
      _ = ∑ i : Fin n, term i := by
            apply Finset.sum_subset (Finset.subset_univ support)
            intro i _ h_not_mem
            have h_weight_zero : weights i = 0 := by
              by_contra h_weight_nonzero
              exact h_not_mem (by simp [support, h_weight_nonzero])
            simp [term, h_weight_zero]
      _ = ∑ i : Fin n, weights i • (X - C (nodes i)) ^ d := by rfl
  rw [← h_polynomial]
  exact sylvesterReznick h_r_two h_r_size reducedNodes reducedWeights h_reduced_nodes
    h_reduced_weights

/-- Colombo's boundary case `d = n - 1`, valid in every positive size. -/
theorem threshold_nonsingular {n : ℕ} (h_n : 1 ≤ n) (nodes : Fin n → ℝ)
    (h_nodes : Function.Injective nodes) :
    (diffPowMatrix nodes (n - 1)).det ≠ 0 := by
  intro h_det
  obtain ⟨weights, h_weights, h_kernel⟩ :=
    (Matrix.exists_mulVec_eq_zero_iff (M := diffPowMatrix nodes (n - 1))).mpr h_det
  have h_size : n ≤ (n - 1) + 1 := by omega
  have h_poly : powerSumPolynomial nodes (n - 1) weights ≠ 0 :=
    powerSumPolynomial_ne_zero nodes h_nodes h_size weights h_weights
  have h_dvd : nodePolynomial nodes ∣ powerSumPolynomial nodes (n - 1) weights :=
    nodePolynomial_dvd_powerSum_of_mulVec_eq_zero nodes weights h_nodes h_kernel
  have h_lower : n ≤ (powerSumPolynomial nodes (n - 1) weights).natDegree := by
    simpa using Polynomial.natDegree_le_of_dvd h_dvd h_poly
  have h_upper : (powerSumPolynomial nodes (n - 1) weights).natDegree ≤ n - 1 :=
    powerSumPolynomial_natDegree_le nodes (n - 1) weights
  omega

/-- The complete odd-exponent branch of Colombo's theorem. -/
theorem odd_nonsingular {n d : ℕ} (h_n : 2 ≤ n) (h_even : Even n) (h_odd : Odd d)
    (h_range : n - 1 ≤ d) (nodes : Fin n → ℝ) (h_nodes : Function.Injective nodes) :
    (diffPowMatrix nodes d).det ≠ 0 := by
  by_cases h_boundary : d = n - 1
  · subst d
    exact threshold_nonsingular (by omega) nodes h_nodes
  obtain ⟨n_half, h_n_even⟩ := h_even
  obtain ⟨d_half, h_d_odd⟩ := h_odd
  have h_high : n + 1 ≤ d := by omega
  have h_size : n ≤ d + 1 := by omega
  have h_gap : Odd (d - n) := by
    refine ⟨d_half - n_half, ?_⟩
    omega
  intro h_det
  obtain ⟨weights, h_weights, h_kernel⟩ :=
    (Matrix.exists_mulVec_eq_zero_iff (M := diffPowMatrix nodes d)).mpr h_det
  have h_lower :
      n + 1 ≤ projectiveRootCount d (powerSumPolynomial nodes d weights) :=
    projectiveRootCount_powerSum_ge_succ nodes weights h_nodes h_size h_weights h_kernel h_gap
  let support : Finset (Fin n) := Finset.univ.filter fun i ↦ weights i ≠ 0
  let indexType := {i : Fin n // i ∈ support}
  let r : ℕ := support.card
  let reindex : Fin r ≃ indexType := support.equivFin.symm
  let reducedNodes : Fin r → ℝ := fun i ↦ nodes (reindex i).1
  let reducedWeights : Fin r → ℝ := fun i ↦ weights (reindex i).1
  have h_r_two : 2 ≤ r := by
    exact two_le_nonzeroSupport_of_mulVec_eq_zero h_n nodes h_nodes weights h_weights h_kernel
  have h_r_n : r ≤ n := by
    dsimp [r, support]
    exact (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (by simp)
  have h_r_size : r ≤ d + 1 := h_r_n.trans h_size
  have h_reduced_nodes : Function.Injective reducedNodes := by
    intro i j hij
    apply reindex.injective
    apply Subtype.ext
    exact h_nodes hij
  have h_reduced_weights (i : Fin r) : reducedWeights i ≠ 0 := by
    change weights (reindex i).1 ≠ 0
    have h_mem := (reindex i).2
    change (reindex i).1 ∈ Finset.univ.filter (fun j ↦ weights j ≠ 0) at h_mem
    exact (Finset.mem_filter.mp h_mem).2
  have h_polynomial :
      powerSumPolynomial reducedNodes d reducedWeights =
        powerSumPolynomial nodes d weights := by
    unfold powerSumPolynomial
    let term : Fin n → ℝ[X] := fun i ↦ weights i • (X - C (nodes i)) ^ d
    calc
      (∑ i : Fin r, reducedWeights i • (X - C (reducedNodes i)) ^ d) =
          ∑ i : indexType, term i.1 := by
            simpa [term, reducedNodes, reducedWeights] using
              (Equiv.sum_comp reindex (fun i : indexType ↦ term i.1))
      _ = ∑ i ∈ support, term i := by
            exact (Finset.sum_subtype support (fun _ ↦ Iff.rfl) term).symm
      _ = ∑ i : Fin n, term i := by
            apply Finset.sum_subset (Finset.subset_univ support)
            intro i _ h_not_mem
            have h_weight_zero : weights i = 0 := by
              by_contra h_weight_nonzero
              exact h_not_mem (by simp [support, h_weight_nonzero])
            simp [term, h_weight_zero]
      _ = ∑ i : Fin n, weights i • (X - C (nodes i)) ^ d := by rfl
  have h_upper : projectiveRootCount d (powerSumPolynomial nodes d weights) ≤ r := by
    rw [← h_polynomial]
    exact sylvesterReznick h_r_two h_r_size reducedNodes reducedWeights h_reduced_nodes
      h_reduced_weights
  omega

end Colombo1928
