import Colombo1928.AlternatingKernel

/-!
# Even exponents

The first result is the odd-size anchor needed by the interlacing argument.  Its proof is
entirely algebraic: the forced projective root count is at least the matrix size, the
Sylvester--Reznick bound is at most the number of nonzero summands, and an even-degree real
binary form has an even projective root count.  An odd matrix size therefore cannot be singular.
-/

noncomputable section

open Matrix Polynomial
open scoped BigOperators

namespace Colombo1928

theorem evenExponent_oddSize_nonsingular {n d : ℕ} (h_n : 2 ≤ n) (h_n_odd : Odd n)
    (h_d_even : Even d) (h_range : n - 1 ≤ d) (nodes : Fin n → ℝ)
    (h_nodes : Function.Injective nodes) :
    (diffPowMatrix nodes d).det ≠ 0 := by
  have h_d_pos : 0 < d := by omega
  have h_size : n ≤ d + 1 := by omega
  intro h_det
  obtain ⟨weights, h_weights, h_kernel⟩ :=
    (Matrix.exists_mulVec_eq_zero_iff (M := diffPowMatrix nodes d)).mpr h_det
  have h_poly_nonzero : powerSumPolynomial nodes d weights ≠ 0 :=
    powerSumPolynomial_ne_zero nodes h_nodes h_size weights h_weights
  have h_lower : n ≤ projectiveRootCount d (powerSumPolynomial nodes d weights) :=
    projectiveRootCount_powerSum_ge_nodes nodes weights h_nodes h_size h_weights h_kernel
  have h_support_two : 2 ≤ (Finset.univ.filter fun i ↦ weights i ≠ 0).card :=
    two_le_nonzeroSupport_of_mulVec_eq_zero h_n nodes h_nodes weights h_weights h_kernel
  have h_upper : projectiveRootCount d (powerSumPolynomial nodes d weights) ≤
      (Finset.univ.filter fun i ↦ weights i ≠ 0).card :=
    projectiveRootCount_powerSum_le_support nodes weights h_nodes h_size h_support_two
  have h_support_le : (Finset.univ.filter fun i ↦ weights i ≠ 0).card ≤ n :=
    (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (by simp)
  have h_count_even : Even (projectiveRootCount d (powerSumPolynomial nodes d weights)) :=
    even_projectiveRootCount_of_even_degree _ d h_poly_nonzero
      (powerSumPolynomial_natDegree_le nodes d weights) h_d_even
  obtain ⟨n_half, h_n_half⟩ := h_n_odd
  obtain ⟨count_half, h_count_half⟩ := h_count_even
  omega

theorem size_two_nonsingular {d : ℕ} (h_d : 0 < d) (nodes : Fin 2 → ℝ)
    (h_nodes : Function.Injective nodes) :
    (diffPowMatrix nodes d).det ≠ 0 := by
  rw [Matrix.det_fin_two]
  have h01 : nodes 0 - nodes 1 ≠ 0 := sub_ne_zero.mpr (h_nodes.ne (by decide))
  have h10 : nodes 1 - nodes 0 ≠ 0 := sub_ne_zero.mpr (h_nodes.ne (by decide))
  simp only [diffPowMatrix_apply]
  simp [h_d.ne', pow_ne_zero d h01, pow_ne_zero d h10]

/-- The derivative of the node polynomial at a node is the product of all other differences. -/
theorem nodePolynomial_derivative_eval {n : ℕ} (nodes : Fin n → ℝ) (i : Fin n) :
    (nodePolynomial nodes).derivative.eval (nodes i) =
      ∏ j ∈ (Finset.univ.erase i), (nodes i - nodes j) := by
  unfold nodePolynomial
  rw [Polynomial.derivative_prod_finset]
  rw [Polynomial.eval_finsetSum]
  rw [Finset.sum_eq_single i]
  · simp [Polynomial.eval_prod]
  · intro j _ hji
    have hi_mem : i ∈ Finset.univ.erase j := by simp [hji.symm]
    rw [Polynomial.eval_mul]
    have hzero :
        (∏ b ∈ Finset.univ.erase j, (X - C (nodes b) : ℝ[X])).eval (nodes i) = 0 := by
      rw [Polynomial.eval_prod]
      apply Finset.prod_eq_zero hi_mem
      simp
    simp [hzero]
  · simp

/-- At two adjacent ordered nodes, the derivatives of the node polynomial have opposite signs. -/
theorem nodePolynomial_derivative_adjacent_mul_neg {n : ℕ}
    (nodes : Fin n → ℝ) (h_nodes : StrictMono nodes)
    (i : Fin n) (hi : (i : ℕ) + 1 < n) :
    (nodePolynomial nodes).derivative.eval (nodes i) *
      (nodePolynomial nodes).derivative.eval (nodes ⟨(i : ℕ) + 1, hi⟩) < 0 := by
  let j : Fin n := ⟨(i : ℕ) + 1, hi⟩
  let s : Finset (Fin n) := (Finset.univ.erase i).erase j
  have hij : i ≠ j := by
    intro h
    have := congrArg Fin.val h
    simp [j] at this
  have hji : j ≠ i := hij.symm
  have hij_lt : i < j := by
    change (i : ℕ) < (i : ℕ) + 1
    omega
  have herase_i : Finset.univ.erase i = insert j s := by
    ext l
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_insert]
    simp only [s, Finset.mem_erase, Finset.mem_univ, and_true]
    by_cases hlj : l = j
    · subst l
      simp [hji]
    · simp [hlj]
  have herase_j : Finset.univ.erase j = insert i s := by
    ext l
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_insert]
    simp only [s, Finset.mem_erase, Finset.mem_univ, and_true]
    by_cases hli : l = i
    · subst l
      simp [hij]
    · simp [hli]
  have hj_not_mem : j ∉ s := by simp [s]
  have hi_not_mem : i ∉ s := by simp [s]
  rw [nodePolynomial_derivative_eval nodes i, nodePolynomial_derivative_eval nodes j]
  rw [herase_i, herase_j, Finset.prod_insert hj_not_mem, Finset.prod_insert hi_not_mem]
  have hpair : (nodes i - nodes j) * (nodes j - nodes i) < 0 := by
    have hn := h_nodes hij_lt
    nlinarith
  have hcommon : 0 < ∏ l ∈ s, (nodes i - nodes l) * (nodes j - nodes l) := by
    apply Finset.prod_pos
    intro l hl
    have hli : l ≠ i := by
      intro h
      subst l
      simp [s] at hl
    have hlj : l ≠ j := by
      intro h
      subst l
      simp [s] at hl
    rcases lt_or_gt_of_ne hli with hlt | hgt
    · have hni := h_nodes hlt
      have hnj := h_nodes (hlt.trans hij_lt)
      nlinarith
    · have hjl : j < l := by
        change (i : ℕ) + 1 < (l : ℕ)
        have hgt_val : (i : ℕ) < (l : ℕ) := hgt
        have hne_val : (l : ℕ) ≠ (i : ℕ) + 1 := by
          intro hval
          apply hlj
          apply Fin.ext
          exact hval
        omega
      have hni := h_nodes (hij_lt.trans hjl)
      have hnj := h_nodes hjl
      nlinarith
  have hcommon' :
      0 < (∏ l ∈ s, (nodes i - nodes l)) *
        (∏ l ∈ s, (nodes j - nodes l)) := by
    simpa only [Finset.prod_mul_distrib] using hcommon
  calc
    ((nodes i - nodes j) * ∏ x ∈ s, (nodes i - nodes x)) *
        ((nodes j - nodes i) * ∏ x ∈ s, (nodes j - nodes x)) =
      ((nodes i - nodes j) * (nodes j - nodes i)) *
        ((∏ x ∈ s, (nodes i - nodes x)) *
          ∏ x ∈ s, (nodes j - nodes x)) := by ring
    _ < 0 := mul_neg_of_neg_of_pos hpair hcommon'

/-- A nonzero real polynomial without real roots has the same nonzero sign everywhere. -/
theorem polynomial_eval_mul_pos_of_roots_eq_zero (p : ℝ[X]) (hp : p ≠ 0)
    (hroots : p.roots = 0) (x y : ℝ) : 0 < p.eval x * p.eval y := by
  have heval_ne (z : ℝ) : p.eval z ≠ 0 := by
    intro hz
    have hmem : z ∈ p.roots := by
      rw [Polynomial.mem_roots hp, Polynomial.IsRoot.def]
      exact hz
    rw [hroots] at hmem
    simp at hmem
  rcases lt_or_gt_of_ne (heval_ne x) with hx | hx
  · rcases lt_or_gt_of_ne (heval_ne y) with hy | hy
    · exact mul_pos_of_neg_of_neg hx hy
    · obtain ⟨z, hz⟩ := intermediate_value_univ₂ p.continuous_aeval continuous_const
          hx.le hy.le
      exact ((heval_ne z) hz).elim
  · rcases lt_or_gt_of_ne (heval_ne y) with hy | hy
    · obtain ⟨z, hz⟩ := intermediate_value_univ₂ p.continuous_aeval continuous_const
          hy.le hx.le
      exact ((heval_ne z) hz).elim
    · exact mul_pos hx hy

/-- Evaluation formula for the derivative of a shifted-power sum. -/
theorem powerSumPolynomial_derivative_eval {n d : ℕ}
    (nodes weights : Fin n → ℝ) (x : ℝ) :
    (powerSumPolynomial nodes d weights).derivative.eval x =
      ∑ j, (d : ℝ) * weights j * (x - nodes j) ^ (d - 1) := by
  unfold powerSumPolynomial
  rw [show (∑ i, weights i • (X - C (nodes i)) ^ d) =
      ∑ i ∈ (Finset.univ : Finset (Fin n)), weights i • (X - C (nodes i)) ^ d by rfl]
  rw [Polynomial.derivative_sum, Polynomial.eval_finsetSum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Polynomial.derivative_smul, Polynomial.derivative_X_sub_C_pow,
    Polynomial.eval_smul, Polynomial.eval_mul]
  simp
  ring

/-- Polar differentiation at the first node deletes its summand and produces the adjacent
odd-exponent skew matrix. -/
theorem polarDerivative_bridge {m d : ℕ} (h_d : 0 < d)
    (nodes weights : Fin (m + 1) → ℝ)
    (h_kernel : diffPowMatrix nodes d *ᵥ weights = 0) :
    diffPowMatrix (fun j : Fin m ↦ nodes j.succ) (d - 1) *ᵥ
        (fun j : Fin m ↦ (d : ℝ) * weights j.succ * (nodes 0 - nodes j.succ)) =
      fun i : Fin m ↦ (nodes 0 - nodes i.succ) *
        (powerSumPolynomial nodes d weights).derivative.eval (nodes i.succ) := by
  funext i
  have hrow := congrFun h_kernel i.succ
  simp only [Matrix.mulVec, dotProduct, diffPowMatrix_apply, Pi.zero_apply] at hrow ⊢
  rw [powerSumPolynomial_derivative_eval]
  let fullTerm : Fin (m + 1) → ℝ := fun j ↦
    (d : ℝ) * weights j * (nodes i.succ - nodes j) ^ (d - 1) * (nodes 0 - nodes j)
  have hhead : fullTerm 0 = 0 := by simp [fullTerm]
  have hfull : (∑ j : Fin m, fullTerm j.succ) = ∑ j : Fin (m + 1), fullTerm j := by
    rw [Fin.sum_univ_succ, hhead, zero_add]
  calc
    (∑ j : Fin m, (nodes i.succ - nodes j.succ) ^ (d - 1) *
        ((d : ℝ) * weights j.succ * (nodes 0 - nodes j.succ))) =
        ∑ j : Fin m, fullTerm j.succ := by
          apply Finset.sum_congr rfl
          intro j _
          simp [fullTerm]
          ring
    _ = ∑ j : Fin (m + 1), fullTerm j := hfull
    _ = ∑ j : Fin (m + 1),
        ((nodes 0 - nodes i.succ) *
            ((d : ℝ) * weights j * (nodes i.succ - nodes j) ^ (d - 1)) +
          (d : ℝ) * (weights j * (nodes i.succ - nodes j) ^ d)) := by
          apply Finset.sum_congr rfl
          intro j _
          have hpow : (nodes i.succ - nodes j) ^ (d - 1) *
              (nodes i.succ - nodes j) = (nodes i.succ - nodes j) ^ d := by
            rw [← pow_succ]
            congr 1
            omega
          dsimp [fullTerm]
          rw [show nodes 0 - nodes j =
            (nodes 0 - nodes i.succ) + (nodes i.succ - nodes j) by ring]
          rw [mul_add]
          calc
            (d : ℝ) * weights j * (nodes i.succ - nodes j) ^ (d - 1) *
                (nodes 0 - nodes i.succ) +
              (d : ℝ) * weights j * (nodes i.succ - nodes j) ^ (d - 1) *
                (nodes i.succ - nodes j) =
              (nodes 0 - nodes i.succ) *
                  ((d : ℝ) * weights j * (nodes i.succ - nodes j) ^ (d - 1)) +
                (d : ℝ) * weights j *
                  ((nodes i.succ - nodes j) ^ (d - 1) *
                    (nodes i.succ - nodes j)) := by ring
            _ = _ := by rw [hpow]; ring
    _ = (nodes 0 - nodes i.succ) *
          (∑ j : Fin (m + 1), (d : ℝ) * weights j *
            (nodes i.succ - nodes j) ^ (d - 1)) +
        (d : ℝ) * (∑ j : Fin (m + 1), weights j *
          (nodes i.succ - nodes j) ^ d) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ = (nodes 0 - nodes i.succ) *
          (∑ j : Fin (m + 1), (d : ℝ) * weights j *
            (nodes i.succ - nodes j) ^ (d - 1)) := by
          rw [show (∑ j : Fin (m + 1), weights j *
            (nodes i.succ - nodes j) ^ d) = 0 by simpa [mul_comm] using hrow]
          ring

/-- Two nonzero alternating vectors have a nonzero dot product: all pointwise products have
the same sign. -/
theorem dotProduct_ne_zero_of_strictlyAlternating_succ {m : ℕ}
    (u v : Fin (m + 1) → ℝ) (hu : StrictlyAlternating u) (hv : StrictlyAlternating v)
    (hu0 : u 0 ≠ 0) (hv0 : v 0 ≠ 0) : u ⬝ᵥ v ≠ 0 := by
  let pointwise : Fin (m + 1) → ℝ := fun i ↦ u i * v i
  have h_adj (i : Fin m) : 0 < pointwise i.castSucc * pointwise i.succ := by
    have hi : (i : ℕ) + 1 < m + 1 := by omega
    have hui := hu i.castSucc hi
    have hvi := hv i.castSucc hi
    have hmul : 0 < (u i.castSucc * u i.succ) * (v i.castSucc * v i.succ) :=
      mul_pos_of_neg_of_neg hui hvi
    dsimp [pointwise]
    nlinarith
  have hp0 : pointwise 0 ≠ 0 := mul_ne_zero hu0 hv0
  rcases lt_or_gt_of_ne hp0 with hp0_neg | hp0_pos
  · have hp_neg (i : Fin (m + 1)) : pointwise i < 0 := by
      induction i using Fin.induction with
      | zero => exact hp0_neg
      | succ i ih =>
          rcases (mul_pos_iff.mp (h_adj i)) with hpos | hneg
          · exact ((not_lt_of_ge hpos.1.le) ih).elim
          · exact hneg.2
    have hsum : (∑ i : Fin (m + 1), pointwise i) < 0 :=
      Finset.sum_neg (fun i _ ↦ hp_neg i) Finset.univ_nonempty
    simpa [dotProduct, pointwise] using ne_of_lt hsum
  · have hp_pos (i : Fin (m + 1)) : 0 < pointwise i := by
      induction i using Fin.induction with
      | zero => exact hp0_pos
      | succ i ih =>
          rcases (mul_pos_iff.mp (h_adj i)) with hpos | hneg
          · exact hpos.2
          · exact ((not_lt_of_ge ih.le) hneg.1).elim
    have hsum : 0 < ∑ i : Fin (m + 1), pointwise i :=
      Finset.sum_pos (fun i _ ↦ hp_pos i) Finset.univ_nonempty
    simpa [dotProduct, pointwise] using ne_of_gt hsum

theorem dotProduct_ne_zero_of_strictlyAlternating {m : ℕ} (h_m : 0 < m)
    (u v : Fin m → ℝ) (hu : StrictlyAlternating u) (hv : StrictlyAlternating v)
    (hu0 : u ⟨0, h_m⟩ ≠ 0) (hv0 : v ⟨0, h_m⟩ ≠ 0) : u ⬝ᵥ v ≠ 0 := by
  cases m with
  | zero => omega
  | succ m =>
      exact dotProduct_ne_zero_of_strictlyAlternating_succ u v hu hv hu0 hv0

/-- A skew-symmetric real matrix of odd size has zero determinant. -/
theorem odd_skew_det_eq_zero {m : ℕ} (h_m_odd : Odd m)
    (S : Matrix (Fin m) (Fin m) ℝ) (hS : Sᵀ = -S) : S.det = 0 := by
  have h := congrArg Matrix.det hS
  rw [Matrix.det_transpose, Matrix.det_neg] at h
  simp only [Fintype.card_fin, h_m_odd.neg_one_pow, neg_one_mul] at h
  linarith

/-- The even-size/even-exponent case for strictly ordered nodes. -/
theorem evenExponent_evenSize_nonsingular_ordered {m d : ℕ} (h_size : 4 ≤ m + 1)
    (h_n_even : Even (m + 1)) (h_d_even : Even d) (h_range : m ≤ d)
    (nodes : Fin (m + 1) → ℝ) (h_nodes : StrictMono nodes) :
    (diffPowMatrix nodes d).det ≠ 0 := by
  classical
  have h_n_two : 2 ≤ m + 1 := by omega
  have h_d_pos : 0 < d := by omega
  have h_d_ge : m + 1 ≤ d := by
    obtain ⟨a, ha⟩ := h_n_even
    obtain ⟨b, hb⟩ := h_d_even
    omega
  have h_projective_size : m + 1 ≤ d + 1 := by omega
  have h_m_three : 3 ≤ m := by omega
  have h_m_odd : Odd m := by
    obtain ⟨a, ha⟩ := h_n_even
    refine ⟨a - 1, ?_⟩
    omega
  have h_e_odd : Odd (d - 1) := by
    obtain ⟨b, hb⟩ := h_d_even
    refine ⟨b - 1, ?_⟩
    omega
  have h_reduced_range : m ≤ d - 1 := by omega
  intro h_det
  obtain ⟨weights, h_weights, h_kernel⟩ :=
    (Matrix.exists_mulVec_eq_zero_iff (M := diffPowMatrix nodes d)).mpr h_det
  let p := powerSumPolynomial nodes d weights
  let q := nodePolynomial nodes
  let support : Finset (Fin (m + 1)) := Finset.univ.filter fun i ↦ weights i ≠ 0
  have hp_nonzero : p ≠ 0 :=
    powerSumPolynomial_ne_zero nodes h_nodes.injective h_projective_size weights h_weights
  have h_lower : m + 1 ≤ projectiveRootCount d p :=
    projectiveRootCount_powerSum_ge_nodes nodes weights h_nodes.injective
      h_projective_size h_weights h_kernel
  have h_support_two : 2 ≤ support.card := by
    exact two_le_nonzeroSupport_of_mulVec_eq_zero h_n_two nodes h_nodes.injective
      weights h_weights h_kernel
  have h_upper : projectiveRootCount d p ≤ support.card := by
    exact projectiveRootCount_powerSum_le_support nodes weights h_nodes.injective
      h_projective_size h_support_two
  have h_support_le : support.card ≤ m + 1 := by
    exact (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (by simp)
  have h_count : projectiveRootCount d p = m + 1 := by omega
  have hq_nonzero : q ≠ 0 := (nodePolynomial_monic nodes).ne_zero
  have h_dvd : q ∣ p :=
    nodePolynomial_dvd_powerSum_of_mulVec_eq_zero nodes weights h_nodes.injective h_kernel
  obtain ⟨rootless, h_factor⟩ := h_dvd
  have hrootless_nonzero : rootless ≠ 0 := by
    intro hz
    apply hp_nonzero
    simp [h_factor, hz]
  have h_roots_card : p.roots.card = m + 1 + rootless.roots.card := by
    rw [h_factor, Polynomial.roots_mul (mul_ne_zero hq_nonzero hrootless_nonzero),
      Multiset.card_add]
    simp [q]
  have hp_degree_le : p.natDegree ≤ d := powerSumPolynomial_natDegree_le nodes d weights
  have hp_degree : p.natDegree = d := by
    unfold projectiveRootCount at h_count
    omega
  have hp_roots_card : p.roots.card = m + 1 := by
    unfold projectiveRootCount at h_count
    omega
  have hrootless_roots : rootless.roots = 0 := by
    apply Multiset.card_eq_zero.mp
    omega
  have hp_derivative_at (i : Fin (m + 1)) :
      p.derivative.eval (nodes i) =
        q.derivative.eval (nodes i) * rootless.eval (nodes i) := by
    have hq_eval : q.eval (nodes i) = 0 := by
      dsimp [q, nodePolynomial]
      rw [Polynomial.eval_prod]
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp
    rw [h_factor, Polynomial.derivative_mul, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_mul, hq_eval]
    ring
  have hp_derivative_alt : StrictlyAlternating (fun i ↦ p.derivative.eval (nodes i)) := by
    intro i hi
    let j : Fin (m + 1) := ⟨(i : ℕ) + 1, hi⟩
    have hq_pair : q.derivative.eval (nodes i) * q.derivative.eval (nodes j) < 0 := by
      simpa [q, j] using nodePolynomial_derivative_adjacent_mul_neg nodes h_nodes i hi
    have hh_pair : 0 < rootless.eval (nodes i) * rootless.eval (nodes j) :=
      polynomial_eval_mul_pos_of_roots_eq_zero rootless hrootless_nonzero
        hrootless_roots _ _
    change p.derivative.eval (nodes i) * p.derivative.eval (nodes j) < 0
    rw [hp_derivative_at i, hp_derivative_at j]
    calc
      (q.derivative.eval (nodes i) * rootless.eval (nodes i)) *
          (q.derivative.eval (nodes j) * rootless.eval (nodes j)) =
        (q.derivative.eval (nodes i) * q.derivative.eval (nodes j)) *
          (rootless.eval (nodes i) * rootless.eval (nodes j)) := by ring
      _ < 0 := mul_neg_of_neg_of_pos hq_pair hh_pair
  let reducedNodes : Fin m → ℝ := fun i ↦ nodes i.succ
  let polarWeights : Fin m → ℝ := fun j ↦
    (d : ℝ) * weights j.succ * (nodes 0 - nodes j.succ)
  let polarValues : Fin m → ℝ := fun i ↦
    (nodes 0 - nodes i.succ) * p.derivative.eval (nodes i.succ)
  have h_reduced_nodes : StrictMono reducedNodes := by
    intro a b hab
    apply h_nodes
    exact Fin.succ_lt_succ_iff.mpr hab
  have h_polar_alt : StrictlyAlternating polarValues := by
    intro i hi
    let j : Fin m := ⟨(i : ℕ) + 1, hi⟩
    have hfull : (i.succ : ℕ) + 1 < m + 1 := by
      change (i : ℕ) + 1 + 1 < m + 1
      omega
    have hp_pair : p.derivative.eval (nodes i.succ) *
        p.derivative.eval (nodes j.succ) < 0 := by
      simpa [j] using hp_derivative_alt i.succ hfull
    have hzero_i : nodes 0 - nodes i.succ < 0 := by
      have := h_nodes (Fin.succ_pos i)
      linarith
    have hzero_j : nodes 0 - nodes j.succ < 0 := by
      have := h_nodes (Fin.succ_pos j)
      linarith
    have hfactor_pair : 0 < (nodes 0 - nodes i.succ) *
        (nodes 0 - nodes j.succ) := mul_pos_of_neg_of_neg hzero_i hzero_j
    change polarValues i * polarValues j < 0
    dsimp [polarValues]
    calc
      ((nodes 0 - nodes i.succ) * p.derivative.eval (nodes i.succ)) *
          ((nodes 0 - nodes j.succ) * p.derivative.eval (nodes j.succ)) =
        ((nodes 0 - nodes i.succ) * (nodes 0 - nodes j.succ)) *
          (p.derivative.eval (nodes i.succ) *
            p.derivative.eval (nodes j.succ)) := by ring
      _ < 0 := mul_neg_of_pos_of_neg hfactor_pair hp_pair
  let S := diffPowMatrix reducedNodes (d - 1)
  have hS_skew : Sᵀ = -S :=
    diffPowMatrix_transpose_eq_neg_of_odd reducedNodes h_e_odd
  have hS_det : S.det = 0 := odd_skew_det_eq_zero h_m_odd S hS_skew
  obtain ⟨z, hz_ne, hz_kernel⟩ :=
    (Matrix.exists_mulVec_eq_zero_iff (M := S)).mpr hS_det
  have hz_alt : StrictlyAlternating z := by
    exact oddSize_skew_kernel_strictlyAlternating h_m_three h_m_odd h_e_odd
      h_reduced_range reducedNodes h_reduced_nodes z hz_ne hz_kernel
  have h_bridge : S *ᵥ polarWeights = polarValues :=
    polarDerivative_bridge h_d_pos nodes weights h_kernel
  have hz_vecMul : Matrix.vecMul z S = 0 := by
    calc
      Matrix.vecMul z S = Sᵀ *ᵥ z := by
        simpa using (Matrix.vecMul_transpose Sᵀ z)
      _ = (-S) *ᵥ z := by rw [hS_skew]
      _ = 0 := by rw [Matrix.neg_mulVec, hz_kernel]; simp
  have h_dot_zero : z ⬝ᵥ polarValues = 0 := by
    rw [← h_bridge, Matrix.dotProduct_mulVec, hz_vecMul]
    simp
  let i0 : Fin m := ⟨0, by omega⟩
  have hz0 : z i0 ≠ 0 := by
    have hi0 : (i0 : ℕ) + 1 < m := by
      change 0 + 1 < m
      omega
    have hzpair := hz_alt i0 hi0
    intro hzero
    rw [hzero, zero_mul] at hzpair
    exact (lt_irrefl 0) hzpair
  have hpv0 : polarValues i0 ≠ 0 := by
    have hi0 : (i0 : ℕ) + 1 < m := by
      change 0 + 1 < m
      omega
    have hvpair := h_polar_alt i0 hi0
    intro hzero
    rw [hzero, zero_mul] at hvpair
    exact (lt_irrefl 0) hvpair
  exact (dotProduct_ne_zero_of_strictlyAlternating (by omega) z polarValues hz_alt
    h_polar_alt hz0 hpv0) h_dot_zero

/-- Colombo's nonsingularity theorem in the remaining even-size/even-exponent branch. -/
theorem evenExponent_evenSize_nonsingular {n d : ℕ} (h_n : 2 ≤ n)
    (h_n_even : Even n) (h_d_even : Even d) (h_range : n - 1 ≤ d)
    (nodes : Fin n → ℝ) (h_nodes : Function.Injective nodes) :
    (diffPowMatrix nodes d).det ≠ 0 := by
  by_cases h_two : n = 2
  · subst n
    exact size_two_nonsingular (by omega) nodes h_nodes
  have h_four : 4 ≤ n := by
    obtain ⟨k, hk⟩ := h_n_even
    omega
  cases n with
  | zero => omega
  | succ m =>
      let σ : Equiv.Perm (Fin (m + 1)) := Tuple.sort nodes
      let sortedNodes : Fin (m + 1) → ℝ := nodes ∘ σ
      have h_sorted_mono : Monotone sortedNodes := Tuple.monotone_sort nodes
      have h_sorted_injective : Function.Injective sortedNodes := h_nodes.comp σ.injective
      have h_sorted_strict : StrictMono sortedNodes :=
        h_sorted_mono.strictMono_of_injective h_sorted_injective
      have h_ordered : (diffPowMatrix sortedNodes d).det ≠ 0 :=
        evenExponent_evenSize_nonsingular_ordered h_four h_n_even h_d_even
          (by simpa using h_range) sortedNodes h_sorted_strict
      have hmatrix : diffPowMatrix sortedNodes d =
          Matrix.reindex σ.symm σ.symm (diffPowMatrix nodes d) := by
        rfl
      intro hdet
      apply h_ordered
      rw [hmatrix, Matrix.det_reindex_self, hdet]

end Colombo1928
