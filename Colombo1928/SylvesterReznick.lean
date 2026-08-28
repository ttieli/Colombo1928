import Colombo1928.ProjectiveRoots
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Analysis.Calculus.LocalExtr.Polynomial
import Mathlib.FieldTheory.Separable

/-!
# The Sylvester--Reznick projective root bound

This file develops the root-count infrastructure required to prove the special form of
Sylvester's theorem used by Colombo's odd branch.  In particular, it treats roots at infinity
as genuine roots and proves invariance under reversal without introducing an axiom.
-/

noncomputable section

open Polynomial

namespace Colombo1928

/-- Exact degree of a padded coefficient reversal. -/
theorem natDegree_reflect_eq_of_ne_zero (p : ℝ[X]) (d : ℕ) (h_nonzero : p ≠ 0)
    (h_degree : p.natDegree ≤ d) :
    (p.reflect d).natDegree = d - p.natTrailingDegree := by
  apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro k h_k
    rw [Polynomial.coeff_reflect]
    by_cases h_kd : k ≤ d
    · rw [Polynomial.revAt_le h_kd]
      apply Polynomial.coeff_eq_zero_of_lt_natTrailingDegree
      omega
    · rw [Polynomial.revAt_eq_self_of_lt (lt_of_not_ge h_kd)]
      apply Polynomial.coeff_eq_zero_of_natDegree_lt
      omega
  · rw [Polynomial.coeff_reflect, Polynomial.revAt_le (Nat.sub_le _ _)]
    have h_trailing_le : p.natTrailingDegree ≤ d :=
      p.natTrailingDegree_le_natDegree.trans h_degree
    rw [Nat.sub_sub_self h_trailing_le]
    exact Polynomial.coeff_natTrailingDegree_ne_zero.mpr h_nonzero

/-- Padded reversal is ordinary reversal followed by the required zero padding. -/
theorem reflect_eq_reverse_mul_X_pow (p : ℝ[X]) (d : ℕ) (h_degree : p.natDegree ≤ d) :
    p.reflect d = p.reverse * X ^ (d - p.natDegree) := by
  have h_add : p.natDegree + (d - p.natDegree) = d := Nat.add_sub_of_le h_degree
  calc
    p.reflect d = p.reflect (p.natDegree + (d - p.natDegree)) := by rw [h_add]
    _ = (p * 1).reflect (p.natDegree + (d - p.natDegree)) := by rw [mul_one]
    _ = p.reflect p.natDegree * (1 : ℝ[X]).reflect (d - p.natDegree) := by
      rw [Polynomial.reflect_mul p 1 le_rfl (by simp)]
    _ = p.reverse * X ^ (d - p.natDegree) := by simp [Polynomial.reverse]

/-- Reversal cannot create a real root when the original nonzero polynomial has none. -/
theorem roots_reverse_eq_zero_of_roots_eq_zero (p : ℝ[X]) (h_nonzero : p ≠ 0)
    (h_roots : p.roots = 0) :
    p.reverse.roots = 0 := by
  classical
  apply (Polynomial.roots_eq_zero_iff_isRoot_eq_bot
    (Polynomial.reverse_eq_zero.not.mpr h_nonzero)).mpr
  ext x
  simp only [Pi.bot_apply, Prop.bot_eq_false, iff_false]
  intro h_root
  by_cases h_x : x = 0
  · subst x
    have h_eval : p.reverse.eval 0 = 0 := h_root
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_zero_reverse] at h_eval
    exact (Polynomial.leadingCoeff_ne_zero.mpr h_nonzero) h_eval
  · letI : Invertible (x⁻¹) := invertibleOfNonzero (inv_ne_zero h_x)
    have h_reflect := Polynomial.eval₂_reflect_eq_zero_iff
      (RingHom.id ℝ) (x⁻¹) p.natDegree p le_rfl
    have h_left :
        Polynomial.eval₂ (RingHom.id ℝ) (⅟(x⁻¹)) (p.reflect p.natDegree) = 0 := by
      simpa [Polynomial.reverse, invOf_eq_inv, h_x] using h_root
    have h_eval : p.eval (x⁻¹) = 0 := by
      simpa using h_reflect.mp h_left
    have h_mem : x⁻¹ ∈ p.roots := by
      rw [Polynomial.mem_roots h_nonzero, Polynomial.IsRoot.def]
      exact h_eval
    rw [h_roots] at h_mem
    simp at h_mem

theorem natTrailingDegree_eq_zero_of_roots_eq_zero (p : ℝ[X]) (h_roots : p.roots = 0) :
    p.natTrailingDegree = 0 := by
  classical
  rw [← Polynomial.rootMultiplicity_eq_natTrailingDegree', ← Polynomial.count_roots, h_roots]
  simp

theorem roots_reflect_card_of_roots_eq_zero (p : ℝ[X]) (d : ℕ) (h_nonzero : p ≠ 0)
    (h_degree : p.natDegree ≤ d) (h_roots : p.roots = 0) :
    (p.reflect d).roots.card = d - p.natDegree := by
  rw [reflect_eq_reverse_mul_X_pow p d h_degree]
  rw [Polynomial.roots_mul (mul_ne_zero
    (Polynomial.reverse_eq_zero.not.mpr h_nonzero) (pow_ne_zero _ Polynomial.X_ne_zero))]
  rw [Multiset.card_add, roots_reverse_eq_zero_of_roots_eq_zero p h_nonzero h_roots,
    Polynomial.roots_X_pow]
  simp

theorem projectiveRootCount_reflect_of_roots_eq_zero (p : ℝ[X]) (d : ℕ)
    (h_nonzero : p ≠ 0) (h_degree : p.natDegree ≤ d) (h_roots : p.roots = 0) :
    projectiveRootCount d (p.reflect d) = projectiveRootCount d p := by
  rw [projectiveRootCount, projectiveRootCount,
    roots_reflect_card_of_roots_eq_zero p d h_nonzero h_degree h_roots,
    natDegree_reflect_eq_of_ne_zero p d h_nonzero h_degree,
    natTrailingDegree_eq_zero_of_roots_eq_zero p h_roots, h_roots]
  simp

theorem projectiveRootCount_mul (d e : ℕ) (p q : ℝ[X]) (h_p_nonzero : p ≠ 0)
    (h_q_nonzero : q ≠ 0) (h_p_degree : p.natDegree ≤ d) (h_q_degree : q.natDegree ≤ e) :
    projectiveRootCount (d + e) (p * q) =
      projectiveRootCount d p + projectiveRootCount e q := by
  unfold projectiveRootCount
  rw [Polynomial.roots_mul (mul_ne_zero h_p_nonzero h_q_nonzero), Multiset.card_add,
    Polynomial.natDegree_mul h_p_nonzero h_q_nonzero]
  omega

theorem reflect_linearFactor (a : ℝ) :
    (X - C a : ℝ[X]).reflect 1 = C (-a) * X + 1 := by
  calc
    (X - C a : ℝ[X]).reflect 1 = (X + C (-a)).reflect 1 := by
      congr 1
      simp [sub_eq_add_neg]
    _ = X.reflect 1 + (C (-a)).reflect 1 := by rw [Polynomial.reflect_add]
    _ = C (-a) * X + 1 := by simp [add_comm]

theorem reflect_shiftedPower (d : ℕ) (a : ℝ) :
    ((X - C a : ℝ[X]) ^ d).reflect d = (C (-a) * X + 1) ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
      rw [pow_succ]
      rw [Polynomial.reflect_mul ((X - C a) ^ d) (X - C a)
        (by simp) (by simp)]
      rw [ih, reflect_linearFactor, pow_succ]

theorem projectiveRootCount_reflect_linearFactor (a : ℝ) :
    projectiveRootCount 1 ((X - C a).reflect 1) = 1 := by
  have h_factor_nonzero : (X - C a : ℝ[X]) ≠ 0 := Polynomial.X_sub_C_ne_zero a
  have h_factor_degree : (X - C a : ℝ[X]).natDegree ≤ 1 := by simp
  have h_reflect := reflect_linearFactor a
  by_cases h_a : a = 0
  · subst a
    simp [projectiveRootCount]
  · have h_neg_a : -a ≠ 0 := neg_ne_zero.mpr h_a
    have h_roots : ((X - C a : ℝ[X]).reflect 1).roots.card = 1 := by
      rw [h_reflect]
      change (C (-a) * X + C 1).roots.card = 1
      rw [Polynomial.roots_C_mul_X_add_C 1 h_neg_a]
      simp
    have h_trailing : (X - C a : ℝ[X]).natTrailingDegree = 0 := by
      rw [Polynomial.natTrailingDegree_eq_zero]
      right
      simp [h_a]
    have h_degree : ((X - C a : ℝ[X]).reflect 1).natDegree = 1 := by
      rw [natDegree_reflect_eq_of_ne_zero _ _ h_factor_nonzero h_factor_degree, h_trailing]
    unfold projectiveRootCount
    rw [h_roots, h_degree]

/-- Padded reversal preserves the total projective root count for a product of real linear
factors. -/
theorem projectiveRootCount_reflect_rootProduct (s : Multiset ℝ) :
    projectiveRootCount s.card
      (((s.map fun a ↦ X - C a).prod).reflect s.card) = s.card := by
  classical
  induction s using Multiset.induction_on with
  | empty => simp [projectiveRootCount]
  | @cons a s ih =>
      let r : ℝ[X] := (s.map fun b ↦ X - C b).prod
      have h_linear_nonzero : (X - C a : ℝ[X]) ≠ 0 := Polynomial.X_sub_C_ne_zero a
      have h_linear_degree : (X - C a : ℝ[X]).natDegree ≤ 1 := by simp
      have h_r_nonzero : r ≠ 0 := by
        simpa [r] using (Polynomial.monic_multisetProd_X_sub_C s).ne_zero
      have h_r_degree : r.natDegree ≤ s.card := by simp [r]
      have h_linear_reflect_nonzero : (X - C a : ℝ[X]).reflect 1 ≠ 0 :=
        Polynomial.reflect_eq_zero_iff.not.mpr h_linear_nonzero
      have h_r_reflect_nonzero : r.reflect s.card ≠ 0 :=
        Polynomial.reflect_eq_zero_iff.not.mpr h_r_nonzero
      have h_linear_reflect_degree : ((X - C a : ℝ[X]).reflect 1).natDegree ≤ 1 := by
        exact (Polynomial.natDegree_reflect_le (N := 1) (p := X - C a)).trans
          (max_le le_rfl h_linear_degree)
      have h_r_reflect_degree : (r.reflect s.card).natDegree ≤ s.card := by
        exact (Polynomial.natDegree_reflect_le (N := s.card) (p := r)).trans
          (max_le le_rfl h_r_degree)
      rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
      rw [show s.card + 1 = 1 + s.card by omega]
      rw [Polynomial.reflect_mul (X - C a) r (by simp) h_r_degree]
      rw [projectiveRootCount_mul 1 s.card _ _ h_linear_reflect_nonzero h_r_reflect_nonzero
        h_linear_reflect_degree h_r_reflect_degree]
      rw [projectiveRootCount_reflect_linearFactor]
      simpa [r] using ih

/-- Padded reversal preserves the number of real projective roots, including multiplicity. -/
theorem projectiveRootCount_reflect (p : ℝ[X]) (d : ℕ) (h_nonzero : p ≠ 0)
    (h_degree : p.natDegree ≤ d) :
    projectiveRootCount d (p.reflect d) = projectiveRootCount d p := by
  classical
  obtain ⟨q, h_factor, h_degree_sum, h_q_roots⟩ :=
    Polynomial.exists_prod_multiset_X_sub_C_mul p
  let r : ℝ[X] := (p.roots.map fun a ↦ X - C a).prod
  have h_r_nonzero : r ≠ 0 := by
    simpa [r] using (Polynomial.monic_multisetProd_X_sub_C p.roots).ne_zero
  have h_q_nonzero : q ≠ 0 := by
    intro hq
    apply h_nonzero
    simpa [r, hq] using h_factor.symm
  have h_roots_le_degree : p.roots.card ≤ p.natDegree := Polynomial.card_roots' p
  have h_roots_le_d : p.roots.card ≤ d := h_roots_le_degree.trans h_degree
  have h_r_degree : r.natDegree ≤ p.roots.card := by simp [r]
  have h_q_degree : q.natDegree ≤ d - p.roots.card := by omega
  have h_add : p.roots.card + (d - p.roots.card) = d := Nat.add_sub_of_le h_roots_le_d
  have h_reflect_factor :
      p.reflect d = r.reflect p.roots.card * q.reflect (d - p.roots.card) := by
    calc
      p.reflect d = (r * q).reflect d := congrArg (Polynomial.reflect d) h_factor.symm
      _ = (r * q).reflect (p.roots.card + (d - p.roots.card)) := by rw [h_add]
      _ = r.reflect p.roots.card * q.reflect (d - p.roots.card) :=
        Polynomial.reflect_mul r q h_r_degree h_q_degree
  have h_r_reflect_nonzero : r.reflect p.roots.card ≠ 0 :=
    Polynomial.reflect_eq_zero_iff.not.mpr h_r_nonzero
  have h_q_reflect_nonzero : q.reflect (d - p.roots.card) ≠ 0 :=
    Polynomial.reflect_eq_zero_iff.not.mpr h_q_nonzero
  have h_r_reflect_degree : (r.reflect p.roots.card).natDegree ≤ p.roots.card := by
    exact (Polynomial.natDegree_reflect_le (N := p.roots.card) (p := r)).trans
      (max_le le_rfl h_r_degree)
  have h_q_reflect_degree : (q.reflect (d - p.roots.card)).natDegree ≤
      d - p.roots.card := by
    exact (Polynomial.natDegree_reflect_le (N := d - p.roots.card) (p := q)).trans
      (max_le le_rfl h_q_degree)
  have h_count_mul := projectiveRootCount_mul p.roots.card (d - p.roots.card)
    (r.reflect p.roots.card) (q.reflect (d - p.roots.card))
    h_r_reflect_nonzero h_q_reflect_nonzero h_r_reflect_degree h_q_reflect_degree
  have h_count_mul' :
      projectiveRootCount d (r.reflect p.roots.card * q.reflect (d - p.roots.card)) =
        projectiveRootCount p.roots.card (r.reflect p.roots.card) +
          projectiveRootCount (d - p.roots.card) (q.reflect (d - p.roots.card)) := by
    exact (congrArg
      (fun degree ↦ projectiveRootCount degree
        (r.reflect p.roots.card * q.reflect (d - p.roots.card))) h_add.symm).trans h_count_mul
  rw [h_reflect_factor]
  rw [h_count_mul']
  rw [show r.reflect p.roots.card =
    ((p.roots.map fun a ↦ X - C a).prod).reflect p.roots.card by rfl]
  rw [projectiveRootCount_reflect_rootProduct]
  rw [projectiveRootCount_reflect_of_roots_eq_zero q (d - p.roots.card)
    h_q_nonzero h_q_degree h_q_roots]
  unfold projectiveRootCount
  rw [h_q_roots]
  simp
  omega

theorem projectiveRootCount_comp_X_add_C (p : ℝ[X]) (d : ℕ) (a : ℝ) :
    projectiveRootCount d (p.comp (X + C a)) = projectiveRootCount d p := by
  unfold projectiveRootCount
  have h_linear : (X + C a : ℝ[X]) = C 1 * X + C a := by simp
  rw [h_linear, Polynomial.roots_comp_C_mul_X_add_C p 1 a isUnit_one]
  rw [Polynomial.natDegree_comp]
  simp

theorem projectiveRootCount_smul (p : ℝ[X]) (d : ℕ) (a : ℝ) (h_a : a ≠ 0) :
    projectiveRootCount d (a • p) = projectiveRootCount d p := by
  unfold projectiveRootCount
  rw [Polynomial.roots_smul_nonzero p h_a, Polynomial.natDegree_smul]
  exact h_a

/-- Rolle's theorem with the root at infinity included in both degrees. -/
theorem projectiveRootCount_le_derivative_add_one (p : ℝ[X]) (d : ℕ)
    (h_degree_pos : 0 < p.natDegree) (h_degree : p.natDegree ≤ d) :
    projectiveRootCount d p ≤ projectiveRootCount (d - 1) p.derivative + 1 := by
  unfold projectiveRootCount
  have h_roots := Polynomial.card_roots_le_derivative p
  rw [Polynomial.natDegree_derivative]
  omega

/-- A nonzero real binomial `X^d - c` has at most two real roots, counted with multiplicity. -/
theorem card_roots_X_pow_sub_C_le_two {d : ℕ} (h_d : 0 < d) (c : ℝ) (h_c : c ≠ 0) :
    ((X : ℝ[X]) ^ d - C c).roots.card ≤ 2 := by
  classical
  let f : ℝ[X] := X ^ d - C c
  have h_f_nonzero : f ≠ 0 := Polynomial.X_pow_sub_C_ne_zero h_d c
  have h_d_cast : (d : ℝ) ≠ 0 := by exact_mod_cast h_d.ne'
  have h_nodup : f.roots.Nodup :=
    Polynomial.nodup_roots (Polynomial.separable_X_pow_sub_C c h_d_cast h_c)
  rw [← Multiset.toFinset_card_of_nodup h_nodup]
  by_cases h_empty : f.roots.toFinset = ∅
  · simp [h_empty]
  · obtain ⟨a, h_a⟩ := Finset.nonempty_iff_ne_empty.mpr h_empty
    have h_subset : f.roots.toFinset ⊆ {a, -a} := by
      intro x h_x
      have h_x_mem : x ∈ f.roots := Multiset.mem_toFinset.mp h_x
      have h_a_mem : a ∈ f.roots := Multiset.mem_toFinset.mp h_a
      have h_x_pow : x ^ d = c := by
        have := (Polynomial.mem_roots h_f_nonzero).mp h_x_mem
        have h_sub : x ^ d - c = 0 := by
          simpa [f, Polynomial.IsRoot.def] using this
        exact sub_eq_zero.mp h_sub
      have h_a_pow : a ^ d = c := by
        have := (Polynomial.mem_roots h_f_nonzero).mp h_a_mem
        have h_sub : a ^ d - c = 0 := by
          simpa [f, Polynomial.IsRoot.def] using this
        exact sub_eq_zero.mp h_sub
      rcases (pow_eq_pow_iff_of_ne_zero h_d.ne').mp (h_x_pow.trans h_a_pow.symm) with
        h_eq | h_neg
      · simp [h_eq]
      · simp [h_neg.1]
    apply (Finset.card_le_card h_subset).trans
    exact (Finset.card_insert_le a {-a}).trans_eq (by simp)

theorem projectiveRootCount_X_pow_sub_C_le_two {d : ℕ} (h_d : 0 < d)
    (c : ℝ) (h_c : c ≠ 0) :
    projectiveRootCount d ((X : ℝ[X]) ^ d - C c) ≤ 2 := by
  unfold projectiveRootCount
  rw [Polynomial.natDegree_X_pow_sub_C]
  simpa using card_roots_X_pow_sub_C_le_two h_d c h_c

theorem powerSumPolynomial_comp_X_add_C {r d : ℕ} (nodes weights : Fin r → ℝ) (a : ℝ) :
    (powerSumPolynomial nodes d weights).comp (X + C a) =
      powerSumPolynomial (fun i ↦ nodes i - a) d weights := by
  apply Polynomial.funext
  intro x
  rw [Polynomial.eval_comp, powerSumPolynomial_eval, powerSumPolynomial_eval]
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  ring

theorem reflect_powerSumPolynomial {r d : ℕ} (nodes weights : Fin r → ℝ) :
    (powerSumPolynomial nodes d weights).reflect d =
      ∑ i, weights i • (C (-nodes i) * X + 1) ^ d := by
  classical
  unfold powerSumPolynomial
  have h_sum (s : Finset (Fin r)) :
      (∑ i ∈ s, weights i • (X - C (nodes i)) ^ d).reflect d =
        ∑ i ∈ s, weights i • (C (-nodes i) * X + 1) ^ d := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s h_not_mem ih =>
        rw [Finset.sum_insert h_not_mem, Finset.sum_insert h_not_mem,
          Polynomial.reflect_add, ih]
        congr 1
        rw [Polynomial.smul_eq_C_mul, Polynomial.smul_eq_C_mul]
        rw [Polynomial.reflect_C_mul, reflect_shiftedPower]
  simpa using h_sum Finset.univ

theorem reflectedLinear_eq_scaled_shift (delta : ℝ) (h_delta : delta ≠ 0) :
    C (-delta) * X + 1 = C (-delta) * (X - C (delta⁻¹)) := by
  apply Polynomial.funext
  intro x
  simp
  field_simp [h_delta]
  ring

theorem derivative_reflectedPower (d : ℕ) (delta weight : ℝ) (h_delta : delta ≠ 0) :
    derivative (weight • (C (-delta) * X + 1) ^ d) =
      ((d : ℝ) * weight * (-delta) ^ d) • (X - C (delta⁻¹)) ^ (d - 1) := by
  have h_power : (C (-delta) * X + 1) ^ d =
      (-delta) ^ d • (X - C (delta⁻¹)) ^ d := by
    rw [reflectedLinear_eq_scaled_shift delta h_delta, mul_pow, ← Polynomial.C_pow,
      ← Polynomial.smul_eq_C_mul]
  rw [h_power, smul_smul, Polynomial.derivative_smul]
  rw [show (X - C (delta⁻¹) : ℝ[X]) = X + C (-delta⁻¹) by simp [sub_eq_add_neg]]
  rw [Polynomial.derivative_X_add_C_pow]
  simp [Polynomial.smul_eq_C_mul]
  ring

theorem derivative_reflect_translated_powerSum {m d : ℕ} (nodes weights : Fin (m + 1) → ℝ)
    (h_nodes : Function.Injective nodes) :
    derivative
      (((powerSumPolynomial nodes d weights).comp (X + C (nodes 0))).reflect d) =
      powerSumPolynomial
        (fun i : Fin m ↦ (nodes i.succ - nodes 0)⁻¹) (d - 1)
        (fun i : Fin m ↦ (d : ℝ) * weights i.succ * (-(nodes i.succ - nodes 0)) ^ d) := by
  rw [powerSumPolynomial_comp_X_add_C]
  rw [reflect_powerSumPolynomial]
  rw [Fin.sum_univ_succ]
  rw [Polynomial.derivative_add]
  have h_head : nodes 0 - nodes 0 = 0 := sub_self _
  simp only [h_head, neg_zero, map_zero, zero_mul, zero_add, one_pow,
    Polynomial.derivative_smul, Polynomial.derivative_one, smul_zero, zero_add]
  unfold powerSumPolynomial
  change derivative (∑ i : Fin m,
      weights i.succ • (C (-(nodes i.succ - nodes 0)) * X + 1) ^ d) = _
  rw [show (∑ i : Fin m, weights i.succ •
      (C (-(nodes i.succ - nodes 0)) * X + 1) ^ d) =
      ∑ i ∈ (Finset.univ : Finset (Fin m)), weights i.succ •
        (C (-(nodes i.succ - nodes 0)) * X + 1) ^ d by rfl]
  rw [Polynomial.derivative_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact derivative_reflectedPower d (nodes i.succ - nodes 0) (weights i.succ)
    (sub_ne_zero.mpr (h_nodes.ne (Fin.succ_ne_zero i)))

/-- The two-summand base case of the Sylvester--Reznick bound. -/
theorem sylvesterReznick_two (d : ℕ) (h_d : 0 < d) (nodes weights : Fin 2 → ℝ)
    (h_nodes : Function.Injective nodes) (h_weights : ∀ i, weights i ≠ 0) :
    projectiveRootCount d (powerSumPolynomial nodes d weights) ≤ 2 := by
  let a : ℝ := nodes 0
  let delta : ℝ := nodes 1 - nodes 0
  let shifted : Fin 2 → ℝ := fun i ↦ nodes i - a
  let pShift : ℝ[X] := powerSumPolynomial shifted d weights
  let g : ℝ[X] := pShift.reflect d
  let scale : ℝ := weights 1 * (-delta) ^ d
  let constant : ℝ := -(weights 0 / scale)
  have h_delta : delta ≠ 0 := by
    dsimp [delta]
    exact sub_ne_zero.mpr (h_nodes.ne (by decide))
  have h_scale : scale ≠ 0 :=
    mul_ne_zero (h_weights 1) (pow_ne_zero _ (neg_ne_zero.mpr h_delta))
  have h_constant : constant ≠ 0 := by
    simp [constant, div_ne_zero (h_weights 0) h_scale]
  have h_shifted_nodes : Function.Injective shifted := by
    intro i j hij
    apply h_nodes
    dsimp [shifted, a] at hij
    linarith
  have h_size : 2 ≤ d + 1 := by omega
  have h_pShift_nonzero : pShift ≠ 0 :=
    powerSumPolynomial_ne_zero shifted h_shifted_nodes h_size weights (fun h ↦ by
      have := congrFun h 0
      simpa using h_weights 0 this)
  have h_pShift_degree : pShift.natDegree ≤ d :=
    powerSumPolynomial_natDegree_le shifted d weights
  have h_translate :
      (powerSumPolynomial nodes d weights).comp (X + C a) = pShift := by
    simpa [pShift, shifted] using powerSumPolynomial_comp_X_add_C nodes weights a
  have h_g_formula :
      g = weights 0 • (1 : ℝ[X]) + scale • (X - C (delta⁻¹)) ^ d := by
    dsimp [g]
    rw [reflect_powerSumPolynomial]
    rw [Fin.sum_univ_two]
    have h_shift_zero : shifted 0 = 0 := by simp [shifted, a]
    have h_shift_one : shifted 1 = delta := by simp [shifted, a, delta]
    rw [h_shift_zero, h_shift_one]
    simp only [neg_zero, map_zero, zero_mul, zero_add, one_pow]
    have h_linear : C (-delta) * X + 1 = C (-delta) * (X - C (delta⁻¹)) := by
      apply Polynomial.funext
      intro x
      simp
      field_simp [h_delta]
      ring
    rw [h_linear, mul_pow]
    simp [Polynomial.smul_eq_C_mul, scale, mul_assoc]
  have h_normalized :
      scale⁻¹ • g.comp (X + C (delta⁻¹)) = X ^ d - C constant := by
    rw [h_g_formula]
    apply Polynomial.funext
    intro x
    simp [Polynomial.eval_smul, h_scale]
    field_simp [h_scale]
    simp [constant]
    field_simp [h_scale]
    ring
  have h_count_translate :
      projectiveRootCount d (powerSumPolynomial nodes d weights) =
        projectiveRootCount d pShift := by
    rw [← h_translate, projectiveRootCount_comp_X_add_C]
  have h_count_reflect : projectiveRootCount d g = projectiveRootCount d pShift := by
    exact projectiveRootCount_reflect pShift d h_pShift_nonzero h_pShift_degree
  have h_count_affine :
      projectiveRootCount d (scale⁻¹ • g.comp (X + C (delta⁻¹))) =
        projectiveRootCount d g := by
    rw [projectiveRootCount_smul _ _ _ (inv_ne_zero h_scale),
      projectiveRootCount_comp_X_add_C]
  calc
    projectiveRootCount d (powerSumPolynomial nodes d weights)
        = projectiveRootCount d pShift := h_count_translate
    _ = projectiveRootCount d g := h_count_reflect.symm
    _ = projectiveRootCount d (scale⁻¹ • g.comp (X + C (delta⁻¹))) := h_count_affine.symm
    _ = projectiveRootCount d (X ^ d - C constant) := by rw [h_normalized]
    _ ≤ 2 := projectiveRootCount_X_pow_sub_C_le_two h_d constant h_constant

/-- Sylvester--Reznick: an honest sum of `r ≥ 2` distinct real `d`th powers has at most
`r` real projective linear factors, counted with multiplicity. -/
theorem sylvesterReznick {r d : ℕ} (h_r : 2 ≤ r) (h_size : r ≤ d + 1)
    (nodes weights : Fin r → ℝ) (h_nodes : Function.Injective nodes)
    (h_weights : ∀ i, weights i ≠ 0) :
    projectiveRootCount d (powerSumPolynomial nodes d weights) ≤ r := by
  induction r using Nat.strong_induction_on generalizing d with
  | h r ih =>
      by_cases h_two : r = 2
      · subst r
        exact sylvesterReznick_two d (by omega) nodes weights h_nodes h_weights
      · have h_three : 3 ≤ r := by omega
        cases r with
        | zero => omega
        | succ m =>
            have h_m : 2 ≤ m := by omega
            have h_d : 0 < d := by omega
            let delta : Fin m → ℝ := fun i ↦ nodes i.succ - nodes 0
            let newNodes : Fin m → ℝ := fun i ↦ (delta i)⁻¹
            let newWeights : Fin m → ℝ :=
              fun i ↦ (d : ℝ) * weights i.succ * (-(delta i)) ^ d
            let p : ℝ[X] := powerSumPolynomial nodes d weights
            let translated : ℝ[X] := p.comp (X + C (nodes 0))
            let g : ℝ[X] := translated.reflect d
            let newP : ℝ[X] := powerSumPolynomial newNodes (d - 1) newWeights
            have h_delta (i : Fin m) : delta i ≠ 0 := by
              dsimp [delta]
              exact sub_ne_zero.mpr (h_nodes.ne (Fin.succ_ne_zero i))
            have h_newNodes : Function.Injective newNodes := by
              intro i j hij
              have h_delta_eq : delta i = delta j := inv_injective hij
              apply Fin.succ_injective
              apply h_nodes
              dsimp [delta] at h_delta_eq
              linarith
            have h_d_cast : (d : ℝ) ≠ 0 := by exact_mod_cast h_d.ne'
            have h_newWeights (i : Fin m) : newWeights i ≠ 0 := by
              exact mul_ne_zero (mul_ne_zero h_d_cast (h_weights i.succ))
                (pow_ne_zero _ (neg_ne_zero.mpr (h_delta i)))
            have h_new_size : m ≤ (d - 1) + 1 := by omega
            have h_newP_nonzero : newP ≠ 0 := by
              let i0 : Fin m := ⟨0, by omega⟩
              exact powerSumPolynomial_ne_zero newNodes h_newNodes h_new_size newWeights
                (fun hzero ↦ h_newWeights i0 (congrFun hzero i0))
            let shifted : Fin (m + 1) → ℝ := fun i ↦ nodes i - nodes 0
            have h_shifted : Function.Injective shifted := by
              intro i j hij
              apply h_nodes
              dsimp [shifted] at hij
              linarith
            have h_translated_eq : translated = powerSumPolynomial shifted d weights := by
              dsimp [translated, p]
              simpa [shifted] using powerSumPolynomial_comp_X_add_C nodes weights (nodes 0)
            have h_translated_nonzero : translated ≠ 0 := by
              rw [h_translated_eq]
              exact powerSumPolynomial_ne_zero shifted h_shifted h_size weights
                (fun hzero ↦ h_weights 0 (congrFun hzero 0))
            have h_translated_degree : translated.natDegree ≤ d := by
              rw [h_translated_eq]
              exact powerSumPolynomial_natDegree_le shifted d weights
            have h_g_nonzero : g ≠ 0 :=
              Polynomial.reflect_eq_zero_iff.not.mpr h_translated_nonzero
            have h_derivative : g.derivative = newP := by
              dsimp [g, translated, p, newP, newNodes, newWeights, delta]
              exact derivative_reflect_translated_powerSum nodes weights h_nodes
            have h_derivative_nonzero : g.derivative ≠ 0 := by
              rw [h_derivative]
              exact h_newP_nonzero
            have h_g_degree_pos : 0 < g.natDegree := by
              have h_ne : g.natDegree ≠ 0 := by
                intro hzero
                exact h_derivative_nonzero (Polynomial.derivative_eq_zero.mpr hzero)
              omega
            have h_g_degree : g.natDegree ≤ d := by
              exact (Polynomial.natDegree_reflect_le (N := d) (p := translated)).trans
                (max_le le_rfl h_translated_degree)
            have h_count_translate : projectiveRootCount d p = projectiveRootCount d translated := by
              dsimp [translated]
              exact (projectiveRootCount_comp_X_add_C p d (nodes 0)).symm
            have h_count_reflect : projectiveRootCount d g = projectiveRootCount d translated := by
              exact projectiveRootCount_reflect translated d h_translated_nonzero
                h_translated_degree
            have h_rolle : projectiveRootCount d g ≤
                projectiveRootCount (d - 1) g.derivative + 1 :=
              projectiveRootCount_le_derivative_add_one g d h_g_degree_pos h_g_degree
            have h_induction : projectiveRootCount (d - 1) newP ≤ m := by
              exact ih m (Nat.lt_succ_self m) h_m h_new_size newNodes newWeights h_newNodes
                h_newWeights
            calc
              projectiveRootCount d p = projectiveRootCount d translated := h_count_translate
              _ = projectiveRootCount d g := h_count_reflect.symm
              _ ≤ projectiveRootCount (d - 1) g.derivative + 1 := h_rolle
              _ = projectiveRootCount (d - 1) newP + 1 := by rw [h_derivative]
              _ ≤ m + 1 := Nat.add_le_add_right h_induction 1

/-- The degree not accounted for by real roots is even: a rootless real quotient cannot have
odd degree. -/
theorem even_natDegree_sub_card_roots (p : ℝ[X]) (h_nonzero : p ≠ 0) :
    Even (p.natDegree - p.roots.card) := by
  obtain ⟨q, h_factor, h_degree_sum, h_q_roots⟩ :=
    Polynomial.exists_prod_multiset_X_sub_C_mul p
  have h_q_nonzero : q ≠ 0 := by
    intro hq
    apply h_nonzero
    rw [← h_factor, hq, mul_zero]
  have h_q_even : Even q.natDegree := by
    rcases Nat.even_or_odd q.natDegree with h_even | h_odd
    · exact h_even
    · obtain ⟨x, h_root⟩ := exists_real_root_of_natDegree_odd q h_q_nonzero h_odd
      have h_mem : x ∈ q.roots := by
        rw [Polynomial.mem_roots h_q_nonzero, Polynomial.IsRoot.def]
        exact h_root
      rw [h_q_roots] at h_mem
      simp at h_mem
  have h_eq : p.natDegree - p.roots.card = q.natDegree := by omega
  simpa [h_eq] using h_q_even

/-- A real binary form of even total degree has an even number of real projective roots,
counted with multiplicity. -/
theorem even_projectiveRootCount_of_even_degree (p : ℝ[X]) (d : ℕ) (h_nonzero : p ≠ 0)
    (h_degree : p.natDegree ≤ d) (h_even : Even d) :
    Even (projectiveRootCount d p) := by
  have h_gap_even := even_natDegree_sub_card_roots p h_nonzero
  have h_roots_le : p.roots.card ≤ p.natDegree := Polynomial.card_roots' p
  have h_count_le : projectiveRootCount d p ≤ d := by
    unfold projectiveRootCount
    omega
  have h_gap_eq : d - projectiveRootCount d p = p.natDegree - p.roots.card := by
    unfold projectiveRootCount
    omega
  obtain ⟨d_half, h_d_half⟩ := h_even
  obtain ⟨gap_half, h_gap_half⟩ := h_gap_even
  refine ⟨d_half - gap_half, ?_⟩
  omega

end Colombo1928
