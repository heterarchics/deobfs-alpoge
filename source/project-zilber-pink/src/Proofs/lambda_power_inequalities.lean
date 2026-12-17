module

public import Proofs.probabilistic_independence_bounds_9

namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds (product_dimension_structure good_filter lam_pow_a_le_j_eventually eventually_c_le_J sc_growth_condition_eventually aeval_bind1_substitution_eq)
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds (eventually_c_le_lam)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.Sc
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.Sc (t sc_inv_lam_pow_c)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.Sc
namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open Filter
open scoped NNReal
noncomputable section
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.matrix_reduction_relation
open _root_.entropy_decomposition_determinant _root_.entropy_decomposition_determinant.probabilistic_independence_bounds

theorem nat_cast_eq {s : Sc} (h : 0 ≤ s.lam) (c : ℕ) : (s.coefficient_true_branch c : ℝ) = s.sc_inv_lam_pow_c c :=
  Real.coe_toNNReal _ (pow_nonneg (inv_nonneg.2 h) c)

theorem lambda_power_shift_identity {s : Sc} (h : 0 < s.lam) (a b : ℕ) :
    s.sc_inv_lam_pow_c (a + b) * s.lam ^ b = s.sc_inv_lam_pow_c a := by
  rw [Sc.sc_inv_lam_pow_c, Sc.sc_inv_lam_pow_c, pow_add, mul_assoc, ← mul_pow, inv_mul_cancel₀ h.ne', one_pow, mul_one]

theorem bound_by_lam {s : Sc} (h : 0 ≤ s.lam) (ht : 1 ≤ s.t) :
    (epsilon_bound_v2 s.inv_sq s.lam : ℝ) ≤ 2 * s.lam := by
  have e : s.inv_sq ≤ 1 := pow_le_one₀ (inv_nonneg.2 (by unfold Sc.t at ht; linarith))
    (inv_le_one_of_one_le₀ ht)
  rw [epsilon_bound_v2, Real.coe_toNNReal', hi_expand]
  exact max_le (by nlinarith) (by linarith)

theorem power_ordering_eventually {C₀ : ℕ} (h₀ : 10 ≤ C₀) :
    ∀ᶠ s : Sc in good_filter, ∀ r : ℕ, (r : ℝ) * s.coefficient_true_branch 16 ≤ s.lam ^ 4 →
      (r : ℝ) ≤ s.lam ^ 20 ∧ Real.log (2 * (s.sc_J_pow_floor C₀ + 1) * (2 * r)) ≤ s.lam ∧
      80 * (r : ℝ) ^ 3 ≤ s.sc_J_pow_floor C₀ + 1 ∧
      ∀ p : product_dimension_structure C₀ s.J, 16 * s.lam ^ 52 ≤ (p.1 : ℕ) ∧
        4 * (p.1 : ℕ) ≤ s.sc_J_pow_floor C₀ + 1 := by
  filter_upwards [eventually_c_le_lam 1, eventually_c_le_J 8, sc_growth_condition_eventually 60, lam_pow_a_le_j_eventually 80 60, lam_pow_a_le_j_eventually 16 52,
    aeval_bind1_substitution_eq (3 * C₀ + 2) 1] with s hl left_kernel_of_one_minus_eps hA h80 pow_k_eq_16 nonvanishing_log_representation r hr
  have lp : 0 < s.lam := one_pos.trans_le hl
  have e : s.sc_inv_lam_pow_c 16 * s.lam ^ 16 = 1 := lambda_power_shift_identity lp 0 16
  rw [nat_cast_eq lp.le] at hr
  have cube_bound_k : (r : ℝ) ≤ s.lam ^ 20 := by
    have := mul_le_mul_of_nonneg_right hr (pow_nonneg lp.le 16)
    rwa [mul_assoc, e, mul_one, ← pow_add] at this
  have h_growth_bound_5 : s.lam ^ 20 ≤ s.J := (pow_le_pow_right₀ hl (by norm_num)).trans hA.2.2
  have galois_invariance_of_dense_set : s.J ≤ s.J ^ C₀ := le_self_pow₀ (by linarith) (by omega)
  have strip_domain_existence : s.J ^ C₀ * 8 ≤ s.J ^ (3 * C₀) := by
    rw [show 3 * C₀ = C₀ + 2 * C₀ by ring, pow_add]
    exact mul_le_mul_of_nonneg_left (left_kernel_of_one_minus_eps.trans (le_self_pow₀ (by linarith) (by omega)))
      (by positivity)
  have S1 : (s.sc_J_pow_floor C₀ : ℝ) ≤ s.J ^ (3 * C₀) := Nat.floor_le (by positivity)
  have extended_structure_polynomial_ring_hom_triangulation : s.J ^ (3 * C₀) < s.sc_J_pow_floor C₀ + 1 := Nat.lt_floor_add_one _
  refine ⟨cube_bound_k, ?_, ?_, fun p => ⟨by linarith [p.2.1], ?_⟩⟩
  · rcases r.eq_zero_or_pos with rfl | ad_scaling_real_extended
    · simpa using lp.le
    have x : 2 * ((s.sc_J_pow_floor C₀ : ℝ) + 1) * (2 * r) ≤ s.J ^ (3 * C₀ + 2) := by
      have schwarz_form_and_metric_smoothness : 0 ≤ s.J ^ (3 * C₀) := by positivity
      rw [pow_add, pow_two]
      calc _ ≤ 2 * (2 * s.J ^ (3 * C₀)) * (2 * s.J) := by gcongr <;> linarith
        _ ≤ _ := by
          nlinarith [mul_nonneg (mul_nonneg schwarz_form_and_metric_smoothness (by linarith : (0 : ℝ) ≤ s.J)) (sub_nonneg.2 left_kernel_of_one_minus_eps)]
    refine (Real.log_le_log (by positivity) x).trans ?_
    rw [Real.log_pow]; push_cast; simpa [Sc.t] using nonvanishing_log_representation
  · nlinarith [pow_le_pow_left₀ r.cast_nonneg cube_bound_k 3]
  · refine Nat.le_succ_of_le (Nat.le_floor ?_)
    push_cast; linarith [p.2.2]

end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.matrix_reduction_relation
