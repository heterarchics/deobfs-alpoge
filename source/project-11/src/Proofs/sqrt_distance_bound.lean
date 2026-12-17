import Proofs.bilinear_form_bounds
import Proofs.ring_hom_instances
import Proofs.hypothesis_bundle_conjunction

open scoped NNReal BigOperators
noncomputable section
namespace multivariate_polynomial_homogeneous.scale_params
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework
open bounded_height_framework.G (partition_block is_norm_on_R2)

variable {A : adelic_structure} {d : entropy_structure A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : parameter_data_structure d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

private theorem sqrt_inequality_bound {a b m c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hm : 1 ≤ m)
    (hc : 2 * c ≤ 2 * m * a ^ 2 + m ^ 2 * b ^ 2) : √(2 * c) ≤ m * (2 * a + b) := by
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg m),
    mul_nonneg (sq_nonneg a) (sub_nonneg.2 hm)]

namespace step_condition_diophantine_approximation_construction
variable {R : approximation_data_diophantine_approximation_construction K dep τ} {q : Nat.Primes} {m : ℕ}

theorem main_construction_property_distance_bound_composition (h : K.parameter_constraints_decaying_lambda_parameters) (hs : valid_dependency_structure K dep τ) (hg : step_condition_diophantine_approximation_construction R q m)
    (ω : ι → ℝ≥0) (hω : ∀ l, ω l = τ l ∨ ω l = 0) (hc : R.small_residual_bound q ω) :
    point_optimality K q (R.scaled_base_element q m) R.promoted_Z ω (R.scaled_weighted_element q m ω) := by
  intro x hx
  have flat_case_split := (parameter_data_structure.level_bound_and_transfer_existence h (Z' := R.promoted_Z) 1 R.transcendence_basis (fun α => (level_size_membership h _).2)
    (card_bound_Q15 h hs).2.2).2.1
  have omega_bound : ∀ β : partition_block dep, (0 : ℝ≥0) ≤ 1 ∧ ω (G.partition_block.fst_2 β) ≤ 1 := fun β =>
    ⟨zero_le_one, by rcases hω (G.partition_block.fst_2 β) with e | e <;> simp [e, hs.tau_le_one]⟩
  have power_inequality : 1 + (K.Q ^ 13 + 1) * K.Q ^ 10 ≤ K.Q ^ 59 := by
    have := h.Q_pow_gap_exceeds_100_nat (show 23 < 59 by norm_num)
    have := h.Q_pow_nat_ge_one 10
    have : K.Q ^ 10 ≤ K.Q ^ 23 := Nat.pow_le_pow_right (by linarith [h.q_lower_bound]) (by norm_num)
    have : (K.Q ^ 13 + 1) * K.Q ^ 10 = K.Q ^ 23 + K.Q ^ 10 := by ring
    linarith
  have weight_bound_via_dp_holds : K.Q ^ 10 + K.Q ^ 10 ≤ K.Q ^ 59 := by
    have := h.Q_pow_gap_exceeds_100_nat (show 10 < 59 by norm_num)
    omega
  have h_sum_equals_theta := ((R.lie_algebra_data_field ω).approximation_distance_estimates h flat_case_split (hx.le_integer_shift h (K.Q ^ 13)) (by norm_num) le_rfl power_inequality).1
  have hxx := (hx.approximation_distance_estimates h flat_case_split hx le_rfl le_rfl weight_bound_via_dp_holds).2.2.1
  have h_k_g_snd := level_count_bound_scaled h hs ω hω
  have hwt := (level_count_and_weight_sum_bound h hs 1 0 _ omega_bound).1
  simp only [Nat.cast_one, one_smul, one_mul] at hwt
  have left_kernel_of_one_minus_eps := h.j_positive
  have is_homogeneous_2 := h.lam_constant_at_least_one
  have hL := h.pos_constant_q_pow_bounds_3
  have hQl {i : ℕ} (hi : 0 < i) : 100 * K.lam_constant ≤ (K.Q : ℝ) ^ i * K.lam_constant := by
    have := h.Q_pow_gap_exceeds_100 hi
    rw [pow_zero, mul_one] at this
    exact mul_le_mul_of_nonneg_right this (by linarith)
  have sc_inv_t_pow_a (i : ℕ) : K.decaying_lambda i ≤ K.lam_constant :=
    (h.antitone_constant_q_pow_bounds (Nat.zero_le i)).trans_eq K.sequence_at_zero
  have antitone_at_37 : ((K.Q ^ 13 : ℕ) : ℝ) * K.decaying_lambda 50 = K.decaying_lambda 37 := by
    rw [Nat.cast_pow]; exact h.Q_pow_mul_cancel rfl
  have h_block_one : K.scaled_J_constant * ((K.Q : ℝ) ^ 2 * K.lam_constant) = K.decaying_lambda 11 * K.J := by
    simp only [parameter_data_structure.scaled_J_constant, parameter_data_structure.sequence_formula]; field_simp
  have frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant : 100 * K.decaying_lambda 11 ≤ K.decaying_lambda 10 := h.gap_exceeds_100 (by norm_num)
  have h_w_pos := h.pos_constant_q_pow_bounds_2 11
  have ha : norm_from_origin x.shift_by_neg_mean ≤ K.Q * K.lam_constant := by
    linarith [(abs_le.1 hxx).2, sc_inv_t_pow_a 50, pow_one (K.Q : ℝ) ▸ hQl one_pos]
  have hδ : dist (R.Θ ω).shift_by_neg_mean (((K.Q ^ 13 : ℕ) : ℝ≥0) • x.shift_by_neg_mean) ≤ (K.Q : ℝ) ^ 2 * K.lam_constant := by
    rw [← step_function_structure_entropy_decomposition_determinant.smul_orthogonal_pair_lattice_steps]
    refine (step_function_structure_entropy_decomposition_determinant.proj_distance_le_distance (show entropy_decomposition_determinant.top_val (A.M.Sub Unit) = 1 from A.mass) _ _).trans ?_
    linarith [(abs_le.1 h_sum_equals_theta).2, sc_inv_t_pow_a 60, sc_inv_t_pow_a 37, hQl two_pos]
  have ht : norm_from_origin (R.Θ ω).shift_by_neg_mean ≤ (K.Q : ℝ) ^ 13 * norm_from_origin x.shift_by_neg_mean + (K.Q : ℝ) ^ 2 * K.lam_constant := by
    have h₁ : norm_from_origin (R.Θ ω).shift_by_neg_mean ≤ dist (R.Θ ω).shift_by_neg_mean (((K.Q ^ 13 : ℕ) : ℝ≥0) • x.shift_by_neg_mean) +
        norm_from_origin (((K.Q ^ 13 : ℕ) : ℝ≥0) • x.shift_by_neg_mean) := dist_triangle _ _ _
    rw [normed_smul_metric_space.norm_smul_normed_cone_structure, NNReal.coe_natCast] at h₁
    push_cast at h₁ hδ
    linarith
  have nonvanishing_log_representation : 0 < Real.log (q : ℕ) := Real.log_pos (by exact_mod_cast q.2.one_lt)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hg.pos
  have hu0 : 0 ≤ (m : ℝ) * Real.log (q : ℕ) := by positivity
  have m_log_q_le_k : (m : ℝ) * Real.log (q : ℕ) ≤ K.scaled_J_constant :=
    hg.hi.trans (sub_le_self _ h.good_seq_iterated_bound.1)
  have length_le_diam : (K.Q : ℝ) ^ 13 * K.scaled_J_constant = K.J := h.q_pow_13_times_eq_J
  have scaled_lambda_antitone_2 : K.decaying_lambda 11 * K.J ≤ K.decaying_lambda 10 * K.J :=
    mul_le_mul_of_nonneg_right (by linarith) left_kernel_of_one_minus_eps.le
  constructor
  ·
    have hd : dist (R.scaled_weighted_element q m ω) (R.scaled_base_element q m) ≤ m * norm_from_origin (R.Θ ω).shift_by_neg_mean := by
      unfold approximation_data_diophantine_approximation_construction.scaled_weighted_element approximation_data_diophantine_approximation_construction.scaled_base_element
      rw [normed_smul_metric_space.smul_sup_x]
      refine ((A.pl q).norm_map_lipschitz_and_bilinear_bounds _ _).1.trans_eq ?_
      rw [← step_function_projection.add_op_commutes_with_projection, dist_comm, normed_smul_metric_space.dist_self_add_eq_norm, step_function_structure_entropy_decomposition_determinant.smul_orthogonal_pair_lattice_steps, normed_smul_metric_space.norm_smul_normed_cone_structure,
        NNReal.coe_natCast]
    calc Real.log (q : ℕ) * dist (R.scaled_weighted_element q m ω) (R.scaled_base_element q m)
        ≤ m * Real.log (q : ℕ) * norm_from_origin (R.Θ ω).shift_by_neg_mean := by
          rw [mul_comm (m : ℝ), mul_assoc]; exact mul_le_mul_of_nonneg_left hd nonvanishing_log_representation.le
      _ ≤ K.scaled_J_constant * ((K.Q : ℝ) ^ 13 * norm_from_origin x.shift_by_neg_mean + (K.Q : ℝ) ^ 2 * K.lam_constant) :=
          mul_le_mul m_log_q_le_k ht (norm_nonneg_normed_cone_structure_2 _) hL.le
      _ = K.J * norm_from_origin x.shift_by_neg_mean + K.decaying_lambda 11 * K.J := by rw [mul_add, h_block_one, ← length_le_diam]; ring
      _ ≤ K.J * (norm_from_origin x.shift_by_neg_mean + K.decaying_lambda 10) := by linarith
  ·
    intro v
    have boolean_component_weight := norm_nonneg_normed_cone_structure_2 v.shift_by_neg_mean
    unfold approximation_data_diophantine_approximation_construction.scaled_weighted_element approximation_data_diophantine_approximation_construction.scaled_base_element
    rw [normed_smul_metric_space.smul_sup_x]
    have g1 := bilinear_lipschitz_energy.all_hypotheses_bundle_holds.upper_set A q ((m : ℝ≥0) • R.y₀) ((m : ℝ≥0) • R.Θ ω) v
    rw [step_function_structure_entropy_decomposition_determinant.smul_orthogonal_pair_lattice_steps, normed_smul_metric_space.bregman_smul_right, NNReal.coe_natCast] at g1
    have g2 := bilinear_lipschitz_energy.all_hypotheses_bundle_holds.bilinear_form_q_theta_x A d q R.y₀ (R.Θ ω) (1 * K.ρ) (K.Q ^ 24) (m : ℝ≥0)
        R.lie_algebra_data.1.1
      (R.lie_algebra_data_field ω).1.1 R.lie_algebra_data.1.2.1 (R.lie_algebra_data_field ω).1.2.1 (h.Q_pow_nat_ge_one 24)
    push_cast at g2
    have hcol : A.Sub_scaled q (((K.Q ^ 24 : ℕ) : ℝ≥0) • R.y₀) (R.Θ ω) ≤ (1 / (K.Q : ℝ) ^ 30) ^ 2 := by
      refine hc.trans (h.trace.2.trans_eq ?_)
      rw [div_pow, one_pow, ← pow_mul]
    push_cast at hcol
    have hcd : 2 * bilinear_lipschitz_energy.bilinear_form_q_theta_x q ((m : ℝ≥0) • R.Θ ω) ((m : ℝ≥0) • R.y₀) ≤
        2 * m * (1 / (K.Q : ℝ) ^ 30) ^ 2 + m ^ 2 * (norm_from_origin (R.Θ ω).shift_by_neg_mean / (K.Q : ℝ) ^ 12) ^ 2 := by
      have := mul_le_mul_of_nonneg_left (add_le_add_right hcol
        ((m : ℝ) * norm_from_origin (R.Θ ω).shift_by_neg_mean ^ 2 / (2 * (K.Q : ℝ) ^ 24))) (Nat.cast_nonneg (α := ℝ) m)
      have e : 2 * ((m : ℝ) * ((1 / (K.Q : ℝ) ^ 30) ^ 2 +
          m * norm_from_origin (R.Θ ω).shift_by_neg_mean ^ 2 / (2 * (K.Q : ℝ) ^ 24))) =
          2 * m * (1 / (K.Q : ℝ) ^ 30) ^ 2 + m ^ 2 * (norm_from_origin (R.Θ ω).shift_by_neg_mean / (K.Q : ℝ) ^ 12) ^ 2 := by
        field_simp
      linarith
    have h_cast_nonneg_4 := norm_nonneg_normed_cone_structure_2 (R.Θ ω).shift_by_neg_mean
    have hsq := sqrt_inequality_bound (by positivity) (by positivity) hm1 hcd
    have hb : 2 * (1 / (K.Q : ℝ) ^ 30) + norm_from_origin (R.Θ ω).shift_by_neg_mean / (K.Q : ℝ) ^ 12 ≤
        3 * ((K.Q : ℝ) ^ 2 * K.lam_constant) := by
      have t_pow_bound : 1 / (K.Q : ℝ) ^ 30 ≤ 1 := (div_le_one (h.Q_pow_positive 30)).2 (h.Q_pow_ge_one 30)
      have h12 : norm_from_origin (R.Θ ω).shift_by_neg_mean / (K.Q : ℝ) ^ 12 ≤ 2 * ((K.Q : ℝ) ^ 2 * K.lam_constant) := by
        rw [div_le_iff₀ (h.Q_pow_positive 12)]
        have := mul_le_mul_of_nonneg_left ha (h.Q_pow_positive 13).le
        have := mul_le_mul_of_nonneg_right (h.Q_pow_monotone (show 2 ≤ 14 by norm_num))
          (show 0 ≤ K.lam_constant by linarith)
        linarith
      linarith [hQl two_pos]
    have h_shift_degree_eq :
        Real.log (q : ℕ) * (norm_from_origin v.shift_by_neg_mean * √(2 * bilinear_lipschitz_energy.bilinear_form_q_theta_x q ((m : ℝ≥0) • R.Θ ω) ((m : ℝ≥0)
            • R.y₀))) ≤
          3 * (norm_from_origin v.shift_by_neg_mean * (K.decaying_lambda 11 * K.J)) := by
      have h₁ := mul_le_mul_of_nonneg_left hsq (mul_nonneg nonvanishing_log_representation.le boolean_component_weight)
      have h₂ := mul_le_mul_of_nonneg_left (mul_le_mul m_log_q_le_k hb (by positivity) hL.le) boolean_component_weight
      rw [← h_block_one]
      linarith
    have hip := normed_smul_metric_space.bregman_one_sided_lipschitz v.shift_by_neg_mean (((K.Q ^ 13 : ℕ) : ℝ≥0) • x.shift_by_neg_mean) (R.Θ ω).shift_by_neg_mean
    rw [normed_smul_metric_space.bregman_smul_right, NNReal.coe_natCast, dist_comm] at hip
    have mul_le_mul_left_2 := mul_le_mul_of_nonneg_left hip hu0
    have hdist := (mul_le_mul m_log_q_le_k (mul_le_mul_of_nonneg_left hδ boolean_component_weight) (mul_nonneg boolean_component_weight dist_nonneg)
      hL.le).trans_eq (show _ = norm_from_origin v.shift_by_neg_mean * (K.decaying_lambda 11 * K.J) by rw [← h_block_one]; ring)
    have hN : |(m : ℝ) * Real.log (q : ℕ) * (K.Q : ℝ) ^ 13 - K.J| ≤ K.J / (K.Q : ℝ) ^ 47 := by
      have e : (K.Q : ℝ) ^ 13 * (K.J / (K.Q : ℝ) ^ 60) = K.J / (K.Q : ℝ) ^ 47 :=
        h.Q_pow_mul_div_cancel _ rfl
      have h₁ := mul_le_mul_of_nonneg_left hg.lo (h.Q_pow_positive 13).le
      have h₂ := mul_le_mul_of_nonneg_left m_log_q_le_k (h.Q_pow_positive 13).le
      rw [mul_sub] at h₁
      rw [abs_le]; constructor <;> linarith
    have hε : K.J / (K.Q : ℝ) ^ 47 * (K.Q * K.lam_constant) ≤ K.decaying_lambda 11 * K.J := by
      calc _ = K.decaying_lambda 46 * K.J := by rw [parameter_data_structure.sequence_formula]; field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (h.antitone_constant_q_pow_bounds (by norm_num)) left_kernel_of_one_minus_eps.le
    have h_inner_le_norm : -(norm_from_origin v.shift_by_neg_mean * (K.decaying_lambda 11 * K.J)) ≤
        ((m : ℝ) * Real.log (q : ℕ) * (K.Q : ℝ) ^ 13 - K.J) * inner_product_form v.shift_by_neg_mean x.shift_by_neg_mean := by
      refine neg_le_of_abs_le ((abs_mul _ _).trans_le ?_)
      calc _ ≤ K.J / (K.Q : ℝ) ^ 47 * (norm_from_origin v.shift_by_neg_mean * (K.Q * K.lam_constant)) :=
            mul_le_mul hN ((normed_smul_metric_space.inner_le_norm_mul_norm_normed_cone_structure_2 _ _).trans (mul_le_mul_of_nonneg_left ha boolean_component_weight))
              (abs_nonneg _) (by positivity)
        _ = norm_from_origin v.shift_by_neg_mean * (K.J / (K.Q : ℝ) ^ 47 * (K.Q * K.lam_constant)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hε boolean_component_weight
    have h_e_le_e_pow_10 := mul_le_mul_of_nonneg_left frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant (mul_nonneg boolean_component_weight left_kernel_of_one_minus_eps.le)
    have modular_existence_of_good_triple := mul_le_mul_of_nonneg_left g1 nonvanishing_log_representation.le
    have h_mul_nonneg_4 := mul_nonneg boolean_component_weight (mul_pos h_w_pos left_kernel_of_one_minus_eps).le
    push_cast at mul_le_mul_left_2 hdist
    linarith

end step_condition_diophantine_approximation_construction

end multivariate_polynomial_homogeneous.scale_params
