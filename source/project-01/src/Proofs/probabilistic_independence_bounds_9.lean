module
public import Proofs.box_approximation_existence
import Proofs.independence_sieve_projection
import Proofs.zmod_approximation_bounds
import Proofs.approximate_eigenvector_bound
public import Proofs.schanuel_growth_parameters
public import Proofs.approximation_distance_bound
public import Proofs.sieve_approximation_shift
public import Proofs.smoothed_eval_bounds
public import Proofs.probabilistic_independence_bounds_8

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
variable [bounded_height_framework_2.schanuel_constants_2.growth_parameters]
open normed_smul_metric_space sieve_projection_bounds
private theorem ex_succ_decomposition {n j : ℕ} (hj : j < n) : ex n j = ex n (j + 1) + 1 + 1 := by unfold ex; omega
private theorem ex_positive (n j : ℕ) : ex n j = (ex n j - 1) + 1 := by unfold ex; omega
private theorem ex_upper_bound_probabilistic_independence_bounds_2 (n j : ℕ) : ex n j + 1 ≤ 2 * n + 51 := by unfold ex; omega
private theorem le_succ_probabilistic_independence_bounds (s : Sc) (n C₀ k : ℕ) : s.lift_to_extended_index n C₀ ≤ s.weight_function_sieve_bilinear_intersection_axioms n C₀ (k + 1) :=
  (Nat.le_self_pow k.succ_ne_zero _).trans (Nat.le_add_right _ _)
private theorem sqrt_lambda_identity {s : Sc} {n C₀ p : ℕ} (h : bounded_height_framework_2.schanuel_constants_2.automorphic_data_axioms s n C₀ p) (a : ℕ) :
    √(s.lam ^ 2 / (bounded_height_framework_2.schanuel_constants_2.sq_2 s) (2 * a)) = (bounded_height_framework_2.schanuel_constants_2.scaled_lambda s) a * s.lam := by
  have ht : 0 < (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s) := by linarith [h.t_lower_bound]
  have := h.lam_pos_parameter_bounds_inequalities
  rw [(h.rho_ge_one _).2, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by unfold bounded_height_framework_2.schanuel_constants_2.scaled_lambda; positivity), bounded_height_framework_2.schanuel_constants_2.scaled_lambda, inv_pow]
  field_simp
  ring
variable (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀)
include h₀
theorem _root_.bounded_height_framework_2.schanuel_constants_2.density_increment_step
    [bounded_height_framework_2.schanuel_constants_2.bounded_by_m (n : ℝ)] [bounded_height_framework_2.schanuel_constants_2.bounded_by_m (C₀ : ℝ)] : ∀ᶠ s : Sc in bounded_height_framework_2.schanuel_constants_2.good_filter, ∀ (p : divisibility_constraints_full C₀ s.J) (W : alg_closure_zmod_p_probabilistic_independence_bounds p.1) [W.IsDense] (T : bounded_computable_fn W n s.lam (bounded_height_framework_2.schanuel_constants_2.inv_sq s))
    (j : ℕ), j < n → ∀ (δ : ℝ) (yo : (product_finite_type → ZMod (s.weight_function_sieve_bilinear_intersection_axioms n C₀ (ex n j + 1))) → W.M.F), approx_condition_A T j δ yo →
    equivariant_projection T s j δ (s.weight_function_sieve_bilinear_intersection_axioms n C₀ (ex n j)) yo → approx_condition_C T j (10 * δ + 1) (2 * s.weight_function_sieve_bilinear_intersection_axioms n C₀ (ex n (j + 1) + 1)) yo := by
  filter_upwards [bounded_height_framework_2.schanuel_constants_2.eventual_polynomial_bound n h₀,
    bounded_height_framework_2.schanuel_constants_2.eventually_X_satisfies_property n (by omega : 1 ≤ C₀)] with s num implies_sieve_eventually p W _ T j hj δ yo hS hP
  have h := num p
  have hq := h.log_card_zmod_variant_le_J (ex_upper_bound_probabilistic_independence_bounds_2 n j)
  have invariant_submodule_complement := fun (Y : product_finite_type → ZMod (s.weight_function_sieve_bilinear_intersection_axioms n C₀ (ex n j))) hY =>
    (implies_sieve_eventually _ Y (by rw [ex_positive n j]; exact le_succ_probabilistic_independence_bounds s n C₀ _) hY).2 p
  have hδ : 0 ≤ δ := by
    obtain ⟨E, sub_zero_one, -⟩ := integer_module_rank_bound (ZMod (s.weight_function_sieve_bilinear_intersection_axioms n C₀ (ex n j + 1))) (Z := fun _ => ()) ⟨∅, fun _ _ _ => rfl⟩
    obtain ⟨E', h_indep_surj, h_surj_8⟩ := integer_module_rank_bound (ZMod (s.weight_function_sieve_bilinear_intersection_axioms n C₀ (ex n j + 1))) sub_zero_one.1
    exact dist_nonneg.trans (hS.up E' E (indep_pair_join_finite h_indep_surj sub_zero_one h_surj_8))
  refine ⟨fun X V hX hi hV => (bounded_height_framework_2.schanuel_constants_2.divisibility_distribution_bound h hj hq hS hP invariant_submodule_complement ?_ hX hi hV).trans (by linarith),
    fun X E hu => (bounded_height_framework_2.schanuel_constants_2.negation_shift_approximation h hj hq hS hP invariant_submodule_complement ?_ hu).trans (by linarith)⟩
  · exact h.div_le_of_le (by exact_mod_cast NeZero.pos _) (by rw [ex_succ_decomposition hj]; exact h.ratio _)
  · rw [ex_positive n j]
    exact_mod_cast h.ratio_upper_bound_by_inverse_fifth _
theorem _root_.bounded_height_framework_2.schanuel_constants_2.eventually_existence_of_r_a (a' : ℕ)
    [bounded_height_framework_2.schanuel_constants_2.bounded_by_m (n : ℝ)] [bounded_height_framework_2.schanuel_constants_2.bounded_by_m (C₀ : ℝ)] (h_growth_bound_2 : 6 * a' + 9 ≤ bounded_height_framework_2.schanuel_constants_2.growth_parameters.al) : ∃ r a : ℕ, r = 2 * a' + 2 ∧ a = 6 * a' + 8 ∧ (∀ᶠ s : Sc in bounded_height_framework_2.schanuel_constants_2.good_filter, ∀ (p : divisibility_constraints_full C₀ s.J) (W : alg_closure_zmod_p_probabilistic_independence_bounds p.1) [W.IsDense]
    (T : bounded_computable_fn W n s.lam (bounded_height_framework_2.schanuel_constants_2.inv_sq s)) (j : ℕ), j < n → ∀ (yo : (product_finite_type → ZMod (s.weight_function_sieve_bilinear_intersection_axioms n C₀ (ex n j + 1))) → W.M.F)
    (X : product_finite_type → ZMod (s.weight_function_sieve_bilinear_intersection_axioms n C₀ (ex n j + 1))) (X' : product_finite_type → ZMod (s.weight_function_sieve_bilinear_intersection_axioms n C₀ (ex n (j + 1) + 1))),
    approx_condition_A T j ((bounded_height_framework_2.schanuel_constants_2.scaled_lambda s) a * s.lam) yo → approx_condition_C T j ((bounded_height_framework_2.schanuel_constants_2.scaled_lambda s) a * s.lam) (2 * s.weight_function_sieve_bilinear_intersection_axioms n C₀ (ex n (j + 1) + 1)) yo →
    proper_analytic_action_data (computable_pair_computable_function_closure_5_2 X X') →
    let v := proj_onto_config_range X' ((bounded_height_framework_2.schanuel_constants_2.sq_2 s) r • yo X ⊞₂ s.s_eq_lam • algebraic_zeros_property W (poly_aeval X (term_inv X')))
    hermitian_norm (proj_onto_special_set v) ≤ (bounded_height_framework_2.schanuel_constants_2.scaled_lambda s) a * s.lam →
    ∃ yh, approx_condition_D T j ((bounded_height_framework_2.schanuel_constants_2.scaled_lambda s) a' * s.lam) yh ∧ ∀ E, zmod_equidistribution_main s E (term_inv X') → dist v (yh E) ≤ (bounded_height_framework_2.schanuel_constants_2.scaled_lambda s) a' * s.lam) := by
  refine ⟨2 * (a' + 1), 2 * (a' + 1) + (2 * (2 * (a' + 1)) + 1) + 1, by omega, by omega, ?_⟩
  set r := 2 * (a' + 1) with hr
  filter_upwards [bounded_height_framework_2.schanuel_constants_2.eventual_polynomial_bound n h₀,
    bounded_height_framework_2.schanuel_constants_2.eventually_X_satisfies_property n (by omega : 1 ≤ C₀),
    bounded_height_framework_2.schanuel_constants_2.seq1_times_lam_ge_one (r + (2 * r + 1) + 1) (bounded_height_framework_2.schanuel_constants_2.conditional_on_K_parameters (by intro _ _; omega)),
    bounded_height_framework_2.schanuel_constants_2.seqs_positive_antitone,
    bounded_height_framework_2.schanuel_constants_2.t_power_times_seq_decay 10 r (a' + 1) (bounded_height_framework_2.schanuel_constants_2.bound_by_million (by norm_num)),
    bounded_height_framework_2.schanuel_constants_2.t_power_times_seq_decay 30 (2 * r + 1) r (bounded_height_framework_2.schanuel_constants_2.bound_by_million (by norm_num)),
    bounded_height_framework_2.schanuel_constants_2.t_power_times_seq_decay 5 0 a' (bounded_height_framework_2.schanuel_constants_2.bound_by_million (by norm_num))]
    with s num implies_sieve_eventually one ⟨pos, anti, _⟩ lin product_upper_set last p W _ T j hj yo X X' hS hP hu v ratio_le_sum_cross
  clear h_growth_bound_2
  have h := num p
  have hl := h.lam_pos_parameter_bounds_inequalities
  have ht : 0 < (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s) := by linarith [h.t_lower_bound]
  obtain ⟨E₀, h_action_data, h_prob_neq_bound⟩ := (implies_sieve_eventually _ X' (le_succ_probabilistic_independence_bounds s n C₀ _) (indep_pair_iff_probabilistic_independence_bounds_2.1 hu).2.1).2 p
  obtain ⟨ρ₁, ρ₂⟩ := h.rho_ge_one r
  have e₁ : 10 * ((bounded_height_framework_2.schanuel_constants_2.sq_2 s) r * ((bounded_height_framework_2.schanuel_constants_2.scaled_lambda s) (r + (2 * r + 1) + 1) * s.lam)) ≤ (bounded_height_framework_2.schanuel_constants_2.scaled_lambda s) (a' + 1) * s.lam := by
    have := anti (show a' + 1 + r + 1 ≤ r + (2 * r + 1) + 1 by omega)
    calc _ = 10 * (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s) ^ r * (bounded_height_framework_2.schanuel_constants_2.scaled_lambda s) (r + (2 * r + 1) + 1) * s.lam := by rw [ρ₂]; ring
      _ ≤ 10 * (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s) ^ r * (bounded_height_framework_2.schanuel_constants_2.scaled_lambda s) (a' + 1 + r + 1) * s.lam := by gcongr
      _ ≤ _ := by gcongr
  have e₂ : √(2 * (3 * (bounded_height_framework_2.schanuel_constants_2.sq_2 s) r * s.lam * (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s)) * (5 * ((bounded_height_framework_2.schanuel_constants_2.sq_2 s) r * ((bounded_height_framework_2.schanuel_constants_2.scaled_lambda s) (r + (2 * r + 1) + 1) * s.lam)))) ≤
      (bounded_height_framework_2.schanuel_constants_2.scaled_lambda s) (a' + 1) * s.lam := by
    refine Real.sqrt_le_iff.2 ⟨(mul_pos (pos _) hl).le, ?_⟩
    calc _ = 30 * (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s) ^ (2 * r + 1) * (bounded_height_framework_2.schanuel_constants_2.scaled_lambda s) (r + (2 * r + 1) + 1) * s.lam ^ 2 := by rw [ρ₂]; ring
      _ ≤ (bounded_height_framework_2.schanuel_constants_2.scaled_lambda s) r * s.lam ^ 2 := by gcongr
      _ = _ := by rw [hr, bounded_height_framework_2.schanuel_constants_2.scaled_lambda, bounded_height_framework_2.schanuel_constants_2.scaled_lambda]; ring
  obtain ⟨yh, hM, hd⟩ := bounded_height_framework_2.schanuel_constants_2.approximation_existence_sieve_projection_bounds_2 h hj (h.log_card_zmod_variant_le_J (ex_upper_bound_probabilistic_independence_bounds_2 n j)) (h.ratio_upper_bound_by_inverse_fifth _) (h.two_p_pow_n1_le _) ρ₁ one e₁ e₂
    (sqrt_lambda_identity h (a' + 1)).le hS hP hu h_action_data h_prob_neq_bound ratio_le_sum_cross
  have fin : 5 * ((bounded_height_framework_2.schanuel_constants_2.scaled_lambda s) (a' + 1) * s.lam) ≤ (bounded_height_framework_2.schanuel_constants_2.scaled_lambda s) a' * s.lam := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by simpa using last) hl.le
  exact ⟨yh, hM.mono fin, fun E hE => (hd E hE).trans fin⟩
theorem _root_.bounded_height_framework_2.schanuel_constants_2.eventually_distance_bound (a' : ℕ)
    [bounded_height_framework_2.schanuel_constants_2.bounded_by_m (n : ℝ)] [bounded_height_framework_2.schanuel_constants_2.bounded_by_m (C₀ : ℝ)] (h_growth_bound_2 : 2 * a' + 3 ≤ bounded_height_framework_2.schanuel_constants_2.growth_parameters.al) : ∃ r : ℕ, r = 2 * a' + 2 ∧ (∀ᶠ s : Sc in bounded_height_framework_2.schanuel_constants_2.good_filter, ∀ (p : divisibility_constraints_full C₀ s.J) (W : alg_closure_zmod_p_probabilistic_independence_bounds p.1) [W.IsDense]
    (T : bounded_computable_fn W n s.lam (bounded_height_framework_2.schanuel_constants_2.inv_sq s)) (j : ℕ), j < n → ∀ (X' : product_finite_type → ZMod (s.weight_function_sieve_bilinear_intersection_axioms n C₀ (ex n (j + 1) + 1))) (V : product_finite_type → ℤ),
    proper_analytic_action_data X' → Indep X' V → parameter_size_constraints_complexity_degree_bounds s n C₀ V → (∀ ω, |(V ω : ℝ)| ≤ s.weight_function_sieve_bilinear_intersection_axioms n C₀ (ex n (j + 1))) →
    ∃ E₀, zmod_equidistribution_main s E₀ (term_inv X') ∧ ∀ E, zmod_equidistribution_main s E V →
      dist (proj_onto_config_range V ((bounded_height_framework_2.schanuel_constants_2.sq_2 s) r • T.q j E₀ ⊞₂ s.s_eq_lam • algebraic_zeros_property W (poly_aeval X' V))) (s.s_eq_lam • T.G (j + 1) E) ≤ (bounded_height_framework_2.schanuel_constants_2.scaled_lambda s) a' * s.lam) := by
  refine ⟨2 * (a' + 1), by omega, ?_⟩
  filter_upwards [bounded_height_framework_2.schanuel_constants_2.eventual_polynomial_bound n h₀,
    bounded_height_framework_2.schanuel_constants_2.eventually_X_satisfies_property n (by omega : 1 ≤ C₀),
    bounded_height_framework_2.schanuel_constants_2.seq1_times_lam_ge_one (a' + 1) (bounded_height_framework_2.schanuel_constants_2.conditional_on_K_parameters (by intro _ _; omega)),
    bounded_height_framework_2.schanuel_constants_2.t_power_times_seq_decay 4 0 a' (bounded_height_framework_2.schanuel_constants_2.bound_by_million (by norm_num)),
    bounded_height_framework_2.schanuel_constants_2.lam_dominates_poly_in_t 1 (2 * (a' + 1)) (bounded_height_framework_2.schanuel_constants_2.bound_by_million (by norm_num)) (bounded_height_framework_2.schanuel_constants_2.conditional_on_K_parameters (by intro _ _; omega))] with s num implies_sieve_eventually one last hρ p W _ T j hj X' V hX hi hV hm
  clear h_growth_bound_2
  have h := num p
  obtain ⟨X₀, h_exists_27, h_equivariant_approx⟩ := (implies_sieve_eventually _ X' (le_succ_probabilistic_independence_bounds s n C₀ _) hX).2 p
  obtain ⟨L₀, hv_exists, h_l0_exists⟩ := hV.2 p
  obtain ⟨ρ₁, ρ₂⟩ := h.rho_ge_one (2 * (a' + 1))
  have hP0 : (0 : ℝ) ≤ ((p.1 : ℕ) : ℝ) ^ n := by positivity
  have hle : (p.1 : ℕ) ^ n ≤ s.weight_function_sieve_bilinear_intersection_axioms n C₀ (ex n (j + 1) + 1) := by
    exact_mod_cast (by linarith [h.two_p_pow_n1_le (ex n (j + 1)), h.power_monotone_in_exponent_sieve_parameter_estimates] :
      ((p.1 : ℕ) : ℝ) ^ n ≤ s.weight_function_sieve_bilinear_intersection_axioms n C₀ (ex n (j + 1) + 1))
  have integrality_iff_real_cast : (s.weight_function_sieve_bilinear_intersection_axioms n C₀ (ex n (j + 1)) : ℝ) / s.weight_function_sieve_bilinear_intersection_axioms n C₀ (ex n (j + 1) + 1) ≤ s.J⁻¹ ^ 5 := by
    refine h.div_le_of_le (by exact_mod_cast NeZero.pos _) (le_trans ?_ (h.ratio _))
    have : 0 < s.J := by linarith [h.U36_one_plus_U_bound]
    gcongr
    linarith [Nat.cast_nonneg (α := ℝ) (s.weight_function_sieve_bilinear_intersection_axioms n C₀ (ex n (j + 1)))]
  obtain ⟨E₀, h_disjoint_surj_2, hd⟩ := bounded_height_framework_2.schanuel_constants_2.inductive_step_distance_bound_sieve_projection_bounds h (T := T) hj (h.h_log_weight_bound _ (ex_upper_bound_probabilistic_independence_bounds_2 n (j + 1))) (h.ratio_upper_bound_by_inverse_fifth _) hle ρ₁
    (by rw [ρ₂]; linarith) hX hi hm integrality_iff_real_cast h_exists_27 h_equivariant_approx hv_exists h_l0_exists
  refine ⟨E₀, h_disjoint_surj_2, fun E hE => (hd E hE).trans ?_⟩
  have := mul_le_mul_of_nonneg_right last h.lam_pos_parameter_bounds_inequalities.le
  simp only [pow_zero, mul_one, add_zero] at this
  rw [sqrt_lambda_identity h]
  linarith
theorem _root_.bounded_height_framework_2.schanuel_constants_2.local_pair_decomposition (c : ℕ)
    [bounded_height_framework_2.schanuel_constants_2.bounded_by_m (n : ℝ)] [bounded_height_framework_2.schanuel_constants_2.bounded_by_m (C₀ : ℝ)] (h_shift_bound : 4 * c + 5 ≤ bounded_height_framework_2.schanuel_constants_2.growth_parameters.be) : ∀ᶠ s : Sc in bounded_height_framework_2.schanuel_constants_2.good_filter, ∀ (p : divisibility_constraints_full C₀ s.J) (W : alg_closure_zmod_p_probabilistic_independence_bounds p.1) [W.IsDense]
    (x x' : (product_finite_type → ZMod ((p.1 : ℕ) ^ n)) → W.M.F) (X Y : product_finite_type → ℤ) (Q : ℤ) (E' : product_finite_type → ZMod ((p.1 : ℕ) ^ n)),
    eqv_and_measurable_structure x → eqv_and_measurable_structure x' → Le x (algebraic_zeros_property W) → Le x' (algebraic_zeros_property W) → Loc X → Loc Y → parameter_size_constraints_complexity_degree_bounds s n C₀ (fun ω => X ω + Q * Y ω) →
    proper_analytic_action_data E' → Indep E' (fun ω => X ω + Q * Y ω) → probability_x (fun ω => E' ω ≠ real_span_lie _ Y ω) ≤ s.J⁻¹ ^ 5 →
    ∃ E₁ E₂, proper_analytic_action_data (computable_pair_computable_function_closure_5_2 E₁ E₂) ∧ probability_x (fun ω => E₁ ω ≠ real_span_lie _ X ω ∨ E₂ ω ≠ real_span_lie _ Y ω) ≤ 3 * s.J⁻¹ ^ 5 ∧
      ∀ E, zmod_equidistribution_main s E (fun ω => X ω + Q * Y ω) →
        dist (proj_onto_config_range (fun ω => X ω + Q * Y ω) (x (linear_form_shift E₁ E₂ Q) ⊞₂ x' E₂)) (x E) ≤ s.sc_inv_lam_pow_c c := by
  filter_upwards [bounded_height_framework_2.schanuel_constants_2.eventual_polynomial_bound n h₀,
    bounded_height_framework_2.schanuel_constants_2.sieve_lambda_power_bound (c + 1) (bounded_height_framework_2.schanuel_constants_2.conditional_on_K_parameters (by intro _ _; omega)),
    bounded_height_framework_2.schanuel_constants_2.c_lam_pow_b_w_succ_le_w 8 0 c (bounded_height_framework_2.schanuel_constants_2.bound_by_million (by norm_num)),
    bounded_height_framework_2.schanuel_constants_2.eventually_c_le_lam 1 (bounded_height_framework_2.schanuel_constants_2.bound_by_million (by norm_num))]
    with s num small last hl p W _ x x' X Y Q E' hx hx' le _ _ _ implies_sieve_eventually h_indep_surj hi h_extend_finite
  clear h_shift_bound
  obtain ⟨L₀, hv_exists, h_l0_exists⟩ := implies_sieve_eventually.2 p
  obtain ⟨E₁, E₂, hu, hpr, hd⟩ := bounded_height_framework_2.schanuel_constants_2.combined_approximation_existence_sieve_projection_bounds (num p) hx hx' le hv_exists h_l0_exists h_indep_surj hi h_extend_finite
  refine ⟨E₁, E₂, hu, hpr, fun E hE => (hd E hE).trans ?_⟩
  have := le_mul_of_one_le_left (entropy_bound_nonneg s) (one_le_pow₀ (n := c + 1) hl)
  simp only [pow_zero, mul_one, add_zero] at last
  linarith
end entropy_decomposition_determinant.probabilistic_independence_bounds
