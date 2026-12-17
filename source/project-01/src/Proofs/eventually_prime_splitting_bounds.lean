module
public import Proofs.sc_parameter_definitions
public import Proofs.schanuel_growth_parameters
public import Proofs.rational_approximation_bounds_3
public import Proofs.equidistribution_fiber_bounds

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.weight_data_structure_analytic_structural_axioms
variable [bounded_height_framework_2.schanuel_constants_2.growth_parameters]
open normed_smul_metric_space
theorem _root_.bounded_height_framework_2.schanuel_constants_2.eventually_and_lam_bound : ∀ᶠ s : Sc in bounded_height_framework_2.schanuel_constants_2.good_filter, eval_option_pl_u (bounded_height_framework_2.schanuel_constants_2.inv_sq s) ≤ 1 / 100 ∧ (epsilon_bound_v2 (bounded_height_framework_2.schanuel_constants_2.inv_sq s) s.lam : ℝ) ≤ 2 * s.lam := by
  filter_upwards [bounded_height_framework_2.schanuel_constants_2.eventually_c_le_t 10 (bounded_height_framework_2.schanuel_constants_2.bound_by_million (by norm_num)),
    bounded_height_framework_2.schanuel_constants_2.eventually_c_le_lam 0 (bounded_height_framework_2.schanuel_constants_2.bound_by_million (by norm_num))] with s ht hl
  have h₀ : 0 ≤ (bounded_height_framework_2.schanuel_constants_2.inv_sq s) := sq_nonneg _
  have h₁ : (bounded_height_framework_2.schanuel_constants_2.inv_sq s) ≤ 1 / 100 :=
    calc (bounded_height_framework_2.schanuel_constants_2.inv_sq s) ≤ (10 : ℝ)⁻¹ ^ 2 := pow_le_pow_left₀ (inv_nonneg.2 (le_trans (by norm_num) ht))
          (inv_anti₀ (by norm_num) ht) 2
      _ = 1 / 100 := by norm_num
  refine ⟨(le_eta h₀ (by linarith)).trans h₁, ?_⟩
  rw [epsilon_bound_v2, Real.coe_toNNReal _ (by unfold hi_embedding; positivity), hi_embedding]
  nlinarith
theorem _root_.bounded_height_framework_2.schanuel_constants_2.eventually_is_unit {C₀ : ℕ} (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in bounded_height_framework_2.schanuel_constants_2.good_filter, ∀ p : divisibility_constraints_full C₀ s.J,
    ultraproduct_transfer_framework (fin_succ_cast_to_field (AlgebraicClosure (ZMod (p.1 : ℕ))) (m := s.sc_J_pow_floor C₀)) s.J⁻¹ := by
  filter_upwards [bounded_height_framework_2.schanuel_constants_2.eventually_c_le_J 2 (bounded_height_framework_2.schanuel_constants_2.bound_by_million (by norm_num))] with s left_kernel_of_one_minus_eps p c
  have pos : 0 < s.J := by linarith
  have hp : 2 * s.J ≤ (p.1 : ℕ) := le_trans (by nlinarith) (J_sq_le_prime h₀ (by linarith) p)
  have hm : 2 * s.J ≤ (s.sc_J_pow_floor C₀ + 1 : ℕ) :=
    calc 2 * s.J ≤ s.J ^ 2 := by nlinarith
      _ ≤ s.J ^ (3 * C₀) := pow_le_pow_right₀ (by linarith) (by omega)
      _ ≤ _ := by exact_mod_cast (Nat.lt_floor_add_one _).le
  have card : ((((s.sc_J_pow_floor C₀ + 1) / (p.1 : ℕ) + 1 : ℕ)) : ℝ) ≤ s.J⁻¹ * (s.sc_J_pow_floor C₀ + 1 : ℕ) :=
    calc _ ≤ ((s.sc_J_pow_floor C₀ + 1 : ℕ) : ℝ) / (p.1 : ℕ) + 1 := by rw [Nat.cast_succ]; gcongr; exact Nat.cast_div_le
      _ ≤ (s.sc_J_pow_floor C₀ + 1 : ℕ) / (2 * s.J) + (s.sc_J_pow_floor C₀ + 1 : ℕ) / (2 * s.J) := by
          gcongr
          exact (one_le_div (by positivity)).2 hm
      _ = _ := by field_simp; ring
  rw [Fintype.card_fin]
  exact le_trans (by exact_mod_cast fiber_card_bound_mod_p_equidistribution_approximation_2 _ _ _ c) card
theorem _root_.bounded_height_framework_2.schanuel_constants_2.eventually_log_bound_by_cubed_quantity (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) (k : ℕ)
    [bounded_height_framework_2.schanuel_constants_2.bounded_by_m (n : ℝ)] [bounded_height_framework_2.schanuel_constants_2.bounded_by_m (C₀ : ℝ)] (hm : k ≤ 2 * n + 51) : ∀ᶠ s : Sc in bounded_height_framework_2.schanuel_constants_2.good_filter, ∀ k' ≤ k,
    100 * Real.log (s.weight_function_sieve_bilinear_intersection_axioms n C₀ k') ≤ (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s) ^ 3 := by
  filter_upwards [bounded_height_framework_2.schanuel_constants_2.triple_bound_on_w_and_v n (C₀ := C₀) (by omega),
    bounded_height_framework_2.schanuel_constants_2.eventually_c_le_t (100 * (k * ((n + 4) * C₀ + 21) + 2)) (bounded_height_framework_2.schanuel_constants_2.scaled_k_product_le_T n C₀ hm),
    bounded_height_framework_2.schanuel_constants_2.eventually_c_le_t 1 (bounded_height_framework_2.schanuel_constants_2.bound_by_million (by norm_num)),
    bounded_height_framework_2.schanuel_constants_2.eventually_c_le_J 1 (bounded_height_framework_2.schanuel_constants_2.bound_by_million (by norm_num))]
    with s ⟨_, hD, _⟩ ht h1 left_kernel_of_one_minus_eps k' hk
  have base : (1 : ℝ) ≤ s.lift_to_extended_index n C₀ := (one_le_pow₀ left_kernel_of_one_minus_eps).trans (Nat.le_ceil _)
  have house_pow_le_pow_house : (1 : ℝ) ≤ (s.lift_to_extended_index n C₀ : ℝ) ^ k := one_le_pow₀ base
  have log_three_n_bounds : Real.log 3 ≤ 2 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
  have : Real.log (s.weight_function_sieve_bilinear_intersection_axioms n C₀ k') ≤ (k * ((n + 4) * C₀ + 21) + 2) * (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s) :=
    calc Real.log (s.weight_function_sieve_bilinear_intersection_axioms n C₀ k') ≤ Real.log (3 * (s.lift_to_extended_index n C₀ : ℝ) ^ k) := by
          refine Real.log_le_log (by exact_mod_cast Nat.succ_pos _) ?_
          rw [Sc.weight_function_sieve_bilinear_intersection_axioms]
          push_cast
          linarith [pow_le_pow_right₀ base hk]
      _ = Real.log 3 + k * s.sc_log_nat_ceil_bound n C₀ := by rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Sc.sc_log_nat_ceil_bound]
      _ ≤ 2 * (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s) + k * (((n + 4) * C₀ + 21) * (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s)) := by gcongr; linarith
      _ = _ := by ring
  calc _ ≤ 100 * (k * ((n + 4) * C₀ + 21) + 2) * (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s) := by linarith
    _ ≤ (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s) * (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s) := by gcongr
    _ ≤ (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s) ^ 3 := by rw [← sq]; exact pow_le_pow_right₀ h1 (by norm_num)
theorem _root_.bounded_height_framework_2.schanuel_constants_2.eventually_log_power_bound (n C₀ : ℕ)
    [bounded_height_framework_2.schanuel_constants_2.bounded_by_m (n : ℝ)] [bounded_height_framework_2.schanuel_constants_2.bounded_by_m (C₀ : ℝ)] : ∀ᶠ s : Sc in bounded_height_framework_2.schanuel_constants_2.good_filter, ∀ p : divisibility_constraints_full C₀ s.J, Real.log (((p.1 : ℕ) ^ n : ℕ)) ≤ s.J := by
  filter_upwards [bounded_height_framework_2.schanuel_constants_2.eventually_log_J_le_scale,
    bounded_height_framework_2.schanuel_constants_2.lam_dominates_poly_in_t (n * (C₀ + 1)) 1 (bounded_height_framework_2.schanuel_constants_2.n_times_C0_plus_one_le_threshold_T n C₀) (bounded_height_framework_2.schanuel_constants_2.conditional_on_K_parameters (by intro _ _; omega)),
    bounded_height_framework_2.schanuel_constants_2.eventually_t_le_lam_le_J] with s h_log_norm_eq_2 hl ⟨ht, _, left_kernel_of_one_minus_eps⟩ p
  have h_compat_3 : 2 ≤ s.J := by linarith
  have : Real.log (p.1 : ℕ) ≤ (C₀ + 1) * (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s) :=
    calc Real.log (p.1 : ℕ) ≤ Real.log (s.J ^ (C₀ + 1)) := by
          refine Real.log_le_log (by exact_mod_cast p.1.2.pos) (p.2.2.trans ?_)
          rw [pow_succ']
          gcongr
      _ ≤ (C₀ + 1) * (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s) := by rw [Real.log_pow]; push_cast; exact mul_le_mul_of_nonneg_left h_log_norm_eq_2 (by positivity)
  rw [Nat.cast_pow, Real.log_pow]
  calc _ ≤ n * ((C₀ + 1) * (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s)) := by gcongr
    _ ≤ s.J := by linarith
theorem _root_.bounded_height_framework_2.schanuel_constants_2.eventually_ratio_bound (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀)
    [bounded_height_framework_2.schanuel_constants_2.bounded_by_m (n : ℝ)] : ∀ᶠ s : Sc in bounded_height_framework_2.schanuel_constants_2.good_filter, ∀ k,
    ((s.sc_J_pow_floor C₀ + 1 : ℕ) * (s.weight_function_sieve_bilinear_intersection_axioms n C₀ k : ℝ)) / s.weight_function_sieve_bilinear_intersection_axioms n C₀ (k + 1) ≤ s.J⁻¹ ^ 4 := by
  filter_upwards [bounded_height_framework_2.schanuel_constants_2.triple_bound_on_w_and_v n (C₀ := C₀) (by omega),
    bounded_height_framework_2.schanuel_constants_2.eventually_c_le_J 1 (bounded_height_framework_2.schanuel_constants_2.bound_by_million (by norm_num))] with s ⟨_, _, hb⟩ left_kernel_of_one_minus_eps k
  have one : 1 ≤ s.J ^ C₀ := one_le_pow₀ left_kernel_of_one_minus_eps
  have base : (1 : ℝ) ≤ s.lift_to_extended_index n C₀ := (one_le_pow₀ left_kernel_of_one_minus_eps).trans (Nat.le_ceil _)
  have house_pow_le_pow_house : (1 : ℝ) ≤ (s.lift_to_extended_index n C₀ : ℝ) ^ k := one_le_pow₀ base
  have nodes : ((s.sc_J_pow_floor C₀ + 1 : ℕ) : ℝ) ≤ 2 * (s.J ^ C₀) ^ 3 := by
    have : (s.sc_J_pow_floor C₀ : ℝ) ≤ s.J ^ (3 * C₀) := Nat.floor_le (by positivity)
    rw [pow_mul'] at this
    push_cast
    linarith [one_le_pow₀ (n := 3) one]
  have sigma_tendsto_at_top : 6 * (s.J ^ C₀) ^ 3 * s.J ^ 4 ≤ s.lift_to_extended_index n C₀ :=
    calc _ ≤ (2 * s.J ^ C₀) ^ 3 * s.J ^ 4 := by gcongr; nlinarith [one_le_pow₀ (n := 3) one]
      _ ≤ (2 * s.J ^ C₀) ^ (n + 3) * s.J ^ 20 := by gcongr <;> linarith
      _ ≤ _ := hb
  rw [inv_pow, ← one_div, div_le_div_iff₀ (by exact_mod_cast Nat.succ_pos _) (by positivity), one_mul]
  simp only [Sc.weight_function_sieve_bilinear_intersection_axioms, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat] at nodes ⊢
  calc _ ≤ 2 * (s.J ^ C₀) ^ 3 * (3 * (s.lift_to_extended_index n C₀ : ℝ) ^ k) * s.J ^ 4 := by gcongr; linarith
    _ = (s.lift_to_extended_index n C₀ : ℝ) ^ k * (6 * (s.J ^ C₀) ^ 3 * s.J ^ 4) := by ring
    _ ≤ (s.lift_to_extended_index n C₀ : ℝ) ^ k * s.lift_to_extended_index n C₀ := by gcongr
    _ ≤ _ := by rw [pow_succ]; linarith
theorem _root_.bounded_height_framework_2.schanuel_constants_2.eventually_coefficient_bounds : ∀ᶠ s : Sc in bounded_height_framework_2.schanuel_constants_2.good_filter, (s.coefficient_true_branch 16 : ℝ) = s.sc_inv_lam_pow_c 16 ∧ s.sc_inv_lam_pow_c 16 * s.lam ^ 4 ≤ 1 ∧ s.sc_inv_lam_pow_c 16 ≤ 1 ∧ s.sc_inv_lam_pow_c 17 ≤ 1 / 2 ∧
    ∀ r : ℕ, r * s.sc_inv_lam_pow_c 16 ≤ s.lam ^ 4 → 80 * (r : ℝ) ^ 3 * s.J⁻¹ ≤ 1 ∧ 9 * √r * s.sc_inv_lam_pow_c 16 ≤ 1 / 2 := by
  filter_upwards [bounded_height_framework_2.schanuel_constants_2.eventually_c_le_lam 1 (bounded_height_framework_2.schanuel_constants_2.bound_by_million (by norm_num)),
    bounded_height_framework_2.schanuel_constants_2.J_dominates_poly_in_lam 80 60 (bounded_height_framework_2.schanuel_constants_2.bound_by_million (by norm_num)) (bounded_height_framework_2.schanuel_constants_2.conditional_on_K_parameters (by intro _ _; omega)),
    bounded_height_framework_2.schanuel_constants_2.c_lam_pow_b_w_succ_le_w 324 4 11 (bounded_height_framework_2.schanuel_constants_2.bound_by_million (by norm_num)),
    bounded_height_framework_2.schanuel_constants_2.c_lam_pow_b_w_succ_le_w 2 0 16 (bounded_height_framework_2.schanuel_constants_2.bound_by_million (by norm_num))] with s hl left_kernel_of_one_minus_eps h₁ h₂
  have pos : 0 < s.lam := by linarith
  have h_kernel_pos : 0 < s.J := lt_of_lt_of_le (by positivity) left_kernel_of_one_minus_eps
  have h_pos_inv_lam_pow : ∀ c, 0 < s.sc_inv_lam_pow_c c := fun c => by unfold Sc.sc_inv_lam_pow_c; positivity
  have ti₁ : ∀ c, s.sc_inv_lam_pow_c c ≤ 1 := fun c => pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hl)
  have small : s.sc_inv_lam_pow_c 16 * s.lam ^ 4 ≤ 1 / 324 := by linarith [ti₁ 11]
  refine ⟨Real.coe_toNNReal _ (h_pos_inv_lam_pow 16).le, by linarith, ti₁ 16, by linarith [ti₁ 16], fun r hr => ⟨?_, ?_⟩⟩
  · have steps : (r : ℝ) ≤ s.lam ^ 20 := by
      rw [Sc.sc_inv_lam_pow_c, inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)] at hr
      exact hr.trans_eq (by ring)
    calc _ ≤ 80 * (s.lam ^ 20) ^ 3 * (80 * s.lam ^ 60)⁻¹ := by gcongr
      _ = 1 := by field_simp
  · refine (abs_le_of_sq_le_sq' ?_ (by norm_num)).2
    rw [mul_pow, mul_pow, Real.sq_sqrt r.cast_nonneg]
    nlinarith [mul_le_mul_of_nonneg_right hr (h_pos_inv_lam_pow 16).le]
theorem _root_.bounded_height_framework_2.schanuel_constants_2.eventually_lower_bound_on_scaled_quantity (a : ℕ)
    (h_growth_bound_2 : 2 * a + 3 ≤ bounded_height_framework_2.schanuel_constants_2.growth_parameters.al) : ∀ᶠ s : Sc in bounded_height_framework_2.schanuel_constants_2.good_filter, 3 + 20 * √(2 * (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s) ^ 2 * s.lam + 1) ≤ (bounded_height_framework_2.schanuel_constants_2.scaled_lambda s) a * s.lam := by
  filter_upwards [bounded_height_framework_2.schanuel_constants_2.lam_dominates_poly_in_t (43 ^ 2) (2 * (a + 1)) (bounded_height_framework_2.schanuel_constants_2.bound_by_million (by norm_num)) (bounded_height_framework_2.schanuel_constants_2.conditional_on_K_parameters (by intro _ _; omega)),
    bounded_height_framework_2.schanuel_constants_2.eventually_t_le_lam_le_J] with s h ⟨ht, hl, _⟩
  clear h_growth_bound_2
  have root : 43 * (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s) ^ (a + 1) ≤ √s.lam := Real.le_sqrt_of_sq_le (by rw [mul_pow, ← pow_mul']; exact h)
  have one : 1 ≤ (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s) * √s.lam := one_le_mul_of_one_le_of_one_le (by linarith) (Real.one_le_sqrt.2 (by linarith))
  have sq : ((bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s) * √s.lam) ^ 2 = (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s) ^ 2 * s.lam := by rw [mul_pow, Real.sq_sqrt (by linarith)]
  have main : √(2 * (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s) ^ 2 * s.lam + 1) ≤ 2 * ((bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s) * √s.lam) := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  rw [bounded_height_framework_2.schanuel_constants_2.scaled_lambda, inv_pow, le_inv_mul_iff₀ (by positivity)]
  calc _ ≤ (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s) ^ a * (43 * ((bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s) * √s.lam)) := by gcongr; linarith
    _ = 43 * (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s) ^ (a + 1) * √s.lam := by ring
    _ ≤ √s.lam * √s.lam := by gcongr
    _ = s.lam := Real.mul_self_sqrt (by linarith)
end entropy_decomposition_determinant.probabilistic_independence_bounds.weight_data_structure_analytic_structural_axioms
