module
public import Proofs.equidistribution_box_approximation
import Proofs.entropy_step_convolution_2
import Proofs.projection_orth_decomp
public import Proofs.schanuel_constants_filter
public import Proofs.rational_approximation_bounds_6
public import Proofs.lift_construction_height_bound

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.Lift
variable [bounded_height_framework.domination_data_structure.OpSubgroupStructure]
open normed_smul_metric_space
section Data
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}
variable {hc : Function.Injective fun i => ((degree_triple i : ℤ) : K)} {z : Fin 3 → M.F} {ρ : ℕ} {h : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (z v) ρ}
end Data
variable {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {C : ℝ} {C₀ : ℕ}
section Exact
variable {z : Fin 3 → A.M.F} {ρ : ℕ} (h : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (z v) ρ) (fin : ∀ v, A.finite_step_range_condition (z v))
end Exact
theorem _root_.bounded_height_framework.domination_data_structure.eventually_primes_geq_seven (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in bounded_height_framework.domination_data_structure.good_filter, ∀ p : product_dimension_structure C₀ s.J, 7 ≤ p.1.1 := by
  filter_upwards [bounded_height_framework.domination_data_structure.eventually_c_le_J 7 (bounded_height_framework.domination_data_structure.bound_by_million (by norm_num))] with s left_kernel_of_one_minus_eps p
  exact_mod_cast (left_kernel_of_one_minus_eps.trans (le_self_pow₀ (by linarith) (by omega))).trans p.2.1
theorem _root_.bounded_height_framework.domination_data_structure.lift_main_approximation_lift_construction_approximation_2_3 (hA : good_curve_structure d C) (h₀ : 10 ≤ C₀) (c : ℕ)
    [bounded_height_framework.domination_data_structure.shift_le_out (C : ℝ)] (h_shift_bound_3 : 3 * c + 8 ≤ bounded_height_framework.domination_data_structure.OpSubgroupStructure.be) : ∃ C' : ℕ, C' = 3 * c + 4 ∧ (∀ᶠ s : Sc in bounded_height_framework.domination_data_structure.good_filter, ∀ (y : Fin 3 → A.M.F) (R D : ℝ),
    (∀ v, IsRat d (y v) R D) → R ≤ s.lam ^ c → D ≤ s.J →
    ∃ w, IsRat d w (3 * R + 15) (3 * D + s.lam ^ C') ∧ p_adic_norm_formula w ≤ ∑ v, p_adic_norm_formula (y v) + 6 ∧
      weight_exception_sum_bound (s.sc_inv_lam_pow_c c) fun p : product_dimension_structure C₀ s.J => ∀ yb : Fin 3 → (A.res p.1).M.F,
        dist (A.field_map p.1 w) (one_point_weighted_sum_probabilistic_independence_bounds (K := AlgebraicClosure (ZMod p.1)) p.1 (fun v => (degree_triple v : ℤ)) yb 6) ≤
          ∑ v, dist (A.field_map p.1 (y v)) (yb v) + 13) := by
  refine ⟨3 * (c + 1) + 1, by omega, ?_⟩
  filter_upwards [bounded_height_framework.domination_data_structure.elliptic_curve_point_approximation_probabilistic_independence_bounds_5 hA h₀ (c + 2) (bounded_height_framework.domination_data_structure.tower_10_pow_100 (by intro _ _; omega)),
    bounded_height_framework.domination_data_structure.eventually_primes_geq_seven h₀,
    bounded_height_framework.domination_data_structure.eventually_c_le_lam 18 (bounded_height_framework.domination_data_structure.bound_by_million (by norm_num)),
    bounded_height_framework.domination_data_structure.eventually_c_le_lam (6 + 6 * C) (bounded_height_framework.domination_data_structure.six_plus_six_x_le_T C),
    bounded_height_framework.domination_data_structure.eventually_c_le_J 3 (bounded_height_framework.domination_data_structure.bound_by_million (by norm_num)),
    bounded_height_framework.domination_data_structure.g_and_w_positive_antitone]
    with s fib valuation_bound_abs_norm_power hl h_kernel_5 left_kernel_of_one_minus_eps ⟨_, _, _, anti⟩ y R D hy hR hD
  clear h_shift_bound_3
  have pair_relation_def : 0 ≤ R := (norm_nonneg_normed_cone_structure_3 _).trans ((hy 0).range.ball_bounds A.mass).1
  have h1 : 1 ≤ s.lam ^ c := one_le_pow₀ (by linarith)
  set ρ := ⌈R⌉₊ + 2 with hρ
  have h_rho_le_r : (ρ : ℝ) ≤ R + 3 := by
    rw [hρ]
    push_cast
    linarith [Nat.ceil_lt_add_one pair_relation_def]
  choose z fin eta_decay_rate ht Z_satisfies_relation mean using fun v => (hy v).quantize_step hA (R' := ρ) one_pos (by
    rw [hρ]
    push_cast
    linarith [Nat.le_ceil R])
  have int : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (z v) ρ := fun v => bounded_at_one_iff.1 (eta_decay_rate v)
  obtain ⟨range, lift_height_triple, h_height_triple⟩ := lift_triple_properties int fin
  have is_real_vector := lift_level_is_three_rho int fin
  have three_rho_le : ((3 * ρ : ℕ) : ℝ) ≤ s.lam ^ (c + 1) := by
    push_cast
    rw [pow_succ]
    nlinarith
  have up : 18 * s.lam ^ (c + 1) ≤ s.lam ^ (c + 2) := by
    rw [pow_succ _ (c + 1), mul_comm]
    gcongr
  have h_sum_d_bound : ∑ v, d.D (z v) ≤ 3 * D := by
    rw [Fin.sum_univ_three]
    linarith [ht 0, ht 1, ht 2]
  have all_t_in_e := lift_triple_discrepancy_bound hA int fin (one_le_pow₀ (by linarith)) three_rho_le
  set E := lift_construct_triple z ρ int fin
  have h_sieve_weight_2 : |(E.box_sum_over_finite_set (imag_det_def (6, 1))).step_mean| ≤ 6 := by
    rw [lift_height_triple]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Fin.sum_univ_three]
    linarith [mean 0, mean 1, mean 2]
  have rat := IsRat.is_rat_of hA (matroid_structure_entropy_decomposition_determinant_3.field_element_property E.tomatrix_step_function_data_structure fin (imag_det_def (6, 1))) range
  refine ⟨_, rat.mono (by push_cast; linarith) (all_t_in_e.trans (add_le_add h_sum_d_bound ?_)), ?_, ?_⟩
  · rw [← pow_mul, mul_comm (c + 1), pow_succ, mul_comm]
    gcongr
  · refine (step_function_structure_entropy_decomposition_determinant.le_R (L := A.M.Sub Unit) A.mass _).trans (h_height_triple.trans ?_)
    have : ∀ v, p_adic_norm_formula (z v) ≤ p_adic_norm_formula (y v) + 2 := fun v => by
      linarith [dist_triangle (z v) (y v) 0, Z_satisfies_relation v, show p_adic_norm_formula (z v) = dist (z v) 0 from rfl,
        show p_adic_norm_formula (y v) = dist (y v) 0 from rfl]
    simp only [Fin.sum_univ_three]
    linarith [this 0, this 1, this 2]
  · have power_sum_nonvanishing : 0 ≤ s.lam ^ (c + 1) := by positivity
    have log : Real.log (2 * E.H * E.is_real_vector) ≤ s.lam ^ (c + 2) := by
      refine (Real.log_le_self (by positivity)).trans ?_
      rw [is_real_vector, show E.H = 3 from rfl]
      push_cast at three_rho_le ⊢
      linarith
    have htJ : ∑ v, d.D (E.z v) ≤ s.J ^ 4 := h_sum_d_bound.trans (by nlinarith [pow_le_pow_left₀ (by norm_num) left_kernel_of_one_minus_eps 3])
    refine (fib E (by rw [is_real_vector]; linarith) log htJ).mono (anti (by omega)) fun p hp yb => ?_
    obtain ⟨E', red, character_orthogonality_2, e⟩ := lift_mod_p_existence p.1 (valuation_bound_abs_norm_power p) int fin
    have h₁ : dist (A.field_map p.1 (E.box_sum_over_finite_set (imag_det_def (6, 1))).is_rat_of) (A.field_map p.1 (E.box_sum_over_finite_set (imag_det_def (6, 1)))) ≤ 6 :=
      (map_is_lipschitz_one_lattice_configuration_box_element _ _ _).trans ((dist_eq_abs_val (L := A.M.Sub Unit) A.mass _).trans_le h_sieve_weight_2)
    have h₂ := (hp E' red (6, 1) character_orthogonality_2).trans (anti (Nat.zero_le _))
    have h₃ := lipschitz_bound_probabilistic_independence_bounds p.1 (coefficients_injective_mod_p (valuation_bound_abs_norm_power p)) (fun v => A.field_map p.1 (z v)) yb 6
    have h₄ : ∀ v, dist (A.field_map p.1 (z v)) (yb v) ≤ 2 + dist (A.field_map p.1 (y v)) (yb v) := fun v =>
      (dist_triangle _ (A.field_map p.1 (y v)) _).trans (by linarith [map_is_lipschitz_one_lattice_configuration_box_element p.1 (z v) (y v), Z_satisfies_relation v])
    rw [e, Sc.sc_inv_lam_pow_c, pow_zero] at h₂
    refine (dist_triangle4 _ _ _ _).trans ((add_le_add_three h₁ h₂ h₃).trans ?_)
    simp only [Fin.sum_univ_three]
    linarith [h₄ 0, h₄ 1, h₄ 2]
end entropy_decomposition_determinant.probabilistic_independence_bounds.Lift
