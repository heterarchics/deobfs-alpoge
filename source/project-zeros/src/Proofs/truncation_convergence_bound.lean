module

public import Proofs.binomial_cone_transform
public import Proofs.periodic_norm_bounds
public import Proofs.torsion_torque_bound
public import Proofs.measurable_indicator_ring
public import Proofs.binomial_mod_p_identities
public import Proofs.submodule_seminorm_lattice

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.cone_evaluation_bounds.truncation_convergence
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space entropy_decomposition_determinant.matrix_step_filtration_foundations

variable {p : ℕ} [Fact p.Prime] {M : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)} {N : filtration_pair M}

theorem truncation_convergence_bound {y : M.F} {A : ℝ} (htop : ∀ a, a < -A → y.step a = ⊤)
    (hbot : ∀ a, A < a → y.step a = ⊥) {D₀ : ℕ} {c : ℝ} (hfp : ∀ D, D₀ ≤ D → N.bounded_lattice_approximation p D c y) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ j i : ℕ,
      rmk_exp_scaling (N.of_Over_pair fun a => binomial_coefficient_seq (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) (-1) (-1) i (floor_scaled_power_filtration_pair_tov_chain p j a)) (C⁻¹ • y) (C⁻¹ • y) (i / (p : ℝ) ^ j) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  obtain ⟨analytic_stratification_jets, cramer_rule_det⟩ : ∃ analytic_stratification_jets : ℝ, analytic_stratification_jets = |c| * p + 2 * |A| * (p : ℝ) ^ (D₀ + 1) + 1 := ⟨_, rfl⟩
  have h_max_nonneg : 0 < analytic_stratification_jets := by rw [cramer_rule_det]; positivity
  obtain ⟨C, hC⟩ : ∃ C : ℝ≥0, (C : ℝ) = analytic_stratification_jets := ⟨⟨analytic_stratification_jets, h_max_nonneg.le⟩, rfl⟩
  have valuation_compat_3 : 0 < C := NNReal.coe_pos.mp (hC ▸ h_max_nonneg)
  refine ⟨C, valuation_compat_3, fun j i => ?_⟩
  have reduce_polynomial_identity_to_S : ∀ a, (C⁻¹ • y).step a = y.step (analytic_stratification_jets * a) := by
    intro a
    rw [step_function_structure_entropy_decomposition_determinant.smul_step_eq_apply (inv_ne_zero valuation_compat_3.ne')]
    congr 1
    rw [NNReal.coe_inv, hC, div_inv_eq_mul, mul_comm]
  have h_coset_prop : (0 : ℝ) < (p : ℝ) ^ j := pow_pos hp0 j
  unfold rmk_exp_scaling
  intro a
  rw [reduce_polynomial_identity_to_S, reduce_polynomial_identity_to_S]
  rcases Nat.eq_zero_or_pos i with rfl | hi
  ·
    have hφ : (N.of_Over_pair fun a => binomial_coefficient_seq (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) (-1) (-1) 0 (floor_scaled_power_filtration_pair_tov_chain p j a)) = 1 := by
      rw [show (fun a => binomial_coefficient_seq (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) (-1) (-1) 0 (floor_scaled_power_filtration_pair_tov_chain p j a)) =
          fun a => (((1 : (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)ˣ) : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) ^ floor_scaled_power_filtration_pair_tov_chain p j a from funext fun a => by simp [binomial_coefficient_seq]]
      exact N.of_one_filtration_pair_tov_chain p j
    rw [hφ, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_by_endomorphism_one]
    simp
  obtain ⟨k, hk⟩ : ∃ k, k = Nat.log p i + 1 := ⟨_, rfl⟩
  have hik : i < p ^ k := hk ▸ Nat.lt_pow_succ_log_self (Fact.out : p.Prime).one_lt i
  have hki : p ^ (k - 1) ≤ i := by
    rw [hk, Nat.add_sub_cancel]
    exact Nat.pow_log_le_self p hi.ne'
  have from_membership : 1 ≤ k := by omega
  have hpk : (p : ℝ) ^ k ≤ p * i := by
    have h : p ^ k ≤ p * i := by
      rw [show k = (k - 1) + 1 by omega, pow_succ, mul_comm]
      exact Nat.mul_le_mul_left p hki
    exact_mod_cast h
  by_cases hj : k + D₀ ≤ j
  ·
    obtain ⟨D, hD⟩ : ∃ D, D = j - k := ⟨_, rfl⟩
    have h_j_le_degree : j = D + k := by omega
    have hper : approximation_property_with_shift p D fun a => binomial_coefficient_seq (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) (-1) (-1) i (floor_scaled_power_filtration_pair_tov_chain p j a) := by
      intro b
      have hfl : floor_scaled_power_filtration_pair_tov_chain p j (b + 1 / (p : ℝ) ^ D) = floor_scaled_power_filtration_pair_tov_chain p j b + ((p ^ k : ℕ) : ℤ) := by
        unfold floor_scaled_power_filtration_pair_tov_chain
        have e : (b + 1 / (p : ℝ) ^ D) * (p : ℝ) ^ j = b * (p : ℝ) ^ j + ((p ^ k : ℕ) : ℝ) := by
          rw [h_j_le_degree, pow_add]
          push_cast
          field_simp
        rw [e, Int.floor_add_natCast]
      beta_reduce
      rw [hfl]
      unfold binomial_coefficient_seq
      have h := filtration_bounds_and_binomial_weights.choose_mod_pJ_invariant (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p (-1 * (floor_scaled_power_filtration_pair_tov_chain p j b + ((p ^ k : ℕ) : ℤ)) + -1) hik
      rw [show -1 * (floor_scaled_power_filtration_pair_tov_chain p j b + ((p ^ k : ℕ) : ℤ)) + -1 + ((p ^ k : ℕ) : ℤ) = -1 * floor_scaled_power_filtration_pair_tov_chain p j b + -1 by ring] at h
      exact h.symm
    have h_contour_integral_eq : countably_valued_measurable fun a => binomial_coefficient_seq (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) (-1) (-1) i (floor_scaled_power_filtration_pair_tov_chain p j a) :=
      (periodic_function_ring.is_simple_periodic_function_ring p j).map _
    have h_approx_cond_14 := hfp D (by omega) _ h_contour_integral_eq hper (analytic_stratification_jets * a)
    refine h_approx_cond_14.trans (y.anti ?_)
    have h_product_bound_6 : (p : ℝ) ^ j = (p : ℝ) ^ D * (p : ℝ) ^ k := by rw [h_j_le_degree, pow_add]
    have h_pow_pos_11 : (0 : ℝ) < (p : ℝ) ^ D := pow_pos hp0 D
    have h1 : c / (p : ℝ) ^ D = c * (p : ℝ) ^ k / (p : ℝ) ^ j := by
      rw [h_product_bound_6]
      field_simp
    have h2 : c * (p : ℝ) ^ k ≤ analytic_stratification_jets * i := by
      have hc1 : c * (p : ℝ) ^ k ≤ |c| * (p : ℝ) ^ k := mul_le_mul_of_nonneg_right (le_abs_self c) (by positivity)
      have norm_inv_two_complex_le_one : |c| * (p : ℝ) ^ k ≤ |c| * (p * i) := mul_le_mul_of_nonneg_left hpk (abs_nonneg c)
      have hc3 : |c| * p ≤ analytic_stratification_jets := by rw [cramer_rule_det]; nlinarith [abs_nonneg A, pow_pos hp0 (D₀ + 1)]
      have kernel_preservation_bounded_height_polynomials_and_eigenform_exi : (0 : ℝ) ≤ i := by positivity
      nlinarith
    have h3 : c / (p : ℝ) ^ D ≤ analytic_stratification_jets * (i / (p : ℝ) ^ j) := by
      rw [h1, mul_div_assoc']
      exact div_le_div_of_nonneg_right h2 h_coset_prop.le
    nlinarith
  ·
    have hjk : j ≤ (k - 1) + D₀ := by omega
    have hpj : (p : ℝ) ^ j ≤ i * (p : ℝ) ^ D₀ := by
      have h : p ^ j ≤ i * p ^ D₀ :=
        (Nat.pow_le_pow_right (Fact.out : p.Prime).pos hjk).trans (by rw [pow_add]; exact Nat.mul_le_mul_right _ hki)
      exact_mod_cast h
    have h_det_norm_lower_bound : 2 * A < analytic_stratification_jets * (i / (p : ℝ) ^ j) := by
      have h_product_bound_6 : (0 : ℝ) < (p : ℝ) ^ D₀ := pow_pos hp0 D₀
      have hq : (1 : ℝ) / (p : ℝ) ^ D₀ ≤ i / (p : ℝ) ^ j := by
        rw [div_le_div_iff₀ h_product_bound_6 h_coset_prop]
        linarith
      have quotient_group_bound : analytic_stratification_jets / (p : ℝ) ^ D₀ ≤ analytic_stratification_jets * (i / (p : ℝ) ^ j) := by
        rw [div_eq_mul_one_div]
        exact mul_le_mul_of_nonneg_left hq h_max_nonneg.le
      have hCA : 2 * A < analytic_stratification_jets / (p : ℝ) ^ D₀ := by
        rw [lt_div_iff₀ h_product_bound_6, cramer_rule_det, pow_succ]
        have hA : 2 * A ≤ 2 * |A| := by linarith [le_abs_self A]
        have e1 : 2 * A * (p : ℝ) ^ D₀ ≤ 2 * |A| * (p : ℝ) ^ D₀ := mul_le_mul_of_nonneg_right hA h_product_bound_6.le
        have e2 : 0 ≤ 2 * |A| * (p : ℝ) ^ D₀ * ((p : ℝ) - 1) :=
          mul_nonneg (mul_nonneg (by positivity) h_product_bound_6.le) (by linarith)
        have eval_rename_sum_inr_eq_aeval_map : 0 ≤ |c| * (p : ℝ) := by positivity
        nlinarith
      linarith
    by_cases ideal_restriction_norm_bound : analytic_stratification_jets * (a - i / (p : ℝ) ^ j) < -A
    · rw [htop _ ideal_restriction_norm_bound]
      exact le_top
    · have bound_monotone_exponent : A < analytic_stratification_jets * a := by nlinarith
      rw [hbot _ bound_monotone_exponent, matroid_structure_entropy_decomposition_determinant_4.Sub.submodule_map_bot_is_bot]
      exact bot_le

end spectral_character_approximation.cone_evaluation_bounds.truncation_convergence
