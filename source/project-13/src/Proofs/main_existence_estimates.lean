import Proofs.main_result_estimates
import Proofs.shear_variance_parameters
import Proofs.dense_subring_lift
import Proofs.schanuel_sieving_mono
import Proofs.valuation_approximation_framework
import Proofs.entropy_sieve_parameter_bounds
import Proofs.split_lift_inductive_bounds
import Proofs.fourier_lattice_approx
import Proofs.lifted_equiv_distance
import Proofs.hensel_lift_decomposition
import Proofs.dense_covering_lattice
import Proofs.equidistribution_scaling_transfer
import Proofs.evaluation_independence_lattice
import Proofs.renaming_approximation
import Proofs.pair_index_data_bound
import Proofs.shevem_height_approximation
import Proofs.galois_approximation_lattice
import Proofs.lattice_approx_bounds
import Proofs.lattice_approx_scaling
import Proofs.midpoint_norm_estimates_2
import Proofs.filtration_root_estimates
import Proofs.norm_distance_identities
import Proofs.transformed_sum_closeness
import Proofs.linear_quadratic_bounds
import Proofs.rational_approximation_bounds

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.main_result_estimates
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller
open bounded_height_framework.schanuel_constants_2 (growth_parameters scale_param inv_sq scaled_lambda ratio_mod_p sc_filter_eventually_iff bound_by_million)
open bounded_height_framework.E.lattice_approximation_construction (lifted_structure_exists)

namespace power_sqrt_inequalities

theorem log_power_sqrt_monotone {J t : ℝ} {n k : ℕ} (left_kernel_of_one_minus_eps : 1 ≤ J) (hk : k ≤ n)
    (h : 5 * (2 * Real.log J + 4) ^ n ≤ √t) :
    5 * (2 * Real.log J + 4) ^ k ≤ √t :=
  (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith [Real.log_nonneg left_kernel_of_one_minus_eps]) hk)
      (by norm_num)).trans h

theorem sqrt_4x_le_x_over_tau_plus_tau {t : ℝ} (ht : 1 ≤ t) : √t ≤ t := by
  have h1 : 1 ≤ √t := Real.one_le_sqrt.2 ht
  nlinarith [Real.mul_self_sqrt (show 0 ≤ t by linarith)]

theorem rational_sqrt_t_bound {t X : ℝ} (ht : 1 ≤ t) (h : 5 * X ≤ √t) : (5 * X - 4) * inverse_fifth_root t ≤ t⁻¹ ^ 5 := by
  have hs : 0 < √t := Real.sqrt_pos.2 (by linarith)
  have e : (5 * X - 4) * inverse_fifth_root t = (5 * X - 4) / √t * t⁻¹ ^ 5 := by unfold inverse_fifth_root; ring
  rw [e]
  exact mul_le_of_le_one_left (by positivity) (div_le_one_of_le₀ (by linarith) hs.le)

theorem admissible_D_bound {t X l : ℝ} {b : ℕ} (ht : 1 ≤ t) (h : 5 * X ≤ √t) (hl : 0 ≤ l) (hl' : l ≤ t ^ b)
    (hb : 1 ≤ b) : (2 * X - 1) * l ^ 256 ≤ t ^ (b * 530) := by
  have h1 : 2 * X - 1 ≤ t := by linarith [sqrt_4x_le_x_over_tau_plus_tau ht]
  calc (2 * X - 1) * l ^ 256 ≤ t * (t ^ b) ^ 256 :=
        mul_le_mul h1 (pow_le_pow_left₀ hl hl' 256) (by positivity) (by linarith)
    _ = t ^ (b * 256 + 1) := by rw [← pow_mul, pow_succ]; ring
    _ ≤ t ^ (b * 530) := pow_le_pow_right₀ ht (by omega)

end power_sqrt_inequalities

open power_sqrt_inequalities in
theorem main_existence_theorem_main_result_estimates (sizes : extended_range_error_bound) {A : adelic_structure} (d : entropy_structure A) (h : d.good_curve_structure 2000)
    (n : ℕ) (J t : ℝ)
    {Q : ∀ (p : Nat.Primes) (n : ℕ) (η : ℝ) (Λ : Finset ℝ), combinatorial_structure_probabilistic_independence_bounds_2 (p := p) (A.res p) n η Λ → Prop}
    (construct_jacket_instance : ∀ (p : Nat.Primes) (η : ℝ) (Λ : Finset ℝ), 0 < η → η < 1 / 4 →
        (∀ l ∈ Λ, 2 ≤ l ∧ 2 * l ≤ (p : ℕ)) →
      (∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → hi_embedding η l ≤ lo η l') → 7 ≤ (p : ℕ) →
      ∃ 𝒥 : combinatorial_structure_probabilistic_independence_bounds_2 (p := p) (A.res p) n η Λ, (𝒥.variance_and_distance_property ∧ Q p n η Λ 𝒥) ∧ ∀ l : Λ, ∃ S :
          dense_embedding_data (p := p) (A.res p) n l η,
        lattice_approximation_construction.lifted_structure_exists S ∧ ∀ (j : Fin n) E, uniform_random_variable E →
          𝒥.comb (fun _ : Unit => E) (fun q => if q.2 = (l, j) then 1 else 0) =
              S.map_2 (S.T.G (j + 1) E))
    (hn : 0 < n) (hT : 10 ^ 6 * ((threshold_max_approximation_framework 2000 n : ℝ) + 1) ^ 3 ≤ t) (left_kernel_of_one_minus_eps : t ^ (exponent_bound_formula_main_result_estimates n * 530) ≤ J)
    (not_indep_x : 5 * (2 * Real.log J + 4) ^ n ≤ √t) :
        schanuel_constants_2.sieving_main_condition d Q n 10 2 (exponent_bound_formula_main_result_estimates n) (exponent_bound_formula_main_result_estimates n * 530) J t := by
  have hb : 1 ≤ exponent_bound_formula_main_result_estimates n ∧ (12 * 6 + 12) * (n + 1) + 9 ≤ exponent_bound_formula_main_result_estimates n - 1 ∧
      threshold_max_approximation_framework 2000 n + 4 ≤ exponent_bound_formula_main_result_estimates n - 1 ∧ 10 * ((n + 4) * 10 + 21) ≤ exponent_bound_formula_main_result_estimates n * 530 := by
    unfold exponent_bound_formula_main_result_estimates; omega
  have m₁ : n ≤ threshold_max_approximation_framework 2000 n := le_trans (le_max_left n 10) (le_max_left _ _)
  have m₂ : 2000 ≤ threshold_max_approximation_framework 2000 n := le_max_right _ _
  have m₃ : 10 ≤ threshold_max_approximation_framework 2000 n := le_trans (le_max_right n 10) (le_max_left _ _)
  let K : growth_parameters := ⟨threshold_max_approximation_framework 2000 n, exponent_bound_formula_main_result_estimates n - 1, 530, t, hb.2.2.1, le_rfl⟩
  have : schanuel_constants_2.bounded_by_m (n : ℝ) := ⟨Nat.cast_le.2 m₁⟩
  have : schanuel_constants_2.bounded_by_m ((10 : ℕ) : ℝ) := ⟨Nat.cast_le.2 m₃⟩
  have : schanuel_constants_2.bounded_by_m (2000 : ℝ) := ⟨by exact_mod_cast m₂⟩
  have all := sc_filter_eventually_iff.1 ((bounded_height_framework.schanuel_constants_2.combined_triple_inequality n (C₀ := 10) (by omega)).and
      (bounded_height_framework.schanuel_constants_2.ordering_chain_eventually.and
    (bounded_height_framework.schanuel_constants_2.J_dominates_poly_in_lam 2 1 (bound_by_million (by norm_num)) (bounded_height_framework.schanuel_constants_2.pair_lift_map (by intro _ _; omega)))))
  have valuation_bound_abs_norm_power : (7 : ℝ) ≤ t := (bound_by_million (by norm_num)).trans hT
  have ht : (3 : ℝ) ≤ t := by linarith
  have seven_le_j : (7 : ℝ) ≤ J :=
    valuation_bound_abs_norm_power.trans ((le_self_pow₀ (by linarith) (Nat.mul_ne_zero (by omega) (by omega))).trans left_kernel_of_one_minus_eps)
  have nonvanishing_log_representation : Real.log J ≤ t := by
    have := log_power_sqrt_monotone (k := 1) (by linarith) hn not_indep_x
    linarith [sqrt_4x_le_x_over_tau_plus_tau (show 1 ≤ t by linarith), Real.log_nonneg (show 1 ≤ J by linarith)]
  have ok : ∀ l : ℝ, t ^ exponent_bound_formula_main_result_estimates n / 2 ≤ l → l ≤ t ^ exponent_bound_formula_main_result_estimates n → growth_parameters.valid_encoding_structure_conditional_midpoint_protocol ⟨J, l⟩ :=
      fun l hl hl' => by
    have house_pow_le_pow_house : t ^ (exponent_bound_formula_main_result_estimates n - 1) ≤ l :=
      calc t ^ (exponent_bound_formula_main_result_estimates n - 1) = t ^ (exponent_bound_formula_main_result_estimates n - 1) * 2 / 2 := by ring
        _ ≤ t ^ (exponent_bound_formula_main_result_estimates n - 1) * t / 2 := by gcongr; linarith
        _ = t ^ exponent_bound_formula_main_result_estimates n / 2 := by rw [← pow_succ, Nat.sub_add_cancel hb.1]
        _ ≤ l := hl
    refine ⟨hT, house_pow_le_pow_house, ?_, nonvanishing_log_representation⟩
    calc l ^ 530 ≤ (t ^ exponent_bound_formula_main_result_estimates n) ^ 530 :=
          pow_le_pow_left₀ (le_trans (by positivity) house_pow_le_pow_house) hl' 530
      _ ≤ J := by rwa [← pow_mul]
  have H := fun l hl hl' => all ⟨J, l⟩ (ok l hl hl')
  have e_t : ∀ s : Sc, scale_param s = t := fun _ => rfl
  intro Λ hΛ hd
  have hη : (0 : ℝ) < t⁻¹ ^ 2 := by positivity
  have eta_bound : t⁻¹ ^ 2 < 1 / 4 := by
    rw [inv_pow, inv_lt_comm₀ (by positivity) (by norm_num)]; nlinarith
  have hJC : J ≤ J ^ 10 := le_self_pow₀ (by linarith) (by omega)
  have ex := fun (p : Nat.Primes) (h₁ : J ^ 10 ≤ (p : ℕ)) (_ : ((p : ℕ) : ℝ) ≤ 2 * J ^ 10) =>
    construct_jacket_instance p _ Λ hη eta_bound (fun l hl => by
      obtain ⟨-, ⟨k₁, k₂, -⟩, k₃⟩ := H l (hΛ l hl).1 (hΛ l hl).2
      exact ⟨k₁.trans k₂, by simp only [pow_one] at k₃; linarith⟩) hd
      (by exact_mod_cast (seven_le_j.trans hJC).trans h₁)
  choose 𝒥 hKN S hL hS using ex
  refine ⟨𝒥, hKN, fun l j z L hz hz' log_height_upper_bound_height_bounds_and_monotonicity => ?_⟩
  have h_theta_param := ok l (hΛ l l.2).1 (hΛ l l.2).2
  obtain ⟨⟨-, hD, -⟩, ⟨k₁, k₂, -⟩, -⟩ := H l (hΛ l l.2).1 (hΛ l l.2).2
  have hz₀ : 10 * Sc.sc_log_nat_ceil_bound ⟨J, l⟩ n 10 ≤ z := by
    refine le_trans ?_ hz
    have : ((10 * ((n + 4) * 10 + 21) : ℕ) : ℝ) ≤ (exponent_bound_formula_main_result_estimates n * 530 : ℕ) := by
      exact_mod_cast hb.2.2.2
    have h2 := mul_le_mul_of_nonneg_right this (show 0 ≤ t by linarith)
    simp only [e_t] at hD
    push_cast at h2 hD ⊢
    linarith
  have hj : (j : ℕ) + 1 ≤ n := j.2
  have hdj := log_power_sqrt_monotone (k := (j : ℕ) + 1) (by linarith) hj not_indep_x
  have adm : lattice_approximation_construction.valid_params_structure n 6 (⟨J, l⟩ : Sc) := ⟨hn, by norm_num, hb.2.1, h_theta_param⟩
  obtain ⟨y, hy, hl⟩ := sizes (K := K) (d := d) (C := 2000) (s := ⟨J, l⟩)
      (fun p => S p.1 p.2.1 p.2.2 l) h adm
    (fun p => hL p.1 p.2.1 p.2.2 l) not_indep_x ((j : ℕ) + 1) hj z hz₀ hz' L log_height_upper_bound_height_bounds_and_monotonicity
  have h_sum_bound_3 := rational_sqrt_t_bound (show 1 ≤ t by linarith) hdj
  obtain ⟨option_condition, ht_result, cone_satisfaction⟩ := hl.mono (h_scaled := scaled_lambda ⟨J, l⟩ 5) (e' := scaled_lambda ⟨J, l⟩ 5) h_sum_bound_3 h_sum_bound_3
  refine ⟨y, option_condition, hy.fin, hy.mean, hy.range.2 _ (by simp [e_t]), ?_, hy.ht.trans ?_, ht_result, ?_⟩
  · exact top_le_iff.1 (hy.range.1 ▸ y.anti (by simp [e_t]))
  · have h1 := admissible_D_bound (b := exponent_bound_formula_main_result_estimates n) (show 1 ≤ t by linarith) hdj
        (by linarith [k₁.trans k₂])
      (hΛ l l.2).2 hb.1
    simp only [bounded_height_framework.schanuel_constants_2.ratio_mod_p, bounded_height_framework.schanuel_constants_2.inv_sq, e_t]
    push_cast at h1 ⊢
    linarith [h1]
  · intro p h₁ h₂ hp E I hE hI hI' hpr
    have h_depends_on_nonzero : DependsOn (fun ω => E ω ≠ int_to_zmod_reduction _ L ω) (I : Set pair_index_type_entropy_decomposition_determinant) := fun ω ω' hω => by
      simp only [int_to_zmod_reduction, depends_on_iff_ker_containment.2 hI hω, depends_on_iff_ker_containment.2 hI' hω]
    have := cone_satisfaction ⟨p, h₁, h₂⟩ hp E ⟨hE, (depends_on_measure_eq_finite_sum h_depends_on_nonzero).trans_le hpr⟩
    rw [hS p h₁ h₂ l j E hE]
    have h5 : (0 : ℝ) ≤ t⁻¹ ^ 5 := by positivity
    exact this.trans (by simp only [bounded_height_framework.schanuel_constants_2.scaled_lambda, e_t]; linarith)

end bounded_height_framework.E.main_result_estimates

end

end

namespace bounded_height_framework.E.main_result_estimates

open bounded_height_framework.E.lattice_approximation_construction

theorem sizes_instance : extended_range_error_bound := by
  have sum_decomposition : fold_decomposition := trivial_lattice_approximation_construction
  have h_indep_transform : indep_local_factorization := independent_transform_existence
  have h_applied_lemma : index_bound_condition_lattice_approximation_construction := main_theorem_lattice_approximation_construction_5
  have h_left_kernel_2 : base_parameter_bounds := base_parameter_bounds_under_tightness
  have h_pre_image_preserves : pre_monotonicity := pre_image_preserves_validity_and_bounds assembly_lattice_approximation_construction
  have h_extend_indep : box_averaged_covering := main_result_e_derived
      (main_result_module_lattice_approximation_construction sum_decomposition linear_combination_additivity_lattice_approximation_construction_2 linear_combination_split_distance_result) module_instance_declaration
  have matrix_reduction_2 : inductive_step_insert := main_assembly_theorem_lattice_approximation_construction section_main_theorem h_applied_lemma h_left_kernel_2 h_extend_indep
  have initial_approx_exists : base_configuration_exists := main_covering_inductive_result h_applied_lemma h_left_kernel_2 box_covering_initial_lattice_approximation_construction_2 matrix_reduction_2
  have h_error_bounds : truncation_and_sieve_error_bounds := approximation_extension_from_hypotheses h_applied_lemma h_left_kernel_2 h_indep_transform (approximation_error_bound_from_local_factorization h_indep_transform)
  have h_nonzero_degree_zero : base_level_property := opaque_main_theorem_lattice_approximation_construction h_applied_lemma h_left_kernel_2 initial_approx_exists
      (box_extension_covering_main sum_decomposition) local_data_implies_modular_function_existence h_error_bounds
    dense_step_one_cover_trivial dense_step_one_cover_refined_transfer ladder_top_level_identity_holds
  have h_lattice_equiv : inductive_step_multilevel :=
    lattice_exists inductive_step_bound_trivial h_pre_image_preserves (pre_preserves_triple_approximation assembly_lattice_approximation_construction h_pre_image_preserves) fintype_gauge_transform_commutes_with_pre
  have induction_step_x : level_inductive_step := main_assembly_inductive_step h_applied_lemma h_left_kernel_2
      (main_assembly_lattice_approximation_construction h_applied_lemma h_left_kernel_2 h_indep_transform metric_space_measurable_balls) h_error_bounds
    trivial_prop_wrapper_equivalence equiv_namespace_assembly main_theorem_assembly_lattice_approximation_construction h_lattice_equiv equivalence_distance_composition_lattice_approximation_construction_3
        (main_theorem_7 h_indep_transform) local_data_implies_modular_function_existence dense_step_one_cover_refined_transfer dense_step_two_cover_extension
  have h_2 : diagonal_level_construction := opaque_diagonal_level_construction h_applied_lemma h_left_kernel_2 dist_bound_namespace_assembly
  exact @main_size_bound_theorem h_applied_lemma h_nonzero_degree_zero induction_step_x h_2 midpoint_norm_inequality_main_result_estimates_3 main_result_E_section holds_main_result_estimates_2 tensor_balance_indicator_extended filtration_construction
      parameter_inequality_chain_instance parameter_satisfaction_main_result_estimates_3
    holds_main_result_estimates_3 closeness_of_transformed_sum_holds secondary_result_E_section tower_monotonicity_implies_norm_identity main_result_module_main_result_estimates five_hypothesis_conjunction_result main_implication_five_hypotheses
        main_implication_six_combine_fibres alias_of_rational_approximation
    three_hypothesis_conjunction_holds

end bounded_height_framework.E.main_result_estimates
