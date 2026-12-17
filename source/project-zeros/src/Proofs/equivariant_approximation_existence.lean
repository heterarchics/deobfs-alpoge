module
public import Proofs.additive_combinatorics_sieve_11
import Proofs.bilinear_integral_bound
import Proofs.sieve_weighted_measure
import Proofs.sieve_constant_bounds
import Proofs.admissible_witness_existence
import Proofs.gauss_sum_bounds
import Proofs.approximate_linear_combination
import Proofs.weighted_integral_cone
import Proofs.cone_lower_bounds
import Proofs.transport_shift_bounds
import Proofs.measurable_smoothed_bound
import Proofs.midpoint_distance_inequalities
import Proofs.interval_indicator_sum
import Proofs.trunc_indicator_sum
import Proofs.entropy_zmod_bound
import Proofs.katet_midpoint_bound
public import Proofs.parametric_inequality_bounds_2

@[expose] public section

open scoped NNReal BigOperators
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.normed_smul_metric_space

theorem main_approximation_existence_additive_combinatorics_sieve_3 (hH : uniform_nonempty_property) (hR : local_uniqueness_property) :
    ∃ c : ℕ, ∀ (w : main_construction_data_additive_combinatorics_sieve) (sc sc₁ : sieve_parameter_context) (g : Parameters),
      sc₁.n = 1 → sc₁.ω = sc.ω → sc₁.T = sc.T → sc₁.e = sc.e → sc₁.τ = sc.τ → sc₁.G = sc.G →
      sc₁.lo = sc.lo → sc₁.Y = sc.Y → main_hypothesis_bundle_main_sieve_estimate c sc g →
    ∀ (q₀ : Nat.Primes), (q₀ : ℝ) ≤ sc.T →
    ∀ (L : ℕ) (amf_construction : flat_sequence g L) (iA exponential_map_definition : ℕ), g.K ≤ 2 * L → Real.exp (L * g.η) ≤ q₀ * (1 - 1 / sc.T) →
      L ≤ iA → iA ≤ exponential_map_definition → exponential_map_definition ≤ g.K → (∀ i, iA ≤ i → i < exponential_map_definition → amf_construction.amf_construction i = 1) → (∀ i, exponential_map_definition ≤ i → amf_construction.amf_construction i = 0) →
      amf_construction.n ≤ sc.n →
    ∀ (n' b k : ℕ) (z : ℝ), amf_construction.n ≤ n' → n' + b ≤ k → sc.T ^ c ≤ (q₀ : ℝ) ^ b →
      sc.Y * (g.β * sc.T) ^ c ≤ (q₀ : ℝ) ^ n' → k * Real.log q₀ ≤ z → z ≤ sc.T →
    ∀ (bounding_function_computation_height_and_lattice_definitions rho_image_in_ball_2 : ℕ) [NeZero bounding_function_computation_height_and_lattice_definitions] [NeZero rho_image_in_ball_2], bounding_function_computation_height_and_lattice_definitions = (q₀ : ℕ) ^ (n' + b) → rho_image_in_ball_2 = (q₀ : ℕ) ^ k →
      sc.Y ^ sc.n * (g.β * sc.T) ^ (c * (sc.n + 1)) ≤ rho_image_in_ball_2 →
    ∀ (approx_condition : w.field_sieve_data sc₁ bounding_function_computation_height_and_lattice_definitions (g.interval_indicator_sum iA exponential_map_definition)) (JB : w.field_sieve_data sc rho_image_in_ball_2 (amf_construction.truncated_indicator_sum iA)),
    ∃ S : (product_finite_type → ZMod rho_image_in_ball_2) → w.A.M.F, Eqv S ∧
      (∀ X, uniform_random_variable X → (S X).step_mean = 0) ∧
      (∀ X, uniform_random_variable X → norm_from_origin (S X) ≤ 2 * Real.sqrt (2 * sc.T)) ∧
      (∀ X, uniform_random_variable X → ∀ (Δ : Type) [Fintype Δ] (Z : product_finite_type → Δ) (κ : Δ → ℤ), Indep X Z → Loc Z →
        H Z ≤ sc.T ^ 10 → (∀ d, |(κ d : ℝ)| ≤ sc.T) →
        dist (S (shift_label X (κ ∘ Z)) ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant Z) (S X ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant Z) ≤ (sc.T ^ 20)⁻¹) ∧
      (∀ X, uniform_random_variable X → ∀ (Δ : Type) (Z : product_finite_type → Δ), Loc Z → H Z ≤ sc.T ^ 10 →
        -(sc.T ^ 20)⁻¹ ≤ inner_product_form (S X) (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant Z)) ∧
      (∀ X, uniform_random_variable X → inner_product_form (S X) (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun ω => (X ω).val / (q₀ : ℕ) ^ n')) ≤ (sc.T ^ 20)⁻¹) ∧
      ∀ X, uniform_random_variable X →
        dist ((approx_condition.Y (fun ω => ((X ω).val : ZMod bounding_function_computation_height_and_lattice_definitions)) ⊞₂
              (⌈sc.T ^ 3⌉₊ : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun ω => (X ω).val / (q₀ : ℕ) ^ n')) ⊞₂
            (JB.Y X ⊞₂ (⌈sc.T ^ 3⌉₊ : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun ω => (X ω).val / (q₀ : ℕ) ^ n')))
          (S X ⊞₂ (2 * ⌈sc.T ^ 3⌉₊ : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun ω => (X ω).val / (q₀ : ℕ) ^ n')) ≤
          (sc.T ^ 3)⁻¹ := by
  obtain ⟨cH, h_card_mul_le⟩ := existence_of_bound_c_for hH
  obtain ⟨cF, hcF⟩ := lift_fiber_construction hH hR
  obtain ⟨m, h_m_def⟩ : ∃ m : ℕ, m = 20 * cF + 60 := ⟨_, rfl⟩
  obtain ⟨c, h_c_def_4⟩ : ∃ c : ℕ, c = 1000 * (m + 1) * (cH + 1) * (cF + 1) := ⟨_, rfl⟩
  refine ⟨c, ?_⟩
  intro w sc sc₁ g one_mem_n one_minus_omega_ne h_one_in_sup h_aeval_invariance fderiv_bound h_one_minus_nonzero h_sieve_component x0_lower_bound sieve_card_bound q₀ hq₀ L amf_construction iA exponential_map_definition hK hypothesis_ref h_one_le_pow_13 h_compat htA h_locally_finite_type_3 h_f_ne_zero_2
    val_3 n' b k z hn' hk hb h_scale_bound_3 h_k_lt_z hypothesis_z bounding_function_computation_height_and_lattice_definitions rho_image_in_ball_2 _ _ h_coeff_bounded h_choose_property height_product_bound_height_invariance_and_dependence approx_condition JB
  obtain ⟨h_sc_lower_bound, analytic_approx, valuation_subring_integral, beta_ne_zero, hce, hc1, obtain_pair_3, h_first_component, unitary_inverse_product, unitary_property, one_le_exp_beta, hX1, mul_support_subset, h_unitary_cond, t_pow_le_truncation, h_homogeneous_2, h_remaining_29, h_lo_bounded,
    sc_t_lower_bound, log_beta_bound, he0, subordinate_pair, hm1, h_product_lower_bound_2, isderm_implies_homogeneity, chain_edge_pos, hTm, hee, h_sum_bound_delta_pow, h_one_le_g, h_pow_lt_one, h_r_bound_le_qy, norm_eq_self_2, q_zero_pow_k, h_q0_ge_one, h_hgq, h_rho_pos_2,
    h_trans, h_strict_witness, h_rho_bound_8, implies_chain_step, h_det_norm_lower_bound, h_exact_bound, hTY, h_log_lower_bound_9, sc_mul_gk_le_s, h_one_mul, beta_pow_bound_2, h_pow_le_pow_11, h_chain_le, h_bound_34, h_mult_eq_one, two_t_le_t_sq, h_power_bound_29,
    h_div_inv, h_cont_within, h_order_cond, h_chain_link, h_ideal_approx, h_approximation_bound_2, h_bilinear_bound_4, h_single_le_sum, h_beta_bound_10, ten_le_t_pow_c, h_bound_113, h_bounding_fn_eq, bounding_function_height, h_t_le_sq, named_assignment,
    first_component, h_inv_t_le_one, hτ', h_lambda_nonneg_2⟩ :=
    large_parametric_inequalities cH cF m c h_m_def h_c_def_4 sc g sieve_card_bound q₀ hq₀ L amf_construction iA exponential_map_definition hK hypothesis_ref h_one_le_pow_13 h_compat htA h_locally_finite_type_3 h_f_ne_zero_2 val_3 n' b k
      z hn' hk hb h_scale_bound_3 h_k_lt_z hypothesis_z bounding_function_computation_height_and_lattice_definitions rho_image_in_ball_2 h_coeff_bounded h_choose_property height_product_bound_height_invariance_and_dependence
  set T := sc.T with ht_def
  set extract_a_component_from_tuple : ℝ := (T ^ m)⁻¹ with h_approx_main
  set automorphic_function_with_character : ℝ := max sc.G ((g.β * T ^ m) ^ cH) with h_extra_prop
  have mono_estimates := sieve_card_bound
  obtain ⟨⟨he, h_tau_fixed_2⟩, opaque_proposition_trivial_proof, k_eta_bound_2, h_bound_122, term_vdaxts, card_prod_le_nb, term_vhdacr, volume_real_thin_eq, h_bound_plus_kappa⟩ := mono_estimates
  let scalar_form_under_central_commutation : sieve_parameter_context :=
    { ω := sc.ω, n := 1, T := T, e := extract_a_component_from_tuple, τ := g.β⁻¹, G := automorphic_function_with_character, lo := sc.lo, Y := sc.Y, scaled_component_has := sc.scaled_component_has,
      n_at_least_one := le_rfl, log_bound_34 := by simpa using sc_t_lower_bound, sc_T_lower_bound := sc.sc_T_lower_bound, t_upper_bound := h_sum_bound_delta_pow, chain_edge_lengths_positive := chain_edge_pos,
      linear_log_cubic_bound := by rw [one_div]; exact inv_anti₀ valuation_subring_integral hTm, tau_positive_2 := inv_pos.mpr beta_ne_zero, tau_le_bound_2 := h_cont_within,
      scale_bound := by rw [h_approx_main, div_inv_eq_mul]; exact h_div_inv }
  have h_det_in_set : Nonempty (w.field_sieve_data scalar_form_under_central_commutation rho_image_in_ball_2 (g.interval_indicator_sum iA exponential_map_definition)) :=
    h_card_mul_le w scalar_form_under_central_commutation g (T ^ m) hTm le_rfl
      ⟨opaque_proposition_trivial_proof.trans hTm, k_eta_bound_2.trans hTm, h_order_cond, h_chain_le.trans (h_chain_link.trans term_vdaxts), h_chain_le.trans (h_chain_link.trans card_prod_le_nb),
        term_vhdacr, h_ideal_approx (inv_anti₀ (by positivity)
          (by rw [← pow_mul]; exact t_pow_le_truncation unitary_property)), h_bound_plus_kappa⟩
      (le_max_right _ _) (inv_anti₀ (by positivity) h_order_cond) le_rfl _ rho_image_in_ball_2
      h_approximation_bound_2 h_bilinear_bound_4 h_single_le_sum
      (by
        show sc.Y ^ 1 * (g.β * T ^ m) ^ cH ≤ rho_image_in_ball_2
        rw [pow_one]
        exact (mul_le_mul_of_nonneg_left (h_chain_le.trans (h_homogeneous_2 le_rfl)) (by positivity)).trans
          (h_rho_bound_8 unitary_property))
      h_trans
  obtain ⟨h_obtain_result⟩ := h_det_in_set
  obtain ⟨h_scale_matroid, approx_cond_2⟩ := main_construction_data_additive_combinatorics_sieve.field_sieve_data.scale_module w approx_condition (sc' := scalar_form_under_central_commutation) one_minus_omega_ne.symm one_mem_n.symm h_sieve_component.symm x0_lower_bound.symm h_one_in_sup.le
    (h_aeval_invariance.le.trans hee) (h_one_minus_nonzero.le.trans (le_max_left _ _)) (h_tau_fixed_2.trans fderiv_bound.symm.le)
    (by
      show 10 * sc.Y ^ 1 ≤ g.β⁻¹ * bounding_function_computation_height_and_lattice_definitions
      rw [pow_one, ← div_eq_inv_mul, le_div_iff₀ beta_ne_zero]
      linarith only [bounding_function_height])
  set V : (product_finite_type → ZMod rho_image_in_ball_2) → product_finite_type → ℕ := fun X ω => (X ω).val / (q₀ : ℕ) ^ n' with hV
  set r : ℝ≥0 := (⌈T ^ 3⌉₊ : ℝ≥0) with hr
  have hr1 : 1 ≤ r := by
    have h : 0 < ⌈T ^ 3⌉₊ := Nat.ceil_pos.mpr (by positivity)
    simp only [hr]
    exact_mod_cast h
  have h_shift_degree_eq : ∀ X : product_finite_type → ZMod rho_image_in_ball_2, uniform_random_variable X →
      dist (approx_condition.Y (fun ω => ((X ω).val : ZMod bounding_function_computation_height_and_lattice_definitions)) ⊞₂ r • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (V X))
        (h_obtain_result.Y X ⊞₂ r • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (V X)) ≤ 50 * extract_a_component_from_tuple := by
    intro X hX
    have h := main_construction_data_additive_combinatorics_sieve.field_sieve_data.dist_smoothed_Y_bound w (sc := scalar_form_under_central_commutation) (q := rho_image_in_ball_2) (qc := bounding_function_computation_height_and_lattice_definitions) (Ω := (q₀ : ℕ) ^ n')
      (u := (q₀ : ℕ) ^ b) (v' := (q₀ : ℕ) ^ (k - (n' + b)))
      (by rw [h_choose_property, h_coeff_bounded, ← pow_add]; congr 1; omega) (by rw [h_coeff_bounded, pow_add]) rfl h_obtain_result h_scale_matroid hX
      (c := fun ω => ((X ω).val : ZMod bounding_function_computation_height_and_lattice_definitions)) (fun ω => by rw [ZMod.val_natCast])
      (by
        show 10 * sc.Y ≤ g.β⁻¹ * (((q₀ : ℕ) ^ n' : ℕ) : ℝ)
        push_cast
        rw [← div_eq_inv_mul, le_div_iff₀ beta_ne_zero]
        linarith only [h_bound_113]) hr1
    rw [approx_cond_2] at h
    exact h
  obtain ⟨h_increment_exponent_2, h_increment_exponent⟩ := main_construction_data_additive_combinatorics_sieve.approximation_structure_field_sieve_construction.forget_restriction w h_approximation_bound_2 h_obtain_result.toapproximation_structure_field_sieve_construction
    (n := sc.n) sc.n_at_least_one
  obtain ⟨h_mono_result, h_mono_result_3⟩ := main_construction_data_additive_combinatorics_sieve.approximation_structure_field_sieve_construction.mono w JB.toapproximation_structure_field_sieve_construction (R' := automorphic_function_with_character) (B' := automorphic_function_with_character) (e' := extract_a_component_from_tuple) (τ' := g.β⁻¹)
    (ε' := extract_a_component_from_tuple) (le_max_left _ _) (le_max_left _ _) hee h_tau_fixed_2 hee
  set e' : ℝ := 120 * extract_a_component_from_tuple with coroot_commutes_with_other_e
  set G' : ℝ := 10 ^ 6 * T ^ 20 * automorphic_function_with_character with hG'
  let sc' : sieve_parameter_context :=
    { ω := sc.ω, n := sc.n, T := T ^ 20, e := e', τ := g.β⁻¹, G := G', lo := sc.lo, Y := sc.Y,
      scaled_component_has := sc.scaled_component_has, n_at_least_one := sc.n_at_least_one, log_bound_34 := sc.log_bound_34.trans h_t_le_sq, sc_T_lower_bound := h_sc_lower_bound.trans h_t_le_sq,
      t_upper_bound := named_assignment, chain_edge_lengths_positive := by positivity, linear_log_cubic_bound := h_inv_t_le_one, tau_positive_2 := inv_pos.mpr beta_ne_zero, tau_le_bound_2 := hτ',
      scale_bound := h_lambda_nonneg_2 }
  set a : Fin 2 → ℕ → ℝ → ℝ≥0 := ![g.interval_indicator_sum iA exponential_map_definition, amf_construction.truncated_indicator_sum iA] with ha
  let J : ∀ i : Fin 2, w.approximation_structure_field_sieve_construction sc'.ω rho_image_in_ball_2 sc'.n (a i) automorphic_function_with_character automorphic_function_with_character extract_a_component_from_tuple sc'.τ extract_a_component_from_tuple :=
    Fin.cases (motive := fun i => w.approximation_structure_field_sieve_construction sc'.ω rho_image_in_ball_2 sc'.n (a i) automorphic_function_with_character automorphic_function_with_character extract_a_component_from_tuple sc'.τ extract_a_component_from_tuple)
      h_increment_exponent_2
      (Fin.cases (motive := fun i => w.approximation_structure_field_sieve_construction sc'.ω rho_image_in_ball_2 sc'.n (a i.succ) automorphic_function_with_character automorphic_function_with_character extract_a_component_from_tuple sc'.τ extract_a_component_from_tuple)
        h_mono_result finZeroElim)
  have iter_join_eq : (fun m μ => ∑ i : Fin 2, (fun _ => (1 : ℝ≥0)) i * a i m μ) = (amf_construction.trunc amf_construction.n).iterative_join := by
    rw [flat_sequence.trunc_eq_additive_combinatorics_sieve, ← partition_sum_identity amf_construction hK h_one_le_pow_13 h_compat htA h_locally_finite_type_3 h_f_ne_zero_2]
    funext m μ
    simp [a, Fin.sum_univ_two]
  obtain ⟨S', hS'⟩ := main_construction_data_additive_combinatorics_sieve.existence_of_combined_jacobian_sc w (sc := sc') Finset.univ (N := 2) (by simp) (by norm_num) a (fun _ => 1) J
    chain_edge_pos.le
    (by
      intro i _
      fin_cases i
      · exact ⟨h_approximation_bound_2.1, h_approximation_bound_2.2.1, h_approximation_bound_2.2.2.1, fun m hm => h_approximation_bound_2.2.2.2 m (sc.n_at_least_one.trans hm)⟩
      · exact JB.iterative_join)
    (by
      intro i _
      fin_cases i
      · exact h_obtain_result.supp
      · exact JB.supp)
    (fun _ _ => le_rfl)
    (fun m μ => (congrFun (congrFun iter_join_eq m) μ).le.trans (CoefficientData.S_bounded_by_one _ m μ))
    chain_edge_pos
    (by
      show ((2 : ℕ) : ℝ) * extract_a_component_from_tuple + e' / 2 ≤ e'
      rw [coroot_commutes_with_other_e]; push_cast; linarith only [chain_edge_pos])
    (by
      show 60 * ((2 : ℕ) : ℝ) * extract_a_component_from_tuple ≤ e'
      rw [coroot_commutes_with_other_e]; push_cast; linarith only [chain_edge_pos])
    h_one_le_g
    (by
      show Real.log (automorphic_function_with_character / extract_a_component_from_tuple) ≤ T ^ 20
      rw [h_approx_main, div_inv_eq_mul]
      have h1 : (automorphic_function_with_character * T ^ m) ^ 20 ≤ sc.Y ^ 2 := h_div_inv.trans sc.lambda_le_Y_squared
      have h2 := Real.log_le_log (by positivity) h1
      rw [Real.log_pow, Real.log_pow] at h2
      push_cast at h2
      linarith only [h2, sc_t_lower_bound, h_t_le_sq, valuation_subring_integral])
    (by
      show ((2 : ℕ) : ℝ) ≤ Real.exp (T ^ 20)
      have := Real.add_one_le_exp (T ^ 20)
      push_cast
      linarith only [this, h_sc_lower_bound, h_t_le_sq])
    (by
      show 10 ^ 5 * ((2 : ℕ) : ℝ) ^ 2 * T ^ 20 * automorphic_function_with_character ≤ G'
      rw [hG']
      push_cast
      calc 10 ^ 5 * (2 : ℝ) ^ 2 * T ^ 20 * automorphic_function_with_character = 4 * 10 ^ 5 * (T ^ 20 * automorphic_function_with_character) := by ring
        _ ≤ 10 ^ 6 * (T ^ 20 * automorphic_function_with_character) := mul_le_mul_of_nonneg_right (by norm_num) (by     positivity)
        _ = 10 ^ 6 * T ^ 20 * automorphic_function_with_character := by ring)
    (by
      show 10 * sc.Y ^ sc.n ≤ g.β⁻¹ * rho_image_in_ball_2
      rw [← div_eq_inv_mul, le_div_iff₀ beta_ne_zero]
      have h1 : (g.β * T) ^ c ≤ (g.β * T) ^ (c * (sc.n + 1)) :=
        h_homogeneous_2 (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
      calc 10 * sc.Y ^ sc.n * g.β = sc.Y ^ sc.n * (10 * g.β) := by ring
        _ ≤ sc.Y ^ sc.n * (g.β * T) ^ (c * (sc.n + 1)) :=
            mul_le_mul_of_nonneg_left (h_beta_bound_10.trans h1) (by positivity)
        _ ≤ rho_image_in_ball_2 := height_product_bound_height_invariance_and_dependence)
    (h_hgq.trans h_t_le_sq)
  obtain ⟨S'', hS''⟩ := main_construction_data_additive_combinatorics_sieve.field_sieve_data.transport_function_equality w iter_join_eq S'
  have quadratic_form_decomp : ∀ X, S'.Y X = h_obtain_result.Y X ⊞₂ JB.Y X := by
    intro X
    rw [hS', binary_sum_eq_add]
    simp only [one_smul]
    congr 1
    · show h_increment_exponent_2.Y X = h_obtain_result.Y X
      rw [h_increment_exponent]
    · show h_mono_result.Y X = JB.Y X
      rw [h_mono_result_3]
  have loc_instance_2 : ∀ X : product_finite_type → ZMod rho_image_in_ball_2, uniform_random_variable X → Loc (V X) :=
    fun X hX => Loc.comp' hX.1 (fun x : ZMod rho_image_in_ball_2 => x.val / (q₀ : ℕ) ^ n')
  have special_repr_impl : ∀ X : product_finite_type → ZMod rho_image_in_ball_2, uniform_random_variable X → H (V X) ≤ T := fun X hX => (entropy_bound_log_q hX _).trans h_hgq
  have h_beta_t_pow_bound : g.β * T ^ 20 ≤ (g.β * T) ^ 20 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ one_le_exp_beta (by norm_num)) (by positivity)
  have h_cf_le_c_2 : 20 * cF ≤ c := h_first_component (by omega)
  have h_pow_le_36 : (T ^ 20) ^ cF ≤ T ^ c := by rw [← pow_mul]; exact t_pow_le_truncation h_cf_le_c_2
  have h_pow_bound_41 : (g.β * T ^ 20) ^ cF ≤ (g.β * T) ^ c := by
    calc (g.β * T ^ 20) ^ cF ≤ ((g.β * T) ^ 20) ^ cF := pow_le_pow_left₀ (by positivity) h_beta_t_pow_bound cF
      _ = (g.β * T) ^ (20 * cF) := (pow_mul _ _ _).symm
      _ ≤ (g.β * T) ^ c := h_homogeneous_2 h_cf_le_c_2
  have h_param_estimates : main_hypothesis_bundle_main_sieve_estimate cF sc' g := by
    refine ⟨⟨?_, le_rfl⟩, opaque_proposition_trivial_proof.trans h_t_le_sq, k_eta_bound_2.trans h_t_le_sq, h_pow_le_36.trans h_bound_122, h_pow_bound_41.trans term_vdaxts, h_pow_bound_41.trans card_prod_le_nb,
      term_vhdacr, h_ideal_approx (inv_anti₀ (by positivity) h_pow_le_36), h_bound_plus_kappa⟩
    show 120 * extract_a_component_from_tuple ≤ ((T ^ 20) ^ cF)⁻¹
    have h1 : T ^ (20 * cF + 60) ≤ T ^ m := t_pow_le_truncation isderm_implies_homogeneity
    have h2 : (120 : ℝ) ≤ T ^ 60 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h_sc_lower_bound 60)
    have h3 : 120 * T ^ (20 * cF) ≤ T ^ m := by
      calc 120 * T ^ (20 * cF) ≤ T ^ 60 * T ^ (20 * cF) := mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = T ^ (20 * cF + 60) := by ring
        _ ≤ T ^ m := h1
    rw [h_approx_main, ← pow_mul, inv_eq_one_div, inv_eq_one_div, mul_one_div,
      div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [h3]
  have h_morphism_eval_4 : ∀ X : product_finite_type → ZMod rho_image_in_ball_2, uniform_random_variable X → inner_product_form (S'.Y X) (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (V X)) ≤ (T ^ 20)⁻¹ := by
    intro X hX
    have key : ∀ (q : ℕ) [NeZero q], q = (q₀ : ℕ) ^ k → ∀ (J : w.field_sieve_data sc' q (amf_construction.trunc amf_construction.n).iterative_join)
        (X : product_finite_type → ZMod q), uniform_random_variable X →
        inner_product_form (J.Y X) (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun ω => (X ω).val / (q₀ : ℕ) ^ n') ≤ 1 / sc'.T := by
      intro q _ hq J X hX
      subst hq
      refine hcF w sc' g h_param_estimates q₀ (hq₀.trans h_t_le_sq) L amf_construction val_3 ?_ k n' hn' (by omega) ?_ ?_ J X hX
      · refine hypothesis_ref.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
        have : 1 / T ^ 20 ≤ 1 / T := one_div_le_one_div_of_le valuation_subring_integral h_t_le_sq
        show 1 - 1 / T ≤ 1 - 1 / T ^ 20
        linarith only [this]
      · show sc.Y ^ sc.n * (g.β * T ^ 20) ^ (cF * (sc.n + 1)) ≤ ((q₀ : ℕ) : ℝ) ^ k
        have h1 : (g.β * T ^ 20) ^ (cF * (sc.n + 1)) ≤ (g.β * T) ^ (c * (sc.n + 1)) := by
          rw [pow_mul, pow_mul]
          exact pow_le_pow_left₀ (by positivity) h_pow_bound_41 _
        calc sc.Y ^ sc.n * (g.β * T ^ 20) ^ (cF * (sc.n + 1)) ≤ sc.Y ^ sc.n * (g.β * T) ^ (c * (sc.n + 1)) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ ≤ rho_image_in_ball_2 := height_product_bound_height_invariance_and_dependence
          _ = ((q₀ : ℕ) : ℝ) ^ k := by rw [q_zero_pow_k]
      · show ((q₀ : ℕ) : ℝ) ^ k ≤ Real.exp (T ^ 20)
        rw [← q_zero_pow_k]
        exact h_trans.trans (Real.exp_le_exp.mpr h_t_le_sq)
    have h := key rho_image_in_ball_2 h_choose_property S'' X hX
    rw [hS''] at h
    simpa [one_div] using h
  refine ⟨S'.Y, S'.eqv, fun X hX => S'.mean X hX, ?_, ?_, ?_, h_morphism_eval_4, ?_⟩
  ·
    intro X hX
    have h := main_construction_data_additive_combinatorics_sieve.field_sieve_data.squared_norm_approx_error_bound w S' hX
    have gram_det_result : weighted_integral_sum_additive_combinatorics_sieve sc'.n (fun m μ => ∑ i ∈ Finset.univ, (fun _ => (1 : ℝ≥0)) i * a i m μ)
        (fun m μ => ∑ i ∈ Finset.univ, (fun _ => (1 : ℝ≥0)) i * a i m μ) ≤ T := by
      rw [iter_join_eq]
      exact (bilinear_form_bound_additive_combinatorics_sieve_3 (CoefficientData.evaluation_bound_under_condition _) (CoefficientData.S_bounded_by_one _) S''.iterative_join.1).trans sc_mul_gk_le_s
    have h_sum_bound_3 : 100 * sc'.e * sc'.T ≤ 1 := by
      show 100 * e' * T ^ 20 ≤ 1
      rw [coroot_commutes_with_other_e, show 100 * (120 * extract_a_component_from_tuple) * T ^ 20 = 12000 * extract_a_component_from_tuple * T ^ 20 by ring]
      exact h_exact_bound (by omega) (by norm_num) (by norm_num) chain_edge_pos.le le_rfl
    have h2 : norm_from_origin (S'.Y X) ^ 2 ≤ 8 * T := by
      have := (abs_le.mp h).2
      linarith only [this, gram_det_result, h_sum_bound_3, analytic_approx]
    have h3 : Real.sqrt (8 * T) = 2 * Real.sqrt (2 * T) := by
      rw [show (8 : ℝ) * T = 2 ^ 2 * (2 * T) by ring, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    rw [← h3, ← Real.sqrt_sq (norm_nonneg_normed_cone_structure_3 (S'.Y X))]
    exact Real.sqrt_le_sqrt h2
  ·
    intro X hX Δ _ Z κ hXZ one_point_weighted_sum_probabilistic_independence_bounds h_intro_var_19 hκ
    have hq4 : 4 * T * g.β ≤ rho_image_in_ball_2 := by
      have h1 : (g.β * T) ^ 2 ≤ (g.β * T) ^ c := h_homogeneous_2 (by omega)
      have h2 : sc.Y * (g.β * T) ^ c ≤ rho_image_in_ball_2 := h_rho_bound_8 le_rfl
      have h3 : (g.β * T) ^ c ≤ sc.Y * (g.β * T) ^ c := le_mul_of_one_le_left (by positivity) h_r_bound_le_qy
      have h4 : 4 * T * g.β ≤ (g.β * T) ^ 2 := by
        rw [sq]; nlinarith only [hX1, mul_support_subset, h_sc_lower_bound, beta_ne_zero, h_unitary_cond]
      linarith only [h1, h2, h3, h4]
    have h := main_construction_data_additive_combinatorics_sieve.field_sieve_data.dist_bound_with_local_map w S' hX one_point_weighted_sum_probabilistic_independence_bounds hXZ
      (h_intro_var_19.trans ((t_pow_le_truncation (show 10 ≤ 20 by norm_num)).trans named_assignment)) κ (fun d => by
        refine (hκ d).trans ?_
        show T ≤ g.β⁻¹ * rho_image_in_ball_2 / 4
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 4), ← div_eq_inv_mul, le_div_iff₀ beta_ne_zero]
        linarith only [hq4])
    refine h.trans ?_
    show 50 * e' ≤ (T ^ 20)⁻¹
    rw [inv_eq_one_div, le_div_iff₀ (by positivity), coroot_commutes_with_other_e,
      show 50 * (120 * extract_a_component_from_tuple) * T ^ 20 = 6000 * extract_a_component_from_tuple * T ^ 20 by ring]
    exact h_exact_bound (by omega) (by norm_num) (by norm_num) chain_edge_pos.le le_rfl
  ·
    intro X hX Δ Z one_point_weighted_sum_probabilistic_independence_bounds h_intro_var_19
    have h := main_construction_data_additive_combinatorics_sieve.field_sieve_data.lower_bound_y_x_z w S' hX one_point_weighted_sum_probabilistic_independence_bounds (h_intro_var_19.trans (t_pow_le_truncation (show 10 ≤ 20 by norm_num)))
    refine le_trans ?_ h
    apply neg_le_neg
    show 100 * e' * T ^ 20 ≤ (T ^ 20)⁻¹
    rw [inv_eq_one_div, le_div_iff₀ (by positivity), coroot_commutes_with_other_e,
      show 100 * (120 * extract_a_component_from_tuple) * T ^ 20 * T ^ 20 = 12000 * extract_a_component_from_tuple * T ^ 40 by ring]
    exact h_exact_bound (by omega) (by norm_num) (by norm_num) chain_edge_pos.le le_rfl
  ·
    intro X hX
    have hA2 : norm_from_origin (h_obtain_result.Y X) ^ 2 ≤ T + 1 := by
      have h := (abs_le.mp (main_construction_data_additive_combinatorics_sieve.field_sieve_data.squared_norm_approx_error_bound w h_obtain_result hX)).2
      have hg : weighted_integral_sum_additive_combinatorics_sieve scalar_form_under_central_commutation.n (g.interval_indicator_sum iA exponential_map_definition) (g.interval_indicator_sum iA exponential_map_definition) ≤ T := by
        refine (bilinear_form_bound_additive_combinatorics_sieve_3 h_bilinear_bound_4 h_single_le_sum h_approximation_bound_2.1).trans ?_
        show ((1 : ℕ) : ℝ) * (g.K * g.η) ≤ T
        rw [Nat.cast_one, one_mul]; exact h_one_mul
      have h_sum_bound_3 : 100 * scalar_form_under_central_commutation.e * scalar_form_under_central_commutation.T ≤ 1 := by
        show 100 * extract_a_component_from_tuple * T ≤ 1
        have := h_exact_bound (j := 1) (C := 100) (by omega) (by norm_num) (by norm_num) chain_edge_pos.le le_rfl
        simpa using this
      linarith only [h, hg, h_sum_bound_3]
    have etale_lifting_3 : norm_from_origin (JB.Y X) ^ 2 ≤ T + 1 := by
      have h := (abs_le.mp (main_construction_data_additive_combinatorics_sieve.field_sieve_data.squared_norm_approx_error_bound w JB hX)).2
      have consistent_weighting_2 : g.consistent_weighting (amf_construction.truncated_indicator_sum iA) := by
        rw [← amf_construction.t_eq_t (h_compat.trans htA)]; exact CoefficientData.evaluation_bound_under_condition _
      have b_le_g_sub_u : ∀ m μ, amf_construction.truncated_indicator_sum iA m μ ≤ 1 := by
        rw [← amf_construction.t_eq_t (h_compat.trans htA)]; exact CoefficientData.S_bounded_by_one _
      have hg : weighted_integral_sum_additive_combinatorics_sieve sc.n (amf_construction.truncated_indicator_sum iA) (amf_construction.truncated_indicator_sum iA) ≤ T :=
        (bilinear_form_bound_additive_combinatorics_sieve_3 consistent_weighting_2 b_le_g_sub_u JB.iterative_join.1).trans sc_mul_gk_le_s
      have h_sum_bound_3 : 100 * sc.e * sc.T ≤ 1 := by
        have := h_exact_bound (j := 1) (C := 100) (by omega) (by norm_num) (by norm_num) he0.le he
        simpa using this
      linarith only [h, hg, h_sum_bound_3]
    have hΔ : inner_product_form (h_obtain_result.Y X ⊞₂ JB.Y X) (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (V X)) - inner_product_form (h_obtain_result.Y X) (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (V X)) -
        inner_product_form (JB.Y X) (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (V X)) ≤ 3 * (T ^ 20)⁻¹ := by
      have h1 : inner_product_form (h_obtain_result.Y X ⊞₂ JB.Y X) (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (V X)) ≤ (T ^ 20)⁻¹ := by
        rw [← quadratic_form_decomp X]; exact h_morphism_eval_4 X hX
      have h2 := main_construction_data_additive_combinatorics_sieve.field_sieve_data.lower_bound_y_x_z w h_obtain_result hX (loc_instance_2 X hX) (special_repr_impl X hX)
      have h3 := main_construction_data_additive_combinatorics_sieve.field_sieve_data.lower_bound_y_x_z w JB hX (loc_instance_2 X hX) (special_repr_impl X hX)
      have h2' : 100 * scalar_form_under_central_commutation.e * scalar_form_under_central_commutation.T ≤ (T ^ 20)⁻¹ := by
        show 100 * extract_a_component_from_tuple * T ≤ (T ^ 20)⁻¹
        rw [inv_eq_one_div, le_div_iff₀ (by positivity),
          show 100 * extract_a_component_from_tuple * T * T ^ 20 = 100 * extract_a_component_from_tuple * T ^ 21 by ring]
        exact h_exact_bound (by omega) (by norm_num) (by norm_num) chain_edge_pos.le le_rfl
      have h_g3_fixed : 100 * sc.e * sc.T ≤ (T ^ 20)⁻¹ := by
        rw [inv_eq_one_div, le_div_iff₀ (by positivity),
          show 100 * sc.e * T * T ^ 20 = 100 * sc.e * T ^ 21 by ring]
        exact h_exact_bound (h_first_component (by omega)) (by norm_num) (by norm_num) he0.le he
      linarith only [h1, h2, h3, h2', h_g3_fixed]
    have hM := metric_space_triple_midpoint_bound (h_obtain_result.Y X) (JB.Y X) (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (V X)) h_sc_lower_bound hA2 etale_lifting_3 hΔ
    have hC := h_shift_degree_eq X hX
    rw [quadratic_form_decomp X]
    have hsplit : dist ((approx_condition.Y (fun ω => ((X ω).val : ZMod bounding_function_computation_height_and_lattice_definitions)) ⊞₂ r • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (V X)) ⊞₂
          (JB.Y X ⊞₂ r • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (V X)))
        ((h_obtain_result.Y X ⊞₂ r • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (V X)) ⊞₂ (JB.Y X ⊞₂ r • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (V X))) ≤ 50 * extract_a_component_from_tuple := by
      refine (op_lipschitz _ _ _ _).trans ?_
      rw [dist_self, add_zero]; exact hC
    have scaled_lambda_le : 50 * extract_a_component_from_tuple ≤ (T ^ 3)⁻¹ / 2 := by
      rw [inv_eq_one_div, div_div, le_div_iff₀ (by positivity),
        show 50 * extract_a_component_from_tuple * (T ^ 3 * 2) = 100 * extract_a_component_from_tuple * T ^ 3 by ring]
      exact h_exact_bound (by omega) (by norm_num) (by norm_num) chain_edge_pos.le le_rfl
    calc _ ≤ _ := dist_triangle _ ((h_obtain_result.Y X ⊞₂ r • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (V X)) ⊞₂
            (JB.Y X ⊞₂ r • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (V X))) _
      _ ≤ 50 * extract_a_component_from_tuple + (T ^ 3)⁻¹ / 2 := add_le_add hsplit hM
      _ ≤ (T ^ 3)⁻¹ := by linarith only [scaled_lambda_le]

end additive_combinatorics_sieve
