import Proofs.sieve_bilinear_implication_chain
import Proofs.q_power_monotonicity

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField height_bound_monomial_system

private theorem subadditivity_join {L : Type*} [Lattice L] [valued_lattice L] (a a' b b' : L) :
    valued_lattice.D1_lt_d (a ⊔ a') (b ⊔ b') ≤ valued_lattice.D1_lt_d a b + valued_lattice.D1_lt_d a' b' := by
  have right := valued_lattice.dist_sup_le a' b' b
  rw [sup_comm a', sup_comm b'] at right
  linarith [valued_lattice.edist_triangle_inequality (a ⊔ a') (b ⊔ a') (b ⊔ b'), valued_lattice.dist_sup_le a b a']

private theorem subadditivity_meet {L : Type*} [Lattice L] [valued_lattice L] (a a' b b' : L) :
    valued_lattice.D1_lt_d (a ⊓ a') (b ⊓ b') ≤ valued_lattice.D1_lt_d a b + valued_lattice.D1_lt_d a' b' := by
  have right := valued_lattice.dist_inf_le a' b' b
  rw [inf_comm a', inf_comm b'] at right
  linarith [valued_lattice.edist_triangle_inequality (a ⊓ a') (b ⊓ a') (b ⊓ b'), valued_lattice.dist_inf_le a b a']

private theorem count_bound_mu {A : masking_structure} {n : ℕ} {K : growth_data_sorting_network_permutation_bounds A n} (hK : K.parameter_constraints_scaled_element_existence) {c c' : ℕ} {X : ℝ}
    (hX : X ≤ ((c : ℝ) + c') * K.D₀) (hcc : c + c' ≤ K.Q ^ 9) :
    2 * X / (1 / (K.Q : ℝ) ^ 60) ≤ K.μ := by
  have h_sum_bound_18 : (c : ℝ) + c' ≤ (K.Q : ℝ) ^ 9 := by exact_mod_cast hcc
  have hD := hK.D0_pos
  have hq := hK.q_pow_pos 60
  have h_sub_ne_zero := hK.hundred_q_pow_i_le_q_pow_j (i := 9) (j := 20) (by norm_num)
  have quad_form_nonneg := (hK.q_pow_pos 9).le
  have e1 : (K.Q : ℝ) ^ 20 * K.D₀ ≤ K.μ / (K.Q : ℝ) ^ 60 :=
    calc (K.Q : ℝ) ^ 20 * K.D₀ ≤ K.S.η * K.μ := hK.Q_pow20_D0_le_eta_mu
      _ ≤ 1 / (K.Q : ℝ) ^ 60 * K.μ := mul_le_mul_of_nonneg_right hK.tr.2 hK.mu_one_nonneg_parameter_bounds_inequalities
      _ = K.μ / (K.Q : ℝ) ^ 60 := by ring
  have e2 : (K.Q : ℝ) ^ 20 * K.D₀ * (K.Q : ℝ) ^ 60 ≤ K.μ := (le_div_iff₀ hq).1 e1
  have g_inverse_lipschitz : 2 * X ≤ (K.Q : ℝ) ^ 20 * K.D₀ := by
    have eventually_property_c_at_top : 2 * (((c : ℝ) + c') * K.D₀) ≤ (K.Q : ℝ) ^ 20 * K.D₀ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith) hD.le
    linarith
  rw [div_div_eq_mul_div, div_one]
  exact (mul_le_mul_of_nonneg_right g_inverse_lipschitz hq.le).trans e2

theorem implication_chain_h_main_implication_chain_2 : implication_chain_e_sieve_bilinear_intersection_axioms := by
  intro embedding_bounds_implies_sieve_2 A n ι _ _ K dep τ a hK _ T T' U U' ϱ bound_3 c c' hT
  have density_zero_filter := embedding_bounds_implies_sieve_2 K.S
  obtain ⟨formal_deriv_coeff, formal_derivative_coeffwise, image_in_domain⟩ := hT
  have hD := hK.D0_pos
  have hμ := hK.mu_one_nonneg_parameter_bounds_inequalities
  refine ⟨fun h_kernel_cond hc => ?_, fun hT' hcc => ?_⟩
  · have hc' : (c : ℝ) ≤ c' := by exact_mod_cast hc
    exact ⟨formal_deriv_coeff, formal_derivative_coeffwise.trans (mul_le_mul_of_nonneg_right hc' hD.le),
      density_zero_filter.mono image_in_domain (mul_le_mul_of_nonneg_right hc' hμ) fun P _ hP E hE => (hP E hE).trans h_kernel_cond⟩
  obtain ⟨h_decompose, growth_condition_2, h_decomp⟩ := hT'
  obtain ⟨hsum, hsup, hinf, bsup, box_sup_bound⟩ := K.S.f_prime_additive.box.sup T T' formal_deriv_coeff h_decompose
  have hε : (0 : ℝ) < 1 / (K.Q : ℝ) ^ 60 := by
    have := hK.q_pow_pos 60
    positivity
  have hX : 4 - A.degree_2 T - A.degree_2 T' ≤ ((c : ℝ) + c') * K.D₀ := by linarith
  have h_factorization_13 := count_bound_mu hK hX hcc
  have count : (c : ℝ) * K.μ + c' * K.μ + 2 * (4 - A.degree_2 T - A.degree_2 T') / (1 / (K.Q : ℝ) ^ 60) ≤
      ((c + c' + 1 : ℕ) : ℝ) * K.μ := by
    push_cast
    linarith
  have h_density_filter_2 := density_zero_filter.and (density_zero_filter.and image_in_domain h_decomp) (density_zero_filter.ae_bound bsup hsum hε)
  have h_density_filter := density_zero_filter.and (density_zero_filter.and image_in_domain h_decomp) (density_zero_filter.ae_bound box_sup_bound hsum hε)
  refine ⟨⟨masking_structure.is_unit_submodule_sup formal_deriv_coeff h_decompose, ?_, density_zero_filter.mono h_density_filter_2 count fun P _ hP E hE => ?_⟩,
    ⟨masking_structure.good_closed_under_meet formal_deriv_coeff h_decompose, ?_, density_zero_filter.mono h_density_filter count fun P _ hP E hE => ?_⟩⟩
  · push_cast
    linarith
  · linarith [subadditivity_join (A.truncated_composition_in_kernel P T) (A.truncated_composition_in_kernel P T') (U P E) (U' P E),
      valued_lattice.edist_triangle_inequality (A.truncated_composition_in_kernel P (T ⊔ T')) (A.truncated_composition_in_kernel P T ⊔ A.truncated_composition_in_kernel P T') (U P E ⊔ U' P E),
      hP.1.1 E hE, hP.1.2 E hE, hP.2]
  · push_cast
    linarith
  · linarith [subadditivity_meet (A.truncated_composition_in_kernel P T) (A.truncated_composition_in_kernel P T') (U P E) (U' P E),
      valued_lattice.edist_triangle_inequality (A.truncated_composition_in_kernel P (T ⊓ T')) (A.truncated_composition_in_kernel P T ⊓ A.truncated_composition_in_kernel P T') (U P E ⊓ U' P E),
      hP.1.1 E hE, hP.1.2 E hE, hP.2]

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
