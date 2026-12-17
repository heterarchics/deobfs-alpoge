import Proofs.bounded_set_implication_chain
import Proofs.q_power_monotonicity_2
import Proofs.translated_set_distance

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework_2.E.ultrafilter_limit_structure_reduction_valuation_roth
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework_2.E.homogeneous_eval_membership_relation bounded_height_framework_2.E.compatible_shift_sequences

private theorem subadditivity_join {L : Type*} [Lattice L] [valued_lattice L] (a a' b b' : L) :
    valued_lattice.discr_abs_ge_one (a ⊔ a') (b ⊔ b') ≤ valued_lattice.discr_abs_ge_one a b + valued_lattice.discr_abs_ge_one a' b' := by
  have right := valued_lattice.dist_sup_le_dist a' b' b
  rw [sup_comm a', sup_comm b'] at right
  linarith [valued_lattice.triangle_inequality_relation (a ⊔ a') (b ⊔ a') (b ⊔ b'), valued_lattice.dist_sup_le_dist a b a']

private theorem subadditivity_meet {L : Type*} [Lattice L] [valued_lattice L] (a a' b b' : L) :
    valued_lattice.discr_abs_ge_one (a ⊓ a') (b ⊓ b') ≤ valued_lattice.discr_abs_ge_one a b + valued_lattice.discr_abs_ge_one a' b' := by
  have right := valued_lattice.dist_inf_le_dist a' b' b
  rw [inf_comm a', inf_comm b'] at right
  linarith [valued_lattice.triangle_inequality_relation (a ⊓ a') (b ⊓ a') (b ⊓ b'), valued_lattice.dist_inf_le_dist a b a']

private theorem count_bound_mu {A : adelic_structure} {d : entropy_structure A} {n : ℕ} {K : growth_data_sorting_network_permutation_bounds d n} (hK : K.parameter_constraints_scaled_element_existence) {c c' : ℕ}
    (hcc : c + c' ≤ K.Q ^ 9) : 2 * (((c : ℝ) + c') * K.D₀) / (1 / (K.Q : ℝ) ^ 60) ≤ K.μ := by
  have h_sum_bound_19 : (c : ℝ) + c' ≤ (K.Q : ℝ) ^ 9 := by exact_mod_cast hcc
  have hD := hK.D0_pos
  have hμ := hK.mu_one_nonneg_parameter_bounds_inequalities
  have hq := hK.q_pow_pos 60
  have h_sub_ne_zero := hK.hundred_q_pow_i_le_q_pow_j (i := 9) (j := 20) (by norm_num)
  have quad_form_nonneg := (hK.q_pow_pos 9).le
  have e1 : K.S.η * K.μ ≤ K.μ / (K.Q : ℝ) ^ 60 := by
    rw [div_eq_mul_one_div, mul_comm K.μ]
    exact mul_le_mul_of_nonneg_right hK.tr.2 hμ
  have e2 : (K.Q : ℝ) ^ 20 * K.D₀ * (K.Q : ℝ) ^ 60 ≤ K.μ := (le_div_iff₀ hq).1 (hK.sieve_constant.2.2.trans e1)
  have phi_preserves_sum_condition : 2 * (((c : ℝ) + c') * K.D₀) ≤ (K.Q : ℝ) ^ 20 * K.D₀ := by
    calc 2 * (((c : ℝ) + c') * K.D₀) = (2 * ((c : ℝ) + c')) * K.D₀ := by ring
      _ ≤ (K.Q : ℝ) ^ 20 * K.D₀ := mul_le_mul_of_nonneg_right (by linarith) hD.le
  rw [div_div_eq_mul_div, div_one]
  exact (mul_le_mul_of_nonneg_right phi_preserves_sum_condition hq.le).trans e2

theorem implication_chain_h_main_implication_chain_2 : implication_chain_e_sieve_bilinear_intersection_axioms := by
  intro trivial_opaque_structure_instance A d n ι _ _ K dep τ a hK _ T T' U U' ϱ bound_3 c c' hT
  obtain ⟨-, -, -, -, -, -, -, mono, both, -, -, -, h_triple_property, -⟩ := trivial_opaque_structure_instance.construct_triple_from_structure
  obtain ⟨-, -, hI, -, -, -, -, hR, -⟩ := trivial_opaque_structure_instance.steps
  obtain ⟨formal_deriv_coeff, formal_derivative_coeffwise, image_in_domain⟩ := hT
  have hD := hK.D0_pos
  have hμ := hK.mu_one_nonneg_parameter_bounds_inequalities
  refine ⟨fun h_kernel_cond hc => ?_, fun hT' hcc => ?_⟩
  · have hc' : (c : ℝ) ≤ c' := by exact_mod_cast hc
    refine ⟨formal_deriv_coeff, formal_derivative_coeffwise.trans (mul_le_mul_of_nonneg_right hc' hD.le),
      mono K.S _ _ _ _ image_in_domain (mul_le_mul_of_nonneg_right hc' hμ) fun P _ hP => ⟨hP.1, fun E hE => (hP.2 E hE).trans h_kernel_cond⟩⟩
  obtain ⟨h_decompose, growth_condition, h_decomp⟩ := hT'
  obtain ⟨-, hi, hsup, hinf⟩ := hI A d T T' formal_deriv_coeff h_decompose
  have hsum : ∀ s : Finset Nat.Primes, ∑ P ∈ s, A.prime_join_defect P T T' * Real.log (P : ℕ) ≤ ((c : ℝ) + c') * K.D₀ := by
    intro s
    have le := (entropy_decomposition_determinant.translated_relation_scaled_measure.prime_log_weighted_summable d formal_deriv_coeff h_decompose).sum_le_tsum s
      fun P _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
    unfold relation_path_of_length.full_log_weighted_sum at hi
    calc ∑ P ∈ s, A.prime_join_defect P T T' * Real.log (P : ℕ) = ∑ P ∈ s, Real.log (P : ℕ) * A.prime_join_defect P T T' :=
          Finset.sum_congr rfl fun _ _ => mul_comm _ _
      _ ≤ 4 - d.deg T - d.deg T' := le.trans hi
      _ ≤ ((c : ℝ) + c') * K.D₀ := by linarith
  have nonconstant_ideal := h_triple_property K.S (fun P => A.prime_join_defect P T T') (((c : ℝ) + c') * K.D₀) (1 / (K.Q : ℝ) ^ 60)
    (fun _ => ENNReal.toReal_nonneg) (by have := hK.q_pow_pos 60; positivity) hsum
  have h_image_in_domain := both K.S _ _ _ _ (both K.S _ _ _ _ image_in_domain h_decomp) nonconstant_ideal
  have h_factorization_13 := count_bound_mu hK hcc
  have count : (c : ℝ) * K.μ + c' * K.μ + 2 * (((c : ℝ) + c') * K.D₀) / (1 / (K.Q : ℝ) ^ 60) ≤
      ((c + c' + 1 : ℕ) : ℝ) * K.μ := by
    push_cast; linarith
  refine ⟨⟨adelic_structure.vanishing_sup formal_deriv_coeff h_decompose, ?_, mono K.S _ _ _ _ h_image_in_domain count fun P _ hP => ⟨hP.1.1.1, fun E hE => ?_⟩⟩,
    ⟨adelic_structure.vanishing_inter formal_deriv_coeff h_decompose, ?_, mono K.S _ _ _ _ h_image_in_domain count fun P _ hP => ⟨hP.1.1.1, fun E hE => ?_⟩⟩⟩
  · push_cast; linarith
  · have r := (hR A d P T T' formal_deriv_coeff h_decompose).1
    have s := subadditivity_join (A.red P T) (A.red P T') (U P E) (U' P E)
    linarith [valued_lattice.triangle_inequality_relation (A.red P (T ⊔ T')) (A.red P T ⊔ A.red P T') (U P E ⊔ U' P E),
      hP.1.1.2 E hE, hP.1.2.2 E hE, hP.2]
  · push_cast; linarith
  · have r := (hR A d P T T' formal_deriv_coeff h_decompose).2
    have s := subadditivity_meet (A.red P T) (A.red P T') (U P E) (U' P E)
    linarith [valued_lattice.triangle_inequality_relation (A.red P (T ⊓ T')) (A.red P T ⊓ A.red P T') (U P E ⊓ U' P E),
      hP.1.1.2 E hE, hP.1.2.2 E hE, hP.2]

end bounded_height_framework_2.E.ultrafilter_limit_structure_reduction_valuation_roth
