import Proofs.ideal_membership_bounds_2
import Proofs.transcendence_size_bounds_2
import Proofs.transcendence_size_parameter
import Proofs.distance_measure_triangle_inequality
import Proofs.null_space_recurrence_bounds
import Proofs.expression_node_measure_2
import Proofs.monotone_bound_transfer
import Proofs.approximation_implication_2
import Proofs.tau_upper_bound_transcendence
import Proofs.submodule_rank_inequalities
import Proofs.annihilator_rank_bound
import Proofs.weight_height_monotonicity
import Proofs.schwarz_lemma_p_adic
import Proofs.hilbert_nullstellensatz_bound
import Proofs.bounded_poly_evaluation
import Proofs.p_adic_approximation_2

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.hilbert_nullstellensatz_core.field_extension_data
open entropy_decomposition_determinant MvPolynomial bounded_height_framework.E bounded_height_framework.E.diophantine_approximation_main_4

theorem polynomial_method_bound [size_bound_class] {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k Q : ℕ}
    (hι : Fintype.card ι ≤ k) (hκ : Fintype.card κ ≤ k) (hφ : Fintype.card φ ≤ k) (hn : 0 < n) (hnk : n ≤ k)
    (hL : good_state_structure ι κ φ n s k)
    (hF : ∀ x : configuration_type_transcendence_size_parameter_2 ι φ s k, (main_structure_instance_transcendence_size_parameter ι κ φ n s k x).problem_valid → (∀ l, (main_structure_instance_transcendence_size_parameter ι κ φ n s k x).τ l ≤ 1) →
      prime_extraction_property_approximation_framework (main_structure_instance_transcendence_size_parameter ι κ φ n s k x) Q Q) :
    multivariate_polynomial_vanishing_approximation_framework ι κ φ n s k ((Q + 1) * size_bound_class.sz k) ((Q + 1) * size_bound_class.sz k) := by
  intro J pl w g τ γ M left_kernel_of_one_minus_eps hτ intertwining_structured_decomposition_partition_3 hM h_main_3
  have hs := hL.le
  have from_membership : 1 ≤ k := le_trans hn hnk
  obtain ⟨hk, hwf⟩ := sz_bound_and_solution_property_transcendence_size_parameter ι κ φ n s k hι hκ hφ hn hnk hL
  have h_size_ge_one : 1 ≤ size_bound_class.sz k := le_trans from_membership hk.le
  have h_pos_2 : (0 : ℝ) < J :=
    lt_of_lt_of_le (by exact_mod_cast Nat.mul_pos (Nat.succ_pos _) h_size_ge_one) left_kernel_of_one_minus_eps
  obtain ⟨x, hA, hG, -⟩ := assignment_existence_result ι φ s k hι hφ from_membership hs g τ γ (fun j f => negation_vector (w j f) / J) hτ
    (fun j hj => ⟨fun f => ⟨((intertwining_structured_decomposition_partition_3 j hj).1 f).1, div_nonneg (Real.log_nonneg (le_max_left _ _)) h_pos_2.le, by
      rw [div_le_iff₀ h_pos_2]; linarith [((intertwining_structured_decomposition_partition_3 j hj).1 f).2.2.2]⟩, (intertwining_structured_decomposition_partition_3 j hj).2.2.1, (intertwining_structured_decomposition_partition_3 j hj).2.2.2⟩)
  have hM' : negation_vector M ≤ ((main_structure_instance_transcendence_size_parameter ι κ φ n s k x).k : ℝ) * J :=
    h_main_3.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk.le) h_pos_2.le)
  have j_squared_eq_neg_one : (Q : ℝ) ≤ J := by
    refine le_trans ?_ left_kernel_of_one_minus_eps
    exact_mod_cast (show Q ≤ (Q + 1) * size_bound_class.sz k from le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_right _ h_size_ge_one))
  obtain ⟨q, hq, q_in_span_2, norm_inv_two_rat_le_one, cubic_diophantine_bound_for_helper_fn⟩ := hF x (hwf x) (tau_upper_bound_transcendence_size_parameter ι κ φ n s k x from_membership) J j_squared_eq_neg_one M hM hM'
  refine ⟨q, hq, q_in_span_2, norm_inv_two_rat_le_one, ?_⟩
  intro y e ρ h_y_decomp hρ h_representation
  obtain ⟨p, hp, N, prime_factor_data, hkp, transition_bound, h_scaled_bound_6, term_mmmkyi⟩ := cubic_diophantine_bound_for_helper_fn _ _
    (main_approximation_implication_instance_transcendence_size_parameter polynomial_evaluation_bound_instance ι κ φ n s k hι hκ hφ hn hnk hL Q J pl w g τ γ M q y e ρ x left_kernel_of_one_minus_eps hτ
      (fun j hj => ⟨(intertwining_structured_decomposition_partition_3 j hj).1, (intertwining_structured_decomposition_partition_3 j hj).2.1⟩) q_in_span_2 h_y_decomp (fun i => (hρ i).1) h_representation hA)
  refine ⟨p, hp, prime_factor_data, lt_trans hk hkp, ?_⟩
  intro z hz
  have hpq : ¬ (p : ℤ) ∣ q := fun h => prime_factor_data (Dvd.dvd.mul_right h M)
  obtain ⟨hrep, log_height_division_bound⟩ := opaque_p_adic_approximation_property ι κ φ n s k pl w y e ρ q p z hp.out hpq (fun i => (hρ i).2) h_representation hz
  exact combined_framework_conclusion_holds main_result_hilbert_nullstellensatz_core dimension_ratio_bound_public congruence_monotonicity_bound_holds coeff_succ_of_x_sq_minus_x_times_q_identity (framework_implication_chain_holds_transcendence_size_parameter congruence_monotonicity_bound_holds product_in_ideal_class_transcendence_size_parameter evaluation_membership_bounds_hilbert_nullstellensatz_core_2 monomial_case_bound_proved atom_power_case_bound_main linear_combination_remainder_ideal_bound) weight_bound_via_dp_conclusion ι κ φ n s k hι hκ hφ hn hnk hL z ρ (fun j f => X (pl j f)) g τ γ x p N
    (evaluate_y_over_D (s := s) (k := k) n z ρ (fun j f => X (pl j f))) (fun v l => negation_vector (eval_integer_coefficient (s := s) (k := k) n y w ρ pl v l) / J)
    (fun i f => negation_vector (w i f) / J)
    (fun c => ⟨(hρ c).1.1, log_height_division_bound c⟩) (fun j _ f => by rw [totalDegree_X]; exact from_membership) hkp transition_bound h_scaled_bound_6
    (fun _ _ => Int.ModEq.refl _) (fun _ _ => rfl) hG (term_mmmkyi _ hrep) hA

end bounded_height_framework.hilbert_nullstellensatz_core.field_extension_data
