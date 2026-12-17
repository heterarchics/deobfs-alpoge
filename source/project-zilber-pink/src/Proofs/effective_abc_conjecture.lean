import Proofs.primitive_recursive_computability
import Proofs.coprime_log_height
import Proofs.tower_exp_approximation

namespace bounded_height_framework.E.weak_weight_structure
open bounded_height_framework.height_bound_monomial_system

theorem lemma_one (hP : primrec2_pow_primitive_recursive_computability_3) (hC : primcodable_arithmetic_closure) (hK : computability_of_composed_function) (hA : computability_of_nested_composition) : bounded_height_framework.E.computability_implies_main_result := by
  intro combined_degree_bound_bounded_height_framework cF h_degree_bound_43 hcF hO hF last_witness hG h_degree_bound_23 h_tower_var
  obtain ⟨s, auxiliary_complex_matrix_G_result, kf, hmf, hkf, hc⟩ := h_degree_bound_23
  obtain ⟨F, hFc, hF'⟩ := h_tower_var
  have hk : Computable₂ fun d t => threshold_k d (rank_bound_height_bound_monomial_system d t) s (lam_eq s d t) (auxiliary_complex_matrix_G_result (lam_eq s d t)) (kf (lam_eq s d t)) :=
    hK hP hC s auxiliary_complex_matrix_G_result kf hmf hkf
  have hS : Computable₂ fun d t => combined_degree_bound_bounded_height_framework (threshold_k d (rank_bound_height_bound_monomial_system d t) s (lam_eq s d t) (auxiliary_complex_matrix_G_result (lam_eq s d t)) (kf (lam_eq s d t))) :=
    h_degree_bound_43.comp₂ hk
  have left_kernel_of_one_minus_eps : Computable₂ fun d t => F (combined_degree_bound_bounded_height_framework (threshold_k d (rank_bound_height_bound_monomial_system d t) s (lam_eq s d t) (auxiliary_complex_matrix_G_result (lam_eq s d t)) (kf (lam_eq s d t)))) :=
    hFc.comp₂ hS
  have hJ1 := (hC (ℕ × ℕ) _ _ left_kernel_of_one_minus_eps (Computable.const 1)).1
  have hQ : Computable₂ fun d t => (F (combined_degree_bound_bounded_height_framework (threshold_k d (rank_bound_height_bound_monomial_system d t) s (lam_eq s d t) (auxiliary_complex_matrix_G_result (lam_eq s d t)) (kf (lam_eq s d t)))) + 1) *
      combined_degree_bound_bounded_height_framework (threshold_k d (rank_bound_height_bound_monomial_system d t) s (lam_eq s d t) (auxiliary_complex_matrix_G_result (lam_eq s d t)) (kf (lam_eq s d t))) := (hC (ℕ × ℕ) _ _ hJ1 hS).2.1
  refine ⟨_, hA hP hC cF _ _ hcF left_kernel_of_one_minus_eps hQ, fun d t => ?_⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact indicator_prop_linear_eq_zero _ _
  obtain ⟨h1, h2, h3, h4⟩ := lower_bounds_bounded_height_framework s (lam_eq s d t) (auxiliary_complex_matrix_G_result (lam_eq s d t)) (kf (lam_eq s d t)) hd (at_least_two_bounded_height_framework d t)
  obtain ⟨k, hk⟩ : ∃ k, k = threshold_k d (rank_bound_height_bound_monomial_system d t) s (lam_eq s d t) (auxiliary_complex_matrix_G_result (lam_eq s d t)) (kf (lam_eq s d t)) := ⟨_, rfl⟩
  rw [← hk] at h1 h2 h3 h4
  have hs := hO.1 k
  have degree_le_x : k ≤ combined_degree_bound_bounded_height_framework k := le_trans (by nlinarith) hs
  have h_nondeg_jacobian_lift := hF' (lie_algebra_basis_structure (rank_bound_height_bound_monomial_system d t) × Fin d) (Fin 7 × Fin d) Unit (auxiliary_complex_matrix_G_result (lam_eq s d t) + 1) (d + 1) (combined_degree_bound_bounded_height_framework k)
    (by rw [Fintype.card_prod, Fintype.card_fin]; nlinarith [Nat.mul_le_mul h1 (show d ≤ k by omega)])
    (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; nlinarith [Nat.mul_le_mul h2 (show d ≤ k by omega)])
    (by rw [Fintype.card_unit]; omega) (Nat.succ_pos _) (h4.trans degree_le_x) (h3.trans degree_le_x)
  have c_choice_2 := hO.2 d _ _ _ _ k _ _ h1 (by rw [Fintype.card_fin]; exact h2) (by omega) (Nat.succ_pos _) h4 h3 h_nondeg_jacobian_lift
  rw [hk] at c_choice_2
  exact hG cF hF last_witness s (auxiliary_complex_matrix_G_result (lam_eq s d t)) (kf (lam_eq s d t)) d t _ _ hd (hc _) c_choice_2

theorem lemma_two_implies_effective_abc_conclusion (hP : primrec2_pow_primitive_recursive_computability_3) (hH : coprime_log_identity) (hV : prime_ideal_valuation_characterization_primitive_recursive_computability_2) (hI : abs_norm_injective_on_height_one) (hN : conditional_coprime_log_inequality_prop) (hQ : exponential_bound_from_coprime_prop) :
    bounded_height_framework.E.result_to_conclusion := by
  rintro ⟨A, hA, h⟩
  refine ⟨fun n => 3 ^ A 1 n, hP.to_comp.comp (Computable.const 3) (hA.comp (Computable.const 1) Computable.id),
    fun n => ?_⟩
  exact hQ hH (hN hV hI) _ (A 1 n) (by positivity) (h 1 n)

end bounded_height_framework.E.weak_weight_structure
