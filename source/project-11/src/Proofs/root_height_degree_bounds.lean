import Proofs.bounded_height_framework
import Proofs.homogeneous_poly_degree_bounds

noncomputable section
namespace bounded_height_framework.D
open NumberField Polynomial entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2)

theorem lower_bound_five_root_height_bounds_3_3 (a N : ℕ) : 5 ≤ multivariate_polynomial_homogeneous.heights_valuations_kahler.final_degree_threshold a N := Nat.le_add_left 5 _

theorem successor_leq (a N : ℕ) : multivariate_polynomial_homogeneous.heights_valuations_kahler.expanded_degree_bound a N + 1 ≤ multivariate_polynomial_homogeneous.heights_valuations_kahler.final_degree_threshold a N := by
  unfold multivariate_polynomial_homogeneous.heights_valuations_kahler.final_degree_threshold
  generalize 100 * a ^ 2 * N ^ 4 = X
  omega

theorem leq_root_height_bounds_3 (a N d : ℕ) : multivariate_polynomial_homogeneous.heights_valuations_kahler.final_degree_threshold a N ≤ multivariate_polynomial_homogeneous.heights_valuations_kahler.total_degree_bound_root_height_bound_homogenization a N d := by
  unfold multivariate_polynomial_homogeneous.heights_valuations_kahler.total_degree_bound_root_height_bound_homogenization
  nlinarith [Nat.zero_le (multivariate_polynomial_homogeneous.heights_valuations_kahler.final_degree_threshold a N)]

theorem lower_bound_two_d_times_f_le_g (a N d : ℕ) : 2 * d * multivariate_polynomial_homogeneous.heights_valuations_kahler.final_degree_threshold a N ≤ multivariate_polynomial_homogeneous.heights_valuations_kahler.total_degree_bound_root_height_bound_homogenization a N d := by
  unfold multivariate_polynomial_homogeneous.heights_valuations_kahler.total_degree_bound_root_height_bound_homogenization
  nlinarith [Nat.zero_le (multivariate_polynomial_homogeneous.heights_valuations_kahler.final_degree_threshold a N)]

theorem five_d_le_total_degree_bound (a N d : ℕ) : 5 * d ≤ multivariate_polynomial_homogeneous.heights_valuations_kahler.total_degree_bound_root_height_bound_homogenization a N d := by
  have := lower_bound_five_root_height_bounds_3_3 a N
  unfold multivariate_polynomial_homogeneous.heights_valuations_kahler.total_degree_bound_root_height_bound_homogenization
  nlinarith

theorem five_le_total_degree_bound (a N d : ℕ) : 5 ≤ multivariate_polynomial_homogeneous.heights_valuations_kahler.total_degree_bound_root_height_bound_homogenization a N d := le_trans (lower_bound_five_root_height_bounds_3_3 a N) (leq_root_height_bounds_3 a N d)

theorem bound_via_composite_function {sigma_embedding_s_component : ℕ → ℕ → ℕ → ℕ} (hF : multivariate_polynomial_homogeneous.heights_valuations_kahler.main_diophantine_approximation_property_root_height_bound_homogenization sigma_embedding_s_component) (hA : multivariate_polynomial_homogeneous.heights_valuations_kahler.p_adic_auxiliary_condition) (hP : multivariate_polynomial_homogeneous.heights_valuations_kahler.global_auxiliary_condition) {a N d J₀ Q : ℕ}
    (hO : number_field_smoothness d (Fin 5) (Fin 2) 2 1 (multivariate_polynomial_homogeneous.heights_valuations_kahler.total_degree_bound_root_height_bound_homogenization a N d) J₀ Q) :
    eisenstein_implication_chain_e a N d ((sigma_embedding_s_component a N d * (J₀ + Q + 1) : ℕ) : ℝ) := by
  intro F _ _ hd G α β lam hD s t hst
  by_contra hlt
  have hlt' := lt_of_not_ge hlt
  obtain ⟨J, index_type_b_index_type_construction, m0, z, h_index_construction, M, j_squared_eq_neg_one, hbound_2, g_nonzero_tau, hz, hρ, hnx, hγ, omega1_relation, hMk, hp⟩ :=
    hF a N d J₀ Q F hd G α β lam hD s t hst hlt'
  obtain ⟨p, hpp, σ, h_mem_filter_snd, hkp, -, boolean_component_weight⟩ := hO F hd J z (multivariate_polynomial_homogeneous.heights_valuations_kahler.pair_of_polynomials index_type_b_index_type_construction m0) (fun _ => 0) (fun _ => multivariate_polynomial_homogeneous.heights_valuations_kahler.expanded_degree_bound a N + 1)
    (fun l => h_index_construction * multivariate_polynomial_homogeneous.heights_valuations_kahler.weight_vector_root_height_bound_homogenization a l) (fun _ => d * multivariate_polynomial_homogeneous.heights_valuations_kahler.expanded_degree_bound a N * h_index_construction) M j_squared_eq_neg_one hbound_2 hz hρ
    (fun j _ => ⟨le_trans (successor_leq a N) (leq_root_height_bounds_3 a N d), hnx, by positivity, hγ⟩)
    omega1_relation hMk
  have hk : multivariate_polynomial_homogeneous.heights_valuations_kahler.final_degree_threshold a N < p := lt_of_le_of_lt (leq_root_height_bounds_3 a N d) hkp
  obtain ⟨quadruple_with_auxiliary_type, h_log_height_bound_6, kernel_nonzero⟩ := hP a N d (multivariate_polynomial_homogeneous.heights_valuations_kahler.total_degree_bound_root_height_bound_homogenization a N d) p σ index_type_b_index_type_construction m0 z h_index_construction g_nonzero_tau (lower_bound_two_d_times_f_le_g a N d) fun i => by
    obtain ⟨α', β', h_poly_witness, h_ring_2, prod_ne_zero_x, height_zero_one_bound, hxz, hx, hm, homogeneous_form_eval_diophantine_approximation_main_2⟩ := hp p (σ i) h_mem_filter_snd hkp
    exact hA a N p hk (index_type_b_index_type_construction.map (MvPolynomial.map (σ i))) (σ i m0) (fun l => σ i (z l)) α' β' h_poly_witness h_ring_2 prod_ne_zero_x height_zero_one_bound hxz hx hm homogeneous_form_eval_diophantine_approximation_main_2
  exact kernel_nonzero (boolean_component_weight quadruple_with_auxiliary_type h_log_height_bound_6)

end bounded_height_framework.D

namespace bounded_height_framework.D

def composite_bound_expression_def (B combined_degree_bound_bounded_height_framework : ℕ → ℕ) (sigma_embedding_s_component : ℕ → ℕ → ℕ → ℕ) (a N d : ℕ) : ℕ :=
  sigma_embedding_s_component a N d * (B (combined_degree_bound_bounded_height_framework (multivariate_polynomial_homogeneous.heights_valuations_kahler.total_degree_bound_root_height_bound_homogenization a N d)) + (B (combined_degree_bound_bounded_height_framework (multivariate_polynomial_homogeneous.heights_valuations_kahler.total_degree_bound_root_height_bound_homogenization a N d)) + 1) * combined_degree_bound_bounded_height_framework (multivariate_polynomial_homogeneous.heights_valuations_kahler.total_degree_bound_root_height_bound_homogenization a N d) + 1)

theorem composite_bound_has_property {B combined_degree_bound_bounded_height_framework : ℕ → ℕ} {sigma_embedding_s_component : ℕ → ℕ → ℕ → ℕ} (hB : finite_type_bound_property B) (hO : oracle_property combined_degree_bound_bounded_height_framework)
    (hF : multivariate_polynomial_homogeneous.heights_valuations_kahler.main_diophantine_approximation_property_root_height_bound_homogenization sigma_embedding_s_component) (hA : multivariate_polynomial_homogeneous.heights_valuations_kahler.p_adic_auxiliary_condition) (hP : multivariate_polynomial_homogeneous.heights_valuations_kahler.global_auxiliary_condition) : explicit_root_height_bound (composite_bound_expression_def B combined_degree_bound_bounded_height_framework sigma_embedding_s_component) := by
  intro a N d
  have h5 := five_le_total_degree_bound a N d
  have five_d_le_result := five_d_le_total_degree_bound a N d
  generalize hk : multivariate_polynomial_homogeneous.heights_valuations_kahler.total_degree_bound_root_height_bound_homogenization a N d = k at h5 five_d_le_result
  have hs := hO.1 k
  have degree_le_x : k ≤ combined_degree_bound_bounded_height_framework k := le_trans (by nlinarith) hs
  have hc : number_field_smoothness d (Fin 5) (Fin 2) 2 1 k (B (combined_degree_bound_bounded_height_framework k)) ((B (combined_degree_bound_bounded_height_framework k) + 1) * combined_degree_bound_bounded_height_framework k) :=
    hO.2 d (Fin 5) (Fin 2) 2 1 k _ _ (by rw [Fintype.card_fin]; omega) (by rw [Fintype.card_fin]; omega)
      (by omega) (by norm_num) (by omega) (by omega)
      (hB _ _ _ _ _ _ (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; omega)
        (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; omega)
        (by rw [Fintype.card_unit]; omega) (by norm_num) (by omega) (by omega))
  subst hk
  exact bound_via_composite_function hF hA hP hc

end bounded_height_framework.D
