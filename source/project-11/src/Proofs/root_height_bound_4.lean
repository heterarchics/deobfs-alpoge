import Proofs.root_height_bound
import Proofs.root_height_homogenization
import Proofs.weight_degree_bounds
import Proofs.valuation_submodule_homogenization
import Proofs.tower_bound_growth
import Proofs.shift_map_composition
import Proofs.bounded_height_framework
import Proofs.smooth_homogeneous_poly
import Proofs.root_height_degree_bounds

noncomputable section

namespace multivariate_polynomial_homogeneous.heights_valuations_kahler

open bounded_height_framework bounded_height_framework.D

theorem bound_via_composite_function {sigma_embedding_s_component : ℕ → ℕ → ℕ → ℕ} (hF : main_diophantine_approximation_property_root_height_bound_homogenization sigma_embedding_s_component) (hA : p_adic_auxiliary_condition)
    (hP : global_auxiliary_condition) {a N d J₀ Q : ℕ}
    (hO : number_field_smoothness d (Fin 5) (Fin 2) 2 1 (total_degree_bound_root_height_bound_homogenization a N d) J₀ Q) :
    eisenstein_implication_chain_e a N d ((sigma_embedding_s_component a N d * (J₀ + Q + 1) : ℕ) : ℝ) := by
  intro F _ _ hd G α β lam hD s t hst
  by_contra hlt
  obtain ⟨J, index_type_b_index_type_construction, m0, z, h_index_construction, M, j_squared_eq_neg_one, hbound_2, g_nonzero_tau, hz, hρ, hnx, hγ, omega1_relation, hMk, hp⟩ :=
    hF a N d J₀ Q F hd G α β lam hD s t hst (lt_of_not_ge hlt)
  obtain ⟨p, _, σ, h_mem_filter_snd, hkp, -, boolean_component_weight⟩ := hO F hd J z (pair_of_polynomials index_type_b_index_type_construction m0) (fun _ => 0)
    (fun _ => expanded_degree_bound a N + 1) (fun l => h_index_construction * weight_vector_root_height_bound_homogenization a l)
    (fun _ => d * expanded_degree_bound a N * h_index_construction) M j_squared_eq_neg_one hbound_2 hz hρ
    (fun _ _ => ⟨(D.successor_leq a N).trans
      (D.leq_root_height_bounds_3 a N d), hnx, by positivity, hγ⟩) omega1_relation hMk
  have hk : final_degree_threshold a N < p :=
    (D.leq_root_height_bounds_3 a N d).trans_lt hkp
  obtain ⟨quadruple_with_auxiliary_type, h_log_height_bound_6, kernel_nonzero⟩ := hP a N d (total_degree_bound_root_height_bound_homogenization a N d) p σ index_type_b_index_type_construction m0 z h_index_construction g_nonzero_tau
    (D.lower_bound_two_d_times_f_le_g a N d) fun i => by
      obtain ⟨α', β', h_poly_witness, h_ring_2, prod_ne_zero_x, height_zero_one_bound, hxz, hx, hm, homogeneous_form_eval_diophantine_approximation_main_2⟩ := hp p (σ i) h_mem_filter_snd hkp
      exact hA a N p hk (index_type_b_index_type_construction.map (MvPolynomial.map (σ i))) (σ i m0) (fun l => σ i (z l)) α' β'
        h_poly_witness h_ring_2 prod_ne_zero_x height_zero_one_bound hxz hx hm homogeneous_form_eval_diophantine_approximation_main_2
  exact kernel_nonzero (boolean_component_weight quadruple_with_auxiliary_type h_log_height_bound_6)

def composite_bound_def (B combined_degree_bound_bounded_height_framework : ℕ → ℕ) (sigma_embedding_s_component : ℕ → ℕ → ℕ → ℕ) (a N d : ℕ) : ℕ :=
  sigma_embedding_s_component a N d * (B (combined_degree_bound_bounded_height_framework (total_degree_bound_root_height_bound_homogenization a N d)) +
    (B (combined_degree_bound_bounded_height_framework (total_degree_bound_root_height_bound_homogenization a N d)) + 1) * combined_degree_bound_bounded_height_framework (total_degree_bound_root_height_bound_homogenization a N d) + 1)

theorem composite_bound_has_property {B combined_degree_bound_bounded_height_framework : ℕ → ℕ} {sigma_embedding_s_component : ℕ → ℕ → ℕ → ℕ} (hB : finite_type_bound_property B)
    (hO : oracle_property combined_degree_bound_bounded_height_framework)
    (hF : main_diophantine_approximation_property_root_height_bound_homogenization sigma_embedding_s_component) (hA : p_adic_auxiliary_condition) (hP : global_auxiliary_condition) :
    explicit_root_height_bound (composite_bound_def B combined_degree_bound_bounded_height_framework sigma_embedding_s_component) := by
  intro a N d
  have h5 := D.five_le_total_degree_bound a N d
  have five_d_le_result := D.five_d_le_total_degree_bound a N d
  generalize hk : total_degree_bound_root_height_bound_homogenization a N d = k at h5 five_d_le_result
  have degree_le_x : k ≤ combined_degree_bound_bounded_height_framework k := le_trans (by nlinarith) (hO.1 k)
  have hc : number_field_smoothness d (Fin 5) (Fin 2) 2 1 k (B (combined_degree_bound_bounded_height_framework k)) ((B (combined_degree_bound_bounded_height_framework k) + 1) * combined_degree_bound_bounded_height_framework k) :=
    hO.2 d (Fin 5) (Fin 2) 2 1 k _ _ (by simp; omega) (by simp; omega) (by omega) (by norm_num)
      (by omega) (by omega)
      (hB _ _ _ _ _ _ (by simp; omega) (by simp; omega) (by simp; omega) (by norm_num) (by omega)
        (by omega))
  subst hk
  exact bound_via_composite_function hF hA hP hc

theorem p_adic_auxiliary_condition_holds : p_adic_auxiliary_condition :=
  main_conjecture_implies_p_adic_condition main_result_30

def bound_from_triple_function (int_to_rat_coe : ℕ → ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ :=
  composite_bound_def tower_bound_multivariate_polynomial_homogeneous number_field_height_witt.combined_degree_bound_number_field_height_witt (compose_weighted_eval_height_function int_to_rat_coe)

def concrete_bound_function : ℕ → ℕ → ℕ → ℕ := bound_from_triple_function cubic_bound_function

theorem concrete_bound_has_property : explicit_root_height_bound concrete_bound_function :=
  composite_bound_has_property tower_bound_satisfies_finite_type_property_multivariate_polynomial_homogeneous number_field_height_witt.shift_map_composition_number_field_height_witt composed_function_satisfies_main_property
    p_adic_auxiliary_condition_holds main_result_global_auxiliary_condition

theorem root_height_bound_exists_root_height_bound_homogenization_3 : existence_of_root_height_bound :=
  fun a N d => ⟨_, concrete_bound_has_property a N d⟩

end multivariate_polynomial_homogeneous.heights_valuations_kahler
