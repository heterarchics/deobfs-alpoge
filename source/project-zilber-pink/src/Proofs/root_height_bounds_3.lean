import Proofs.root_height_bounds_2
import Proofs.bounded_height_computation

noncomputable section
namespace bounded_height_framework.D
open NumberField Polynomial entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions
open entropy_decomposition_determinant.probabilistic_independence_bounds (positive_valuation_set)

theorem lower_bound_five_root_height_bounds_3_2 (a N : ℕ) : 5 ≤ bound_upper_root_height_bounds_3 a N := Nat.le_add_left 5 _

theorem plus_one_le_root_height_bounds_3 (a N : ℕ) : d_scaler_nonzero a N + 1 ≤ bound_upper_root_height_bounds_3 a N := by
  unfold bound_upper_root_height_bounds_3
  generalize 100 * a ^ 2 * N ^ 4 = X
  omega

theorem le_root_height_bounds_3 (a N d : ℕ) : bound_upper_root_height_bounds_3 a N ≤ bound_scaled_by_degree a N d := by
  unfold bound_scaled_by_degree
  nlinarith [Nat.zero_le (bound_upper_root_height_bounds_3 a N)]

theorem two_d_times_le (a N d : ℕ) : 2 * d * bound_upper_root_height_bounds_3 a N ≤ bound_scaled_by_degree a N d := by
  unfold bound_scaled_by_degree
  nlinarith [Nat.zero_le (bound_upper_root_height_bounds_3 a N)]

theorem five_d_le (a N d : ℕ) : 5 * d ≤ bound_scaled_by_degree a N d := by
  have := lower_bound_five_root_height_bounds_3_2 a N
  unfold bound_scaled_by_degree
  nlinarith

theorem five_le (a N d : ℕ) : 5 ≤ bound_scaled_by_degree a N d := le_trans (lower_bound_five_root_height_bounds_3_2 a N) (le_root_height_bounds_3 a N d)

theorem height_bound_unfold {sigma_embedding_s_component : ℕ → ℕ → ℕ → ℕ} (hF : main_reduction_property_root_height_bounds_3 sigma_embedding_s_component) (hA : p_adic_criterion_hypothesis_root_height_bounds_3_2) (hP : multi_ring_hom_criterion) {a N d J₀ Q : ℕ}
    (hO : number_field_smoothness d (Fin 5) (Fin 2) 2 1 (bound_scaled_by_degree a N d) J₀ Q) :
    prop_pmt_transfer_estimate a N d ((sigma_embedding_s_component a N d * (J₀ + Q + 1) : ℕ) : ℝ) := by
  intro F _ _ hd G α β lam hD s t hst
  by_contra hlt
  have hlt' := lt_of_not_ge hlt
  obtain ⟨J, lie_subalgebra_carrier_condition, m0, z, h_index_construction, M, j_squared_eq_neg_one, hbound_3, g_nonzero_tau, hz, hρ, hnx, hγ, omega1_relation, hMk, hp⟩ :=
    hF a N d J₀ Q F hd G α β lam hD s t hst hlt'
  obtain ⟨p, hpp, σ, h_mem_filter_snd, hkp, -, boolean_component_weight⟩ := hO F hd J z (t_pow_r_eq lie_subalgebra_carrier_condition m0) (fun _ => 0) (fun _ => d_scaler_nonzero a N + 1)
    (fun l => h_index_construction * wt a l) (fun _ => d * d_scaler_nonzero a N * h_index_construction) M j_squared_eq_neg_one hbound_3 hz hρ
    (fun j _ => ⟨le_trans (plus_one_le_root_height_bounds_3 a N) (le_root_height_bounds_3 a N d), hnx, by positivity, hγ⟩)
    omega1_relation hMk
  have hk : bound_upper_root_height_bounds_3 a N < p := lt_of_le_of_lt (le_root_height_bounds_3 a N d) hkp
  obtain ⟨hypothesis_structure_nonzero_weights, h_log_height_bound_11, kernel_nonzero⟩ := hP a N d (bound_scaled_by_degree a N d) p σ lie_subalgebra_carrier_condition m0 z h_index_construction g_nonzero_tau (two_d_times_le a N d) fun i => by
    obtain ⟨α', β', h_poly_witness, h_ring, prod_ne_zero_2, height_zero_one_bound_2, hxz, hx, hm, homogeneous_form_eval_diophantine_approximation_main_2⟩ := hp p (σ i) h_mem_filter_snd hkp
    exact hA a N p hk (lie_subalgebra_carrier_condition.map (MvPolynomial.map (σ i))) (σ i m0) (fun l => σ i (z l)) α' β' h_poly_witness h_ring prod_ne_zero_2 height_zero_one_bound_2 hxz hx hm homogeneous_form_eval_diophantine_approximation_main_2
  exact kernel_nonzero (boolean_component_weight hypothesis_structure_nonzero_weights h_log_height_bound_11)

theorem exists_list_with_covering_property {tower_height combined_degree_bound_bounded_height_framework : ℕ → ℕ} (hC : cover_property_bounded_height_framework tower_height) (hO : oracle_property combined_degree_bound_bounded_height_framework) (d k : ℕ) (hk : 5 * d ≤ k) (transfer_prop_a : 5 ≤ k) :
    ∃ 𝒯 : List problem_data, (∀ T ∈ 𝒯, T.problem_valid ∧ T.k ≤ tower_height (combined_degree_bound_bounded_height_framework k)) ∧ ∀ J₀ Q : ℕ, (∀ T ∈ 𝒯, T.admissible_tree_pullback_submodule J₀ Q) →
      number_field_smoothness d (Fin 5) (Fin 2) 2 1 k ((J₀ + Q + 1) * tower_height (combined_degree_bound_bounded_height_framework k)) (((Q + 1) * tower_height (combined_degree_bound_bounded_height_framework k) + 1) * combined_degree_bound_bounded_height_framework k) := by
  have hs := hO.1 k
  have degree_le_x : k ≤ combined_degree_bound_bounded_height_framework k := le_trans (by nlinarith) hs
  obtain ⟨𝒯, hT, h⟩ := hC (Fin 5 × Fin d) (Fin 2 × Fin d) Unit 2 1 (combined_degree_bound_bounded_height_framework k)
    (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; omega)
    (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; omega)
    (by rw [Fintype.card_unit]; omega) (by norm_num) (by omega) (by omega)
  refine ⟨𝒯, hT, fun J₀ Q hH => ?_⟩
  exact hO.2 d (Fin 5) (Fin 2) 2 1 k _ _ (by rw [Fintype.card_fin]; omega) (by rw [Fintype.card_fin]; omega)
    (by omega) (by norm_num) (by omega) (by omega) (h J₀ Q hH)

theorem main_conclusion_root_height_bounds_3 {tower_height combined_degree_bound_bounded_height_framework : ℕ → ℕ} {sigma_embedding_s_component : ℕ → ℕ → ℕ → ℕ} (hM : existence_of_smoothness_bounded_height_framework_3) (hC : cover_property_bounded_height_framework tower_height) (hO : oracle_property combined_degree_bound_bounded_height_framework)
    (hF : main_reduction_property_root_height_bounds_3 sigma_embedding_s_component) (hA : p_adic_criterion_hypothesis_root_height_bounds_3_2) (hP : multi_ring_hom_criterion) : existence_of_root_height_bound := by
  intro a N d
  obtain ⟨𝒯, hT, h⟩ := exists_list_with_covering_property hC hO d (bound_scaled_by_degree a N d) (five_d_le a N d) (five_le a N d)
  obtain ⟨J₀, Q, hH⟩ := uniform_J0Q_exists hM 𝒯 fun T hT' => (hT T hT').1
  exact ⟨_, height_bound_unfold hF hA hP (h J₀ Q hH)⟩

end bounded_height_framework.D

namespace bounded_height_framework.D

def galois_representation_data (B combined_degree_bound_bounded_height_framework : ℕ → ℕ) (sigma_embedding_s_component : ℕ → ℕ → ℕ → ℕ) (a N d : ℕ) : ℕ :=
  sigma_embedding_s_component a N d * (B (combined_degree_bound_bounded_height_framework (bound_scaled_by_degree a N d)) + (B (combined_degree_bound_bounded_height_framework (bound_scaled_by_degree a N d)) + 1) * combined_degree_bound_bounded_height_framework (bound_scaled_by_degree a N d) + 1)

theorem constructed_bound_satisfies {B combined_degree_bound_bounded_height_framework : ℕ → ℕ} {sigma_embedding_s_component : ℕ → ℕ → ℕ → ℕ} (hB : finite_type_bound_property B) (hO : oracle_property combined_degree_bound_bounded_height_framework)
    (hF : main_reduction_property_root_height_bounds_3 sigma_embedding_s_component) (hA : p_adic_criterion_hypothesis_root_height_bounds_3_2) (hP : multi_ring_hom_criterion) : minkowski_lower_bound_condition (galois_representation_data B combined_degree_bound_bounded_height_framework sigma_embedding_s_component) := by
  intro a N d
  have h5 := five_le a N d
  have five_d_le_result := five_d_le a N d
  generalize hk : bound_scaled_by_degree a N d = k at h5 five_d_le_result
  have hs := hO.1 k
  have degree_le_x : k ≤ combined_degree_bound_bounded_height_framework k := le_trans (by nlinarith) hs
  have hc : number_field_smoothness d (Fin 5) (Fin 2) 2 1 k (B (combined_degree_bound_bounded_height_framework k)) ((B (combined_degree_bound_bounded_height_framework k) + 1) * combined_degree_bound_bounded_height_framework k) :=
    hO.2 d (Fin 5) (Fin 2) 2 1 k _ _ (by rw [Fintype.card_fin]; omega) (by rw [Fintype.card_fin]; omega)
      (by omega) (by norm_num) (by omega) (by omega)
      (hB _ _ _ _ _ _ (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; omega)
        (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; omega)
        (by rw [Fintype.card_unit]; omega) (by norm_num) (by omega) (by omega))
  subst hk
  exact height_bound_unfold hF hA hP hc

end bounded_height_framework.D
