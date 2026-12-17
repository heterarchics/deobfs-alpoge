import Proofs.mod_pow_congruence_lift
import Proofs.weighted_sum_diophantine_bound
import Proofs.sqrt_exponential_decay_bounds
import Proofs.diophantine_parameter_bounds
import Proofs.entropy_step_convolution
import Proofs.degree_truncation_shift
import Proofs.energy_approximation_bounds
import Proofs.color_move_energy_invariance
import Proofs.matrix_det_submodule_weight
import Proofs.gaussian_entropy_bounds
import Proofs.log_absval_padic_sum
import Proofs.elliptic_mass_height
import Proofs.splitting_field_coeff_gap
import Proofs.lattice_distance_structure_2
import Proofs.eventually_node_condition
import Proofs.degree_error_decomposition
import Proofs.height_prime_eventual_bound
import Proofs.padic_val_energy_bounds
import Proofs.padic_matrix_height_bounds_2
import Proofs.height_prime_bounds
import Proofs.height_prime_bound_eventually
import Proofs.sl3_generators
import Proofs.submodule_height_bounds
import Proofs.matrix_determinant_entropy
import Proofs.telescoping_height_bound
import Proofs.padic_val_coprime_split
import Proofs.orthogonal_pair_projection
import Proofs.gaussian_moment_bounds_2
import Proofs.extended_graph_local_field
import Proofs.base_case_lift_transfer
import Proofs.mass_distribution_step_fn
import Proofs.structure_preserving_limits
import Proofs.continuous_lub_selection_2
import Proofs.entropy_structure_nonempty

noncomputable section
namespace multivariate_polynomial_homogeneous.scale_params
open entropy_decomposition_determinant bounded_height_framework bounded_height_framework.E

private theorem power_bound_eight_t_squared {b : ℕ} {J t : ℝ} (ht : 8 ≤ t)
    (left_kernel_of_one_minus_eps : t ^ (10 * (b + 30)) ≤ J) : 8 * t ^ 2 ≤ J :=
  calc 8 * t ^ 2 ≤ t * t ^ 2 := by gcongr
    _ = t ^ 3 := by ring
    _ ≤ t ^ (10 * (b + 30)) := pow_le_pow_right₀ (by linarith) (by omega)
    _ ≤ J := left_kernel_of_one_minus_eps

private theorem power_bound_400q_fourteen {Q t : ℝ} (hQ : 100 ≤ Q) (ht : Q ^ 200 ≤ t) :
    400 * Q ^ 14 ≤ t ^ 3 :=
  calc 400 * Q ^ 14 ≤ Q ^ 2 * Q ^ 14 := by gcongr; nlinarith
    _ = Q ^ 16 := by ring
    _ ≤ (Q ^ 200) ^ 3 := by rw [← pow_mul]; exact pow_le_pow_right₀ (by linarith) (by norm_num)
    _ ≤ t ^ 3 := by gcongr

theorem set_cardinality_and_element_bounds {n b C Q : ℕ} {c₀ J t : ℝ} (h_det_norm_lower_bound : growth_conditions n b C c₀ J t) (hQ : 100 ≤ Q)
    (hn : n ≤ Q) (ht : (Q : ℝ) ^ 200 ≤ t) :
    (∀ z ∈ size_set_diophantine_approximation_construction J t Q, t ^ 2 ≤ z ∧ z ≤ 2 * J) ∧
      100 * (n : ℝ) * (size_set_diophantine_approximation_construction J t Q).card ≤ t ^ 3 := by
  have hQ' : (100 : ℝ) ≤ Q := by exact_mod_cast hQ
  have h_matrix_eq_3 : (Q : ℝ) ≤ t := (le_self_pow₀ (by linarith) (by norm_num)).trans ht
  have left_kernel_of_one_minus_eps : 8 * t ^ 2 ≤ J := power_bound_eight_t_squared (by linarith) h_det_norm_lower_bound.h_growth_bound_4
  have j_squared_eq_neg_one : 0 ≤ J := by linarith [h_det_norm_lower_bound.j_lower_bound_2]
  have h12 : 100 ≤ (Q : ℝ) ^ 12 := hQ'.trans (le_self_pow₀ (by linarith) (by norm_num))
  have h13 : 100 ≤ (Q : ℝ) ^ 13 := hQ'.trans (le_self_pow₀ (by linarith) (by norm_num))
  have h_f1_ne_f2 : J / (Q : ℝ) ^ 12 ≤ J / 100 := div_le_div_of_nonneg_left j_squared_eq_neg_one (by norm_num) h12
  have h_div_bound : J / (Q : ℝ) ^ 13 ≤ J / 100 := div_le_div_of_nonneg_left j_squared_eq_neg_one (by norm_num) h13
  refine ⟨fun z hz => ?_, ?_⟩
  · simp only [size_set_diophantine_approximation_construction, Finset.mem_insert, Finset.mem_image, Finset.mem_range] at hz
    rcases hz with rfl | ⟨i, hi, rfl⟩
    · exact ⟨le_rfl, by linarith⟩
    · have hi' : (i : ℝ) * (J / (Q : ℝ) ^ 13) ≤ J + J / (Q : ℝ) ^ 13 :=
        calc (i : ℝ) * (J / (Q : ℝ) ^ 13) ≤ ((Q : ℝ) ^ 13 + 1) * (J / (Q : ℝ) ^ 13) := by
              gcongr; exact_mod_cast (by omega : i ≤ Q ^ 13 + 1)
          _ = J + J / (Q : ℝ) ^ 13 := by rw [add_mul, mul_div_cancel₀ _ (by positivity), one_mul]
      have : 0 ≤ J / (Q : ℝ) ^ 12 := by positivity
      have : 0 ≤ (i : ℝ) * (J / (Q : ℝ) ^ 13) := by positivity
      unfold size_offset_diophantine_approximation_construction
      constructor <;> nlinarith
  · have hc : (size_set_diophantine_approximation_construction J t Q).card ≤ Q ^ 13 + 3 := by
      have := (Finset.card_image_le (s := Finset.range (Q ^ 13 + 2))
        (f := fun i : ℕ => size_offset_diophantine_approximation_construction J t Q + i * (J / (Q : ℝ) ^ 13))).trans_eq
        (Finset.card_range _)
      exact (Finset.card_insert_le _ _).trans (by omega)
    have hc' : ((size_set_diophantine_approximation_construction J t Q).card : ℝ) ≤ 4 * (Q : ℝ) ^ 13 :=
      (Nat.cast_le.2 hc).trans (by push_cast; linarith)
    calc 100 * (n : ℝ) * (size_set_diophantine_approximation_construction J t Q).card ≤ 100 * Q * (4 * (Q : ℝ) ^ 13) := by
          gcongr
      _ = 400 * (Q : ℝ) ^ 14 := by ring
      _ ≤ t ^ 3 := power_bound_400q_fourteen hQ' ht

theorem hypothesis_degree_bounds {T : bounded_height_framework.problem_data} {s : module_map_teichmuller.scale_params} {m : ℕ} (hyp :
    local_field_graph_evaluation.wellformedness_conditions T s m) :
    T.n ≤ m ∧ 0 < T.n ∧ 100 ≤ 100 * m ^ 3 ∧ T.n ≤ 100 * m ^ 3 := by
  have hnm : T.n ≤ m := hyp.wf.card.2.1.trans hyp.k
  have hm : 1 ≤ m := hyp.wf.card.2.2.trans_le hyp.k
  have hn : 0 < T.n := let ⟨l⟩ :=
      hyp.wf.ne; (hyp.wf.dep l).1.trans_le (hyp.wf.dep l).2
  have m_ge_three : m ≤ m ^ 3 := Nat.le_self_pow (by norm_num) m
  exact ⟨hnm, hn, by omega, by omega⟩

end multivariate_polynomial_homogeneous.scale_params
