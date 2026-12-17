module
public import Proofs.rat_integral_functional
public import Proofs.matrix_map_height
public import Proofs.trunc_matrix_coeff_bound
public import Proofs.degree_difference_bounds
public import Proofs.trace_house_bound
public import Proofs.field_element_coloring_bound

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant normed_smul_metric_space katet_metric_space probabilistic_independence_bounds

namespace cardinality_log_sum_bounds
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : masking_structure L)

theorem card_partition_eq_double_sum {k : ℕ} (R : Fin k → ℕ) : Fintype.card (matrix_submodule_construction.sigma_type_of_fin_pairs R) = 2 * ∑ v, R v := by
  simp [matrix_submodule_construction.sigma_type_of_fin_pairs, Fintype.card_sigma, Finset.mul_sum]

theorem real_inequality_bound_log_real_inequality_bounds {supported_by_K_only d H : ℝ} (supported_by_k_3 : 1 ≤ supported_by_K_only) (hd : 1 ≤ d) (hH : 1 ≤ H) {n e : ℕ} (he1 : 1 ≤ e)
    (he : e ≤ 2 * n) :
    ((2 * n : ℕ) : ℝ) * Real.log (supported_by_K_only * (2 * H) ^ (e - 1)) + 3 * entropy_bound_m (e + 2 * (2 * n)) +
        3 * ((e : ℝ) + 2 * ((2 * n : ℕ) : ℝ)) * Real.log d ≤
      (80 + 20 * (Real.log supported_by_K_only + Real.log d) / Real.log 2) * (n : ℝ) ^ 2 * Real.log (2 * H * n) := by
  have hn1 : 1 ≤ n := by omega
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have linear_le_tower : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set Λ := Real.log (2 * H * n) with hΛ
  have two_le_two_hn : 2 ≤ 2 * H * n := by nlinarith
  have rank_exp_bound : Real.log 2 ≤ Λ := Real.log_le_log (by norm_num) two_le_two_hn
  have h_norm_nonzero : 0 ≤ Λ := linear_le_tower.le.trans rank_exp_bound
  have h_pos_scaled : 0 ≤ Real.log (2 * H) := Real.log_nonneg (by linarith)
  have hlH : Real.log (2 * H) ≤ Λ := Real.log_le_log (by linarith) (by nlinarith)
  have lead_coeff_ne_zero : 0 ≤ Real.log supported_by_K_only := Real.log_nonneg supported_by_k_3
  have log_d_plus_two_nonneg : 0 ≤ Real.log d := Real.log_nonneg hd
  set a := Real.log supported_by_K_only / Real.log 2 with ha
  set b := Real.log d / Real.log 2 with hb
  have ha0 : 0 ≤ a := div_nonneg lead_coeff_ne_zero linear_le_tower.le
  have corollary_Q : 0 ≤ b := div_nonneg log_d_plus_two_nonneg linear_le_tower.le
  have hca : Real.log supported_by_K_only = a * Real.log 2 := by rw [ha]; field_simp
  have hdb : Real.log d = b * Real.log 2 := by rw [hb]; field_simp
  have h_reduce_poly_id : Real.log supported_by_K_only ≤ a * Λ := by rw [hca]; exact mul_le_mul_of_nonneg_left rank_exp_bound ha0
  have log_rank_bound : Real.log d ≤ b * Λ := by rw [hdb]; exact mul_le_mul_of_nonneg_left rank_exp_bound corollary_Q
  have hsplit : (80 + 20 * (Real.log supported_by_K_only + Real.log d) / Real.log 2) = 80 + 20 * (a + b) := by
    rw [ha, hb]; field_simp
  rw [hsplit]
  have h_log_nonneg_26 : Real.log (supported_by_K_only * (2 * H) ^ (e - 1)) = Real.log supported_by_K_only + ((e - 1 : ℕ) : ℝ) * Real.log (2 * H) := by
    rw [Real.log_mul (by linarith) (by positivity), Real.log_pow]
  have one_lt_e : ((e - 1 : ℕ) : ℝ) ≤ 2 * n := by
    have : e - 1 ≤ 2 * n := by omega
    exact_mod_cast this
  have analytic_approx : Real.log (supported_by_K_only * (2 * H) ^ (e - 1)) ≤ a * Λ + 2 * n * Λ := by
    rw [h_log_nonneg_26]
    have : ((e - 1 : ℕ) : ℝ) * Real.log (2 * H) ≤ 2 * n * Λ :=
      mul_le_mul one_lt_e hlH h_pos_scaled (by positivity)
    linarith
  have h_one_le_pow_30 : ((e + 2 * (2 * n) : ℕ) : ℝ) ≤ 6 * n := by
    have : e + 2 * (2 * n) ≤ 6 * n := by omega
    exact_mod_cast this
  have hm1 : (1 : ℝ) ≤ ((e + 2 * (2 * n) : ℕ) : ℝ) := by
    have : 1 ≤ e + 2 * (2 * n) := by omega
    exact_mod_cast this
  have h_minkowski_approx : Real.log 6 ≤ 3 * Real.log 2 := by
    rw [← Real.log_rpow (by norm_num)]
    exact Real.log_le_log (by norm_num) (by norm_num)
  have hlm : Real.log (2 * ((e + 2 * (2 * n) : ℕ) : ℝ)) ≤ 4 * Λ := by
    have h12 : Real.log (2 * ((e + 2 * (2 * n) : ℕ) : ℝ)) ≤ Real.log (6 * (2 * H * n)) :=
      Real.log_le_log (by linarith) (by nlinarith)
    rw [Real.log_mul (x := 6) (by norm_num) (by nlinarith), ← hΛ] at h12
    linarith
  have iterated_tower_bounds_2 : entropy_bound_m (e + 2 * (2 * n)) ≤ 6 * n * (4 * Λ) := by
    unfold entropy_bound_m
    exact mul_le_mul h_one_le_pow_30 hlm (Real.log_nonneg (by linarith)) (by positivity)
  have implies_chain_step : ((e : ℝ) + 2 * ((2 * n : ℕ) : ℝ)) ≤ 6 * n := by
    have : (e : ℝ) ≤ 2 * n := by exact_mod_cast he
    push_cast; linarith
  have h_not_in_triple : 3 * ((e : ℝ) + 2 * ((2 * n : ℕ) : ℝ)) * Real.log d ≤ 18 * n * (b * Λ) := by
    have := mul_le_mul implies_chain_step log_rank_bound log_d_plus_two_nonneg (by positivity)
    linarith
  have not_in_t1 : ((2 * n : ℕ) : ℝ) * Real.log (supported_by_K_only * (2 * H) ^ (e - 1)) ≤ 2 * n * (a * Λ + 2 * n * Λ) := by
    push_cast
    exact mul_le_mul_of_nonneg_left analytic_approx (by positivity)
  have hnn : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  have a_lambda_nonneg : 0 ≤ a * Λ := mul_nonneg ha0 h_norm_nonzero
  have h_max_with_property : 0 ≤ b * Λ := mul_nonneg corollary_Q h_norm_nonzero
  have ceiling_quotient_formula : (n : ℝ) * (a * Λ) ≤ (n : ℝ) ^ 2 * (a * Λ) := mul_le_mul_of_nonneg_right hnn a_lambda_nonneg
  have degree_formula_local_embedding_approximation : (n : ℝ) * (b * Λ) ≤ (n : ℝ) ^ 2 * (b * Λ) := mul_le_mul_of_nonneg_right hnn h_max_with_property
  have unit_shift_lemma : (n : ℝ) * Λ ≤ (n : ℝ) ^ 2 * Λ := mul_le_mul_of_nonneg_right hnn h_norm_nonzero
  have pair_four_eq_neg_2 : 0 ≤ (n : ℝ) ^ 2 * (a * Λ) := by positivity
  have pair_five_eq_inv : 0 ≤ (n : ℝ) ^ 2 * (b * Λ) := by positivity
  have bounded_isotropic_set_cardinality : 0 ≤ (n : ℝ) ^ 2 * Λ := by positivity
  have x1 : 2 * (n : ℝ) * (a * Λ + 2 * n * Λ) = 2 * ((n : ℝ) * (a * Λ)) + 4 * ((n : ℝ) ^ 2 * Λ) := by ring
  have c0_prime_bound : 3 * (6 * (n : ℝ) * (4 * Λ)) = 72 * ((n : ℝ) * Λ) := by ring
  have n0_times_c0_cubed_bound : 18 * (n : ℝ) * (b * Λ) = 18 * ((n : ℝ) * (b * Λ)) := by ring
  have delta_le_v0_times_two_pow_T : (80 + 20 * (a + b)) * (n : ℝ) ^ 2 * Λ =
      80 * ((n : ℝ) ^ 2 * Λ) + 20 * ((n : ℝ) ^ 2 * (a * Λ)) + 20 * ((n : ℝ) ^ 2 * (b * Λ)) := by ring
  rw [x1] at not_in_t1
  rw [n0_times_c0_cubed_bound] at h_not_in_triple
  rw [delta_le_v0_times_two_pow_T]
  have not_in_iterated_tower : 3 * entropy_bound_m (e + 2 * (2 * n)) ≤ 72 * ((n : ℝ) * Λ) := by rw [← c0_prime_bound]; linarith
  linarith

theorem weighted_sum_energy_bound : ∃ c : ℝ, ∀ {k : ℕ} (E : h.matrix_family_structure k) (s : Finset (place_type_measure_minkowski_constructions L)) (x : place_type_measure_minkowski_constructions L → ℝ),
    (∀ p ∈ s, ∃ E' : matrix_step_filtration_foundations.matrix_step_function_data_structure (h.A.res p.1.P).M k, E.matrix_family_local_compat p E' ∧
      x p = ∑ e ∈ Finset.Icc 1 (2 * E.total_rank_sum), (finite_strict_complete_distance.is_pow_of_succ (E'.step_infimum_submodule e) - finite_strict_complete_distance.is_pow_of_succ (E.step_infimum_submodule e))) →
    ∑ p ∈ s, x p * h.normalized_log_norm_field_ext_galois_submodule p ≤
      2 * E.total_rank_sum * (∑ v, h.rat_integral_def (E.z v) + c * E.total_rank_sum ^ 2 * Real.log (2 * E.H * E.total_rank_sum)) := by
  classical
  obtain ⟨supported_by_K_only, supported_by_k_3, hN⟩ := trace_house_bound.matrix_to_vector_house_bound h
  have moller_column_decomposition : (1 : ℝ) ≤ (Fintype.card h.D : ℝ) := by
    have h1 : 0 < Module.finrank ℚ L := Module.finrank_pos
    rw [Module.finrank_eq_card_basis h.b] at h1
    exact_mod_cast h1
  refine ⟨80 + 20 * (Real.log supported_by_K_only + Real.log (Fintype.card h.D)) / Real.log 2, ?_⟩
  intro k E s x hx
  obtain ⟨hW, is_homogeneous⟩ := field_element_coloring_bound.field_element_sum_bound_field_element_coloring_bound h E
  set c := 80 + 20 * (Real.log supported_by_K_only + Real.log (Fintype.card h.D)) / Real.log 2 with hc
  have hH : (1 : ℝ) ≤ (E.H : ℝ) := by exact_mod_cast E.one_le
  have key : ∀ e ∈ Finset.Icc 1 (2 * E.total_rank_sum), ∀ g : place_type_measure_minkowski_constructions L → ℝ,
      (∀ p ∈ s, ∃ E' : matrix_step_filtration_foundations.matrix_step_function_data_structure (h.A.res p.1.P).M k, E.matrix_family_local_compat p E' ∧
        g p = finite_strict_complete_distance.is_pow_of_succ (E'.step_infimum_submodule e) - finite_strict_complete_distance.is_pow_of_succ (E.step_infimum_submodule e)) →
      ∑ p ∈ s, g p * h.normalized_log_norm_field_ext_galois_submodule p ≤ ∑ v, h.rat_integral_def (E.z v) + c * E.total_rank_sum ^ 2 * Real.log (2 * E.H * E.total_rank_sum) := by
    intro e he g hg
    obtain ⟨he1, e2_intertwining⟩ := Finset.mem_Icc.1 he
    have is_open_n := hN (block_matrix_construction_field_valuation_galois E.parameterized_level_map E.R e) ((2 * (E.H : ℝ)) ^ (e - 1)) (house_bound_iterated_matrix E.parameterized_level_map E.bound E.R e)
    have hN1 : (1 : ℝ) ≤ supported_by_K_only * (2 * (E.H : ℝ)) ^ (e - 1) :=
      one_le_mul_of_one_le_of_one_le supported_by_k_3 (one_le_pow₀ (by linarith))
    have hm := h.prime_sum_height_upper_bound (matrix_submodule_construction.lam E.z E.R) hW (block_matrix_construction_field_valuation_galois E.parameterized_level_map E.R e) hN1 is_open_n
      (s.image fun p => p.1.P)
    rw [card_partition_eq_double_sum, Fintype.card_fin] at hm
    have h_mem_6 := real_inequality_bound_log_real_inequality_bounds (d := (Fintype.card h.D : ℝ)) supported_by_k_3 moller_column_decomposition hH (n := E.total_rank_sum) he1 e2_intertwining
    set T := s.image fun p : place_type_measure_minkowski_constructions L => p.1.P with hT
    have last_component_7 : ∑ p ∈ s, g p * h.normalized_log_norm_field_ext_galois_submodule p =
        ∑ P ∈ T, Real.log (P : ℕ) / (Fintype.card h.D : ℝ) * ∑ p ∈ s with p.1.P = P, g p := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : place_type_measure_minkowski_constructions L => p.1.P) (t := T)
        (fun p hp => Finset.mem_image_of_mem _ hp)]
      refine Finset.sum_congr rfl fun P _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hpP := (Finset.mem_filter.1 hp).2
      simp only [Ext.normalized_log_norm_field_ext_galois_submodule, hpP]
      ring
    have hle := Finset.sum_le_sum fun P (hP : P ∈ T) =>
      mul_le_mul_of_nonneg_left
        (submodule_degree_difference_bounds.sum_degree_differences_bound h P E hW (s.filter fun p => p.1.P = P)
          (fun p hp => (Finset.mem_filter.1 hp).2) e g (fun p hp => hg p (Finset.mem_filter.1 hp).1))
        (div_nonneg (Real.log_nonneg (by exact_mod_cast P.2.one_lt.le)) (by positivity) :
          0 ≤ Real.log (P : ℕ) / (Fintype.card h.D : ℝ))
    have heq : ∑ P ∈ T, Real.log (P : ℕ) / (Fintype.card h.D : ℝ) *
          h.A.local_relative_measure P (matrix_submodule_construction.matrix_row_entry (basis_matrix_lift h.ω (block_matrix_construction_field_valuation_galois E.parameterized_level_map E.R e)))
            (matroid_structure_entropy_decomposition_determinant_4.Sub.sum_submodule ⊤ (h.e (matrix_submodule_construction.sigma_type_of_fin_pairs E.R) (matrix_submodule_construction.lam E.z E.R))) =
        (∑ P ∈ T, Real.log (P : ℕ) * h.A.local_relative_measure P (matrix_submodule_construction.matrix_row_entry (basis_matrix_lift h.ω (block_matrix_construction_field_valuation_galois E.parameterized_level_map E.R e)))
            (matroid_structure_entropy_decomposition_determinant_4.Sub.sum_submodule ⊤ (h.e (matrix_submodule_construction.sigma_type_of_fin_pairs E.R) (matrix_submodule_construction.lam E.z E.R)))) /
          (Fintype.card h.D : ℝ) := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have h_matrix_eq : E.total_rank_sum = ∑ v, E.R v := rfl
    rw [← h_matrix_eq] at hm
    rw [last_component_7]
    linarith
  set g : ℕ → place_type_measure_minkowski_constructions L → ℝ := fun e p =>
    if hp : p ∈ s then finite_strict_complete_distance.is_pow_of_succ ((hx p hp).choose.step_infimum_submodule e) - finite_strict_complete_distance.is_pow_of_succ (E.step_infimum_submodule e) else 0 with def_g_def
  have hgs : ∀ e, ∀ p (hp : p ∈ s), g e p = finite_strict_complete_distance.is_pow_of_succ ((hx p hp).choose.step_infimum_submodule e) - finite_strict_complete_distance.is_pow_of_succ (E.step_infimum_submodule e) := by
    intro e p hp
    simp [def_g_def, hp]
  calc ∑ p ∈ s, x p * h.normalized_log_norm_field_ext_galois_submodule p = ∑ e ∈ Finset.Icc 1 (2 * E.total_rank_sum), ∑ p ∈ s, g e p * h.normalized_log_norm_field_ext_galois_submodule p := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [(hx p hp).choose_spec.2, Finset.sum_mul]
        exact Finset.sum_congr rfl fun e _ => by rw [hgs e p hp]
    _ ≤ ∑ e ∈ Finset.Icc 1 (2 * E.total_rank_sum),
          (∑ v, h.rat_integral_def (E.z v) + c * E.total_rank_sum ^ 2 * Real.log (2 * E.H * E.total_rank_sum)) :=
        Finset.sum_le_sum fun e he => key e he (g e)
          (fun p hp => ⟨(hx p hp).choose, (hx p hp).choose_spec.1, hgs e p hp⟩)
    _ = 2 * E.total_rank_sum * (∑ v, h.rat_integral_def (E.z v) + c * E.total_rank_sum ^ 2 * Real.log (2 * E.H * E.total_rank_sum)) := by
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
        push_cast
        ring

end cardinality_log_sum_bounds

end additive_combinatorics_sieve.Field
