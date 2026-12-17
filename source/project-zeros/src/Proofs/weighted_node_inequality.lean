module

public import Proofs.graph_energy_expansion
public import Proofs.summation_by_parts
public import Proofs.block_matrix_entropy
public import Proofs.step_function_counting_energy
public import Proofs.energy_decomposition_identity
public import Proofs.log_sum_upper_bound

@[expose] public section

noncomputable section

namespace spectral_character_approximation.arithmetic_geometry_heights

open entropy_decomposition_determinant entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_3 entropy_decomposition_determinant.matrix_step_filtration_foundations Matrix Polynomial normed_smul_metric_space spectral_character_approximation.arithmetic_geometry_heights.coprime_edge_log_sum_bounds

namespace labeled_edge_structure

set_option maxHeartbeats 800000 in
theorem main_inequality_with_constant : ∃ C : ℝ, ∀ (A : matroid_structure_entropy_decomposition_determinant_3) (d : entropy_structure A) (k : ℕ) (F : labeled_edge_structure A k) (a H : ℕ),
    1 ≤ a → 1 ≤ H → (∀ v, |F.node v| ≤ H) → (∀ w v, F.u a w v ≠ 0) →
      (1 / k : ℝ) * ∑ w, d.D (F.E.support_pair (int_pair_to_rat_pair (F.def_height_bounds_and_constructions_3 a w))) ≤
        ∑ v, d.D (F.E.z v) + Real.log a * F.main_quantity + 1 / 2 * ∑ v, F.fiber_weighted_sum v * norm_from_origin (F.node_field_element v) ^ 2 -
          A.delta_i F.interpolation_matrix F.S + C * k * (2 * F.pair_relation_def : ℕ) ^ 2 * Real.log (Real.exp 1 * k) +
          C * k ^ 2 * (2 * F.pair_relation_def : ℕ) * Real.log (2 * a * H * k * (2 * F.pair_relation_def : ℕ)) := by
  obtain ⟨shifted_distance_log_sum_bound, hG⟩ := degree_sum_bound_step_function_and_node_energy
  refine ⟨max shifted_distance_log_sum_bound 0 + 5, fun A d k F a H ha hH extended_node_to_base hu => ?_⟩
  have transfer_prop_a : 2 ≤ k := F.two_le
  have transition_matrix_existence : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have from_membership : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have h_analytic_on_ball : 0 ≤ Real.log a := Real.log_nonneg (by exact_mod_cast ha)
  have h_pair_relation : 1 ≤ F.pair_relation_def := F.h_pair_relation_def
  obtain ⟨kronecker_delta_index⟩ : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  have hp0 := E_nonvanishing F ha hu kronecker_delta_index
  have h_pos_log_nonneg : int_pair_to_rat_pair (F.def_height_bounds_and_constructions_3 a kronecker_delta_index) ≠ 0 := hp0.1
  have h_scaled_bound_12 := F.E.tomatrix_step_function_data_structure.step_id_on_valid hp0
  obtain ⟨K0, hK0⟩ : ∃ K0 : ℝ, K0 = (k * (2 * F.pair_relation_def : ℕ) ^ 2 * Real.log 4 +
      shifted_distance_log_sum_bound * (k * (2 * F.pair_relation_def) : ℕ) * Real.log (2 * (k * (2 * F.pair_relation_def) : ℕ))) + ∑ v, d.D (F.E.z v) -
      A.delta_i F.interpolation_matrix F.S + Real.log a * (∑ v, ∑ j : Fin (2 * F.pair_relation_def),
        ((2 * F.pair_relation_def - j : ℕ) : ℝ) * finite_strict_complete_distance.is_pow_of_succ ((F.E.z v).step ((F.pair_relation_def : ℝ) - j))) := ⟨_, rfl⟩
  have hper : ∀ c : Fin k, ∑ n : Fin (k * (2 * F.pair_relation_def)),
      -d.deg ((F.E.support_pair (int_pair_to_rat_pair (F.def_height_bounds_and_constructions_3 a (F.fin_cyclic_shift c n)))).step ((F.E.total_rank_sum : ℝ) - (((k * (2 * F.pair_relation_def)) - n - 1 : ℕ) : ℝ))) ≤
      K0 - ∑ n : Fin (k * (2 * F.pair_relation_def)), auxiliary_weighted_sum F a n (F.fin_cyclic_shift c n) := by
    intro c
    have hg := hG A d k F a ha hu c
    have is_unit_preserved_under_ring_map : ∑ n : Fin (k * (2 * F.pair_relation_def)), d.deg ((F.submodule_from_truncated_matrix a c n).map (F.matrix_single_row a c n) : A.M.Sub Unit) =
        ∑ n : Fin (k * (2 * F.pair_relation_def)), d.deg ((F.E.support_pair (int_pair_to_rat_pair (F.def_height_bounds_and_constructions_3 a (F.fin_cyclic_shift c n)))).step
          ((F.E.total_rank_sum : ℝ) - (((k * (2 * F.pair_relation_def)) - n - 1 : ℕ) : ℝ))) :=
      Finset.sum_congr rfl fun n _ => by rw [(F.mapped_submodule_step_and_dimension ha hu c n).1]
    rw [is_unit_preserved_under_ring_map, F.sum_toric_forms_identity d ha hu c, degree_as_negative_sum F d] at hg
    have hT : ∑ n : Fin (k * (2 * F.pair_relation_def)), auxiliary_weighted_sum F a n (F.fin_cyclic_shift c n) ≤ ∑ n : Fin (k * (2 * F.pair_relation_def)),
        (F.E.density_x ((k * (2 * F.pair_relation_def)) - n) * Real.log (F.weighted_product_definition a c n) +
          A.delta_i (row_vector_from_pair (F.def_height_bounds_and_constructions_3 a (F.fin_cyclic_shift c n)) ((k * (2 * F.pair_relation_def)) - n)) (F.E.step_infimum_submodule ((k * (2 * F.pair_relation_def)) - n))) :=
      Finset.sum_le_sum fun n _ => auxiliary_sum_upper_bound F d ha hu c n
    rw [Finset.sum_neg_distrib, hK0]
    linarith
  have hsum : ∑ w, d.D (F.E.support_pair (int_pair_to_rat_pair (F.def_height_bounds_and_constructions_3 a w))) ≤
      k * K0 - ∑ w, ∑ n : Fin (k * (2 * F.pair_relation_def)), auxiliary_weighted_sum F a n w := by
    have h := Finset.sum_le_sum fun c (_ : c ∈ Finset.univ) => hper c
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      double_sum_reindexing_coprime_edge_log_sum_bounds F (k * (2 * F.pair_relation_def)) (fun n w => auxiliary_weighted_sum F a n w)] at h
    have hW : ∑ c : Fin k, ∑ n : Fin (k * (2 * F.pair_relation_def)), -d.deg ((F.E.support_pair (int_pair_to_rat_pair (F.def_height_bounds_and_constructions_3 a (F.fin_cyclic_shift c n)))).step
        ((F.E.total_rank_sum : ℝ) - (((k * (2 * F.pair_relation_def)) - n - 1 : ℕ) : ℝ))) = ∑ w, d.D (F.E.support_pair (int_pair_to_rat_pair (F.def_height_bounds_and_constructions_3 a w))) :=
      (double_sum_reindexing_coprime_edge_log_sum_bounds F (k * (2 * F.pair_relation_def)) (fun n w => -d.deg ((F.E.support_pair (int_pair_to_rat_pair (F.def_height_bounds_and_constructions_3 a w))).step
        ((F.E.total_rank_sum : ℝ) - (((k * (2 * F.pair_relation_def)) - n - 1 : ℕ) : ℝ))))).trans
        (Finset.sum_congr rfl fun w _ => (divisor_degree_step_expansion F d ha hu w).symm)
    linarith
  rw [graph_energy_expansion F a] at hsum
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = norm_from_origin ((F.E.support_pair (int_pair_to_rat_pair (F.def_height_bounds_and_constructions_3 a kronecker_delta_index))).translate_step F.E.total_rank_sum) := ⟨_, rfl⟩
  have hy0 : 0 ≤ y := by rw [hy]; exact dist_nonneg
  have omega1_relation := F.squared_norm_as_weighted_sum hp0
  have hM1 := F.weighted_sum_upper_bound_step_function_and_node_energy hp0
  have hM2 := F.sum_lower_bound_inequality hp0
  rw [← hy] at omega1_relation hM1 hM2
  have log_height_bound_7 := F.energy_decomposition_identity h_pos_log_nonneg
  rw [h_scaled_bound_12, ← hy] at log_height_bound_7
  have hip : ∀ v, inner_product_form (F.node_field_element v) ((F.E.mk_step_function_data.support_pair ((F.node v : ℚ), 1)).translate_step F.E.total_rank_sum) ≤ norm_from_origin (F.node_field_element v) * y ∧
      inner_product_form (F.node_field_element v) ((F.E.mk_step_function_data.support_pair ((F.node v : ℚ), 1)).translate_step F.E.total_rank_sum) ≤
        (2 * F.pair_relation_def : ℕ) * ((k * (2 * F.pair_relation_def)) : ℕ) := fun v => by
    have h := F.height_double_bound v h_pos_log_nonneg
    rw [h_scaled_bound_12, ← hy] at h
    exact h
  have h_log_exp_k : Real.log (Real.exp 1 * k) = 1 + Real.log k := by
    rw [Real.log_mul (Real.exp_pos 1).ne' transition_matrix_existence.ne', Real.log_exp]
  have complexification_tensor_lift : 1 ≤ Real.log (Real.exp 1 * k) := by rw [h_log_exp_k]; linarith [Real.log_nonneg from_membership]
  have is_min_on_point : ∀ v, 0 ≤ ∑ n : Fin (k * (2 * F.pair_relation_def)), F.f_i v n := fun v =>
    Finset.sum_nonneg fun n _ => F.entropy_bound_nonneg v n
  have hKM : ∀ v, ∑ n : Fin (k * (2 * F.pair_relation_def)), F.f_i v n -
      ∑ n : Fin (k * (2 * F.pair_relation_def)), (((n : ℕ) : ℝ) / k - 1) * F.E.density_x (k * (2 * F.pair_relation_def) - n) ≤
      (k : ℝ) / 2 * norm_from_origin (F.node_field_element v) ^ 2 + 2 * k * (2 * F.pair_relation_def : ℕ) := fun v => by
    have h1 := F.sum_le_height_bound v
    have h2 := (hip v).1
    have q : norm_from_origin (F.node_field_element v) * y - y ^ 2 / (2 * k) ≤ (k : ℝ) / 2 * norm_from_origin (F.node_field_element v) ^ 2 := by
      have h0 : 0 ≤ ((k : ℝ) * norm_from_origin (F.node_field_element v) - y) ^ 2 / (2 * k) := by positivity
      have e : (k : ℝ) / 2 * norm_from_origin (F.node_field_element v) ^ 2 - (norm_from_origin (F.node_field_element v) * y - y ^ 2 / (2 * k)) =
          ((k : ℝ) * norm_from_origin (F.node_field_element v) - y) ^ 2 / (2 * k) := by
        field_simp
        ring
      linarith
    linarith [hM2]
  have h_group : ∀ v, (∑ w ∈ Finset.univ.erase v, (Real.log a + Real.log |((F.node w - F.node v : ℤ) : ℝ)| +
      1 / |((F.node w - F.node v : ℤ) : ℝ)|)) = ((k : ℝ) - 1) * Real.log a + F.fiber_weighted_sum v +
      ∑ w ∈ Finset.univ.erase v, 1 / |((F.node w - F.node v : ℤ) : ℝ)| := fun v => by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ v),
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, log_sum_expansion]
    have e1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
    have e2 : ∑ w ∈ Finset.univ.erase v, Real.log |((F.node w - F.node v : ℤ) : ℝ)| =
        ∑ w ∈ Finset.univ.erase v, Real.log |((F.node v - F.node w : ℤ) : ℝ)| :=
      Finset.sum_congr rfl fun w _ => by
        rw [show ((F.node w - F.node v : ℤ) : ℝ) = -((F.node v - F.node w : ℤ) : ℝ) by push_cast; ring, abs_neg]
    rw [e1, e2]
  have boolean_component_weight : ∀ v, (∑ w ∈ Finset.univ.erase v, (Real.log a + Real.log |((F.node w - F.node v : ℤ) : ℝ)| +
        1 / |((F.node w - F.node v : ℤ) : ℝ)|)) * ∑ n : Fin (k * (2 * F.pair_relation_def)), F.f_i v n -
      F.fiber_weighted_sum v * ∑ n : Fin (k * (2 * F.pair_relation_def)), (((n : ℕ) : ℝ) / k - 1) * F.E.density_x (k * (2 * F.pair_relation_def) - n) ≤
      ((k : ℝ) - 1) * Real.log a * inner_product_form (F.node_field_element v) ((F.E.mk_step_function_data.support_pair ((F.node v : ℚ), 1)).translate_step F.E.total_rank_sum) +
        F.fiber_weighted_sum v * ((k : ℝ) / 2 * norm_from_origin (F.node_field_element v) ^ 2 + 2 * k * (2 * F.pair_relation_def : ℕ)) +
        2 * Real.log (Real.exp 1 * k) * ((2 * F.pair_relation_def : ℕ) * ((k * (2 * F.pair_relation_def)) : ℕ)) := fun v => by
    rw [h_group v]
    have a1 : ((k : ℝ) - 1) * Real.log a * ∑ n : Fin (k * (2 * F.pair_relation_def)), F.f_i v n ≤
        ((k : ℝ) - 1) * Real.log a * inner_product_form (F.node_field_element v) ((F.E.mk_step_function_data.support_pair ((F.node v : ℚ), 1)).translate_step F.E.total_rank_sum) :=
      mul_le_mul_of_nonneg_left (F.sum_le_height_bound v) (mul_nonneg (by linarith) h_analytic_on_ball)
    have a2 : (∑ w ∈ Finset.univ.erase v, 1 / |((F.node w - F.node v : ℤ) : ℝ)|) *
        ∑ n : Fin (k * (2 * F.pair_relation_def)), F.f_i v n ≤
        2 * Real.log (Real.exp 1 * k) * ((2 * F.pair_relation_def : ℕ) * ((k * (2 * F.pair_relation_def)) : ℕ)) :=
      mul_le_mul (F.sum_inverse_node_distance_bound v) ((F.sum_le_height_bound v).trans (hip v).2) (is_min_on_point v) (by linarith)
    have a3 := mul_le_mul_of_nonneg_left (hKM v) (log_sum_nonneg F v)
    linarith
  have hVs := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => boolean_component_weight v
  have s1 : ∑ v, ((∑ w ∈ Finset.univ.erase v, (Real.log a + Real.log |((F.node w - F.node v : ℤ) : ℝ)| +
        1 / |((F.node w - F.node v : ℤ) : ℝ)|)) * ∑ n : Fin (k * (2 * F.pair_relation_def)), F.f_i v n -
      F.fiber_weighted_sum v * ∑ n : Fin (k * (2 * F.pair_relation_def)), (((n : ℕ) : ℝ) / k - 1) * F.E.density_x (k * (2 * F.pair_relation_def) - n)) =
      ∑ v, (∑ w ∈ Finset.univ.erase v, (Real.log a + Real.log |((F.node w - F.node v : ℤ) : ℝ)| +
        1 / |((F.node w - F.node v : ℤ) : ℝ)|)) * ∑ n : Fin (k * (2 * F.pair_relation_def)), F.f_i v n -
      (∑ v, F.fiber_weighted_sum v) * ∑ n : Fin (k * (2 * F.pair_relation_def)), (((n : ℕ) : ℝ) / k - 1) * F.E.density_x (k * (2 * F.pair_relation_def) - n) := by
    rw [Finset.sum_sub_distrib, Finset.sum_mul]
  have t1 : ∑ v, ((k : ℝ) - 1) * Real.log a * inner_product_form (F.node_field_element v) ((F.E.mk_step_function_data.support_pair ((F.node v : ℚ), 1)).translate_step F.E.total_rank_sum) =
      ((k : ℝ) - 1) * Real.log a * ∑ v, inner_product_form (F.node_field_element v) ((F.E.mk_step_function_data.support_pair ((F.node v : ℚ), 1)).translate_step F.E.total_rank_sum) :=
    (Finset.mul_sum _ _ _).symm
  have t2 : ∑ v, F.fiber_weighted_sum v * ((k : ℝ) / 2 * norm_from_origin (F.node_field_element v) ^ 2 + 2 * k * (2 * F.pair_relation_def : ℕ)) =
      (k : ℝ) / 2 * ∑ v, F.fiber_weighted_sum v * norm_from_origin (F.node_field_element v) ^ 2 + 2 * k * (2 * F.pair_relation_def : ℕ) * ∑ v, F.fiber_weighted_sum v := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  have bound_on_bind_one_pow_lie_lattice_entry_bounds : ∑ _v : Fin k, 2 * Real.log (Real.exp 1 * k) * ((2 * F.pair_relation_def : ℕ) * ((k * (2 * F.pair_relation_def)) : ℕ) : ℝ) =
      k * (2 * Real.log (Real.exp 1 * k) * ((2 * F.pair_relation_def : ℕ) * ((k * (2 * F.pair_relation_def)) : ℕ))) := by
    simp
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, t1, t2, bound_on_bind_one_pow_lie_lattice_entry_bounds, s1] at hVs
  have hX : ∑ v, ∑ j : Fin (2 * F.pair_relation_def), ((2 * F.pair_relation_def - j : ℕ) : ℝ) * finite_strict_complete_distance.is_pow_of_succ ((F.E.z v).step ((F.pair_relation_def : ℝ) - j)) ≤
      1 / 2 * ∑ v, norm_from_origin (F.node_field_element v) ^ 2 + k * F.pair_relation_def := by
    calc _ ≤ ∑ v, (1 / 2 * norm_from_origin (F.node_field_element v) ^ 2 + (F.pair_relation_def : ℝ)) :=
          Finset.sum_le_sum fun v _ => step_function_weighted_sum_bound (F.r_formula_explicit_invariants v ▸ F.E.int v) (F.E.fin v)
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp
  have four_k_eq := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hX h_analytic_on_ball) transition_matrix_existence.le
  have hSE : ∑ n : Fin (k * (2 * F.pair_relation_def)), ((2 * (n : ℕ) + 1 - (n : ℕ) / k : ℕ) : ℝ) * F.E.density_x (k * (2 * F.pair_relation_def) - n) =
      ∑ n : Fin (k * (2 * F.pair_relation_def)), (2 * ((n : ℕ) : ℝ) + 1) * F.E.density_x (k * (2 * F.pair_relation_def) - n) -
      ∑ n : Fin (k * (2 * F.pair_relation_def)), (((n : ℕ) / k : ℕ) : ℝ) * F.E.density_x (k * (2 * F.pair_relation_def) - n) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Nat.cast_sub ((Nat.div_le_self _ _).trans (by omega))]
    push_cast
    ring
  have log_a_ineq : Real.log a * (k * y ^ 2 - y ^ 2 / 2) ≤ k * (Real.log a * ∑ n : Fin (k * (2 * F.pair_relation_def)),
      ((2 * (n : ℕ) + 1 - (n : ℕ) / k : ℕ) : ℝ) * F.E.density_x (k * (2 * F.pair_relation_def) - n)) := by
    have h : y ^ 2 - y ^ 2 / (2 * k) ≤ ∑ n : Fin (k * (2 * F.pair_relation_def)),
        ((2 * (n : ℕ) + 1 - (n : ℕ) / k : ℕ) : ℝ) * F.E.density_x (k * (2 * F.pair_relation_def) - n) := by
      rw [hSE]; linarith
    have e : (k : ℝ) * (y ^ 2 - y ^ 2 / (2 * k)) = k * y ^ 2 - y ^ 2 / 2 := by field_simp
    have h2 := mul_le_mul_of_nonneg_left h transition_matrix_existence.le
    rw [e] at h2
    have h3 := mul_le_mul_of_nonneg_left h2 h_analytic_on_ball
    linarith
  have log_a_eq : (k : ℝ) * (Real.log a * F.main_quantity) = Real.log a * (((k : ℝ) - 1) *
      ∑ v, inner_product_form (F.node_field_element v) ((F.E.mk_step_function_data.support_pair ((F.node v : ℚ), 1)).translate_step F.E.total_rank_sum)) -
      Real.log a * (k * y ^ 2 - y ^ 2 / 2) + Real.log a * ((k : ℝ) / 2 * ∑ v, norm_from_origin (F.node_field_element v) ^ 2) := by
    rw [log_height_bound_7]
    field_simp
  have sl_condition : ∑ v, F.fiber_weighted_sum v ≤ k * (k * Real.log (2 * H)) := by
    calc ∑ v, F.fiber_weighted_sum v ≤ ∑ _v : Fin k, (k : ℝ) * Real.log (2 * H) :=
          Finset.sum_le_sum fun v _ => node_weight_log_bound F hH extended_node_to_base v
      _ = _ := by simp
  have desc_factor := mul_le_mul_of_nonneg_left (bound_N_times_T_inv shifted_distance_log_sum_bound (by omega : 1 ≤ k) h_pair_relation ha hH sl_condition) transition_matrix_existence.le
  rw [one_div, inv_mul_le_iff₀ transition_matrix_existence]
  have intermediate_field_existence_inductive_bound_existence : ∑ w, d.D (F.E.support_pair (int_pair_to_rat_pair (F.def_height_bounds_and_constructions_3 a w))) ≤ k * K0 - k * (Real.log a * ∑ n : Fin (k * (2 * F.pair_relation_def)),
      ((2 * (n : ℕ) + 1 - (n : ℕ) / k : ℕ) : ℝ) * F.E.density_x (k * (2 * F.pair_relation_def) - n)) +
      (((k : ℝ) - 1) * Real.log a * ∑ v, inner_product_form (F.node_field_element v) ((F.E.mk_step_function_data.support_pair ((F.node v : ℚ), 1)).translate_step F.E.total_rank_sum) +
        ((k : ℝ) / 2 * ∑ v, F.fiber_weighted_sum v * norm_from_origin (F.node_field_element v) ^ 2 + 2 * k * (2 * F.pair_relation_def : ℕ) * ∑ v, F.fiber_weighted_sum v) +
        k * (2 * Real.log (Real.exp 1 * k) * ((2 * F.pair_relation_def : ℕ) * ((k * (2 * F.pair_relation_def)) : ℕ)))) := by
    linarith only [hsum, hVs]
  have d_j_b_maps_join_SS_to_join_SS : (k : ℝ) * K0 ≤ k * (k * (2 * F.pair_relation_def : ℕ) ^ 2 * Real.log 4 +
      shifted_distance_log_sum_bound * (k * (2 * F.pair_relation_def) : ℕ) * Real.log (2 * (k * (2 * F.pair_relation_def) : ℕ))) + k * ∑ v, d.D (F.E.z v) -
      k * A.delta_i F.interpolation_matrix F.S + k * (Real.log a * (1 / 2 * ∑ v, norm_from_origin (F.node_field_element v) ^ 2 + k * F.pair_relation_def)) := by
    rw [hK0]; linarith only [four_k_eq]
  linarith only [intermediate_field_existence_inductive_bound_existence, d_j_b_maps_join_SS_to_join_SS, log_a_ineq, log_a_eq, desc_factor]

end labeled_edge_structure

end spectral_character_approximation.arithmetic_geometry_heights
