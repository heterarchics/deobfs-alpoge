module

public import Proofs.field_element_sum_identity
public import Proofs.weighted_sum_construction_2
public import Proofs.partial_sum_triangle_bound
public import Proofs.reduction_distance_bounds
public import Proofs.zmod_covering_preservation
public import Proofs.filtration_error_terms
public import Proofs.normed_cone_structure
public import Proofs.independent_family_props

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.corrected_maps_and_height_bounds.field_element_decay_and_sum_identities
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem teichmuller_map_is_measurable {E : main_structure_spectral_character_approximation L} (F : E.filtration_data_diophantine_approximation_main_10) : uniform_random_variable fun ω (j : Fin F.S.r) => F.X.X' j ω :=
  uniform_random_variable.fst_2 (F.X.measurable_split_coordinates F.S.r le_rfl)

theorem pair_x_u_measurable {E : main_structure_spectral_character_approximation L} (F : E.filtration_data_diophantine_approximation_main_10) :
    uniform_random_variable fun ω (j : Fin F.S.r) => (corrected_difference_map F j ω, F.X.U ω j) := by
  have h := F.X.measurable_split_coordinates F.S.r le_rfl
  let e : ((i : Fin F.S.r) → vec_mod_q E.w.D (F.S.N i)) ×
      ((i : Fin (F.S.r + 1 - F.S.r)) → vec_mod_q E.w.D (F.S.N (F.S.r + (i : ℕ)))) × (Fin F.S.r → vec_mod_q E.w.D F.S.frame_determinant_bounded) ≃
      ((j : Fin F.S.r) → vec_mod_q E.w.D (F.S.N j) × vec_mod_q E.w.D F.S.frame_determinant_bounded) ×
        ((i : Fin (F.S.r + 1 - F.S.r)) → vec_mod_q E.w.D (F.S.N (F.S.r + (i : ℕ)))) :=
    { toFun := fun p => (fun j => (p.1 j - modular_action_structure.modular_frame_parameters.reduce_mod_q (F.S.N j) (p.2.2 j), p.2.2 j), p.2.1)
      invFun := fun q => (fun j => (q.1 j).1 + modular_action_structure.modular_frame_parameters.reduce_mod_q (F.S.N j) (q.1 j).2, q.2,
        fun j => (q.1 j).2)
      left_inv := fun p => by
        obtain ⟨a, b, c⟩ := p
        simp only [sub_add_cancel]
      right_inv := fun q => by
        obtain ⟨a, b⟩ := q
        refine Prod.ext (funext fun j => ?_) rfl
        simp }
  have h2 : uniform_random_variable (shifted_pair (fun ω (j : Fin F.S.r) => (corrected_difference_map F j ω, F.X.U ω j))
      (fun ω (i : Fin (F.S.r + 1 - F.S.r)) => F.X.X (F.S.r + i) ω)) :=
    independent_family_measure.indep_equiv_map h e
  exact uniform_random_variable.fst_2 h2

theorem u0_lower_bound (hH : field_galois_approximation.uniform_nonempty_property L) : ∀ k : ℕ, ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c → ∀ F : E.filtration_data_diophantine_approximation_main_10,
    -(E.Z ^ k)⁻¹ ≤ inner_product_form (u₀ F) (def_field_element_decay_and_sum_identities F) := by
  intro k
  obtain ⟨c₀, hc₀⟩ := spectral_character_approximation.main_structure_spectral_character_approximation.approximation_distance_bounds_2.cone_foldr_summability.inverse_power_dominates_error (L := L) (k + 2)
  refine ⟨max c₀ 3, fun E hE F => ?_⟩
  have h_disjoint_surj_4 : E.valid_encoding_structure_conditional_midpoint_protocol c₀ := hE.mono (le_max_left _ _)
  have hcR : 3 ≤ E.nat_matrix_to_real := (le_max_right _ _).trans hE.1
  have hc1 : 1 ≤ E.nat_matrix_to_real := le_trans (by norm_num) hcR
  have hr := F.r_eq
  have one_point_weighted_sum_probabilistic_independence_bounds := E.lower_bound_z
  have jac_det_field : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) one_point_weighted_sum_probabilistic_independence_bounds
  have h_z_nonneg : (0 : ℝ) < E.Z := lt_of_lt_of_le one_pos jac_det_field
  have analytic_approx : (1 : ℝ) ≤ E.sc.T := by linarith [E.sc.sc_T_lower_bound]
  have beta_ne_zero : 0 < E.g.β := E.g.beta_pos_x
  have hA : (E.A : ℝ) = E.g.β * E.Z := by
    rw [main_structure_spectral_character_approximation.A, Real.coe_toNNReal _ (mul_nonneg beta_ne_zero.le h_z_nonneg.le)]
  have h_poly_coeff_nonneg : (0 : ℝ) < E.A := by rw [hA]; positivity
  have hm1 : 1 ≤ F.m' := F.m_ge_one.trans F.m_leq_D_n
  have h_main_2 : ∀ j, chain_and_tails_property E.w E.sc E.nat_matrix_to_real E.B F.m' (F.e j) :=
    fun j => ⟨hm1, F.m_le_sc_n, E.g, E.beta_T_bounds, E.beta_times_t_le_b_2, filtration_truncation.spectral_index_splitting.filtration_error_term_satisfies_bounded_automorphism_family F j⟩
  have h_sieve_bound_4 : ∀ i : Fin F.S.r, is_admissible_packing E.w E.sc F.m' (F.S.N i) := fun i => F.adm i (by have := i.isLt; omega)
  have hUX' : ∀ i : Fin F.S.r, uniform_random_variable (F.X.X' i) := fun i => (indep_pi_iff.1 (teichmuller_map_is_measurable F)).1 i
  have card_u_le_card_z : ∀ j : Fin F.S.r, uniform_random_variable (corrected_difference_map F j) := fun j => uniform_random_variable.fst_2 ((indep_pi_iff.1 (pair_x_u_measurable F)).1 j)
  have h_intro_var_19 : ∀ j : Fin F.S.r, H (corrected_difference_map F j) ≤ E.sc.T ^ 2 := by
    intro j
    rw [(card_u_le_card_z j).H, Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]
    have h1 := (h_sieve_bound_4 j).2
    have h2 : E.sc.T ≤ E.sc.T ^ 2 := le_self_pow₀ analytic_approx (by norm_num)
    linarith
  have he0 : 0 < E.sc.e := E.sc.chain_edge_lengths_positive
  have zero_character_bounded_denominator : 0 ≤ E.sc.e * E.sc.T ^ 2 := by positivity
  have h_lift_preserves_pair : ∀ i j : Fin F.S.r, -(E.sc.e * E.sc.T ^ 2) ≤
      inner_product_form (E.ℛ.sieve_map_definition (F.e i) (F.S.N i) (F.X.X' i)) (kernel_quotient_path_construction E.w.W (corrected_difference_map F j)) := fun i j =>
    spectral_character_approximation.sieve_data_structure_spectral_character_approximation.lower_bound_y_x_z E.ℛ hc1 (h_main_2 i) (h_sieve_bound_4 i) (hUX' i) (card_u_le_card_z j).1 (h_intro_var_19 j)
  have height_bound_bilinear : ∀ j : Fin F.S.r, -((F.S.r : ℝ) * (E.sc.e * E.sc.T ^ 2)) ≤ inner_product_form (u₀ F) (kernel_quotient_path_construction E.w.W (corrected_difference_map F j)) := by
    intro j
    unfold u₀ main_structure_spectral_character_approximation.product_construction_diophantine_approximation_main_10
    rw [entropy_decomposition_determinant.normed_smul_metric_space.inner_symm_normed_cone_structure]
    refine le_trans ?_ (spectral_character_approximation.main_structure_spectral_character_approximation.decays_at_infinity_with_integrable_weight.finset_sum_le_fold Finset.univ _ _)
    calc -((F.S.r : ℝ) * (E.sc.e * E.sc.T ^ 2)) = ∑ _i : Fin F.S.r, -(E.sc.e * E.sc.T ^ 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ _ := Finset.sum_le_sum fun i _ => by rw [entropy_decomposition_determinant.normed_smul_metric_space.inner_symm_normed_cone_structure]; exact h_lift_preserves_pair i j
  have integral_valued_implies_bounded_denominator : 0 ≤ (F.S.r : ℝ) * (E.sc.e * E.sc.T ^ 2) := by positivity
  have h_measure_bound_3 : -((F.S.r : ℝ) * (E.g.β * E.Z * ((F.S.r : ℝ) * (E.sc.e * E.sc.T ^ 2)))) ≤
      inner_product_form (u₀ F) (weighted_sum_of_corrected_maps F) := by
    unfold weighted_sum_of_corrected_maps
    refine le_trans ?_ (spectral_character_approximation.main_structure_spectral_character_approximation.decays_at_infinity_with_integrable_weight.finset_sum_le_fold Finset.univ _ _)
    simp only [entropy_decomposition_determinant.normed_smul_metric_space.inner_smul_right_normed_cone_structure]
    have log_height_bound : ∀ j : Fin F.S.r, -(E.g.β * E.Z * ((F.S.r : ℝ) * (E.sc.e * E.sc.T ^ 2))) ≤
        ((F.σ j).toNNReal : ℝ) * inner_product_form (u₀ F) (kernel_quotient_path_construction E.w.W (corrected_difference_map F j)) := by
      intro j
      have hs0 : (0 : ℝ) ≤ (F.σ j).toNNReal := NNReal.coe_nonneg _
      have hs1 : ((F.σ j).toNNReal : ℝ) ≤ E.g.β * E.Z := by
        rw [Real.coe_toNNReal']
        exact max_le (F.filtration_bound j) (by positivity)
      have p1 := mul_le_mul_of_nonneg_left (height_bound_bilinear j) hs0
      have p2 := mul_le_mul_of_nonneg_right hs1 integral_valued_implies_bounded_denominator
      linarith
    calc _ = ∑ _j : Fin F.S.r, -(E.g.β * E.Z * ((F.S.r : ℝ) * (E.sc.e * E.sc.T ^ 2))) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ _ := Finset.sum_le_sum fun j _ => log_height_bound j
  have h_lin_indep_3 : (F.S.r : ℝ) ≤ E.Z := by
    rw [hr]; exact le_trans (by exact_mod_cast F.r_le) F.m_le_z_2
  have h_ramification_tower : E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ (k + 2))⁻¹ := hc₀ E h_disjoint_surj_4
  unfold def_field_element_decay_and_sum_identities
  rw [entropy_decomposition_determinant.normed_smul_metric_space.inner_smul_right_normed_cone_structure, NNReal.coe_inv]
  have h1 := mul_le_mul_of_nonneg_left h_measure_bound_3 (inv_nonneg.mpr h_poly_coeff_nonneg.le)
  have kernel_nonzero_2 : E.g.β * E.Z ≠ 0 := by positivity
  have e1 : (E.A : ℝ)⁻¹ * -((F.S.r : ℝ) * (E.g.β * E.Z * ((F.S.r : ℝ) * (E.sc.e * E.sc.T ^ 2)))) =
      -((F.S.r : ℝ) ^ 2 * (E.sc.e * E.sc.T ^ 2)) := by
    rw [hA]; field_simp
  have norm_inv_two_real_le_one : (F.S.r : ℝ) ^ 2 ≤ E.Z ^ 2 := pow_le_pow_left₀ (by positivity) h_lin_indep_3 2
  have h2 : (F.S.r : ℝ) ^ 2 * (E.sc.e * E.sc.T ^ 2) ≤ E.Z ^ 2 * (E.Z ^ (k + 2))⁻¹ :=
    mul_le_mul norm_inv_two_real_le_one h_ramification_tower zero_character_bounded_denominator (by positivity)
  have e2 : E.Z ^ 2 * (E.Z ^ (k + 2))⁻¹ = (E.Z ^ k)⁻¹ := by
    rw [pow_add]; field_simp
  linarith

end spectral_character_approximation.main_structure_spectral_character_approximation.corrected_maps_and_height_bounds.field_element_decay_and_sum_identities

end
