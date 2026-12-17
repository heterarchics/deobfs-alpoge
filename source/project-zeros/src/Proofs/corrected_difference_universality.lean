module

public import Proofs.field_element_sum_identity
public import Proofs.partial_sum_triangle_bound
public import Proofs.reduction_distance_bounds
public import Proofs.zmod_covering_preservation
public import Proofs.normed_cone_structure
public import Proofs.independent_family_props
public import Proofs.entropy_dependence_restriction

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.corrected_maps_and_height_bounds.corrected_map_universality
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {E : main_structure_spectral_character_approximation L}

theorem pair_universality (F : E.filtration_data_diophantine_approximation_main_10) : uniform_random_variable fun ω (j : Fin F.S.r) => (corrected_difference_map F j ω, F.X.U ω j) := by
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

theorem element_property_and_bound (F : E.filtration_data_diophantine_approximation_main_10) (j : Fin F.S.r) : uniform_random_variable (corrected_difference_map F j) ∧ H (corrected_difference_map F j) ≤ E.sc.T ^ 2 := by
  have card_u_le_card_z : uniform_random_variable (corrected_difference_map F j) := by
    let g : ((i : Fin F.S.r) → vec_mod_q E.w.D (F.S.N i) × vec_mod_q E.w.D F.S.frame_determinant_bounded) →+ vec_mod_q E.w.D (F.S.N j) :=
      (AddMonoidHom.fst _ _).comp
        (Pi.evalAddMonoidHom (fun i : Fin F.S.r => vec_mod_q E.w.D (F.S.N i) × vec_mod_q E.w.D F.S.frame_determinant_bounded) j)
    have hg : Function.Surjective g := fun y =>
      ⟨Pi.single (M := fun i : Fin F.S.r => vec_mod_q E.w.D (F.S.N i) × vec_mod_q E.w.D F.S.frame_determinant_bounded) j (y, 0), by
        show (Pi.single (M := fun i : Fin F.S.r => vec_mod_q E.w.D (F.S.N i) × vec_mod_q E.w.D F.S.frame_determinant_bounded) j (y, 0) j).1 = y
        rw [Pi.single_eq_same]⟩
    exact uniform_random_variable.comp (pair_universality F) (surjective_add_hom_is_measurable g hg)
  refine ⟨card_u_le_card_z, ?_⟩
  have analytic_approx : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.sc_T_lower_bound
  have h_sieve_bound_4 : is_admissible_packing E.w E.sc F.m' (F.S.N j) := F.adm j (by have h1 := j.isLt; have h2 := F.r_eq; omega)
  rw [uniform_random_variable.H card_u_le_card_z]
  have hcard : Real.log (Fintype.card (vec_mod_q E.w.D (F.S.N j))) =
      (Fintype.card E.w.D : ℝ) * Real.log (F.S.N j) := by
    have : (Fintype.card (vec_mod_q E.w.D (F.S.N j)) : ℝ) = ((F.S.N j : ℕ) : ℝ) ^ Fintype.card E.w.D := by
      simp [vec_mod_q, Fintype.card_pi, ZMod.card]
    rw [this, Real.log_pow]
  rw [hcard]
  exact h_sieve_bound_4.2.trans (le_self_pow₀ analytic_approx (by norm_num))

end spectral_character_approximation.main_structure_spectral_character_approximation.corrected_maps_and_height_bounds.corrected_map_universality

namespace spectral_character_approximation.main_structure_spectral_character_approximation.corrected_maps_and_height_bounds.field_element_decay_and_sum_identities
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem sc_bound_coefficient (hH : field_galois_approximation.uniform_nonempty_property L) : ∀ k : ℕ, ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c → ∀ F : E.filtration_data_diophantine_approximation_main_10,
    -(E.g.β * (E.Z ^ k)⁻¹) ≤ (E.A : ℝ) * inner_product_form F.B (def_field_element_decay_and_sum_identities F) := by
  intro k
  obtain ⟨c₀, hc₀⟩ := spectral_character_approximation.main_structure_spectral_character_approximation.approximation_distance_bounds_2.cone_foldr_summability.inverse_power_dominates_error (L := L) (k + 2)
  refine ⟨max c₀ 3, fun E hE F => ?_⟩
  have h_disjoint_surj_4 : E.valid_encoding_structure_conditional_midpoint_protocol c₀ := hE.mono (le_max_left _ _)
  have hcR : 3 ≤ E.nat_matrix_to_real := (le_max_right _ _).trans hE.1
  have one_point_weighted_sum_probabilistic_independence_bounds := E.lower_bound_z
  have jac_det_field : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) one_point_weighted_sum_probabilistic_independence_bounds
  have h_z_nonneg : (0 : ℝ) < E.Z := lt_of_lt_of_le one_pos jac_det_field
  have beta_ne_zero : 0 < E.g.β := E.g.beta_pos_x
  have h_log_height_nonneg_4 : uniform_random_variable (F.X.X 0) := by
    have h := F.X.measurable_split_coordinates 0 (Nat.zero_le _)
    let g : ((i : Fin 0) → vec_mod_q E.w.D (F.S.N i)) ×
        ((i : Fin (F.S.r + 1 - 0)) → vec_mod_q E.w.D (F.S.N (0 + (i : ℕ)))) × (Fin F.S.r → vec_mod_q E.w.D F.S.frame_determinant_bounded) →+
        vec_mod_q E.w.D (F.S.N 0) :=
      (Pi.evalAddMonoidHom (fun i : Fin (F.S.r + 1 - 0) => vec_mod_q E.w.D (F.S.N (0 + (i : ℕ)))) ⟨0, by omega⟩).comp
        ((AddMonoidHom.fst _ _).comp (AddMonoidHom.snd _ _))
    have hg : Function.Surjective g := fun y =>
      ⟨(0, Pi.single (M := fun i : Fin (F.S.r + 1 - 0) => vec_mod_q E.w.D (F.S.N (0 + (i : ℕ)))) ⟨0, by omega⟩ y, 0),
        by
          show Pi.single (M := fun i : Fin (F.S.r + 1 - 0) => vec_mod_q E.w.D (F.S.N (0 + (i : ℕ)))) ⟨0, by omega⟩ y ⟨0, by omega⟩ = y
          exact Pi.single_eq_same _ _⟩
    exact uniform_random_variable.comp h (surjective_add_hom_is_measurable g hg)
  have hc1 : 1 ≤ E.nat_matrix_to_real := le_trans (by omega) hcR
  have h_main_2 : spectral_character_approximation.chain_and_tails_property E.w E.sc E.nat_matrix_to_real E.B F.m (E.weighted_step_function F.v) :=
    ⟨F.existence_of_threshold_c_top.1, F.existence_of_threshold_c_top.2.1, E.g, E.beta_T_bounds, E.beta_times_t_le_b_2, F.existence_of_threshold_c_top.2.2.2.1⟩
  have hip : ∀ j : Fin F.S.r, -(E.sc.e * E.sc.T ^ 2) ≤ inner_product_form F.B (kernel_quotient_path_construction E.w.W (corrected_maps_and_height_bounds.corrected_difference_map F j)) := fun j =>
    spectral_character_approximation.sieve_data_structure_spectral_character_approximation.lower_bound_y_x_z E.ℛ hc1 h_main_2 F.existence_of_threshold_c_top.2.2.2.2 h_log_height_nonneg_4 (corrected_map_universality.element_property_and_bound F j).1.1
      (corrected_map_universality.element_property_and_bound F j).2
  have h_ramification_tower : E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ (k + 2))⁻¹ := hc₀ E h_disjoint_surj_4
  have hy0 : (0 : ℝ) ≤ (E.Z ^ (k + 2))⁻¹ := by positivity
  have log_height_bound : ∀ j : Fin F.S.r, -(E.g.β * E.Z * (E.Z ^ (k + 2))⁻¹) ≤
      ((F.σ j).toNNReal : ℝ) * inner_product_form F.B (kernel_quotient_path_construction E.w.W (corrected_maps_and_height_bounds.corrected_difference_map F j)) := by
    intro j
    have hs0 : (0 : ℝ) ≤ (F.σ j).toNNReal := NNReal.coe_nonneg _
    have hs1 : ((F.σ j).toNNReal : ℝ) ≤ E.g.β * E.Z := by
      rw [Real.coe_toNNReal']
      exact max_le (F.filtration_bound j) (by positivity)
    have hi := hip j
    have p1 := mul_nonneg hs0
      (by linarith : (0 : ℝ) ≤ inner_product_form F.B (kernel_quotient_path_construction E.w.W (corrected_maps_and_height_bounds.corrected_difference_map F j)) + E.sc.e * E.sc.T ^ 2)
    have p2 := mul_nonneg hs0 (by linarith : (0 : ℝ) ≤ (E.Z ^ (k + 2))⁻¹ - E.sc.e * E.sc.T ^ 2)
    have two_pow_le_ack_three := mul_nonneg (by linarith : (0 : ℝ) ≤ E.g.β * E.Z - (F.σ j).toNNReal) hy0
    nlinarith
  have hsum : -(E.g.β * (E.Z ^ k)⁻¹) ≤ inner_product_form F.B (corrected_maps_and_height_bounds.weighted_sum_of_corrected_maps F) := by
    unfold spectral_character_approximation.main_structure_spectral_character_approximation.corrected_maps_and_height_bounds.weighted_sum_of_corrected_maps
    refine le_trans ?_ (spectral_character_approximation.main_structure_spectral_character_approximation.decays_at_infinity_with_integrable_weight.finset_sum_le_fold Finset.univ _ F.B)
    simp only [entropy_decomposition_determinant.normed_smul_metric_space.inner_smul_right_normed_cone_structure]
    have hr : (F.S.r : ℝ) ≤ E.Z := by
      rw [F.r_eq]
      exact le_trans (by exact_mod_cast F.r_le) F.m_le_z_2
    have hq : 0 ≤ E.g.β * E.Z * (E.Z ^ (k + 2))⁻¹ := by positivity
    have e1 : E.g.β * E.Z * (E.Z ^ (k + 2))⁻¹ * E.Z = E.g.β * (E.Z ^ k)⁻¹ := by
      rw [pow_add]
      field_simp
      try ring
    have hqr := mul_le_mul_of_nonneg_left hr hq
    calc -(E.g.β * (E.Z ^ k)⁻¹) ≤ ∑ _j : Fin F.S.r, -(E.g.β * E.Z * (E.Z ^ (k + 2))⁻¹) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_neg, neg_le_neg_iff]
          calc (F.S.r : ℝ) * (E.g.β * E.Z * (E.Z ^ (k + 2))⁻¹)
              = E.g.β * E.Z * (E.Z ^ (k + 2))⁻¹ * F.S.r := mul_comm _ _
            _ ≤ E.g.β * E.Z * (E.Z ^ (k + 2))⁻¹ * E.Z := hqr
            _ = E.g.β * (E.Z ^ k)⁻¹ := e1
      _ ≤ _ := Finset.sum_le_sum fun j _ => log_height_bound j
  have h_poly_coeff_nonneg : (E.A : ℝ) ≠ 0 := by exact_mod_cast main_structure_A_nonzero E
  rw [def_field_element_decay_and_sum_identities]
  simp only [entropy_decomposition_determinant.normed_smul_metric_space.inner_smul_right_normed_cone_structure, NNReal.coe_inv]
  rw [← mul_assoc, mul_inv_cancel₀ h_poly_coeff_nonneg, one_mul]
  exact hsum

end spectral_character_approximation.main_structure_spectral_character_approximation.corrected_maps_and_height_bounds.field_element_decay_and_sum_identities

end
