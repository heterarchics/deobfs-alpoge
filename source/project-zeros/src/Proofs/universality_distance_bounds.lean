module

public import Proofs.weighted_sum_construction_2
public import Proofs.smoothed_dist_bounds
public import Proofs.zmod_surjection_bounds_2
public import Proofs.filtration_error_terms
public import Proofs.independent_family_props
public import Proofs.entropy_dependence_restriction
public import Proofs.independent_family_isomorphism

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.corrected_maps_and_height_bounds.shifted_evaluation_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

section local_data_modular_frame_parameters

variable {E : main_structure_spectral_character_approximation L}

theorem X_prime_decomposition_decomposition_and_distance_bounds_3 (F : E.filtration_data_diophantine_approximation_main_10) (j : Fin F.S.r) (ω : product_finite_type) :
    F.X.X' j ω = corrected_difference_map F j ω + modular_action_structure.modular_frame_parameters.reduce_mod_q (F.S.N j) (F.X.U ω j) := by
  unfold corrected_difference_map
  exact (sub_add_cancel _ _).symm

theorem X_prime_universality (F : E.filtration_data_diophantine_approximation_main_10) : uniform_random_variable fun ω (j : Fin F.S.r) => F.X.X' j ω :=
  uniform_random_variable.fst_2 (F.X.measurable_split_coordinates F.S.r le_rfl)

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

theorem norm_monotone_subadditive (F : E.filtration_data_diophantine_approximation_main_10) (j : ℕ) : ∀ k : ℕ, j + k ≤ F.S.r → F.S.N (j + k) ≤ F.S.N j := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have h1 := ih (by omega)
    have h2 := F.S.S_N_recurrence (j + k) (by omega)
    have kernel_nonzero_2 : F.S.N (j + k) ≠ 0 := NeZero.ne _
    have hP : 0 < F.S.P * F.S.P ^ F.S.υ := by
      rcases Nat.eq_zero_or_pos (F.S.P * F.S.P ^ F.S.υ) with h | h
      · rw [h2, h, zero_mul] at kernel_nonzero_2
        exact absurd rfl kernel_nonzero_2
      · exact h
    have h3 : F.S.N (j + k + 1) ≤ F.S.N (j + k) := by
      rw [h2]
      exact Nat.le_mul_of_pos_left _ hP
    rw [← add_assoc]
    exact le_trans h3 h1

end local_data_modular_frame_parameters

theorem distance_bound_exists_constant : ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c → ∀ (F : E.filtration_data_diophantine_approximation_main_10) (j : Fin F.S.r),
    dist (E.ℛ.sieve_map_definition (F.e j) (F.S.N j) (F.X.X' j) ⊞₂ (F.σ j / E.A).toNNReal • kernel_quotient_path_construction E.w.W (corrected_difference_map F j))
      (E.ℛ.sieve_map_definition (F.e j) F.S.frame_determinant_bounded (fun ω => F.X.U ω j) ⊞₂ (F.σ j / E.A).toNNReal • kernel_quotient_path_construction E.w.W (corrected_difference_map F j)) ≤
      3 * (E.sc.e * E.sc.T ^ 2) := by
  obtain ⟨c₁, h₁⟩ := reduce_sum_of_boxes_modulus_with_error (L := L)
  refine ⟨c₁ + 10, ?_⟩
  intro E hE F j
  have h_approx_condition : E.valid_encoding_structure_conditional_midpoint_protocol c₁ := hE.mono (by omega)
  obtain ⟨hcR, -, -⟩ := hE
  have hr := F.r_eq
  have hj := j.isLt
  have analytic_approx : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.sc_T_lower_bound
  have h_z_nonneg : (0 : ℝ) < E.Z := lt_of_lt_of_le (by norm_num) E.lower_bound_z
  have beta_ne_zero : 0 < E.g.β := E.g.beta_pos_x
  have hA : (E.A : ℝ) = E.g.β * E.Z := by
    rw [main_structure_spectral_character_approximation.A, Real.coe_toNNReal _ (mul_nonneg beta_ne_zero.le h_z_nonneg.le)]
  have h_poly_coeff_nonneg : (0 : ℝ) < E.A := by rw [hA]; positivity
  have hc1 : 1 ≤ E.nat_matrix_to_real := le_trans (by omega) hcR
  have hm1 : 1 ≤ F.m' := F.m_ge_one.trans F.m_leq_D_n
  have h_main_2 : chain_and_tails_property E.w E.sc E.nat_matrix_to_real E.B F.m' (F.e j) :=
    ⟨hm1, F.m_le_sc_n, E.g, E.beta_T_bounds, E.beta_times_t_le_b_2, filtration_truncation.spectral_index_splitting.filtration_error_term_satisfies_bounded_automorphism_family F j⟩
  have h_sieve_bound_4 : is_admissible_packing E.w E.sc F.m' (F.S.N j) := F.adm j (by omega)
  have h_indep_subset : uniform_random_variable fun ω => (corrected_difference_map F j ω, F.X.U ω j) :=
    (indep_pi_iff.1 (pair_universality F)).1 j
  have card_u_le_card_z : uniform_random_variable (corrected_difference_map F j) := uniform_random_variable.fst_2 h_indep_subset
  have hXZ : uniform_random_variable (shifted_pair (fun ω => F.X.U ω j) (corrected_difference_map F j)) :=
    independent_family_measure.indep_equiv_map h_indep_subset (Equiv.prodComm _ _)
  have hX' : uniform_random_variable (F.X.X' j) := (indep_pi_iff.1 (X_prime_universality F)).1 j
  have hH : H (corrected_difference_map F j) ≤ E.sc.T ^ 2 := by
    rw [uniform_random_variable.H card_u_le_card_z]
    have hcard : Real.log (Fintype.card (vec_mod_q E.w.D (F.S.N j))) =
        (Fintype.card E.w.D : ℝ) * Real.log (F.S.N j) := by
      have : (Fintype.card (vec_mod_q E.w.D (F.S.N j)) : ℝ) = ((F.S.N j : ℕ) : ℝ) ^ Fintype.card E.w.D := by
        simp [vec_mod_q, Fintype.card_pi, ZMod.card]
      rw [this, Real.log_pow]
    rw [hcard]
    exact h_sieve_bound_4.2.trans (le_self_pow₀ analytic_approx (by norm_num))
  have over_preserves_membership : ∀ τ k μ, F.e j τ k μ ≤ (F.σ j / E.A).toNNReal := by
    intro τ k μ
    simp only [filtration_data_diophantine_approximation_main_10.e, single_automorphism_measure]
    split_ifs
    · have hind : (E.union_of_sets_for_block F.i).indicator (1 : ℝ → ℝ≥0) μ ≤ 1 := by
        unfold Set.indicator
        split_ifs <;> simp
      calc (F.α (k + j) / (E.A : ℝ)).toNNReal * (E.union_of_sets_for_block F.i).indicator 1 μ
          ≤ (F.α (k + j) / (E.A : ℝ)).toNNReal * 1 := mul_le_mul_of_nonneg_left hind (by positivity)
        _ = (F.α (k + j) / (E.A : ℝ)).toNNReal := mul_one _
        _ ≤ (F.σ j / E.A).toNNReal := Real.toNNReal_le_toNNReal
            (div_le_div_of_nonneg_right ((F.kappa_alpha_le_one _).trans (F.sigma_antitone (Nat.le_add_left _ _))) h_poly_coeff_nonneg.le)
    · positivity
  have hs : (F.σ j / E.A).toNNReal ≤ 1 := by
    rw [Real.toNNReal_le_one, div_le_one h_poly_coeff_nonneg, hA]
    exact F.filtration_bound j
  have h_param_bound_7 : F.S.frame_determinant_bounded * E.Υ ≤ F.S.N j := by
    have h1 := norm_monotone_subadditive F j (F.S.r - j) (by omega)
    rw [show (j : ℕ) + (F.S.r - j) = F.S.r by omega] at h1
    have h2 := F.upper_monotone_in_level
    rw [← hr] at h2
    rw [mul_comm]
    exact le_trans h2 h1
  have hw := (h₁ E h_approx_condition 0 (F.S.N j) F.S.frame_determinant_bounded (corrected_difference_map F j) (fun ω => F.X.U ω j) h_indep_subset h_param_bound_7).1
  have hc : E.add_mod_q (corrected_difference_map F j) (fun ω => F.X.U ω j) = F.X.X' j := by
    funext ω
    rw [X_prime_decomposition_decomposition_and_distance_bounds_3 F j ω]
    rfl
  rw [hc] at hw
  have homogeneous_form_eval_diophantine_approximation_main_2 : (fun o => E.w.twisted_module_map 1 (F.X.X' j) o ≠
        1 * E.w.twisted_module_map 1 (fun ω => F.X.U ω j) o + lift_vec_to_O (E.w.basis_poly_term 1) (corrected_difference_map F j o)) =
      (fun o => E.w.twisted_module_map 1 (F.X.X' j) o ≠ E.w.twisted_module_map 1 (corrected_difference_map F j) o + E.w.twisted_module_map 1 (fun ω => F.X.U ω j) o) := by
    funext o
    rw [one_mul, add_comm]
  have hpr : probability_x (fun o => E.w.twisted_module_map 1 (F.X.X' j) o ≠
      1 * E.w.twisted_module_map 1 (fun ω => F.X.U ω j) o + lift_vec_to_O (E.w.basis_poly_term 1) (corrected_difference_map F j o)) ≤ E.sc.τ / 8 := by
    rw [homogeneous_form_eval_diophantine_approximation_main_2]
    linarith [E.sc.tau_positive_2]
  exact spectral_character_approximation.sieve_data_structure_spectral_character_approximation.dist_bound_with_smoothing_factor_three E.ℛ hc1 h_main_2 F.good_sequence_properties h_sieve_bound_4 hXZ hX' hH over_preserves_membership hs 1 (Or.inl rfl)
    (lift_vec_to_O (E.w.basis_poly_term 1)) hpr

end spectral_character_approximation.main_structure_spectral_character_approximation.corrected_maps_and_height_bounds.shifted_evaluation_bounds

end
