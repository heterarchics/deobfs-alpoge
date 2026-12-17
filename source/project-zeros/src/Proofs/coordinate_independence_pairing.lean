module

public import Proofs.weighted_sum_construction_2
public import Proofs.inner_product_shift_preserve
public import Proofs.normed_cone_bounds
public import Proofs.bilinear_form_subadditivity_2
public import Proofs.bilinear_form_divisibility
public import Proofs.filtration_error_terms
public import Proofs.isometry_predicate_property
public import Proofs.equidistribution_independence
public import Proofs.independent_family_props
public import Proofs.convex_sum_pairing_bounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.corrected_maps_and_height_bounds.hyperbolic_beta_inequality
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field independent_family_measure

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace leave_one_out_independence

variable {E : main_structure_spectral_character_approximation L}

theorem pair_map_satisfies_property (F : E.filtration_data_diophantine_approximation_main_10) : uniform_random_variable fun ω (j : Fin F.S.r) => (corrected_difference_map F j ω, F.X.U ω j) := by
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

theorem base_point_satisfies_property (F : E.filtration_data_diophantine_approximation_main_10) : uniform_random_variable (F.X.X 0) := by
  have h := F.X.measurable_split_coordinates 0 (Nat.zero_le _)
  have h1 := uniform_random_variable.fst_2 (uniform_random_variable.snd h)
  exact (indep_pi_iff.1 h1).1 ⟨0, by omega⟩

def leave_one_out_pairing (F : E.filtration_data_diophantine_approximation_main_10) (k : Fin F.S.r) :=
  shifted_pair (fun ω (j : Fin F.S.r) => corrected_difference_map F j ω) fun ω (j : {j : Fin F.S.r // j ≠ k}) => F.X.U ω j.1

theorem leave_one_out_independent (F : E.filtration_data_diophantine_approximation_main_10) (k : Fin F.S.r) : uniform_random_variable (shifted_pair (fun ω => F.X.U ω k) (leave_one_out_pairing F k)) := by
  have hU := pair_map_satisfies_property F
  have key := modular_pair_constructions.bijective_map_preserves_independent hU
    (f := fun x : ((j : Fin F.S.r) → vec_mod_q E.w.D (F.S.N j) × vec_mod_q E.w.D F.S.frame_determinant_bounded) =>
      ((x k).2, ((fun j => (x j).1), fun j : {j : Fin F.S.r // j ≠ k} => (x j.1).2)))
  refine key ⟨?_, ?_⟩
  · intro x y hxy
    simp only [Prod.mk.injEq] at hxy
    obtain ⟨hk, h1, h2⟩ := hxy
    funext j
    refine Prod.ext (congrFun h1 j) ?_
    by_cases hj : j = k
    · subst hj; exact hk
    · exact congrFun h2 ⟨j, hj⟩
  · rintro ⟨a, b, c⟩
    refine ⟨fun j => (b j, if hj : j = k then a else c ⟨j, hj⟩), ?_⟩
    refine Prod.ext ?_ (Prod.ext rfl ?_)
    · simp
    · funext j
      simp [j.2]

theorem coordinate_j_independent_of_leave_one_out_k (F : E.filtration_data_diophantine_approximation_main_10) (k j : Fin F.S.r) : measurable_wrt (corrected_difference_map F j) (leave_one_out_pairing F k) := by
  intro ω ω' h
  simp only [leave_one_out_pairing, shifted_pair, Prod.mk.injEq] at h
  exact congrFun h.1 j

theorem distinct_coordinate_independent_of_leave_one_out (F : E.filtration_data_diophantine_approximation_main_10) {j k : Fin F.S.r} (hj : j ≠ k) :
    measurable_wrt (fun ω => F.X.U ω j) (leave_one_out_pairing F k) := by
  intro ω ω' h
  simp only [leave_one_out_pairing, shifted_pair, Prod.mk.injEq] at h
  exact congrFun h.2 ⟨j, hj⟩

abbrev decompose_zmod_fin (F : E.filtration_data_diophantine_approximation_main_10) (j : Fin F.S.r) : E.w.W.M.F :=
  (E.A⁻¹ * (F.σ j).toNNReal) • kernel_quotient_path_construction E.w.W fun ω => F.X.U ω j

abbrev combined_element_F (F : E.filtration_data_diophantine_approximation_main_10) : E.w.W.M.F :=
  E.product_construction_diophantine_approximation_main_10 (fun j : Fin F.S.r => F.e j) (fun _ => F.S.frame_determinant_bounded) (fun j ω => F.X.U ω j) ⊞₂ E.A⁻¹ • weighted_sum_of_corrected_maps F

theorem scaled_element_as_sum (F : E.filtration_data_diophantine_approximation_main_10) : E.A⁻¹ • weighted_sum_of_U_maps F = span_of_finset_pairwise Finset.univ (decompose_zmod_fin F) := by
  unfold weighted_sum_of_U_maps
  rw [additive_combinatorics_sieve.scalar_mul_sum_commutes]
  congr 1
  funext j
  exact (mul_smul _ _ _).symm

theorem A_pos (E : main_structure_spectral_character_approximation L) : 0 < E.A := by
  unfold main_structure_spectral_character_approximation.A
  exact Real.toNNReal_pos.2 (mul_pos E.g.beta_pos_x (by linarith [E.lower_bound_z]))

theorem vanishing_and_distance_identity (F : E.filtration_data_diophantine_approximation_main_10) (hr : F.S.r ≠ 0) :
    F.B.step_mean = 0 ∧ (combined_element_F F).step_mean = 0 ∧ (E.A⁻¹ • weighted_sum_of_U_maps F).step_mean = 0 ∧
      inner_product_form (E.S.residual_map (combined_element_F F)) (E.S.residual_map (E.A⁻¹ • weighted_sum_of_U_maps F)) = inner_product_form (combined_element_F F) (E.A⁻¹ • weighted_sum_of_U_maps F) := by
  have hP := pair_map_satisfies_property F
  have hZU : ∀ j : Fin F.S.r, uniform_random_variable fun ω => (corrected_difference_map F j ω, F.X.U ω j) := fun j => (indep_pi_iff.1 hP).1 j
  have h_intro_11 : ∀ j : Fin F.S.r, Loc (corrected_difference_map F j) := fun j => (uniform_random_variable.fst_2 (hZU j)).1
  have h_obtained_3 : ∀ j : Fin F.S.r, uniform_random_variable fun ω => F.X.U ω j := fun j => uniform_random_variable.snd (hZU j)
  have hLU : ∀ j : Fin F.S.r, Loc fun ω => F.X.U ω j := fun j => (h_obtained_3 j).1
  have h_log_height_nonneg_4 := base_point_satisfies_property F
  have h_cong_lift : chain_and_tails_property E.w E.sc E.nat_matrix_to_real E.B F.m (E.weighted_step_function F.v) :=
    ⟨F.existence_of_threshold_c_top.1, F.existence_of_threshold_c_top.2.1, E.g, E.beta_T_bounds, E.beta_times_t_le_b_2, F.existence_of_threshold_c_top.2.2.2.1⟩
  have hBN : is_nonpositive_on_special_set F.B := E.ℛ.apply_satisfies (F.X.X 0) h_cong_lift F.existence_of_threshold_c_top.2.2.2.2 h_log_height_nonneg_4
  have pow_le_house_pow := Ext.norm_add_nonneg_smul E.w.toExt
  have h_cone_prob_indep : convex_cone_with_addition {x : E.w.W.M.F | is_nonpositive_on_special_set x} := ⟨by
      have h0 := loc_implies_of_construction (W := E.w.W)
        (Loc.pair_relation_base (hLU ⟨0, Nat.pos_of_ne_zero hr⟩) (Z' := fun _ : product_finite_type => ()) (fun _ _ _ => rfl))
      rwa [W_const_eq_zero] at h0, fun c x hx => pow_le_house_pow.2.2 c x hx, fun x hx y hy => pow_le_house_pow.2.1 x y hx hy⟩
  have h_chain_tails : ∀ j : Fin F.S.r, chain_and_tails_property E.w E.sc E.nat_matrix_to_real E.B F.m' (F.e j) := fun j =>
    ⟨le_trans F.m_ge_one F.m_leq_D_n, F.m_le_sc_n, E.g, E.beta_T_bounds, E.beta_times_t_le_b_2, filtration_truncation.spectral_index_splitting.filtration_error_term_satisfies_bounded_automorphism_family F j⟩
  have h_s_eq : ∀ j : Fin F.S.r, is_nonpositive_on_special_set (E.ℛ.sieve_map_definition (F.e j) F.S.frame_determinant_bounded fun ω => F.X.U ω j) := fun j =>
    E.ℛ.apply_satisfies _ (h_chain_tails j) F.good_sequence_properties (h_obtained_3 j)
  have h_intro_55 : ∀ j : Fin F.S.r, stabilizer_of_coloring (fun ω => F.X.U ω j) (E.ℛ.sieve_map_definition (F.e j) F.S.frame_determinant_bounded fun ω => F.X.U ω j) := fun j =>
    E.ℛ.fix _ (h_chain_tails j) F.good_sequence_properties (h_obtained_3 j)
  have h_alpha_coord_eq : is_nonpositive_on_special_set (combined_element_F F) :=
    h_cone_prob_indep.box _ (h_cone_prob_indep.span_of_finset_pairwise fun j _ => h_s_eq j) _
      (h_cone_prob_indep.smul _ _ (h_cone_prob_indep.span_of_finset_pairwise fun j _ => h_cone_prob_indep.smul _ _ (loc_implies_of_construction (h_intro_11 j))))
  have h_eval_eq_one : is_nonpositive_on_special_set (E.A⁻¹ • weighted_sum_of_U_maps F) :=
    h_cone_prob_indep.smul _ _ (h_cone_prob_indep.span_of_finset_pairwise fun j _ => h_cone_prob_indep.smul _ _ (loc_implies_of_construction (hLU j)))
  refine ⟨hBN.step_mean, h_alpha_coord_eq.step_mean, h_eval_eq_one.step_mean, ?_⟩
  have hgr : ∀ i : Fin F.S.r, ∃ u' : E.w.W.M.F, field_galois_approximation.field_surj_onto E.w.tomasking_structure (decompose_zmod_fin F i) ∧ field_galois_approximation.field_surj_onto E.w.tomasking_structure u' ∧
      step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (decompose_zmod_fin F i) u' ∧ step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (decompose_zmod_fin F i) u' (combined_element_F F) ∧
      ∀ j ∈ Finset.univ, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (decompose_zmod_fin F i) u' (decompose_zmod_fin F j) := by
    intro i
    obtain ⟨u', hu', h_le_two_s_minus_t, h_k_z_eq, transition_bound⟩ :=
      spectral_character_approximation.dense_embedding_data.complement_pair_existence (h := E.w.tomasking_structure) (leave_one_out_independent F i) (E.A⁻¹ * (F.σ i).toNNReal)
    have complement_nonempty_closed := (fixed_set_of_cocycle_nonempty_closed (X := E.w.W.M.F) (leave_one_out_pairing F i)).1
    have hK : convex_cone_with_addition {y : E.w.W.M.F | step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (decompose_zmod_fin F i) u' y} :=
      ⟨transition_bound 0 h_cone_prob_indep.zero complement_nonempty_closed.zero, fun c x hx => h_le_two_s_minus_t.mirror_smul_x hx c,
        fun x hx y hy => h_le_two_s_minus_t.between_add_closed hx hy⟩
    refine ⟨u', field_galois_approximation.field_surj_onto.smul (field_galois_approximation.to_is_integral (hLU i)) _, hu', h_le_two_s_minus_t, ?_, fun j _ => ?_⟩
    · refine hK.box _ (hK.span_of_finset_pairwise fun j _ => ?_) _ (hK.smul _ _ (hK.span_of_finset_pairwise fun j _ => ?_))
      · by_cases hj : j = i
        · subst hj; exact h_k_z_eq _ (h_intro_55 j)
        · exact transition_bound _ (h_s_eq j) (stabilizer_of_coloring.mono (h_intro_55 j) (distinct_coordinate_independent_of_leave_one_out F hj))
      · exact transition_bound _ (h_cone_prob_indep.smul _ _ (loc_implies_of_construction (h_intro_11 j)))
          (complement_nonempty_closed.smul _ _ (stabilizer_of_coloring.mono (W_Z_satisfies_predicate (h_intro_11 j)) (coordinate_j_independent_of_leave_one_out_k F i j)))
    · by_cases hj : j = i
      · subst hj; exact h_le_two_s_minus_t.mirror_point_n
      · exact transition_bound _ (h_cone_prob_indep.smul _ _ (loc_implies_of_construction (hLU j)))
          (complement_nonempty_closed.smul _ _ (stabilizer_of_coloring.mono (W_Z_satisfies_predicate (hLU j)) (distinct_coordinate_independent_of_leave_one_out F hj)))
  choose u' hu' using hgr
  rw [scaled_element_as_sum F]
  exact spectral_character_approximation.dense_embedding_data.inner_product_shift_preservation.inner_product_form_preserved_under_finset_sum E.S Finset.univ (decompose_zmod_fin F) u' (combined_element_F F)
    (Finset.univ_nonempty_iff.2 ⟨⟨0, Nat.pos_of_ne_zero hr⟩⟩) fun i _ => hu' i

end leave_one_out_independence

theorem main_inequality_bound_hyperbolic_beta_inequality (hH : field_galois_approximation.uniform_nonempty_property L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ F : E.filtration_data_diophantine_approximation_main_10, E.closeness_condition F.m F.r (E.Z ^ k')⁻¹ (E.weighted_step_function F.v) →
      E.S.b F.B (E.S.base_point (corrected_maps_and_height_bounds.scaled_composite_construction F ⊞₂ corrected_maps_and_height_bounds.weighted_sum_of_corrected_maps F)) + inner_product_form F.B (corrected_maps_and_height_bounds.weighted_sum_of_U_maps F) -
          E.g.β * (E.Z ^ k)⁻¹ ≤
        E.S.b F.B (E.S.base_point ((corrected_maps_and_height_bounds.scaled_composite_construction F ⊞₂ corrected_maps_and_height_bounds.weighted_sum_of_corrected_maps F) ⊞₂ corrected_maps_and_height_bounds.weighted_sum_of_U_maps F)) := by
  intro k
  obtain ⟨κ, c1, hN⟩ := uniform_polynomial_bound.ball_bounds (L := L)
  obtain ⟨k', c2, hR⟩ := b_function_triangle_inequality (L := L) κ k
  refine ⟨0, max c1 c2, fun E hE F _ => ?_⟩
  have one_point_weighted_sum_probabilistic_independence_bounds : (100 : ℝ) ≤ E.Z := E.lower_bound_z
  have h_sum_bound_3 : 0 ≤ E.g.β * (E.Z ^ k)⁻¹ := by
    have := E.g.beta_pos_x
    have : 0 < E.Z := by linarith
    positivity
  by_cases hr : F.S.r = 0
  · have h0 : corrected_maps_and_height_bounds.weighted_sum_of_U_maps F = 0 := by
      haveI : IsEmpty (Fin F.S.r) := by rw [hr]; infer_instance
      simp [corrected_maps_and_height_bounds.weighted_sum_of_U_maps, span_of_finset_pairwise, Finset.univ_eq_empty]
    rw [h0, op_zero_right, inner_zero_right_normed_cone_structure_3]
    linarith
  obtain ⟨exponential_growth_bounds_4, nu, perturbation_weight⟩ := hN E (hE.mono (le_max_left _ _)) F
  obtain ⟨power_bound_formula, mu, complement_wrt_subalgebra_sup, h_ih_result_2⟩ := leave_one_out_independence.vanishing_and_distance_identity F hr
  have hA := leave_one_out_independence.A_pos E
  have exp_cancel : ∀ y : E.w.W.M.F, E.A • (E.A⁻¹ • y) = y := fun y => by
    rw [← mul_smul, mul_inv_cancel₀ hA.ne', one_smul]
  have ex : corrected_maps_and_height_bounds.scaled_composite_construction F ⊞₂ corrected_maps_and_height_bounds.weighted_sum_of_corrected_maps F = E.A • leave_one_out_independence.combined_element_F F := by
    unfold corrected_maps_and_height_bounds.scaled_composite_construction
    rw [leave_one_out_independence.combined_element_F, smul_dist_add, exp_cancel]
  have eval_mv_poly_map : (corrected_maps_and_height_bounds.scaled_composite_construction F ⊞₂ corrected_maps_and_height_bounds.weighted_sum_of_corrected_maps F) ⊞₂ corrected_maps_and_height_bounds.weighted_sum_of_U_maps F =
      E.A • (leave_one_out_independence.combined_element_F F ⊞₂ E.A⁻¹ • corrected_maps_and_height_bounds.weighted_sum_of_U_maps F) := by
    rw [smul_dist_add, ← ex, exp_cancel]
  have inner_product_scaling : inner_product_form F.B (corrected_maps_and_height_bounds.weighted_sum_of_U_maps F) = (E.A : ℝ) * inner_product_form F.B (E.A⁻¹ • corrected_maps_and_height_bounds.weighted_sum_of_U_maps F) := by
    rw [inner_product_identities.inner_smul_right_normed_cone_structure, NNReal.coe_inv, ← mul_assoc,
      mul_inv_cancel₀ (NNReal.coe_ne_zero.2 hA.ne'), one_mul]
  have h_ideal_membership : inner_product_form (E.S.residual_map (leave_one_out_independence.combined_element_F F)) (E.S.residual_map (E.A⁻¹ • corrected_maps_and_height_bounds.weighted_sum_of_U_maps F)) -
      inner_product_form (leave_one_out_independence.combined_element_F F) (E.A⁻¹ • corrected_maps_and_height_bounds.weighted_sum_of_U_maps F) ≤ (E.Z ^ k')⁻¹ := by
    rw [h_ih_result_2, sub_self]
    exact inv_nonneg.2 (pow_nonneg (by linarith) _)
  have h := hR E (hE.mono (le_max_right _ _)) F.B (leave_one_out_independence.combined_element_F F) (E.A⁻¹ • corrected_maps_and_height_bounds.weighted_sum_of_U_maps F) power_bound_formula mu complement_wrt_subalgebra_sup exponential_growth_bounds_4 nu
    perturbation_weight h_ideal_membership
  rw [eval_mv_poly_map, ex, inner_product_scaling]
  exact h

end spectral_character_approximation.main_structure_spectral_character_approximation.corrected_maps_and_height_bounds.hyperbolic_beta_inequality

end
