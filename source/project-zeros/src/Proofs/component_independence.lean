module

public import Proofs.weighted_sum_construction_2
public import Proofs.bilinear_form_divisibility
public import Proofs.filtration_error_terms
public import Proofs.equidistribution_independence

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.corrected_maps_and_height_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field spectral_character_approximation.modular_action_structure.modular_frame_parameters independent_family_measure

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace component_independence_and_convexity

theorem foldr_closure {X : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] {𝒦 : Set X} (h : convex_cone_with_addition 𝒦) {σ : Type}
    (u : σ → X) : ∀ l : List σ, (∀ i ∈ l, u i ∈ 𝒦) → (l.map u).foldr (· ⊞₂ ·) 0 ∈ 𝒦
  | [], _ => h.zero
  | a :: l, hl => h.box _ (hl a List.mem_cons_self) _
      (foldr_closure h u l fun i hi => hl i (List.mem_cons_of_mem _ hi))

section local_data_modular_frame_parameters

variable {S : parameter_structure_modular_frame_parameters} {D : Type} [Fintype D] [DecidableEq D]

theorem T_eq_s_pow (X : local_data_modular_frame_parameters S D) {ω ω' : product_finite_type} (h0 : X.select_vector ω = X.select_vector ω') (h1 : X.V ω = X.V ω')
    (h2 : X.A ω = X.A ω') : ∀ j, X.T j ω = X.T j ω'
  | 0 => by funext c; simp [local_data_modular_frame_parameters.T, h0]
  | j + 1 => by
    have ih := T_eq_s_pow X h0 h1 h2 j
    have ha : X.local_coefficient j ω = X.local_coefficient j ω' := by funext c; simp [local_data_modular_frame_parameters.local_coefficient, h1, h2]
    funext c
    simp only [local_data_modular_frame_parameters.T]
    rw [ih, ha]

theorem X_prime_agrees_on_equal_data (X : local_data_modular_frame_parameters S D) {ω ω' : product_finite_type} (h0 : X.select_vector ω = X.select_vector ω') (h1 : X.V ω = X.V ω')
    (h2 : X.A ω = X.A ω') (j : ℕ) : X.X' j ω = X.X' j ω' := by
  have hX : ∀ i, X.X i ω = X.X i ω' := by
    intro i
    have ha : X.local_coefficient i ω = X.local_coefficient i ω' := by funext c; simp [local_data_modular_frame_parameters.local_coefficient, h1, h2]
    funext c
    simp only [local_data_modular_frame_parameters.X]
    rw [ha, T_eq_s_pow X h0 h1 h2 i]
  funext c
  simp only [local_data_modular_frame_parameters.X']
  rw [hX j, hX (j + 1)]

def shift_erase (X : local_data_modular_frame_parameters S D) (k : Fin S.r) :=
  shifted_pair (shifted_pair X.select_vector (shifted_pair X.V X.A)) fun ω (j : {j : Fin S.r // j ≠ k}) => X.U ω j.1

theorem k_th_component_independent (X : local_data_modular_frame_parameters S D) (k : Fin S.r) : uniform_random_variable (shifted_pair (fun ω => X.U ω k) (shift_erase X k)) := by
  have hU : uniform_random_variable (shifted_pair X.select_vector (shifted_pair X.V (shifted_pair X.A X.U))) := X.unit_interval_measure
  have key := modular_pair_constructions.bijective_map_preserves_independent hU
    (f := fun x => (x.2.2.2 k, ((x.1, x.2.1, x.2.2.1), fun j : {j : Fin S.r // j ≠ k} => x.2.2.2 j.1)))
  refine key ⟨?_, ?_⟩
  · rintro ⟨a, b, c, d⟩ ⟨a', b', c', d'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨hk, ⟨rfl, rfl, rfl⟩, hd⟩ := h
    have iterated_deriv_eq : d = d' := by
      funext j
      by_cases hj : j = k
      · subst hj; exact hk
      · exact congrFun hd ⟨j, hj⟩
    rw [iterated_deriv_eq]
  · rintro ⟨u, ⟨a, b, c⟩, d⟩
    refine ⟨(a, b, c, fun j => if hj : j = k then u else d ⟨j, hj⟩), ?_⟩
    refine Prod.ext ?_ (Prod.ext rfl ?_)
    · simp
    · funext j
      simp [j.2]

theorem j_th_component_independent_of_k (X : local_data_modular_frame_parameters S D) {j k : Fin S.r} (hj : j ≠ k) : measurable_wrt (fun ω => X.U ω j) (shift_erase X k) := by
  intro ω ω' h
  simp only [shift_erase, shifted_pair, Prod.mk.injEq] at h
  exact congrFun h.2 ⟨j, hj⟩

theorem X_prime_independent_of_restricted (X : local_data_modular_frame_parameters S D) (k : Fin S.r) (j : ℕ) : measurable_wrt (X.X' j) (shift_erase X k) := by
  intro ω ω' h
  simp only [shift_erase, shifted_pair, Prod.mk.injEq] at h
  exact X_prime_agrees_on_equal_data X h.1.1 h.1.2.1 h.1.2.2 j

theorem combined_V_independent (X : local_data_modular_frame_parameters S D) (k : Fin S.r) : measurable_wrt (shifted_pair X.select_vector X.V) (shift_erase X k) := by
  intro ω ω' h
  simp only [shift_erase, shifted_pair, Prod.mk.injEq] at h
  simp only [shifted_pair, h.1.1, h.1.2.1]

theorem U_k_independent_of_A_U (X : local_data_modular_frame_parameters S D) (k : Fin S.r) : measurable_wrt (fun ω => X.U ω k) (shifted_pair X.A X.U) := by
  intro ω ω' h
  simp only [shifted_pair, Prod.mk.injEq] at h
  simp only [h.2]

end local_data_modular_frame_parameters

variable {E : main_structure_spectral_character_approximation L}

theorem b_invariant_under_extra_term (F : E.filtration_data_diophantine_approximation_main_10) :
    E.S.b F.B (E.S.base_point ((scaled_composite_construction F ⊞₂ F.sigma_weighted_sum) ⊞₂ weighted_sum_of_U_maps F)) = E.S.b F.B (E.S.base_point (scaled_composite_construction F ⊞₂ F.sigma_weighted_sum)) := by
  have hU : uniform_random_variable (shifted_pair F.X.select_vector (shifted_pair F.X.V (shifted_pair F.X.A F.X.U))) := F.X.unit_interval_measure
  obtain ⟨h_subset_orbit, h_indep_bound_3, h_prob_indep_9⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hU
  obtain ⟨hV, hAU, h_indep_pair_22⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 h_indep_bound_3
  obtain ⟨-, u_le_u_sq, -⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hAU
  have h_indep_25 : entropy_decomposition_determinant.probabilistic_independence_bounds.Indep (shifted_pair F.X.select_vector F.X.V) (shifted_pair F.X.A F.X.U) := (Indep.associativity_x h_prob_indep_9 h_indep_pair_22).1
  have h_obtained_3 : ∀ j : Fin F.S.r, uniform_random_variable fun ω => F.X.U ω j :=
    ((indep_pi_iff (E := fun j ω => F.X.U ω j)).1 u_le_u_sq).1
  have hLU : ∀ j : Fin F.S.r, Loc fun ω => F.X.U ω j := fun j => (h_obtained_3 j).1
  have all_loc : ∀ j : ℕ, Loc (F.X.X' j) := by
    intro j
    refine hU.1.pair_relation_base ?_
    intro ω ω' h
    simp only [shifted_pair, Prod.mk.injEq] at h
    exact X_prime_agrees_on_equal_data F.X h.1 h.2.1 h.2.2.1 j
  have h_log_height_nonneg_4 : uniform_random_variable (F.X.X 0) := by
    have h0 := F.X.measurable_split_coordinates 0 (Nat.zero_le _)
    have h1 := (indep_pair_iff_probabilistic_independence_bounds_3.1 (indep_pair_iff_probabilistic_independence_bounds_3.1 h0).2.1).1
    exact (indep_pi_iff.1 h1).1 ⟨0, Nat.succ_pos _⟩
  have h_cong_lift : chain_and_tails_property E.w E.sc E.nat_matrix_to_real E.B F.m (E.weighted_step_function F.v) :=
    ⟨F.existence_of_threshold_c_top.1, F.existence_of_threshold_c_top.2.1, E.g, E.beta_T_bounds, E.beta_times_t_le_b_2, F.existence_of_threshold_c_top.2.2.2.1⟩
  have hBN : is_nonpositive_on_special_set F.B := E.ℛ.apply_satisfies (F.X.X 0) h_cong_lift F.existence_of_threshold_c_top.2.2.2.2 h_log_height_nonneg_4
  have effective_transfer_property_holds : stabilizer_of_coloring (shifted_pair F.X.select_vector F.X.V) F.B :=
    stabilizer_of_coloring.mono (E.ℛ.fix (F.X.X 0) h_cong_lift F.existence_of_threshold_c_top.2.2.2.2 h_log_height_nonneg_4) (asymptotic_growth_and_weighted_sums.initial_component_divisibility F.X)
  have pow_le_house_pow := Ext.norm_add_nonneg_smul E.w.toExt
  have h_cone_prob_indep : convex_cone_with_addition {x : E.w.W.M.F | is_nonpositive_on_special_set x} := ⟨by
      have h0 := loc_implies_of_construction (W := E.w.W) (Loc.pair_relation_base h_subset_orbit.1 (Z' := fun _ : product_finite_type => ()) (fun _ _ _ => rfl))
      rwa [W_const_eq_zero] at h0, fun c x hx => pow_le_house_pow.2.2 c x hx, fun x hx y hy => pow_le_house_pow.2.1 x y hx hy⟩
  have h_chain_tails : ∀ j : Fin F.S.r, chain_and_tails_property E.w E.sc E.nat_matrix_to_real E.B F.m' (F.e j) := fun j =>
    ⟨le_trans F.m_ge_one F.m_leq_D_n, F.m_le_sc_n, E.g, E.beta_T_bounds, E.beta_times_t_le_b_2, filtration_truncation.spectral_index_splitting.filtration_error_term_satisfies_bounded_automorphism_family F j⟩
  have h_s_eq : ∀ j : Fin F.S.r, is_nonpositive_on_special_set (E.ℛ.sieve_map_definition (F.e j) F.S.frame_determinant_bounded fun ω => F.X.U ω j) := fun j =>
    E.ℛ.apply_satisfies _ (h_chain_tails j) F.good_sequence_properties (h_obtained_3 j)
  have h_intro_55 : ∀ j : Fin F.S.r, stabilizer_of_coloring (fun ω => F.X.U ω j) (E.ℛ.sieve_map_definition (F.e j) F.S.frame_determinant_bounded fun ω => F.X.U ω j) := fun j =>
    E.ℛ.fix _ (h_chain_tails j) F.good_sequence_properties (h_obtained_3 j)
  have h_nonpos_on_special_3 : is_nonpositive_on_special_set (scaled_composite_construction F ⊞₂ F.sigma_weighted_sum) :=
    h_cone_prob_indep.box _ (h_cone_prob_indep.smul _ _ (h_cone_prob_indep.span_of_finset_pairwise fun j _ => h_s_eq j)) _
      (h_cone_prob_indep.span_of_finset_pairwise fun j _ => h_cone_prob_indep.smul _ _ (loc_implies_of_construction (all_loc j)))
  have : E.w.W.IsDense := Ext.is_dense_field_ext E.w.toExt
  have derivation_coefficient_uniqueness : ∀ l : List (Fin F.S.r), l.Nodup →
      E.S.b F.B (E.S.base_point ((scaled_composite_construction F ⊞₂ F.sigma_weighted_sum) ⊞₂
        (l.map fun (j : Fin F.S.r) => (F.σ j).toNNReal • kernel_quotient_path_construction E.w.W fun ω => F.X.U ω j).foldr (· ⊞₂ ·) 0)) =
      E.S.b F.B (E.S.base_point (scaled_composite_construction F ⊞₂ F.sigma_weighted_sum)) := by
    intro l
    induction l with
    | nil => intro _; simp only [List.map_nil, List.foldr_nil, op_zero_right]
    | cons k t ih =>
      intro hl
      obtain ⟨hk, ht⟩ := List.nodup_cons.1 hl
      have ih := ih ht
      simp only [List.map_cons, List.foldr_cons]
      by_cases hσ : (F.σ k).toNNReal = 0
      · rw [hσ, asymptotic_growth_and_weighted_sums.zero_smul_eq_zero_asymptotic_growth_and_weighted_sums, midpoint_zero_left]
        exact ih
      have h_lift_preserves_pair := k_th_component_independent F.X k
      obtain ⟨u', hu', h_le_two_s_minus_t, h_k_z_eq, transition_bound⟩ := spectral_character_approximation.dense_embedding_data.complement_pair_existence (h := E.w.tomasking_structure) h_lift_preserves_pair (F.σ k).toNNReal
      have hu : field_galois_approximation.field_surj_onto E.w.tomasking_structure ((F.σ k).toNNReal • kernel_quotient_path_construction E.w.W fun ω => F.X.U ω k) :=
        ⟨(path_x.F (Setoid.ker fun ω => F.X.U ω k)).scaling (F.σ k).toNNReal,
          is_entropy_decomposition_determinant_3.scale (kernel_quotient_valid (h_obtained_3 k).1)
            (lt_of_le_of_ne (F.σ k).toNNReal.2 (Ne.symm (by exact_mod_cast hσ))),
          E.w.W.scale _ _ hσ (kernel_quotient_valid (h_obtained_3 k).1)⟩
      have complement_nonempty_closed := (fixed_set_of_cocycle_nonempty_closed (X := E.w.W.M.F) (shift_erase F.X k)).1
      have hK : convex_cone_with_addition {y : E.w.W.M.F | step_function_structure_entropy_decomposition_determinant.good_matrix_predicate ((F.σ k).toNNReal • kernel_quotient_path_construction E.w.W fun ω => F.X.U ω k) u' y} :=
        ⟨transition_bound 0 h_cone_prob_indep.zero complement_nonempty_closed.zero, fun c x hx => h_le_two_s_minus_t.mirror_smul_x hx c,
          fun x hx y hy => h_le_two_s_minus_t.between_add_closed hx hy⟩
      have h_x_ne_zero : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate ((F.σ k).toNNReal • kernel_quotient_path_construction E.w.W fun ω => F.X.U ω k) u' (scaled_composite_construction F ⊞₂ F.sigma_weighted_sum) := by
        refine hK.box _ (hK.smul _ _ (hK.span_of_finset_pairwise fun j _ => ?_)) _ (hK.span_of_finset_pairwise fun j _ => ?_)
        · by_cases hj : j = k
          · rw [hj]; exact h_k_z_eq _ (h_intro_55 k)
          · exact transition_bound _ (h_s_eq j) (stabilizer_of_coloring.mono (h_intro_55 j) (j_th_component_independent_of_k F.X hj))
        · exact transition_bound _ (h_cone_prob_indep.smul _ _ (loc_implies_of_construction (all_loc j)))
            (complement_nonempty_closed.smul _ _ (stabilizer_of_coloring.mono (W_Z_satisfies_predicate (all_loc j)) (X_prime_independent_of_restricted F.X k j)))
      have hTK : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate ((F.σ k).toNNReal • kernel_quotient_path_construction E.w.W fun ω => F.X.U ω k) u'
          ((t.map fun (j : Fin F.S.r) => (F.σ j).toNNReal • kernel_quotient_path_construction E.w.W fun ω => F.X.U ω j).foldr (· ⊞₂ ·) 0) := by
        refine foldr_closure hK _ t fun j hj => ?_
        have hjk : j ≠ k := fun h => hk (h ▸ hj)
        exact transition_bound _ (h_cone_prob_indep.smul _ _ (loc_implies_of_construction (hLU j)))
          (complement_nonempty_closed.smul _ _ (stabilizer_of_coloring.mono (W_Z_satisfies_predicate (hLU j)) (j_th_component_independent_of_k F.X hjk)))
      have h_degree_le_n : is_nonpositive_on_special_set ((t.map fun (j : Fin F.S.r) => (F.σ j).toNNReal • kernel_quotient_path_construction E.w.W fun ω => F.X.U ω j).foldr (· ⊞₂ ·) 0) :=
        foldr_closure h_cone_prob_indep _ t fun j _ => h_cone_prob_indep.smul _ _ (loc_implies_of_construction (hLU j))
      have h_alpha_coord_eq : is_nonpositive_on_special_set ((scaled_composite_construction F ⊞₂ F.sigma_weighted_sum) ⊞₂
          (t.map fun (j : Fin F.S.r) => (F.σ j).toNNReal • kernel_quotient_path_construction E.w.W fun ω => F.X.U ω j).foldr (· ⊞₂ ·) 0) :=
        h_cone_prob_indep.box _ h_nonpos_on_special_3 _ h_degree_le_n
      have hBK : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate ((F.σ k).toNNReal • kernel_quotient_path_construction E.w.W fun ω => F.X.U ω k) u' F.B :=
        transition_bound _ hBN (stabilizer_of_coloring.mono effective_transfer_property_holds (combined_V_independent F.X k))
      have h_indep_5 : entropy_decomposition_determinant.probabilistic_independence_bounds.Indep (shifted_pair F.X.select_vector F.X.V) fun ω => F.X.U ω k :=
        h_indep_25.mono (indep_self _) (U_k_independent_of_A_U F.X k)
      have hip : inner_product_form F.B ((F.σ k).toNNReal • kernel_quotient_path_construction E.w.W fun ω => F.X.U ω k) = 0 := by
        rw [inner_product_identities.inner_smul_right_normed_cone_structure, (indep_conditional_expectation_orthogonality h_indep_5 effective_transfer_property_holds).2, mul_zero]
      rw [op_commutativity ((F.σ k).toNNReal • kernel_quotient_path_construction E.w.W fun ω => F.X.U ω k), ← h_le_two_s_minus_t.indep_add_assoc h_x_ne_zero hTK,
        spectral_character_approximation.dense_embedding_data.bilinear_shift_identity E.S hu hu' h_le_two_s_minus_t (h_le_two_s_minus_t.between_add_closed h_x_ne_zero hTK) hBK h_alpha_coord_eq.step_mean hBN.step_mean, hip, add_zero]
      exact ih
  exact derivation_coefficient_uniqueness _ (Finset.nodup_toList _)

end component_independence_and_convexity

theorem b_difference_lower_bound (hH : field_galois_approximation.uniform_nonempty_property L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ F : E.filtration_data_diophantine_approximation_main_10, E.closeness_condition F.m F.r (E.Z ^ k')⁻¹ (E.weighted_step_function F.v) →
      E.S.b F.B (E.S.base_point ((corrected_maps_and_height_bounds.scaled_composite_construction F ⊞₂ F.sigma_weighted_sum) ⊞₂ corrected_maps_and_height_bounds.weighted_sum_of_U_maps F)) - E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b F.B (E.S.base_point (corrected_maps_and_height_bounds.scaled_composite_construction F ⊞₂ F.sigma_weighted_sum)) := by
  intro k
  refine ⟨0, 0, fun E _ F _ => ?_⟩
  rw [component_independence_and_convexity.b_invariant_under_extra_term F]
  have hβ := E.g.beta_pos_x
  have one_point_weighted_sum_probabilistic_independence_bounds : (100 : ℝ) ≤ E.Z := E.lower_bound_z
  have h0 : 0 ≤ E.g.β * (E.Z ^ k)⁻¹ := by
    have : 0 < E.Z := by linarith
    positivity
  linarith

end spectral_character_approximation.main_structure_spectral_character_approximation.corrected_maps_and_height_bounds

end
