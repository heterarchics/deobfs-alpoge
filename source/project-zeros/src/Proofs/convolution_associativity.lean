module

public import Proofs.weighted_sum_construction_2
public import Proofs.binary_op_additivity
public import Proofs.norm_recurrence_modular_split
public import Proofs.filtration_error_terms
public import Proofs.weighted_sum_independence
public import Proofs.probabilistic_independence_bounds_4

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.corrected_maps_and_height_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field independent_family_measure

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace shifted_integrability

theorem block_2 (w : field_galois_approximation.main_construction_data_additive_combinatorics_sieve L) {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {T : product_finite_type → Γ} {T' : product_finite_type → Δ}
    (hT : uniform_random_variable (shifted_pair T T')) {x y z : w.W.M.F} (hx : stabilizer_of_coloring T x) (hy : stabilizer_of_coloring T y) (hz : stabilizer_of_coloring T' z)
    (h_alpha_coord_eq : is_nonpositive_on_special_set x) (h_13 : is_nonpositive_on_special_set y) (h_kappa_in_set : is_nonpositive_on_special_set z) (h0 : is_nonpositive_on_special_set (0 : w.W.M.F)) :
    (x ⊞₂ z) ⊞₂ y = x ⊞₂ (y ⊞₂ z) := by
  have pair_zero_eq_encode_decode_state : stabilizer_of_coloring T' (0 : w.W.M.F) := fun g _ => smul_zero_eq_zero_indexed_family_kernel_3 g
  have e1 := (spectral_character_approximation.approximation_decomposition_bounds.binary_op_additivity w hT hx hy hz pair_zero_eq_encode_decode_state h_alpha_coord_eq h_13 h_kappa_in_set h0).1
  have e2 := (spectral_character_approximation.approximation_decomposition_bounds.binary_op_additivity w hT hx hy pair_zero_eq_encode_decode_state hz h_alpha_coord_eq h_13 h0 h_kappa_in_set).1
  rw [op_zero_right, op_zero_right] at e1
  rw [op_zero_right, midpoint_zero_left] at e2
  rw [e1, ← e2]

theorem independence_of_components {A B C : Type} [Fintype A] [Fintype B] [Fintype C] {a : product_finite_type → A} {b : product_finite_type → B}
    {c : product_finite_type → C} (h : uniform_random_variable fun ω => (a ω, b ω, c ω)) : uniform_random_variable (shifted_pair a c) := by
  let e : A × (B × C) ≃ (A × C) × B :=
    { toFun := fun x => ((x.1, x.2.2), x.2.1)
      invFun := fun y => (y.1.1, (y.2, y.1.2))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h2 : uniform_random_variable (shifted_pair (shifted_pair a c) b) := h.comp (equiv_is_valid e)
  exact uniform_random_variable.fst_2 h2

theorem convolution_decomposition_convolution_associativity_and_independence (h : masking_structure L) {ι : Type} [Fintype ι] [DecidableEq ι] {Γ Δ : ι → Type}
    [∀ j, Fintype (Γ j)] [∀ j, Fintype (Δ j)] (Z : ∀ j, product_finite_type → Γ j) (Z' : ∀ j, product_finite_type → Δ j)
    (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable (shifted_pair (fun ω j => Z j ω) (fun ω j => Z' j ω))) (t : ι → ℝ≥0) :
    additive_combinatorics_sieve.matrix_patch h.W (fun j => shifted_pair (Z j) (Z' j)) t = additive_combinatorics_sieve.matrix_patch h.W Z t ⊞₂ additive_combinatorics_sieve.matrix_patch h.W Z' t := by
  let e : ((∀ j, Γ j) × (∀ j, Δ j)) ≃ ∀ j, Γ j × Δ j :=
    { toFun := fun p j => (p.1 j, p.2 j)
      invFun := fun f => (fun j => (f j).1, fun j => (f j).2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hP : uniform_random_variable fun ω j => shifted_pair (Z j) (Z' j) ω := one_point_weighted_sum_probabilistic_independence_bounds.comp (equiv_is_valid e)
  have hP' := indep_pi_iff.1 hP
  exact additive_combinatorics_sieve.Field.field_galois_approximation.weighted_sum_of_pair_decomposition Z Z' hP'.2 (fun j => uniform_random_variable.indep_2 (hP'.1 j)) t

end shifted_integrability

namespace shifted_integrability

theorem assoc_of_three_operations (E : main_structure_spectral_character_approximation L) (F : E.filtration_data_diophantine_approximation_main_10) :
    (scaled_composite_construction F ⊞₂ weighted_sum_of_corrected_maps F) ⊞₂ weighted_sum_of_U_maps F = (scaled_composite_construction F ⊞₂ F.sigma_weighted_sum) ⊞₂ weighted_sum_of_U_maps F := by
  have hfr := F.X.measurable_split_coordinates F.S.r le_rfl
  have h_x_le_u : uniform_random_variable (shifted_pair (fun ω (j : Fin F.S.r) => F.X.X' j ω) F.X.U) := independence_of_components hfr
  let κ : (Fin F.S.r → vec_mod_q E.w.D F.S.frame_determinant_bounded) → ∀ j : Fin F.S.r, vec_mod_q E.w.D (F.S.N j) :=
    fun u j => -modular_action_structure.modular_frame_parameters.reduce_mod_q (F.S.N j) (u j)
  have hZU : uniform_random_variable (shifted_pair (fun ω (j : Fin F.S.r) => corrected_difference_map F j ω) F.X.U) := by
    have h := h_x_le_u.add_shift κ
    have e : (fun ω (j : Fin F.S.r) => corrected_difference_map F j ω) =
        fun ω => (fun j : Fin F.S.r => F.X.X' j ω) + κ (F.X.U ω) := by
      funext ω j
      simp only [corrected_difference_map, κ, Pi.add_apply, sub_eq_add_neg]
    rw [e]
    exact h
  have card_u_le_card_z := hZU.swap
  have hUX := h_x_le_u.swap
  have extension_defect : ∀ j : Fin F.S.r, uniform_random_variable fun ω => F.X.U ω j := (indep_pi_iff.1 hUX.fst_2).1
  have jac_det_field : ∀ j : Fin F.S.r, uniform_random_variable (corrected_difference_map F j) := (indep_pi_iff.1 hZU.fst_2).1
  have hX1 : ∀ j : Fin F.S.r, uniform_random_variable (F.X.X' j) := (indep_pi_iff.1 h_x_le_u.fst_2).1
  have pow_le_house_pow := Ext.norm_add_nonneg_smul E.w.toExt
  have h0 : is_nonpositive_on_special_set (0 : E.w.W.M.F) := by
    have h := loc_implies_of_construction (W := E.w.W) (Loc.pair_relation_base hUX.fst_2.1 (Z' := fun _ : product_finite_type => ()) (fun _ _ _ => rfl))
    rwa [W_const_eq_zero] at h
  have h_cone_prob_indep : convex_cone_with_addition {x : E.w.W.M.F | is_nonpositive_on_special_set x} :=
    ⟨h0, fun c x hx => pow_le_house_pow.2.2 c x hx, fun x hx y hy => pow_le_house_pow.2.1 x y hx hy⟩
  have config_range_nonempty_5 := (fixed_set_of_cocycle_nonempty_closed (X := E.w.W.M.F) F.X.U).1
  have config_range_nonempty_4 := (fixed_set_of_cocycle_nonempty_closed (X := E.w.W.M.F) fun ω (j : Fin F.S.r) => corrected_difference_map F j ω).1
  have config_range_nonempty_2 := (fixed_set_of_cocycle_nonempty_closed (X := E.w.W.M.F) fun ω (j : Fin F.S.r) => F.X.X' j ω).1
  have hfU : stabilizer_of_coloring F.X.U (weighted_sum_of_U_maps F) := config_range_nonempty_5.span_of_finset_pairwise fun j _ =>
    config_range_nonempty_5.smul _ _ (stabilizer_of_coloring.mono (W_Z_satisfies_predicate (extension_defect j).1) fun ω ω' h => congrFun h j)
  have nonnegativity_bound : is_nonpositive_on_special_set (weighted_sum_of_U_maps F) := h_cone_prob_indep.span_of_finset_pairwise fun j _ => h_cone_prob_indep.smul _ _ (loc_implies_of_construction (extension_defect j).1)
  have h_linear_indep : stabilizer_of_coloring (fun ω (j : Fin F.S.r) => corrected_difference_map F j ω) (weighted_sum_of_corrected_maps F) := config_range_nonempty_4.span_of_finset_pairwise fun j _ =>
    config_range_nonempty_4.smul _ _ (stabilizer_of_coloring.mono (W_Z_satisfies_predicate (jac_det_field j).1) fun ω ω' h => congrFun h j)
  have h_squared_norm_mul : is_nonpositive_on_special_set (weighted_sum_of_corrected_maps F) := h_cone_prob_indep.span_of_finset_pairwise fun j _ => h_cone_prob_indep.smul _ _ (loc_implies_of_construction (jac_det_field j).1)
  have hfX : stabilizer_of_coloring (fun ω (j : Fin F.S.r) => F.X.X' j ω) F.sigma_weighted_sum := config_range_nonempty_2.span_of_finset_pairwise fun j _ =>
    config_range_nonempty_2.smul _ _ (stabilizer_of_coloring.mono (W_Z_satisfies_predicate (hX1 j).1) fun ω ω' h => congrFun h j)
  have h_n_le_x : is_nonpositive_on_special_set F.sigma_weighted_sum := h_cone_prob_indep.span_of_finset_pairwise fun j _ => h_cone_prob_indep.smul _ _ (loc_implies_of_construction (hX1 j).1)
  have hm1 : 1 ≤ F.m' := le_trans F.m_ge_one F.m_leq_D_n
  have h_main_2 : ∀ j, spectral_character_approximation.chain_and_tails_property E.w E.sc E.nat_matrix_to_real E.B F.m' (F.e j) :=
    fun j => ⟨hm1, F.m_le_sc_n, E.g, E.beta_T_bounds, E.beta_times_t_le_b_2, filtration_truncation.spectral_index_splitting.filtration_error_term_satisfies_bounded_automorphism_family F j⟩
  have hfu : stabilizer_of_coloring F.X.U (scaled_composite_construction F) := config_range_nonempty_5.smul _ _ (config_range_nonempty_5.span_of_finset_pairwise fun j _ =>
    stabilizer_of_coloring.mono (E.ℛ.fix (fun ω => F.X.U ω j) (h_main_2 j) F.good_sequence_properties (extension_defect j)) fun ω ω' h => congrFun h j)
  have norm_sq_eq_3 : is_nonpositive_on_special_set (scaled_composite_construction F) := h_cone_prob_indep.smul _ _ (h_cone_prob_indep.span_of_finset_pairwise fun j _ =>
    E.ℛ.apply_satisfies (fun ω => F.X.U ω j) (h_main_2 j) F.good_sequence_properties (extension_defect j))
  have eL : (scaled_composite_construction F ⊞₂ weighted_sum_of_corrected_maps F) ⊞₂ weighted_sum_of_U_maps F = scaled_composite_construction F ⊞₂ (weighted_sum_of_U_maps F ⊞₂ weighted_sum_of_corrected_maps F) :=
    block_2 E.w card_u_le_card_z hfu hfU h_linear_indep norm_sq_eq_3 nonnegativity_bound h_squared_norm_mul h0
  have inverse_complexity_factor : (scaled_composite_construction F ⊞₂ F.sigma_weighted_sum) ⊞₂ weighted_sum_of_U_maps F = scaled_composite_construction F ⊞₂ (weighted_sum_of_U_maps F ⊞₂ F.sigma_weighted_sum) :=
    block_2 E.w hUX hfu hfU hfX norm_sq_eq_3 nonnegativity_bound h_n_le_x h0
  let t : Fin F.S.r → ℝ≥0 := fun j => (F.σ j).toNNReal
  have hk : ∀ j : Fin F.S.r, kernel_quotient_path_construction E.w.W (shifted_pair (fun ω => F.X.U ω j) (corrected_difference_map F j)) =
      kernel_quotient_path_construction E.w.W (shifted_pair (fun ω => F.X.U ω j) (F.X.X' j)) := by
    intro j
    unfold kernel_quotient_path_construction
    congr 2
    refine Setoid.ext fun ω ω' => ?_
    simp only [Setoid.ker_def, shifted_pair, Prod.mk.injEq, corrected_difference_map]
    constructor
    · rintro ⟨h1, h2⟩
      rw [h1] at h2
      exact ⟨h1, sub_left_inj.1 h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, by rw [h1, h2]⟩
  have mZ := convolution_decomposition_convolution_associativity_and_independence E.w.tomasking_structure (fun j ω => F.X.U ω j) (corrected_difference_map F) card_u_le_card_z t
  have extended_sum_with_sigma := convolution_decomposition_convolution_associativity_and_independence E.w.tomasking_structure (fun j ω => F.X.U ω j) (fun j : Fin F.S.r => F.X.X' j) hUX t
  have E_in_algebra : additive_combinatorics_sieve.matrix_patch E.w.W (fun j => shifted_pair (fun ω => F.X.U ω j) (corrected_difference_map F j)) t =
      additive_combinatorics_sieve.matrix_patch E.w.W (fun j : Fin F.S.r => shifted_pair (fun ω => F.X.U ω j) (F.X.X' j)) t := by
    unfold additive_combinatorics_sieve.matrix_patch
    congr 1
    funext j
    rw [hk j]
  have derivation_mul_valuation_bound_valuation_quadratic_form_bounds : weighted_sum_of_U_maps F ⊞₂ weighted_sum_of_corrected_maps F = weighted_sum_of_U_maps F ⊞₂ F.sigma_weighted_sum :=
    calc weighted_sum_of_U_maps F ⊞₂ weighted_sum_of_corrected_maps F = additive_combinatorics_sieve.matrix_patch E.w.W (fun j => shifted_pair (fun ω => F.X.U ω j) (corrected_difference_map F j)) t := mZ.symm
      _ = additive_combinatorics_sieve.matrix_patch E.w.W (fun j : Fin F.S.r => shifted_pair (fun ω => F.X.U ω j) (F.X.X' j)) t := E_in_algebra
      _ = weighted_sum_of_U_maps F ⊞₂ F.sigma_weighted_sum := extended_sum_with_sigma
  rw [eL, inverse_complexity_factor, derivation_mul_valuation_bound_valuation_quadratic_form_bounds]

end shifted_integrability

theorem pair_evaluation_lower_bound_one_step (hH : field_galois_approximation.uniform_nonempty_property L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ F : E.filtration_data_diophantine_approximation_main_10, E.closeness_condition F.m F.r (E.Z ^ k')⁻¹ (E.weighted_step_function F.v) →
      E.S.b F.B (E.S.base_point ((corrected_maps_and_height_bounds.scaled_composite_construction F ⊞₂ corrected_maps_and_height_bounds.weighted_sum_of_corrected_maps F) ⊞₂ corrected_maps_and_height_bounds.weighted_sum_of_U_maps F)) - E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b F.B (E.S.base_point ((corrected_maps_and_height_bounds.scaled_composite_construction F ⊞₂ F.sigma_weighted_sum) ⊞₂ corrected_maps_and_height_bounds.weighted_sum_of_U_maps F)) := by
  intro k
  refine ⟨0, 0, fun E _ F _ => ?_⟩
  rw [shifted_integrability.assoc_of_three_operations E F]
  have hβ : 0 ≤ E.g.β := E.g.beta_pos_x.le
  have one_point_weighted_sum_probabilistic_independence_bounds : (100 : ℝ) ≤ E.Z := E.lower_bound_z
  have hnn : 0 ≤ E.g.β * (E.Z ^ k)⁻¹ := mul_nonneg hβ (inv_nonneg.2 (pow_nonneg (by linarith) _))
  linarith

end spectral_character_approximation.main_structure_spectral_character_approximation.corrected_maps_and_height_bounds

end
