module
public import Proofs.conditional_independence
public import Proofs.number_field_diophantine_house
public import Proofs.vector_family_update
public import Proofs.measurable_admissible_witness
public import Proofs.equidistribution_independence
public import Proofs.residual_pairing_preservation
public import Proofs.field_pair_relation
public import Proofs.galois_approximation_isometry
public import Proofs.independent_family_existence
public import Proofs.family_orthogonality_integral
public import Proofs.integral_valuation_sum_orthogonality

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_independence_counting
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_independent_family_orthogonality

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem transitive_field_independence_counting {Γ Δ : Type} {B : partition_block} {Z : saturation_set → Γ} {Z' : saturation_set → Δ} (h : B.is_compatible_with Z) (h' : measurable_wrt Z' Z) :
    B.is_compatible_with Z' :=
  ⟨h.1.pair_relation_base h', fun a b hab => h' a b (h.2 hab)⟩

theorem swap_preserves_field_independence_counting {Γ Δ : Type} (Z : saturation_set → Γ) (Z' : saturation_set → Δ) : measurable_wrt (pair_height_add Z' Z) (pair_height_add Z Z') := fun a b h => by
  have h1 : Z a = Z b := congrArg Prod.fst h
  have h2 : Z' a = Z' b := congrArg Prod.snd h
  simp only [pair_height_add, h1, h2]

theorem main_lower_bound_existence_field_independence_counting (hH : uniform_nonempty_property L) : ∃ c₂ : ℕ, ∀ c : ℕ, c₂ ≤ c →
    ∀ (cF : ℕ) (w : main_construction_data_additive_combinatorics_sieve L) (sc : sieve_parameter_context) (g : Parameters) (r_val : ℝ) (σ : L ≃ₐ[ℚ] L) (p : transcendental_witness L) (κ : Type)
      [Fintype κ] [DecidableEq κ] (K : field_data_structure_main_existence_theorem w c cF sc g r_val σ p κ) (N : κ → ℕ) [∀ α, NeZero (N α)] (hN : K.U.good_sequence_properties N), (∀ α, K.good_norm_condition (N α)) →
    ∀ AuxiliaryDataStructure : ∀ α, saturation_set → uniform_ball w.D (N α), proper_analytic_action_data (fun o α => AuxiliaryDataStructure α o) → ∀ α : κ,
      single_weight_integral_sum 1 (auxiliary_nonneg_function g (K.iA α) (prime_power_exponent p)) - sc.T ^ (-4 : ℤ) ≤
        fin_sum_inclusion (w.field_map p (K.U.combine_2 N hN AuxiliaryDataStructure)) (gamma_condition (w.A.res p.1.P) (compose_projection_inclusion p (AuxiliaryDataStructure α))) := by
  obtain ⟨c₀, hc₀⟩ := coordinate_update_distance_bound hH
  refine ⟨max c₀ 1, fun c hc cF w sc g r_val σ p κ _ _ K N _ hN depth_bound_hypothesis AuxiliaryDataStructure hL α => ?_⟩
  classical
  haveI : w.W.IsDense := w.tomasking_structure.is_dense_field_ext
  obtain ⟨_, _, _, _, _, hΓ, -⟩ := family_update_independence.number_field_diophantine_approximation_bound K (le_trans (le_max_right _ _) hc) (depth_bound_hypothesis α)
    (by linarith [sc.sieve_context_lower_bounds.1])
  obtain ⟨h_det_unit, hOu, phi_x_integral⟩ := indep_pair_iff_probabilistic_independence_bounds_3.mp (family_update_independence.indep_split_by_predicate α hL)
  obtain ⟨m, R, h_galois_scaling, h_taylor_eq, existence_of_differentiable_determinant_function, hm⟩ := independent_family_existence K hΓ (depth_bound_hypothesis α) h_det_unit
  have gauss_theta_witness : measurable_wrt (pair_height_add (compose_projection_inclusion p (AuxiliaryDataStructure α)) R) (AuxiliaryDataStructure α) := fun a b h => by
    have h' : Setoid.ker (AuxiliaryDataStructure α) a b := h
    rw [← existence_of_differentiable_determinant_function] at h'
    exact h'
  have h_eval_ne_prob : measurable_wrt (compose_projection_inclusion p (AuxiliaryDataStructure α)) (AuxiliaryDataStructure α) := fun a b h => congrArg Prod.fst (gauss_theta_witness a b h)
  have galois_root_ge_one : measurable_wrt R (AuxiliaryDataStructure α) := fun a b h => congrArg Prod.snd (gauss_theta_witness a b h)
  have h_prime_ideal : Indep (pair_height_add (compose_projection_inclusion p (AuxiliaryDataStructure α)) R) (fun o (β : {β // β ≠ α}) => AuxiliaryDataStructure β o) :=
    phi_x_integral.mono gauss_theta_witness (fun _ _ h => h)
  have h2 := (Indep.shift_associativity (h_prime_ideal.symm.mono (fun _ _ h => h) (swap_preserves_field_independence_counting _ _)) h_taylor_eq.symm).1
  have h_bound_79 : Indep (compose_projection_inclusion p (AuxiliaryDataStructure α)) (fun o => (R o, fun β : {β // β ≠ α} => AuxiliaryDataStructure β o)) :=
    h2.symm.mono (fun _ _ h => h) (swap_preserves_field_independence_counting _ _)
  obtain ⟨L₀, h_indep_pair_12, h_l_property, lift_independence_2, hdist⟩ :=
    hc₀ c (le_trans (le_max_left _ _) hc) cF w sc g r_val σ p κ K α N hN depth_bound_hypothesis AuxiliaryDataStructure hL R h_galois_scaling.1 h_bound_79
  have h_o_exists : Indep R (fun o (β : {β // β ≠ α}) => AuxiliaryDataStructure β o) := phi_x_integral.mono galois_root_ge_one (fun _ _ h => h)
  have valuation_compat := (Indep.shift_associativity lift_independence_2 h_o_exists).2
  obtain ⟨real_span_of_B, real_span_b, indep_block_exists⟩ := proper_analytic_action_data.dep_surjective_index h_galois_scaling valuation_compat
  have h_proper_action_10 : Indep L₀ (fun o (β : {β // β ≠ α}) => AuxiliaryDataStructure β o) :=
    lift_independence_2.mono (fun _ _ h => h) (fun a b h => congrArg Prod.snd h)
  have hU' : proper_analytic_action_data (fun o β => Function.update AuxiliaryDataStructure α L₀ β o) :=
    family_update_independence.linear_update_preserves_property AuxiliaryDataStructure α (indep_pair_iff_probabilistic_independence_bounds_3.mpr ⟨h_indep_pair_12, hOu, h_proper_action_10⟩)
  have h_y_bound_3 : real_span_of_B.is_compatible_with (fun o β => Function.update AuxiliaryDataStructure α L₀ β o) := transitive_field_independence_counting indep_block_exists (fun a b h => by
    have h1 : L₀ a = L₀ b := congrArg Prod.fst h
    have h2 : ∀ β (hβ : β ≠ α), AuxiliaryDataStructure β a = AuxiliaryDataStructure β b := fun β hβ => congrFun (congrArg Prod.snd h) ⟨β, hβ⟩
    funext β
    by_cases hβ : β = α
    · subst hβ
      simp only [Function.update_self]
      exact h1
    · simp only [Function.update_of_ne hβ]
      exact h2 β hβ)
  obtain ⟨h_orthogonal_all, h_triple_bound_3⟩ := integral_and_valuation_zero_of_constructed_element K N hN (Function.update AuxiliaryDataStructure α L₀) hU' real_span_of_B h_y_bound_3
  obtain ⟨prop_forall_lambda_zero, h_block_snd, term_bieynn⟩ := proper_analytic_action_data.dep_surjective_index h_det_unit phi_x_integral
  have h_orthogonal_6 := integral_of_constructed_element K N hN AuxiliaryDataStructure hL α prop_forall_lambda_zero h_block_snd term_bieynn
  have log_bound_12 : real_span_of_B.top w.W = gamma_condition w.W R := by unfold partition_block.top gamma_condition; rw [real_span_b]
  have h_intro_39 : prop_forall_lambda_zero.top w.W = gamma_condition w.W (AuxiliaryDataStructure α) := by unfold partition_block.top gamma_condition; rw [h_block_snd]
  have pair_is_loc : Loc (compose_projection_inclusion p (AuxiliaryDataStructure α)) := h_det_unit.1.pair_relation_base h_eval_ne_prob
  have h_kernel_quotient_eq_2 : gamma_condition w.W (AuxiliaryDataStructure α) = gamma_condition w.W (compose_projection_inclusion p (AuxiliaryDataStructure α)) ⊞₂ real_span_of_B.top w.W := by
    rw [log_bound_12, ← (indep_pair_map_add_and_orthogonal (W := w.W) h_taylor_eq).1]
    unfold gamma_condition
    rw [existence_of_differentiable_determinant_function]
  have h_e_eq_zero : measurable_wrt (compose_projection_inclusion p (AuxiliaryDataStructure α)) (fun o => (L₀ o, fun β : {β // β ≠ α} => AuxiliaryDataStructure β o)) := by
    rw [← h_l_property]
    intro a b h
    have h1 : L₀ a = L₀ b := congrArg Prod.fst h
    simp only [compose_projection_inclusion, main_construction_data_additive_combinatorics_sieve.twisted_module_map, h1]
  have h_compatible : real_span_of_B.is_compatible_with (compose_projection_inclusion p (AuxiliaryDataStructure α)) := transitive_field_independence_counting indep_block_exists h_e_eq_zero
  have h_k_le_card : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (real_span_of_B.top w.W) (real_span_of_B.neg_2 w.W) (gamma_condition w.W (compose_projection_inclusion p (AuxiliaryDataStructure α))) :=
    (admissibility_of w.tomasking_structure real_span_of_B (field_surj_onto.valid_implies_well_formed (loc_implies_property pair_is_loc)) (stabilizer_of_coloring.identity_lift_in_equivalence_class (W_Z_satisfies_predicate pair_is_loc) h_compatible)).1
  have h_k_le_d : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (real_span_of_B.top w.W) (real_span_of_B.neg_2 w.W) (real_span_of_B.top w.W) := by
    have hon := modular_pair_constructions.is_implies_measurable (W := w.W) real_span_b (W_Z_satisfies_predicate h_galois_scaling.1)
    rw [← log_bound_12] at hon
    exact field_pair_implies_relation w.tomasking_structure real_span_of_B hon
  have k_le_x_pow_nine : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (real_span_of_B.top w.W) (real_span_of_B.neg_2 w.W) (gamma_condition w.W (AuxiliaryDataStructure α)) := by
    rw [h_kernel_quotient_eq_2]
    exact field_pair_closed_under_addition w.tomasking_structure real_span_of_B h_k_le_card h_k_le_d
  have h_le_two_s_minus_t := field_pair_satisfies_condition w.tomasking_structure real_span_of_B
  have left_cancellation_x : gamma_condition w.W (AuxiliaryDataStructure α) ⊞₂ real_span_of_B.neg_2 w.W = gamma_condition w.W (compose_projection_inclusion p (AuxiliaryDataStructure α)) := by
    rw [h_kernel_quotient_eq_2]
    exact h_le_two_s_minus_t.between_add_n_identity h_k_le_card
  have hrR : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (w.field_map p (real_span_of_B.neg_2 w.W)) (w.field_map p (real_span_of_B.top w.W)) := by
    have h := residual_preserves_pairing_of_scaled_components w.tomasking_structure p real_span_of_B 1
    simp only [one_smul] at h
    exact h.symm
  have symmetric_predicate : field_surj_onto w.tomasking_structure (real_span_of_B.neg_2 w.W) := element_of_type_B_satisfies_property real_span_of_B
  have h_surjective : field_surj_onto w.tomasking_structure (real_span_of_B.top w.W) := by rw [log_bound_12]; exact loc_implies_property h_galois_scaling.1
  have h_plus_top_zero : real_span_of_B.neg_2 w.W ⊞₂ real_span_of_B.top w.W = 0 := modular_pair_constructions.add_top_eq_zero real_span_of_B
  obtain ⟨-, -, h_proper_analytic_action_8⟩ := frobenius_map_preserves_structure w.tomasking_structure p symmetric_predicate h_surjective h_le_two_s_minus_t.symm h_plus_top_zero k_le_x_pow_nine.symm hrR
  have h_kernel_quotient_eq_4 : gamma_condition (w.A.res p.1.P) (compose_projection_inclusion p (AuxiliaryDataStructure α)) =
      w.field_map p (gamma_condition w.W (AuxiliaryDataStructure α)) ⊞₂ w.field_map p (real_span_of_B.neg_2 w.W) := by
    rw [← projection_commutes_with_local_section w.tomasking_structure p pair_is_loc, ← left_cancellation_x, h_proper_analytic_action_8]
  have rep_in_lattice : prop_forall_lambda_zero.top w.W ⊞₂ prop_forall_lambda_zero.neg_2 w.W = 0 := by rw [op_commutativity]; exact modular_pair_constructions.add_top_eq_zero prop_forall_lambda_zero
  have h_field_surj : field_surj_onto w.tomasking_structure (prop_forall_lambda_zero.top w.W) := by rw [h_intro_39]; exact loc_implies_property h_det_unit.1
  have h_r_in_l : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (w.field_map p (prop_forall_lambda_zero.top w.W)) (w.field_map p (prop_forall_lambda_zero.neg_2 w.W)) := by
    have h := residual_preserves_pairing_of_scaled_components w.tomasking_structure p prop_forall_lambda_zero 1
    simp only [one_smul] at h
    exact h
  obtain ⟨-, fold_sum_property, -⟩ := frobenius_map_preserves_structure w.tomasking_structure p h_field_surj (element_of_type_B_satisfies_property prop_forall_lambda_zero) (field_pair_satisfies_condition w.tomasking_structure prop_forall_lambda_zero) rep_in_lattice h_orthogonal_6 h_r_in_l
  have analytic_approx_3 : single_weight_integral_sum 1 (auxiliary_nonneg_function g (K.iA α) (prime_power_exponent p)) - (sc.T ^ 5)⁻¹ ≤
      fin_sum_inclusion (w.field_map p (K.U.combine_2 N hN AuxiliaryDataStructure)) (w.field_map p (gamma_condition w.W (AuxiliaryDataStructure α))) := by
    rw [← h_intro_39, fold_sum_property, h_intro_39]
    exact lower_bound_field_independent_family_orthogonality K N hN AuxiliaryDataStructure hL α
  obtain ⟨-, h_inner_prod_zero, -⟩ := frobenius_map_preserves_structure w.tomasking_structure p symmetric_predicate h_surjective h_le_two_s_minus_t.symm h_plus_top_zero h_orthogonal_all.symm hrR
  have inner_product_zero_2 : fin_sum_inclusion (w.field_map p (K.U.combine_2 N hN (Function.update AuxiliaryDataStructure α L₀))) (w.field_map p (real_span_of_B.neg_2 w.W)) = 0 := by
    rw [h_inner_prod_zero, hermitian_trace_form_symmetric]
    exact h_triple_bound_3
  have h_sc_lower_bound : 100 ≤ sc.T := by
    rw [K.T_eq]
    exact le_trans K.h_lower_bound_17 (le_self_pow₀ (by linarith [K.h_lower_bound_17]) (by norm_num))
  have h_hundred_le : r_val ≤ sc.T := by
    rw [K.T_eq]
    exact le_self_pow₀ (by linarith [K.h_lower_bound_17]) (by norm_num)
  have h_log_decomposition : Real.log m ≤ sc.T := by
    have hN1 : (1 : ℝ) ≤ N α := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (N α))
    have hd : (Fintype.card w.D : ℝ) * Real.log (N α) ≤ r_val := (depth_bound_hypothesis α).2.2.2
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · subst h0
      simp only [Nat.cast_zero, Real.log_zero]
      linarith
    · have h1 : Real.log m ≤ Real.log ((N α : ℝ) ^ Fintype.card w.D) :=
        Real.log_le_log (by exact_mod_cast hpos) hm
      rw [Real.log_pow] at h1
      linarith
  have h_red : p_adic_norm_formula (w.field_map p (real_span_of_B.neg_2 w.W)) ≤ sc.T := by
    rw [residual_preserves_bottom w.tomasking_structure p real_span_of_B, (antipodal_properties (partition_block.weight_inverse_exists (W := w.A.res p.1.P) real_span_of_B)).1]
    have htop : real_span_of_B.top (w.A.res p.1.P) = gamma_condition (w.A.res p.1.P) R := by unfold partition_block.top gamma_condition; rw [real_span_b]
    have hsq : p_adic_norm_formula (real_span_of_B.top (w.A.res p.1.P)) ^ 2 ≤ sc.T := by
      rw [htop, norm_sq_W_eq_H h_galois_scaling.1, h_galois_scaling.H, Fintype.card_fin]
      exact h_log_decomposition
    have h0 := norm_nonneg_normed_cone_structure_3 (real_span_of_B.top (w.A.res p.1.P))
    nlinarith
  have hlip := inner_lipschitz_in_second_arg (w.field_map p (real_span_of_B.neg_2 w.W)) (w.field_map p (K.U.combine_2 N hN (Function.update AuxiliaryDataStructure α L₀)))
    (w.field_map p (K.U.combine_2 N hN AuxiliaryDataStructure))
  rw [hermitian_trace_form_symmetric (w.field_map p (real_span_of_B.neg_2 w.W)) (w.field_map p (K.U.combine_2 N hN (Function.update AuxiliaryDataStructure α L₀))), inner_product_zero_2] at hlip
  have H_product_rule : p_adic_norm_formula (w.field_map p (real_span_of_B.neg_2 w.W)) *
      dist (w.field_map p (K.U.combine_2 N hN (Function.update AuxiliaryDataStructure α L₀))) (w.field_map p (K.U.combine_2 N hN AuxiliaryDataStructure)) ≤
      sc.T * (6 * (4 * sc.T ^ (-9 : ℤ))) :=
    mul_le_mul h_red hdist dist_nonneg (by linarith)
  have hb : -(sc.T * (6 * (4 * sc.T ^ (-9 : ℤ)))) ≤
      fin_sum_inclusion (w.field_map p (K.U.combine_2 N hN AuxiliaryDataStructure)) (w.field_map p (real_span_of_B.neg_2 w.W)) := by
    rw [hermitian_trace_form_symmetric]
    linarith
  have h_t_pos_2 : 0 < sc.T := by linarith
  have four_vector_interleave : sc.T ^ (-4 : ℤ) = (sc.T ^ 4)⁻¹ := by rw [zpow_neg]; norm_cast
  have h_adjoin_ext : sc.T * (6 * (4 * sc.T ^ (-9 : ℤ))) = 24 * (sc.T ^ 8)⁻¹ := by
    rw [zpow_neg]
    norm_cast
    field_simp
    ring
  have key : (sc.T ^ 5)⁻¹ + 24 * (sc.T ^ 8)⁻¹ ≤ (sc.T ^ 4)⁻¹ := by
    have bounded_height_and_index_main_implication : (sc.T ^ 5)⁻¹ = sc.T ^ 3 * (sc.T ^ 8)⁻¹ := by field_simp
    have eventually_property_c_at_top : (sc.T ^ 4)⁻¹ = sc.T ^ 4 * (sc.T ^ 8)⁻¹ := by field_simp
    rw [bounded_height_and_index_main_implication, eventually_property_c_at_top]
    have hi : 0 < (sc.T ^ 8)⁻¹ := by positivity
    have h3 : 1 ≤ sc.T ^ 3 := one_le_pow₀ (by linarith)
    have h4 : sc.T ^ 4 = sc.T * sc.T ^ 3 := by ring
    have hle : sc.T ^ 3 + 24 ≤ sc.T ^ 4 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hle hi.le]
  rw [h_kernel_quotient_eq_4]
  calc single_weight_integral_sum 1 (auxiliary_nonneg_function g (K.iA α) (prime_power_exponent p)) - sc.T ^ (-4 : ℤ)
      ≤ (single_weight_integral_sum 1 (auxiliary_nonneg_function g (K.iA α) (prime_power_exponent p)) - (sc.T ^ 5)⁻¹) +
          -(sc.T * (6 * (4 * sc.T ^ (-9 : ℤ)))) := by rw [four_vector_interleave, h_adjoin_ext]; linarith
    _ ≤ fin_sum_inclusion (w.field_map p (K.U.combine_2 N hN AuxiliaryDataStructure)) (w.field_map p (gamma_condition w.W (AuxiliaryDataStructure α))) +
          fin_sum_inclusion (w.field_map p (K.U.combine_2 N hN AuxiliaryDataStructure)) (w.field_map p (real_span_of_B.neg_2 w.W)) := add_le_add analytic_approx_3 hb
    _ ≤ _ := additive_pairing _ _ _

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_independence_counting
