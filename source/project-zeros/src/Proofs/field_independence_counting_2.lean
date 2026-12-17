module
public import Proofs.conditional_independence_swap
public import Proofs.number_field_diophantine
public import Proofs.vector_family_update
public import Proofs.admissible_witness_existence
public import Proofs.equidistribution_independence
public import Proofs.residual_pairing_preservation
public import Proofs.field_pair_relation_properties
public import Proofs.isometry_predicate_property
public import Proofs.independent_family_galois
public import Proofs.orthogonality_integral_sum
public import Proofs.integral_valuation_sum

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_independence_counting
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_independent_family_orthogonality

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem transitive_field_independence_counting {Γ Δ : Type} {B : partition_block} {Z : product_finite_type → Γ} {Z' : product_finite_type → Δ} (h : B.is_compatible_with Z) (h' : measurable_wrt Z' Z) :
    B.is_compatible_with Z' :=
  ⟨h.1.pair_relation_base h', fun a b hab => h' a b (h.2 hab)⟩

theorem swap_preserves_field_independence_counting {Γ Δ : Type} (Z : product_finite_type → Γ) (Z' : product_finite_type → Δ) : measurable_wrt (shifted_pair Z' Z) (shifted_pair Z Z') := fun a b h => by
  have h1 : Z a = Z b := congrArg Prod.fst h
  have h2 : Z' a = Z' b := congrArg Prod.snd h
  simp only [shifted_pair, h1, h2]

theorem main_lower_bound_existence_field_independence_counting (hH : uniform_nonempty_property L) : ∃ c₂ : ℕ, ∀ c : ℕ, c₂ ≤ c →
    ∀ (cF : ℕ) (w : main_construction_data_additive_combinatorics_sieve L) (sc : sieve_parameter_context) (g : Parameters) (r_val : ℝ) (σ : L ≃ₐ[ℚ] L) (p : place_type_measure_minkowski_constructions L) (κ : Type)
      [Fintype κ] [DecidableEq κ] (K : field_data_structure_main_existence_theorem w c cF sc g r_val σ p κ) (N : κ → ℕ) [∀ α, NeZero (N α)] (hN : K.U.is_admissible_packing N), (∀ α, K.good_norm_condition (N α)) →
    ∀ AuxiliaryDataStructure : ∀ α, product_finite_type → vec_mod_q w.D (N α), uniform_random_variable (fun o α => AuxiliaryDataStructure α o) → ∀ α : κ,
      single_weight_integral_sum 1 (auxiliary_nonneg_function g (K.iA α) (prime_power_exponent p)) - sc.T ^ (-4 : ℤ) ≤
        inner_product_form (w.field_map p (K.U.combine_x N hN AuxiliaryDataStructure)) (kernel_quotient_path_construction (w.A.res p.1.P) (compose_projection_inclusion p (AuxiliaryDataStructure α))) := by
  obtain ⟨c₀, hc₀⟩ := coordinate_update_distance_bound hH
  refine ⟨max c₀ 1, fun c hc cF w sc g r_val σ p κ _ _ K N _ hN depth_bound_hypothesis AuxiliaryDataStructure hL α => ?_⟩
  classical
  haveI : w.W.IsDense := w.tomasking_structure.is_dense_field_ext
  obtain ⟨_, _, _, _, _, hΓ, -⟩ := family_update_independence.number_field_diophantine_approximation_bound K (le_trans (le_max_right _ _) hc) (depth_bound_hypothesis α)
    (by linarith [sc.sieve_context_lower_bounds.1])
  obtain ⟨h_det_unit, hOu, phi_x_integral⟩ := indep_pair_iff_probabilistic_independence_bounds_3.mp (family_update_independence.split_preserves_property α hL)
  obtain ⟨m, R, h_galois_scaling, h_taylor_eq, existence_of_differentiable_determinant_function, hm⟩ := independent_family_existence K hΓ (depth_bound_hypothesis α) h_det_unit
  have gauss_theta_witness : measurable_wrt (shifted_pair (compose_projection_inclusion p (AuxiliaryDataStructure α)) R) (AuxiliaryDataStructure α) := fun a b h => by
    have h' : Setoid.ker (AuxiliaryDataStructure α) a b := h
    rw [← existence_of_differentiable_determinant_function] at h'
    exact h'
  have h_eval_ne_prob : measurable_wrt (compose_projection_inclusion p (AuxiliaryDataStructure α)) (AuxiliaryDataStructure α) := fun a b h => congrArg Prod.fst (gauss_theta_witness a b h)
  have galois_root_ge_one : measurable_wrt R (AuxiliaryDataStructure α) := fun a b h => congrArg Prod.snd (gauss_theta_witness a b h)
  have h_prime_ideal : Indep (shifted_pair (compose_projection_inclusion p (AuxiliaryDataStructure α)) R) (fun o (β : {β // β ≠ α}) => AuxiliaryDataStructure β o) :=
    phi_x_integral.mono gauss_theta_witness (fun _ _ h => h)
  have h2 := (Indep.associativity_x (h_prime_ideal.symm.mono (fun _ _ h => h) (swap_preserves_field_independence_counting _ _)) h_taylor_eq.symm).1
  have h_bound_87 : Indep (compose_projection_inclusion p (AuxiliaryDataStructure α)) (fun o => (R o, fun β : {β // β ≠ α} => AuxiliaryDataStructure β o)) :=
    h2.symm.mono (fun _ _ h => h) (swap_preserves_field_independence_counting _ _)
  obtain ⟨L₀, h_indep_pair_17, h_l_property, lift_independence, hdist⟩ :=
    hc₀ c (le_trans (le_max_left _ _) hc) cF w sc g r_val σ p κ K α N hN depth_bound_hypothesis AuxiliaryDataStructure hL R h_galois_scaling.1 h_bound_87
  have h_o_exists : Indep R (fun o (β : {β // β ≠ α}) => AuxiliaryDataStructure β o) := phi_x_integral.mono galois_root_ge_one (fun _ _ h => h)
  have valuation_compat := (Indep.associativity_x lift_independence h_o_exists).2
  obtain ⟨real_span_of_B, real_span_b, indep_block_exists⟩ := uniform_random_variable.indep_implies_exists_basis h_galois_scaling valuation_compat
  have h_proper_action_26 : Indep L₀ (fun o (β : {β // β ≠ α}) => AuxiliaryDataStructure β o) :=
    lift_independence.mono (fun _ _ h => h) (fun a b h => congrArg Prod.snd h)
  have hU' : uniform_random_variable (fun o β => Function.update AuxiliaryDataStructure α L₀ β o) :=
    family_update_independence.independence_via_updated_family AuxiliaryDataStructure α (indep_pair_iff_probabilistic_independence_bounds_3.mpr ⟨h_indep_pair_17, hOu, h_proper_action_26⟩)
  have h_y_bound_2 : real_span_of_B.is_compatible_with (fun o β => Function.update AuxiliaryDataStructure α L₀ β o) := transitive_field_independence_counting indep_block_exists (fun a b h => by
    have h1 : L₀ a = L₀ b := congrArg Prod.fst h
    have h2 : ∀ β (hβ : β ≠ α), AuxiliaryDataStructure β a = AuxiliaryDataStructure β b := fun β hβ => congrFun (congrArg Prod.snd h) ⟨β, hβ⟩
    funext β
    by_cases hβ : β = α
    · subst hβ
      simp only [Function.update_self]
      exact h1
    · simp only [Function.update_of_ne hβ]
      exact h2 β hβ)
  obtain ⟨h_orthogonal_all, h_triple_bound_2⟩ := integral_and_valuation_zero_of_constructed_element K N hN (Function.update AuxiliaryDataStructure α L₀) hU' real_span_of_B h_y_bound_2
  obtain ⟨schanuel_style_algebraicity, h_block_snd, term_voirim⟩ := uniform_random_variable.indep_implies_exists_basis h_det_unit phi_x_integral
  have h_orthogonal_7 := integral_of_constructed_element K N hN AuxiliaryDataStructure hL α schanuel_style_algebraicity h_block_snd term_voirim
  have log_bound_32 : real_span_of_B.top w.W = kernel_quotient_path_construction w.W R := by unfold partition_block.top kernel_quotient_path_construction; rw [real_span_b]
  have h_intro_16 : schanuel_style_algebraicity.top w.W = kernel_quotient_path_construction w.W (AuxiliaryDataStructure α) := by unfold partition_block.top kernel_quotient_path_construction; rw [h_block_snd]
  have pair_is_loc : Loc (compose_projection_inclusion p (AuxiliaryDataStructure α)) := h_det_unit.1.pair_relation_base h_eval_ne_prob
  have h_kernel_quotient_eq_2 : kernel_quotient_path_construction w.W (AuxiliaryDataStructure α) = kernel_quotient_path_construction w.W (compose_projection_inclusion p (AuxiliaryDataStructure α)) ⊞₂ real_span_of_B.top w.W := by
    rw [log_bound_32, ← (indep_pair_map_add_and_orthogonal (W := w.W) h_taylor_eq).1]
    unfold kernel_quotient_path_construction
    rw [existence_of_differentiable_determinant_function]
  have h_e_eq_zero : measurable_wrt (compose_projection_inclusion p (AuxiliaryDataStructure α)) (fun o => (L₀ o, fun β : {β // β ≠ α} => AuxiliaryDataStructure β o)) := by
    rw [← h_l_property]
    intro a b h
    have h1 : L₀ a = L₀ b := congrArg Prod.fst h
    simp only [compose_projection_inclusion, main_construction_data_additive_combinatorics_sieve.twisted_module_map, h1]
  have h_compatible : real_span_of_B.is_compatible_with (compose_projection_inclusion p (AuxiliaryDataStructure α)) := transitive_field_independence_counting indep_block_exists h_e_eq_zero
  have h_k_le_card : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (real_span_of_B.top w.W) (real_span_of_B.tag_negate w.W) (kernel_quotient_path_construction w.W (compose_projection_inclusion p (AuxiliaryDataStructure α))) :=
    (admissibility_of w.tomasking_structure real_span_of_B (field_surj_onto.apply_satisfies (to_is_integral pair_is_loc)) (stabilizer_of_coloring.sqrt_2 (W_Z_satisfies_predicate pair_is_loc) h_compatible)).1
  have h_k_le_d : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (real_span_of_B.top w.W) (real_span_of_B.tag_negate w.W) (real_span_of_B.top w.W) := by
    have hon := modular_pair_constructions.is_implies_measurable (W := w.W) real_span_b (W_Z_satisfies_predicate h_galois_scaling.1)
    rw [← log_bound_32] at hon
    exact field_pair_implies_relation w.tomasking_structure real_span_of_B hon
  have k_le_x_pow_nine : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (real_span_of_B.top w.W) (real_span_of_B.tag_negate w.W) (kernel_quotient_path_construction w.W (AuxiliaryDataStructure α)) := by
    rw [h_kernel_quotient_eq_2]
    exact field_pair_closed_under_addition w.tomasking_structure real_span_of_B h_k_le_card h_k_le_d
  have h_le_two_s_minus_t := field_pair_satisfies_condition w.tomasking_structure real_span_of_B
  have left_cancellation_x : kernel_quotient_path_construction w.W (AuxiliaryDataStructure α) ⊞₂ real_span_of_B.tag_negate w.W = kernel_quotient_path_construction w.W (compose_projection_inclusion p (AuxiliaryDataStructure α)) := by
    rw [h_kernel_quotient_eq_2]
    exact h_le_two_s_minus_t.between_add_n_identity h_k_le_card
  have hrR : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (w.field_map p (real_span_of_B.tag_negate w.W)) (w.field_map p (real_span_of_B.top w.W)) := by
    have h := scaled_top_bottom_pairing w.tomasking_structure p real_span_of_B 1
    simp only [one_smul] at h
    exact h.symm
  have symmetric_predicate : field_surj_onto w.tomasking_structure (real_span_of_B.tag_negate w.W) := element_of_type_B_satisfies_property real_span_of_B
  have h_surjective : field_surj_onto w.tomasking_structure (real_span_of_B.top w.W) := by rw [log_bound_32]; exact to_is_integral h_galois_scaling.1
  have h_plus_top_zero : real_span_of_B.tag_negate w.W ⊞₂ real_span_of_B.top w.W = 0 := modular_pair_constructions.add_top_eq_zero real_span_of_B
  obtain ⟨-, -, h_proper_analytic_action_13⟩ := map_preserves_kernel_and_addition w.tomasking_structure p symmetric_predicate h_surjective h_le_two_s_minus_t.symm h_plus_top_zero k_le_x_pow_nine.symm hrR
  have h_kernel_quotient_eq_5 : kernel_quotient_path_construction (w.A.res p.1.P) (compose_projection_inclusion p (AuxiliaryDataStructure α)) =
      w.field_map p (kernel_quotient_path_construction w.W (AuxiliaryDataStructure α)) ⊞₂ w.field_map p (real_span_of_B.tag_negate w.W) := by
    rw [← projection_commutes_with_local_section w.tomasking_structure p pair_is_loc, ← left_cancellation_x, h_proper_analytic_action_13]
  have rep_in_lattice : schanuel_style_algebraicity.top w.W ⊞₂ schanuel_style_algebraicity.tag_negate w.W = 0 := by rw [op_commutativity]; exact modular_pair_constructions.add_top_eq_zero schanuel_style_algebraicity
  have h_field_surj_2 : field_surj_onto w.tomasking_structure (schanuel_style_algebraicity.top w.W) := by rw [h_intro_16]; exact to_is_integral h_det_unit.1
  have h_r_in_l : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (w.field_map p (schanuel_style_algebraicity.top w.W)) (w.field_map p (schanuel_style_algebraicity.tag_negate w.W)) := by
    have h := scaled_top_bottom_pairing w.tomasking_structure p schanuel_style_algebraicity 1
    simp only [one_smul] at h
    exact h
  obtain ⟨-, fold_sum_property, -⟩ := map_preserves_kernel_and_addition w.tomasking_structure p h_field_surj_2 (element_of_type_B_satisfies_property schanuel_style_algebraicity) (field_pair_satisfies_condition w.tomasking_structure schanuel_style_algebraicity) rep_in_lattice h_orthogonal_7 h_r_in_l
  have analytic_approx : single_weight_integral_sum 1 (auxiliary_nonneg_function g (K.iA α) (prime_power_exponent p)) - (sc.T ^ 5)⁻¹ ≤
      inner_product_form (w.field_map p (K.U.combine_x N hN AuxiliaryDataStructure)) (w.field_map p (kernel_quotient_path_construction w.W (AuxiliaryDataStructure α))) := by
    rw [← h_intro_16, fold_sum_property, h_intro_16]
    exact lower_bound_field_independent_family_orthogonality K N hN AuxiliaryDataStructure hL α
  obtain ⟨-, h_inner_prod_zero_3, -⟩ := map_preserves_kernel_and_addition w.tomasking_structure p symmetric_predicate h_surjective h_le_two_s_minus_t.symm h_plus_top_zero h_orthogonal_all.symm hrR
  have inner_product_zero_2 : inner_product_form (w.field_map p (K.U.combine_x N hN (Function.update AuxiliaryDataStructure α L₀))) (w.field_map p (real_span_of_B.tag_negate w.W)) = 0 := by
    rw [h_inner_prod_zero_3, inner_symm_normed_cone_structure]
    exact h_triple_bound_2
  have h_sc_lower_bound : 100 ≤ sc.T := by
    rw [K.T_eq]
    exact le_trans K.h_lower_bound_25 (le_self_pow₀ (by linarith [K.h_lower_bound_25]) (by norm_num))
  have h_hundred_le_2 : r_val ≤ sc.T := by
    rw [K.T_eq]
    exact le_self_pow₀ (by linarith [K.h_lower_bound_25]) (by norm_num)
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
  have h_red : norm_from_origin (w.field_map p (real_span_of_B.tag_negate w.W)) ≤ sc.T := by
    rw [residual_preserves_bottom w.tomasking_structure p real_span_of_B, (antipodal_properties (partition_block.top_relation (W := w.A.res p.1.P) real_span_of_B)).1]
    have htop : real_span_of_B.top (w.A.res p.1.P) = kernel_quotient_path_construction (w.A.res p.1.P) R := by unfold partition_block.top kernel_quotient_path_construction; rw [real_span_b]
    have hsq : norm_from_origin (real_span_of_B.top (w.A.res p.1.P)) ^ 2 ≤ sc.T := by
      rw [htop, norm_sq_W_eq_H h_galois_scaling.1, h_galois_scaling.H, Fintype.card_fin]
      exact h_log_decomposition
    have h0 := norm_nonneg_normed_cone_structure_3 (real_span_of_B.top (w.A.res p.1.P))
    nlinarith
  have hlip := inner_lipschitz_in_second_arg (w.field_map p (real_span_of_B.tag_negate w.W)) (w.field_map p (K.U.combine_x N hN (Function.update AuxiliaryDataStructure α L₀)))
    (w.field_map p (K.U.combine_x N hN AuxiliaryDataStructure))
  rw [inner_symm_normed_cone_structure (w.field_map p (real_span_of_B.tag_negate w.W)) (w.field_map p (K.U.combine_x N hN (Function.update AuxiliaryDataStructure α L₀))), inner_product_zero_2] at hlip
  have H_product_rule : norm_from_origin (w.field_map p (real_span_of_B.tag_negate w.W)) *
      dist (w.field_map p (K.U.combine_x N hN (Function.update AuxiliaryDataStructure α L₀))) (w.field_map p (K.U.combine_x N hN AuxiliaryDataStructure)) ≤
      sc.T * (6 * (4 * sc.T ^ (-9 : ℤ))) :=
    mul_le_mul h_red hdist dist_nonneg (by linarith)
  have hb : -(sc.T * (6 * (4 * sc.T ^ (-9 : ℤ)))) ≤
      inner_product_form (w.field_map p (K.U.combine_x N hN AuxiliaryDataStructure)) (w.field_map p (real_span_of_B.tag_negate w.W)) := by
    rw [inner_symm_normed_cone_structure]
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
    have bounded_rational_projection_from_linear_map : (sc.T ^ 4)⁻¹ = sc.T ^ 4 * (sc.T ^ 8)⁻¹ := by field_simp
    rw [bounded_height_and_index_main_implication, bounded_rational_projection_from_linear_map]
    have hi : 0 < (sc.T ^ 8)⁻¹ := by positivity
    have h3 : 1 ≤ sc.T ^ 3 := one_le_pow₀ (by linarith)
    have h4 : sc.T ^ 4 = sc.T * sc.T ^ 3 := by ring
    have hle : sc.T ^ 3 + 24 ≤ sc.T ^ 4 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hle hi.le]
  rw [h_kernel_quotient_eq_5]
  calc single_weight_integral_sum 1 (auxiliary_nonneg_function g (K.iA α) (prime_power_exponent p)) - sc.T ^ (-4 : ℤ)
      ≤ (single_weight_integral_sum 1 (auxiliary_nonneg_function g (K.iA α) (prime_power_exponent p)) - (sc.T ^ 5)⁻¹) +
          -(sc.T * (6 * (4 * sc.T ^ (-9 : ℤ)))) := by rw [four_vector_interleave, h_adjoin_ext]; linarith
    _ ≤ inner_product_form (w.field_map p (K.U.combine_x N hN AuxiliaryDataStructure)) (w.field_map p (kernel_quotient_path_construction w.W (AuxiliaryDataStructure α))) +
          inner_product_form (w.field_map p (K.U.combine_x N hN AuxiliaryDataStructure)) (w.field_map p (real_span_of_B.tag_negate w.W)) := add_le_add analytic_approx hb
    _ ≤ _ := additive_pairing _ _ _

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_independence_counting
