module

public import Proofs.diophantine_approximation_stability
public import Proofs.galois_field_decomposition
public import Proofs.height_bounded_extension
public import Proofs.spectral_approximation_bounds_2
public import Proofs.multilinear_sum_estimate
public import Proofs.option_det_extension

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem main_inequality_decay (hH : field_galois_approximation.uniform_nonempty_property L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (f f' : quotient_valid_sections L) (q : ι → ℕ) [∀ i, NeZero (q i)]
      (X : ∀ i, product_finite_type → vec_mod_q E.w.D (q i)), (Fintype.card ι : ℝ) ≤ E.Z ^ κ → 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n →
      (∀ τ j, f τ j ≤ m) → (∀ τ j, f' τ j ≤ m) → E.distinct_indexed_pairs f f' →
      ((E.total_index_sum f + E.total_index_sum f' : ℕ) : ℝ) ≤ E.Z ^ 3 → (∀ i, is_admissible_packing E.w E.sc m (q i)) →
      (∀ i, E.good_norm_condition m (E.total_index_sum f + E.total_index_sum f') (q i)) → E.family_independence X →
      inner_product_form (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 (fun _ => E.mk_word f) q X)) (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 (fun _ => E.mk_word f') q X)) ≤
        (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨conditional_weight_function, hP⟩ := approximation_extension_fiber_decomposition.multilinear_sum_bound hH (κ + 4) (k + κ + 11)
  obtain ⟨sigma_embedding_s_component, hD⟩ := approximation_extension_fiber_decomposition.lift_top_mod_p_pow_r hH κ (k + κ + 11)
  obtain ⟨box_theta_transform, hQ⟩ := approximation_extension_fiber_decomposition.existence_of_power_triple (L := L)
  obtain ⟨combined_param, normalized_cross_term⟩ := approximation_extension_fiber_decomposition.good_norm_gives_coverage (L := L)
  refine ⟨max (max conditional_weight_function sigma_embedding_s_component) (max box_theta_transform combined_param), fun E hE => ?_⟩
  have h_conjugation : E.valid_encoding_structure_conditional_midpoint_protocol conditional_weight_function := valid_encoding_structure_conditional_midpoint_protocol.mono (le_trans (le_max_left conditional_weight_function sigma_embedding_s_component) (le_max_left _ _)) hE
  have h_one_le_pow_7 : E.valid_encoding_structure_conditional_midpoint_protocol sigma_embedding_s_component := valid_encoding_structure_conditional_midpoint_protocol.mono (le_trans (le_max_right conditional_weight_function sigma_embedding_s_component) (le_max_left _ _)) hE
  have h_adjoin_le_q : E.valid_encoding_structure_conditional_midpoint_protocol box_theta_transform := valid_encoding_structure_conditional_midpoint_protocol.mono (le_trans (le_max_left box_theta_transform combined_param) (le_max_right _ _)) hE
  have subalgebra_le_e : E.valid_encoding_structure_conditional_midpoint_protocol combined_param := valid_encoding_structure_conditional_midpoint_protocol.mono (le_trans (le_max_right box_theta_transform combined_param) (le_max_right _ _)) hE
  intro ι _ _ m f f' q _ X hcard hm1 witt_map_eq hmn hf hf' h_mem_4 h_cubic_identity_2 h_sieve_bound_4 h_domain hX
  obtain ⟨F, hF, factorization_eq_2⟩ := approximation_extension_fiber_decomposition.direct_limit_exists E m f hf
  obtain ⟨F', hF', h_inverse_limit_result⟩ := approximation_extension_fiber_decomposition.direct_limit_exists E m f' hf'
  have graded_ring_inst : approximation_extension_fiber_decomposition.diophantine_approximation_triple E m (E.total_index_sum f) (E.total_index_sum f') F F' :=
    ⟨hm1, witt_map_eq, hmn, h_cubic_identity_2, hF, hF', approximation_extension_fiber_decomposition.respects_agreement E (fun τ j hj => (factorization_eq_2 τ j hj).symm)
      (fun τ j hj => (h_inverse_limit_result τ j hj).symm) h_mem_4⟩
  obtain ⟨e, hs1, pfaffian_as_determinant_of_submatrix, h_matroid_closure_2⟩ := hQ E h_adjoin_le_q m (E.total_index_sum f + E.total_index_sum f') hm1 witt_map_eq hmn (by exact_mod_cast h_cubic_identity_2)
  haveI : NeZero (E.P ^ e) := ⟨pow_ne_zero _ (Nat.pos_iff_ne_zero.mp (lt_of_lt_of_le (by norm_num) E.lower_bound_on_M))⟩
  have hA1 := normalized_cross_term E subalgebra_le_e m _ _ hm1 witt_map_eq hmn (by exact_mod_cast h_cubic_identity_2) hs1
  have hA2 := normalized_cross_term E subalgebra_le_e m _ _ hm1 witt_map_eq hmn (by exact_mod_cast h_cubic_identity_2) pfaffian_as_determinant_of_submatrix
  have hp : E.pairwise_inner_product F F' (fun _ => (E.total_index_sum f, E.total_index_sum f')) q X =
      inner_product_form (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 (fun _ => E.mk_word f) q X)) (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 (fun _ => E.mk_word f') q X)) := by
    show inner_product_form (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 (fun _ => E.mk_word (F (E.total_index_sum f))) q X))
      (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 (fun _ => E.mk_word (F' (E.total_index_sum f'))) q X)) = _
    rw [approximation_extension_fiber_decomposition.quotient_congruence E factorization_eq_2, approximation_extension_fiber_decomposition.quotient_congruence E h_inverse_limit_result]
  rw [← hp]
  have h_pow_bound_8 : approximation_extension_fiber_decomposition.valuation_transfer_main E m (E.total_index_sum f) (E.total_index_sum f') (fun _ : ι => (E.total_index_sum f, E.total_index_sum f')) q :=
    ⟨fun _ => ⟨le_rfl, le_rfl⟩, h_domain, h_sieve_bound_4⟩
  have hPQ : approximation_extension_fiber_decomposition.valuation_transfer_main E m (E.total_index_sum f) (E.total_index_sum f') (fun _ : ι => (E.total_index_sum f, E.total_index_sum f'))
      (fun _ => E.P ^ e) := ⟨fun _ => ⟨le_rfl, le_rfl⟩, fun _ => hs1, fun _ => hA1⟩
  obtain ⟨X', hX', h1⟩ := hD E h_one_le_pow_7 m _ _ F F' _ q (fun _ => E.P ^ e) X hcard graded_ring_inst h_pow_bound_8 hPQ hX
  have one_point_weighted_sum_probabilistic_independence_bounds : (100 : ℝ) ≤ E.Z := E.lower_bound_z
  have hu : 1 ≤ E.Z ^ κ := one_le_pow₀ (by linarith)
  have hw : 1 ≤ E.Z ^ 3 := one_le_pow₀ (by linarith)
  have h_w_lt_n : (E.total_index_sum f : ℝ) + E.total_index_sum f' ≤ E.Z ^ 3 := by exact_mod_cast h_cubic_identity_2
  have corollary_Q : (0 : ℝ) ≤ E.total_index_sum f := Nat.cast_nonneg _
  have hc0 : (0 : ℝ) ≤ E.total_index_sum f' := Nat.cast_nonneg _
  have hK : ((Fintype.card ι + E.total_index_sum f' + 1 : ℕ) : ℝ) ≤ E.Z ^ (κ + 4) := by
    have huw : E.Z ^ κ * E.Z ^ 3 * 100 ≤ E.Z ^ (κ + 4) := by
      rw [pow_add, show E.Z ^ 4 = E.Z ^ 3 * E.Z by ring]
      nlinarith [mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ E.Z ^ κ) (by linarith : (0:ℝ) ≤ E.Z ^ 3))
        (sub_nonneg.mpr one_point_weighted_sum_probabilistic_independence_bounds)]
    have h_coeff_eq_5 : E.Z ^ κ ≤ E.Z ^ κ * E.Z ^ 3 := le_mul_of_one_le_right (by linarith) hw
    have h2' : E.Z ^ 3 ≤ E.Z ^ κ * E.Z ^ 3 := le_mul_of_one_le_left (by linarith) hu
    have h_g3_fixed : 1 ≤ E.Z ^ κ * E.Z ^ 3 := one_le_mul_of_one_le_of_one_le hu hw
    push_cast
    linarith
  have h2 := hP E h_conjugation m _ _ F F' (Fintype.card ι) (E.P ^ e) graded_ring_inst ⟨e, rfl⟩ hs1 pfaffian_as_determinant_of_submatrix h_matroid_closure_2 hA1 hA2 hK X' rfl hX'
  have h_delta_nonneg_3 : 0 ≤ (E.Z ^ (k + κ + 11))⁻¹ := inv_nonneg.mpr (pow_nonneg (by linarith) _)
  have t1 : ((E.total_index_sum f : ℝ) + 1) * ((E.total_index_sum f' : ℝ) + 1) ^ 2 ≤ (2 * E.Z ^ 3) * (2 * E.Z ^ 3) ^ 2 := by
    gcongr <;> linarith
  have t2 : (Fintype.card ι : ℝ) * (((E.total_index_sum f : ℝ) + 1) * ((E.total_index_sum f' : ℝ) + 1) ^ 2) ≤
      E.Z ^ κ * ((2 * E.Z ^ 3) * (2 * E.Z ^ 3) ^ 2) := mul_le_mul hcard t1 (by positivity) (by positivity)
  have bound_on_bind_one_pow_lie_lattice_entry_bounds : 12 * ((Fintype.card ι : ℝ) * (((E.total_index_sum f : ℝ) + 1) * ((E.total_index_sum f' : ℝ) + 1) ^ 2)) + 1 ≤
      E.Z ^ (κ + 11) := by
    have bilinear_vanishing_main_implication : E.Z ^ κ * ((2 * E.Z ^ 3) * (2 * E.Z ^ 3) ^ 2) = 8 * E.Z ^ (κ + 9) := by ring
    have h_block_one : E.Z ^ (κ + 11) = E.Z ^ (κ + 9) * E.Z ^ 2 := by ring
    have h_sub_ne_zero : 1 ≤ E.Z ^ (κ + 9) := one_le_pow₀ (by linarith)
    have hZ2 : (10000 : ℝ) ≤ E.Z ^ 2 := by nlinarith
    rw [h_block_one]
    nlinarith
  have hfin : E.Z ^ (κ + 11) * (E.Z ^ (k + κ + 11))⁻¹ = (E.Z ^ k)⁻¹ := by
    have h_z_nonneg : E.Z ≠ 0 := by linarith
    rw [show k + κ + 11 = (κ + 11) + k by ring, pow_add E.Z (κ + 11) k, mul_inv, ← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero _ h_z_nonneg), one_mul]
  calc E.pairwise_inner_product F F' (fun _ => (E.total_index_sum f, E.total_index_sum f')) q X
      ≤ E.pairwise_inner_product F F' (fun _ => (E.total_index_sum f, E.total_index_sum f')) (fun _ => E.P ^ e) X' + (E.Z ^ (k + κ + 11))⁻¹ := h1
    _ ≤ 4 * (Fintype.card ι : ℝ) * ((E.total_index_sum f : ℝ) + 1) * ((E.total_index_sum f' : ℝ) + 1) ^ 2 *
          (3 * (E.Z ^ (k + κ + 11))⁻¹) + (E.Z ^ (k + κ + 11))⁻¹ := by linarith [h2]
    _ = (12 * ((Fintype.card ι : ℝ) * (((E.total_index_sum f : ℝ) + 1) * ((E.total_index_sum f' : ℝ) + 1) ^ 2)) + 1) *
          (E.Z ^ (k + κ + 11))⁻¹ := by ring
    _ ≤ E.Z ^ (κ + 11) * (E.Z ^ (k + κ + 11))⁻¹ := mul_le_mul_of_nonneg_right bound_on_bind_one_pow_lie_lattice_entry_bounds h_delta_nonneg_3
    _ = (E.Z ^ k)⁻¹ := hfin

theorem closeness_bound_with_matrix (hH : field_galois_approximation.uniform_nonempty_property L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ {μ : Type} [Fintype μ] [DecidableEq μ] (m : ℕ) (f f' : quotient_valid_sections L) (a c : Option μ → bounded_measurable_function L)
      (G : Matrix (Option μ) (Option μ) ℤ) (q q' : Option μ → ℕ) [∀ i, NeZero (q i)] [∀ i, NeZero (q' i)]
      (X : ∀ i, product_finite_type → vec_mod_q E.w.D (q i)) (W : ∀ i, product_finite_type → vec_mod_q E.w.D (q' i)), G = 1 ∨ G = option_matrix μ →
      (Fintype.card (Option μ) : ℝ) ≤ E.Z ^ κ → 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n →
      (∀ τ j, f τ j ≤ m) → (∀ τ j, f' τ j ≤ m) → E.distinct_indexed_pairs f f' →
      ((E.total_index_sum f + E.total_index_sum f' : ℕ) : ℝ) ≤ E.Z ^ 3 → (∀ i, E.parameter_size_constraints_complexity_degree_bounds m (a i) (q i)) → (∀ i, E.parameter_size_constraints_complexity_degree_bounds m (c i) (q' i)) →
      (∀ i τ j μ', a i τ j μ' ≤ E.mk_word f τ j μ') → (∀ i τ j μ', c i τ j μ' ≤ E.mk_word f' τ j μ') →
      (∀ i, E.good_norm_condition m (E.total_index_sum f + E.total_index_sum f') (q i)) → (∀ i, E.good_norm_condition m (E.total_index_sum f + E.total_index_sum f') (q' i)) →
      E.family_independence X → E.family_independence W →
      (∀ i, probability_x (fun ω => E.lift_to_power (E.total_index_sum f + E.total_index_sum f') (W i) ω ≠
        E.matrix_transformed_family G (E.total_index_sum f + E.total_index_sum f') X i ω) ≤ E.sc.τ / 16) →
      inner_product_form (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 a q X)) (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 c q' W)) ≤ (E.Z ^ k)⁻¹ :=
  approximation_extension_fiber_decomposition.option_type_extension_bound hH (main_inequality_decay hH)

end spectral_character_approximation.main_structure_spectral_character_approximation

end
