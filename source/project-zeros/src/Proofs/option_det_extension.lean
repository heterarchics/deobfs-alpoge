module

public import Proofs.index_pair_compatibility
public import Proofs.pairing_distance_bounds
public import Proofs.height_bounded_extension
public import Proofs.power_decay_existence
public import Proofs.diophantine_approximation_refinement
public import Proofs.energy_residual_bounds
public import Proofs.index_restriction_decomposition
public import Proofs.operator_norm_and_concentration

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.approximation_extension_fiber_decomposition
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem det_of_special_matrix_eq_one (μ : Type) [Fintype μ] [DecidableEq μ] : (option_matrix μ).det = 1 := by
  let e : Option μ ≃ μ ⊕ PUnit.{1} := Equiv.optionEquivSumPUnit μ
  rw [← Matrix.det_reindex_self e]
  have h : Matrix.reindex e e (option_matrix μ) = Matrix.fromBlocks 1 (Matrix.of fun _ _ => 1) 0 1 := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [Matrix.reindex_apply, e, option_matrix, Matrix.one_apply, Matrix.fromBlocks,
        Matrix.of_apply]
  rw [h, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, Matrix.det_one, mul_one]

theorem option_type_extension_bound (hH : field_galois_approximation.uniform_nonempty_property L) (h_trace_zero : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (f f' : quotient_valid_sections L) (q : ι → ℕ) [∀ i, NeZero (q i)]
        (X : ∀ i, product_finite_type → vec_mod_q E.w.D (q i)), (Fintype.card ι : ℝ) ≤ E.Z ^ κ → 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n →
        (∀ τ j, f τ j ≤ m) → (∀ τ j, f' τ j ≤ m) → E.distinct_indexed_pairs f f' →
        ((E.total_index_sum f + E.total_index_sum f' : ℕ) : ℝ) ≤ E.Z ^ 3 → (∀ i, is_admissible_packing E.w E.sc m (q i)) →
        (∀ i, E.good_norm_condition m (E.total_index_sum f + E.total_index_sum f') (q i)) → E.family_independence X →
        inner_product_form (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 (fun _ => E.mk_word f) q X)) (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 (fun _ => E.mk_word f') q X)) ≤
          (E.Z ^ k)⁻¹) :
    ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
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
      inner_product_form (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 a q X)) (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 c q' W)) ≤ (E.Z ^ k)⁻¹  := by
  intro κ k
  obtain ⟨k₁, c₁, h₁⟩ := transfer_inequality_with_matrix (L := L) κ (k + 1)
  obtain ⟨k₂, c₂, h₂⟩ := distance_bound_identity_or_swap (L := L) κ (k + κ + 2)
  obtain ⟨k₃, c₃, h₃⟩ := approximation_refinement_diophantine_approximation_main_10 (L := L) k₁
  obtain ⟨c₄, h₄⟩ := h_trace_zero κ (k + 1)
  obtain ⟨h_witness_20, h₅⟩ := power_decay_existence hH (max (max k₁ k₂) k₃)
  obtain ⟨c₆, h₆⟩ := exists_multi_dimensional_residual_bound (L := L) κ
  refine ⟨c₁ + c₂ + c₃ + c₄ + h_witness_20 + c₆, ?_⟩
  intro E hE μ _ _ m f f' a c G q q' _ _ X W hG hcard hm1 witt_map_eq hmn hf hf' h_mem_4 h_sum_bound_15 hFa hFc hac hcc h_bilinear_bound_2 h_extra_hypothesis_6 hX hW
    hres
  have intro_hypothesis : ∀ c' : ℕ, c' ≤ c₁ + c₂ + c₃ + c₄ + h_witness_20 + c₆ → E.valid_encoding_structure_conditional_midpoint_protocol c' := fun c' h => hE.mono h
  have jac_det_field : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.lower_bound_z
  have h_z_nonneg : (0 : ℝ) < E.Z := lt_of_lt_of_le one_pos jac_det_field
  have hinv : ∀ i j : ℕ, i ≤ j → (E.Z ^ j)⁻¹ ≤ (E.Z ^ i)⁻¹ := fun i j h =>
    inv_anti₀ (pow_pos h_z_nonneg _) (pow_le_pow_right₀ jac_det_field h)
  have from_membership : k₁ ≤ max (max k₁ k₂) k₃ := le_trans (le_max_left _ _) (le_max_left _ _)
  have transfer_prop_a : k₂ ≤ max (max k₁ k₂) k₃ := le_trans (le_max_right _ _) (le_max_left _ _)
  have k_at_least_three : k₃ ≤ max (max k₁ k₂) k₃ := le_max_right _ _
  have param_size_bound_2 : ∀ g : quotient_valid_sections L, (∀ τ j, g τ j ≤ m) → ∀ q₀ : ℕ, is_admissible_packing E.w E.sc m q₀ → E.parameter_size_constraints_complexity_degree_bounds m (E.mk_word g) q₀ :=
    fun g hg q₀ hq => ⟨hm1, hmn, witt_map_eq, approximation_existence_and_bounds.bounded_implies_smooth_approximation_existence_and_bounds E hg, hq⟩
  have h_card_sum_bound : ∀ g : quotient_valid_sections L, (∀ τ j, g τ j ≤ m) → E.total_index_sum g ≤ E.total_index_sum f + E.total_index_sum f' →
      E.closeness_condition m (E.total_index_sum f + E.total_index_sum f') (E.Z ^ max (max k₁ k₂) k₃)⁻¹ (E.mk_word g) := by
    intro g hg hgt
    obtain ⟨F, inverse_limit_f, h_f_eq_enreal⟩ := direct_limit_exists E m g hg
    have h_val_gt_one_2 : (E.total_index_sum g : ℝ) ≤ E.Z ^ 3 :=
      le_trans (by exact_mod_cast hgt : (E.total_index_sum g : ℝ) ≤ ((E.total_index_sum f + E.total_index_sum f' : ℕ) : ℝ)) h_sum_bound_15
    have hR := h₅ E (intro_hypothesis h_witness_20 (by omega)) m (E.total_index_sum g) (F (E.total_index_sum g)) hm1 witt_map_eq hmn h_val_gt_one_2 ⟨F, inverse_limit_f, rfl⟩
    rw [quotient_congruence E h_f_eq_enreal] at hR
    exact closeness_condition.mono le_rfl hgt le_rfl hR
  have h_mem_span_4 := h_card_sum_bound f hf (Nat.le_add_right _ _)
  have h_mono_projection := h_card_sum_bound f' hf' (Nat.le_add_left _ _)
  have h_main_apply : ∀ i, E.closeness_condition m (E.total_index_sum f + E.total_index_sum f') (E.Z ^ k₁)⁻¹ (a i) := fun i =>
    h₃ E (intro_hypothesis c₃ (by omega)) m _ (a i) (E.mk_word f) hm1 witt_map_eq hmn (hFa i).2.2.2.1 (approximation_existence_and_bounds.bounded_implies_smooth_approximation_existence_and_bounds E hf) h_sum_bound_15 (hac i)
      (closeness_condition.mono le_rfl le_rfl (hinv _ _ k_at_least_three) h_mem_span_4)
  have h_transform_set : ∀ i, E.closeness_condition m (E.total_index_sum f + E.total_index_sum f') (E.Z ^ k₁)⁻¹ (c i) := fun i =>
    h₃ E (intro_hypothesis c₃ (by omega)) m _ (c i) (E.mk_word f') hm1 witt_map_eq hmn (hFc i).2.2.2.1 (approximation_existence_and_bounds.bounded_implies_smooth_approximation_existence_and_bounds E hf') h_sum_bound_15
      (hcc i) (closeness_condition.mono le_rfl le_rfl (hinv _ _ k_at_least_three) h_mono_projection)
  have closeness_mono_2 := closeness_condition.mono le_rfl le_rfl (hinv _ _ from_membership) h_mem_span_4
  have closeness_mono := closeness_condition.mono le_rfl le_rfl (hinv _ _ from_membership) h_mono_projection
  have h_binary_entries : ∀ i j, G i j = 0 ∨ G i j = 1 := by
    rcases hG with rfl | rfl <;> intro i j
    · by_cases h : i = j <;> simp [Matrix.one_apply, h]
    · unfold option_matrix; split_ifs <;> simp
  have h_extension_2 : G.det = 1 := by
    rcases hG with rfl | rfl
    · exact Matrix.det_one
    · exact det_of_special_matrix_eq_one μ
  have h_matrix_entries : ∀ i j, (1 : Matrix (Option μ) (Option μ) ℤ) i j = 0 ∨ (1 : Matrix (Option μ) (Option μ) ℤ) i j = 1 :=
    fun i j => by by_cases h : i = j <;> simp [Matrix.one_apply, h]
  have h_ring_map_eval : ∀ i, probability_x (fun ω => E.lift_to_power (E.total_index_sum f + E.total_index_sum f') (W i) ω ≠
      E.matrix_transformed_family 1 (E.total_index_sum f + E.total_index_sum f') W i ω) ≤ E.sc.τ / 16 := by
    intro i
    have h1 : ∀ ω, E.matrix_transformed_family 1 (E.total_index_sum f + E.total_index_sum f') W i ω = E.lift_to_power (E.total_index_sum f + E.total_index_sum f') (W i) ω := by
      intro ω
      simp [matrix_transformed_family, Matrix.one_apply]
    simp only [h1, ne_eq, not_true_eq_false]
    simp only [probability_x, Set.setOf_false, measureReal_empty]
    exact div_nonneg E.sc.tau_positive_2.le (by norm_num)
  have s1 := h₁ E (intro_hypothesis c₁ (by omega)) m (E.total_index_sum f + E.total_index_sum f') a c (E.mk_word f) G q q' q' X W W hcard h_sum_bound_15 h_binary_entries
    h_extension_2 hFa (fun i => param_size_bound_2 f hf (q i) (hFa i).2.2.2.2) hFc hFc hac h_main_apply closeness_mono_2 h_transform_set h_bilinear_bound_2 h_extra_hypothesis_6 h_extra_hypothesis_6 hX hW hW hres hres
  have s2 := h₂ E (intro_hypothesis c₂ (by omega)) m (E.total_index_sum f + E.total_index_sum f') (E.mk_word f) G q q' X W hG hcard h_sum_bound_15
    (fun i => param_size_bound_2 f hf (q i) (hFa i).2.2.2.2) (fun i => param_size_bound_2 f hf (q' i) (hFc i).2.2.2.2)
    (closeness_condition.mono le_rfl le_rfl (hinv _ _ transfer_prop_a) h_mem_span_4) h_bilinear_bound_2 h_extra_hypothesis_6 hX hW hres
  have h_bound_107 := h₆ E (intro_hypothesis c₆ (by omega)) m c q' W hcard hFc
    (fun i => (indep_pi_iff.mp (show uniform_random_variable (fun o i => W i o) from hW)).1 i)
  have cost_bound_scaled : norm_from_origin (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 c q' W)) ≤ E.Z ^ (κ + 1) := by
    rw [dense_embedding_data.prime_element_operator_properties.norm_of_s_eq_norm (S := E.S)]
    exact h_bound_107
  have e2 : E.Z ^ (κ + 1) * (E.Z ^ (k + κ + 2))⁻¹ = (E.Z ^ (k + 1))⁻¹ := by
    rw [show k + κ + 2 = (k + 1) + (κ + 1) by omega, pow_add E.Z (k + 1) (κ + 1), mul_inv, mul_left_comm,
      mul_inv_cancel₀ (pow_ne_zero _ h_z_nonneg.ne'), mul_one]
  have hmid : norm_from_origin (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 c q' W)) *
      dist (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 (fun _ => E.mk_word f) q X)) (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 (fun _ => E.mk_word f) q' W)) ≤
        (E.Z ^ (k + 1))⁻¹ := by
    rw [← e2]
    exact mul_le_mul cost_bound_scaled (by rw [dist_comm]; exact s2) dist_nonneg (by positivity)
  have s2' := entropy_decomposition_determinant.normed_smul_metric_space.inner_lipschitz_in_second_arg (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 c q' W)) (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 (fun _ => E.mk_word f) q X))
    (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 (fun _ => E.mk_word f) q' W))
  have main_theorem_chain_2_main_implication_chains := h₁ E (intro_hypothesis c₁ (by omega)) m (E.total_index_sum f + E.total_index_sum f') c (fun _ => E.mk_word f) (E.mk_word f') 1 q' q' q' W W W
    hcard h_sum_bound_15 h_matrix_entries Matrix.det_one hFc (fun i => param_size_bound_2 f' hf' (q' i) (hFc i).2.2.2.2)
    (fun i => param_size_bound_2 f hf (q' i) (hFc i).2.2.2.2) (fun i => param_size_bound_2 f hf (q' i) (hFc i).2.2.2.2) hcc h_transform_set closeness_mono
    (fun _ => closeness_mono_2) h_extra_hypothesis_6 h_extra_hypothesis_6 h_extra_hypothesis_6 hW hW hW h_ring_map_eval h_ring_map_eval
  have main_theorem_chain_3_main_implication_chains := h₄ E (intro_hypothesis c₄ (by omega)) m f f' q' W hcard hm1 witt_map_eq hmn hf hf' h_mem_4 h_sum_bound_15 (fun i => (hFc i).2.2.2.2)
    h_extra_hypothesis_6 hW
  have c1 := inner_symm_normed_cone_structure (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 (fun _ => E.mk_word f) q X)) (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 c q' W))
  have c2 := inner_symm_normed_cone_structure (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 (fun _ => E.mk_word f') q' W)) (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 (fun _ => E.mk_word f) q' W))
  have hε : 4 * (E.Z ^ (k + 1))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    have h_char_eval : 4 * E.Z⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one h_z_nonneg]
      linarith [E.lower_bound_z]
    calc 4 * (E.Z ^ (k + 1))⁻¹ = (4 * E.Z⁻¹) * (E.Z ^ k)⁻¹ := by rw [pow_succ, mul_inv]; ring
      _ ≤ 1 * (E.Z ^ k)⁻¹ := mul_le_mul_of_nonneg_right h_char_eval (by positivity)
      _ = (E.Z ^ k)⁻¹ := one_mul _
  linarith

end spectral_character_approximation.main_structure_spectral_character_approximation.approximation_extension_fiber_decomposition

end
