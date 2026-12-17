module

public import Proofs.sieve_predicate_ops
public import Proofs.predicate_height_bounds
public import Proofs.admissible_function_sieve
public import Proofs.diophantine_approximation_bound_3
public import Proofs.lwe_rounding_error_bound
public import Proofs.approximation_transfer_2
public import Proofs.tower_map_additivity
public import Proofs.step_function_truncation_bounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.canonical_submodule_pair

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.step_function_truncation_transform

theorem entropy_triple_inequality {sc : sieve_parameter_context} (hT : zmod_equidistribution_main.sieve_condition sc) : 3 * zmod_equidistribution_main.sieve_decay_power sc 4 ≤ zmod_equidistribution_main.sieve_decay_power sc 5 := by
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
  set x := sc.T ^ ((2 : ℝ) / 243) with hx
  have hx0 : 0 ≤ x := by positivity
  have hx3 : 3 ≤ x := by
    have hx2 : x ^ (243 : ℕ) = sc.T ^ (2 : ℕ) := by
      rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul valuation_subring_integral.le]; norm_num
    by_contra h_finite_family
    have hlt : x < 3 := lt_of_not_ge h_finite_family
    have h1 : x ^ (243 : ℕ) < 3 ^ (243 : ℕ) := pow_lt_pow_left₀ hlt hx0 (by norm_num)
    have h2 : sc.T ≤ sc.T ^ (2 : ℕ) := le_self_pow₀ analytic_approx (by norm_num)
    have h3 : (3 : ℝ) ^ (243 : ℕ) ≤ 10 ^ 5000 :=
      calc (3 : ℝ) ^ (243 : ℕ) ≤ 10 ^ (243 : ℕ) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
        _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    have h5 : sc.T ^ (2 : ℕ) < sc.T ^ (2 : ℕ) :=
      calc sc.T ^ (2 : ℕ) = x ^ (243 : ℕ) := hx2.symm
        _ < 3 ^ (243 : ℕ) := h1
        _ ≤ 10 ^ 5000 := h3
        _ ≤ sc.T := hT.1
        _ ≤ sc.T ^ (2 : ℕ) := h2
    exact lt_irrefl _ h5
  have bounded_height_and_index_main_implication : zmod_equidistribution_main.sieve_decay_power sc 5 = x * zmod_equidistribution_main.sieve_decay_power sc 4 := by
    unfold zmod_equidistribution_main.sieve_decay_power
    rw [hx, ← Real.rpow_add valuation_subring_integral]
    norm_num
  have h4 : 0 ≤ zmod_equidistribution_main.sieve_decay_power sc 4 := by unfold zmod_equidistribution_main.sieve_decay_power; positivity
  rw [bounded_height_and_index_main_implication]
  nlinarith

theorem existence_of_uniform_constant_c : ∃ c : ℕ, ∀ {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] {P : σ → grid_function_type} {q : σ → ℕ} [∀ α, NeZero (q α)]
    {D R o ε S S₁ radius_val : ℝ}
    (θ : ℝ≥0) (q' : σ → ℕ) [∀ α, NeZero (q' α)],
    zmod_equidistribution_main.sieve_condition sc → sc.e ≤ (sc.T ^ c)⁻¹ → zeta_root_condition w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, (P α).valid_encoding_structure_conditional_midpoint_protocol m k₀ k₁) → (∀ α, zc ≤ Real.log (q α)) → (∀ α, Real.log (q α) ≤ z) → 1 ≤ z →
    (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) → matrix_word_data.parameter_constraints_predicate_height_bounds S S₁ radius_val → R ≤ S₁ / 2 →
    (Fintype.card σ : ℝ) * z ≤ S₁ → D ≤ S / 10 ^ 10 → (∀ α, Real.log (q α) + 30 * Real.log sc.T ≤ U) →
    lo + (c + 30) * Real.log sc.T ≤ U → zc ≤ lo → U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    θ ≤ 1 → (∀ α, q' α ∣ q α ∧ (q' α : ℝ) * sc.T ^ c ≤ q α ∧ zc ≤ Real.log (q' α)) → 1 ≤ Fintype.card σ → 0 ≤ zc →
    ∀ s : approximation_data_admissible_function_sieve w sc h η P q D R o ε,
      ∃ s' : approximation_data_admissible_function_sieve w sc h η (subtract_threshold_admissible_function_sieve θ P) q (D + S₁ ^ 6 * Real.log S) (R + 100 * Real.sqrt (Fintype.card σ * z) * Real.log S₁)
          (o + 5 * radius_val) (ε + o₁ sc),
        s'.y = scale_tower θ s.y ∧ ∀ δ : ℝ, zmod_equidistribution_main.lwe_rounding_error_bound sc (approx_bound_fn h η P) s.y lo U δ →
          zmod_equidistribution_main.lwe_rounding_error_bound sc (approx_bound_fn h η (subtract_threshold_admissible_function_sieve θ P)) s'.y lo (U - 10 * Real.log sc.T) (δ + o₁ sc) := by
  obtain ⟨cc, hcc⟩ := zmod_equidistribution_main.existence_of_constant_c
  obtain ⟨mv_poly_add_coeff, hca⟩ := zmod_equidistribution_main.truncation_step2_exists_c
  refine ⟨max cc mv_poly_add_coeff, ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z σ _ _ P q _ D R o ε S S₁ radius_val θ q' _ hT _ hsup result_x coeff_complex_height_bound hqz coordinate_satisfies_H h_m_le_z
    sieve_card_bound hRS bounded_lie_approx h_last_hyp_2 tail_in_u eighth_arg linarith_step hU hθ hq' hM1 h_ne_zero_8 s
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
  have iterated_tower_bounds_2 : (2 : ℝ) ≤ sc.T :=
    le_trans (by norm_num) (le_trans (le_self_pow₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : (5000 : ℕ) ≠ 0)) hT.1)
  have h_log_abs_norm : 0 ≤ Real.log sc.T := Real.log_nonneg analytic_approx
  have h_log_two_le : Real.log 2 ≤ Real.log sc.T := Real.log_le_log (by norm_num) iterated_tower_bounds_2
  have t_pow_le_truncation : ∀ n : ℕ, (1 : ℝ) ≤ sc.T ^ n := fun n => one_le_pow₀ analytic_approx
  have hpos : ∀ (n : ℕ) [NeZero n], (0 : ℝ) < n := fun n _ => by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have h_one_le_m : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast hM1
  have h_smooth_restriction : ((cc : ℕ) : ℝ) ≤ ((max cc mv_poly_add_coeff : ℕ) : ℝ) := by exact_mod_cast le_max_left cc mv_poly_add_coeff
  have h_val_bound_2 : ((mv_poly_add_coeff : ℕ) : ℝ) ≤ ((max cc mv_poly_add_coeff : ℕ) : ℝ) := by exact_mod_cast le_max_right cc mv_poly_add_coeff
  have eL : (((max cc mv_poly_add_coeff : ℕ) : ℝ) + 30) * Real.log sc.T = ((max cc mv_poly_add_coeff : ℕ) : ℝ) * Real.log sc.T + 30 * Real.log sc.T := by ring
  have h_support_finite_7 : 0 ≤ ((max cc mv_poly_add_coeff : ℕ) : ℝ) * Real.log sc.T := mul_nonneg (Nat.cast_nonneg _) h_log_abs_norm
  have h_log_upper_bound_8 : lo + 30 * Real.log sc.T ≤ U := by linarith
  have h_log_upper_bound_4 : lo + ((mv_poly_add_coeff : ℕ) + 30) * Real.log sc.T ≤ U := by
    have := mul_le_mul_of_nonneg_right (add_le_add_right h_val_bound_2 30) h_log_abs_norm
    linarith
  have mul_eq_zero_2 : ((mv_poly_add_coeff : ℝ) + 30) * Real.log sc.T ≤ U := by linarith
  have scaled_q_bound : ∀ α, (q' α : ℝ) * sc.T ^ cc ≤ q α := fun α =>
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ analytic_approx (le_max_left cc mv_poly_add_coeff)) (Nat.cast_nonneg _)) (hq' α).2.1
  have threshold_x : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) :=
    le_trans (le_mul_of_one_le_right (by linarith) coordinate_satisfies_H) h_m_le_z
  have hlq : ∀ α, Real.log (q α) ≤ U + 30 * Real.log sc.T := fun α => by linarith [tail_in_u α]
  have approximation_bound_4 : ∀ α, (q' α : ℝ) ≤ q α := fun α =>
    le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (t_pow_le_truncation cc)) (scaled_q_bound α)
  have h_l_eq_q : ∀ α, Real.log (q' α) ≤ U + 30 * Real.log sc.T := fun α =>
    (Real.log_le_log (hpos (q' α)) (approximation_bound_4 α)).trans (hlq α)
  have h_valid_encoding_9 : ∀ α, (subtract_threshold_admissible_function_sieve θ P α).valid_encoding_structure_conditional_midpoint_protocol m k₀ k₁ := preserves_admissible_function_sieve θ result_x
  have valid_encoding : ∀ α, (cap_threshold θ P α).valid_encoding_structure_conditional_midpoint_protocol m k₀ k₁ := fun α => min_truncation_preserves_property_step_function_truncation_transform θ (result_x α)
  have h_valid_encoding_4 : ∀ α, grid_function_type.valid_encoding_structure_conditional_midpoint_protocol (fun j k => (1 / 2 : ℝ≥0) * (P α j k + min (P α j k) θ)) m k₀ k₁ :=
    fun α => averaged_truncation_preserves_property θ (result_x α)
  have h_height_bound_13 : ∀ α, (subtract_threshold_admissible_function_sieve θ P α).iterative_join h η = fun j μ => (P α).iterative_join h η j μ - θ := fun α =>
    shifted_kernel_eq_subtraction (P α) h η θ
  have indicator_bound_triple : ∀ α, (cap_threshold θ P α).iterative_join h η = fun j μ => min ((P α).iterative_join h η j μ) θ := fun α =>
    min_commutes_with_transform (P α) h η θ
  have h_approx_set := fun α => midpoint_linear (P α) h η θ
  have h_approx_exists : ∀ α, ∃ ζ : structure_with_cell_distance_bound w sc (q α) ((subtract_threshold_admissible_function_sieve θ P α).iterative_join h η), zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main ζ := fun α =>
    (hsup _ (h_valid_encoding_9 α)).2 (q α) (coeff_complex_height_bound α) (hlq α)
  choose greedy_basis_inductive_2 h_choice_6 using h_approx_exists
  have h_witt_congruence_4 : ∀ α, corner_distance_structure (scale_tower θ (s.ζ α).toapproximation_data_field_sieve_construction) (greedy_basis_inductive_2 α).toapproximation_data_field_sieve_construction (zmod_equidistribution_main.sieve_decay_power sc 4) := by
    intro α
    have integral_valued_implies_bounded_denominator : (1 : ℝ) ≤ q α := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (q α))
    have hx1 : (1 : ℝ) ≤ (q α : ℝ) * sc.T ^ 10 := one_le_mul_of_one_le_of_one_le integral_valued_implies_bounded_denominator (t_pow_le_truncation 10)
    obtain ⟨Q, h_log_height_nonneg_2, hQx, hq_bound, h_pow_le_5⟩ := exists_natural_log_bound (lo := lo) hx1
    have : NeZero Q := ⟨h_log_height_nonneg_2.ne'⟩
    have h_one_le_gr : (0 : ℝ) < Q := by exact_mod_cast h_log_height_nonneg_2
    have hx2 : (1 : ℝ) ≤ (Q : ℝ) * sc.T ^ 10 :=
      one_le_mul_of_one_le_of_one_le (by exact_mod_cast h_log_height_nonneg_2) (t_pow_le_truncation 10)
    obtain ⟨Q₂, h_q2_pos, log_bound_21, q_two_exists, h_log_upper_bound⟩ := exists_natural_log_bound (lo := lo) hx2
    have : NeZero Q₂ := ⟨h_q2_pos.ne'⟩
    have log_product_eq_2 : Real.log ((q α : ℝ) * sc.T ^ 10) = Real.log (q α) + 10 * Real.log sc.T := by
      rw [Real.log_mul (hpos (q α)).ne' (pow_pos valuation_subring_integral 10).ne', Real.log_pow]; push_cast; ring
    have h_log_ge_two : Real.log ((Q : ℝ) * sc.T ^ 10) = Real.log Q + 10 * Real.log sc.T := by
      rw [Real.log_mul h_one_le_gr.ne' (pow_pos valuation_subring_integral 10).ne', Real.log_pow]; push_cast; ring
    rw [log_product_eq_2] at h_pow_le_5
    rw [h_log_ge_two] at h_log_upper_bound
    have h_log_bound_50 : Real.log Q ≤ U - 19 * Real.log sc.T := by
      have hm : max (Real.log (q α) + 10 * Real.log sc.T) lo ≤ U - 20 * Real.log sc.T :=
        max_le (by linarith [tail_in_u α]) (by linarith)
      linarith
    have h_log_q_upper : Real.log Q ≤ U + 30 * Real.log sc.T := by linarith
    have h_log_bound_110 : Real.log Q₂ ≤ U + 30 * Real.log sc.T := by
      have hm : max (Real.log Q + 10 * Real.log sc.T) lo ≤ U + 20 * Real.log sc.T :=
        max_le (by linarith) (by linarith)
      linarith
    have h_log_eq : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := h_log_q_upper.trans hU
    have h_log_split : Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ) := h_log_bound_110.trans hU
    have fa : Nonempty (w.field_sieve_data sc Q ((P α).iterative_join h η)) := (hsup _ (result_x α)).1 Q hq_bound h_log_q_upper
    have teichmuller_rep_eval : Nonempty (w.field_sieve_data sc Q fun j μ => min ((P α).iterative_join h η j μ) θ) := by
      rw [← indicator_bound_triple α]; exact (hsup _ (valid_encoding α)).1 Q hq_bound h_log_q_upper
    have fr : Nonempty (w.field_sieve_data sc Q fun j μ => (P α).iterative_join h η j μ - θ) := by
      rw [← h_height_bound_13 α]; exact (hsup _ (h_valid_encoding_9 α)).1 Q hq_bound h_log_q_upper
    have global_main_theorem : Nonempty (w.field_sieve_data sc Q₂ ((P α).iterative_join h η)) := (hsup _ (result_x α)).1 Q₂ q_two_exists h_log_bound_110
    have homogeneous_poly_linear_combination : Nonempty (w.field_sieve_data sc Q₂ fun j μ => min ((P α).iterative_join h η j μ) θ) := by
      rw [← indicator_bound_triple α]; exact (hsup _ (valid_encoding α)).1 Q₂ q_two_exists h_log_bound_110
    have paired_weight_bracket_h_e_op_o : Nonempty (w.field_sieve_data sc Q
        ((1 / 2 : ℝ≥0) • ((P α).iterative_join h η + fun j μ => min ((P α).iterative_join h η j μ) θ))) := by
      rw [← h_approx_set α]; exact (hsup _ (h_valid_encoding_4 α)).1 Q hq_bound h_log_q_upper
    have ch : ∃ h_cell_distance_bound : structure_with_cell_distance_bound w sc (q α)
        ((1 / 2 : ℝ≥0) • ((P α).iterative_join h η + fun j μ => min ((P α).iterative_join h η j μ) θ)), zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main h_cell_distance_bound := by
      rw [← h_approx_set α]; exact (hsup _ (h_valid_encoding_4 α)).2 (q α) (coeff_complex_height_bound α) (hlq α)
    have valuation_comap_inequality : ∃ ζ' : structure_with_cell_distance_bound w sc (q' α) (fun j μ => min ((P α).iterative_join h η j μ) θ), zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main ζ' := by
      rw [← indicator_bound_triple α]; exact (hsup _ (valid_encoding α)).2 (q' α) (hq' α).2.2 (h_l_eq_q α)
    obtain ⟨h_cell_bound_b, h_transitive⟩ : ∃ h_cell_bound_b : structure_with_cell_distance_bound w sc (q α) (fun j μ => min ((P α).iterative_join h η j μ) θ), zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main h_cell_bound_b := by
      rw [← indicator_bound_triple α]; exact (hsup _ (valid_encoding α)).2 (q α) (coeff_complex_height_bound α) (hlq α)
    have key : ∀ (b : ℕ → ℝ → ℝ≥0), (fun j μ => (P α).iterative_join h η j μ - θ) = b →
        ∀ h_shifted_approx_struct : structure_with_cell_distance_bound w sc (q α) b, zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main h_shifted_approx_struct →
          corner_distance_structure (scale_tower θ (s.ζ α).toapproximation_data_field_sieve_construction) h_shifted_approx_struct.toapproximation_data_field_sieve_construction (zmod_equidistribution_main.sieve_decay_power sc 4) := by
      intro b hb h_shifted_approx_struct h_range_base
      subst hb
      exact hcc (w := w) (sc := sc) (q := q α) (q' := q' α) (Q := Q) (a := (P α).iterative_join h η) (θ := θ)
        hT hθ (hq' α).1 (scaled_q_bound α) hQx h_log_eq fa teichmuller_rep_eval fr valuation_comap_inequality (Q₂ := Q₂) log_bound_21 h_log_split global_main_theorem homogeneous_poly_linear_combination paired_weight_bracket_h_e_op_o ch
        (s.good α) h_transitive h_range_base
    exact key _ (h_height_bound_13 α).symm (greedy_basis_inductive_2 α) (h_choice_6 α)
  have c1_e_nonzero : 0 < zmod_equidistribution_main.sieve_decay_power sc 4 := by
    unfold zmod_equidistribution_main.sieve_decay_power; exact Real.rpow_pos_of_pos valuation_subring_integral _
  have half_pow_sq : Real.sqrt (∑ _α : σ, zmod_equidistribution_main.sieve_decay_power sc 4 ^ 2) = zmod_equidistribution_main.sieve_decay_power sc 4 * Real.sqrt (Fintype.card σ) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _),
      Real.sqrt_sq c1_e_nonzero.le, mul_comm]
  have co_intertwining : zmod_equidistribution_main.sieve_decay_power sc 4 ≤ o₁ sc := by
    show zmod_equidistribution_main.sieve_decay_power sc 4 ≤ zmod_equidistribution_main.sieve_decay_power sc 5
    exact sieve_auxiliary_monotone_in_k analytic_approx (by norm_num)
  have im_lower_bound_relaxation : 3 * zmod_equidistribution_main.sieve_decay_power sc 4 ≤ o₁ sc := entropy_triple_inequality hT
  have box_extension_bound : corner_distance_structure (scale_tower θ s.y) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (greedy_basis_inductive_2 α).toapproximation_data_field_sieve_construction)
      ((ε + o₁ sc) * Real.sqrt (Fintype.card σ)) := by
    intro X hX
    have h1 := corner_distance_structure.scale_tower θ s.Z_satisfies_relation X hX
    have h2 : dist ((scale_tower θ (approximation_data_field_sieve_construction.iInf_mem_x fun α => (s.ζ α).toapproximation_data_field_sieve_construction)).Y X) ((approximation_data_field_sieve_construction.iInf_mem_x fun α => (greedy_basis_inductive_2 α).toapproximation_data_field_sieve_construction).Y X) ≤
        zmod_equidistribution_main.sieve_decay_power sc 4 * Real.sqrt (Fintype.card σ) := by
      rw [product_distribution_commutes θ (fun α => (s.ζ α).toapproximation_data_field_sieve_construction) X hX, ← half_pow_sq]
      exact (corner_distance_structure.iInf_mem_x (e := fun _ => zmod_equidistribution_main.sieve_decay_power sc 4) fun α => h_witt_congruence_4 α) X hX
    have h3 := dist_triangle ((scale_tower θ s.y).Y X) ((scale_tower θ (approximation_data_field_sieve_construction.iInf_mem_x fun α => (s.ζ α).toapproximation_data_field_sieve_construction)).Y X)
      ((approximation_data_field_sieve_construction.iInf_mem_x fun α => (greedy_basis_inductive_2 α).toapproximation_data_field_sieve_construction).Y X)
    have h4 : zmod_equidistribution_main.sieve_decay_power sc 4 * Real.sqrt (Fintype.card σ) ≤ o₁ sc * Real.sqrt (Fintype.card σ) :=
      mul_le_mul_of_nonneg_right co_intertwining (Real.sqrt_nonneg _)
    have e : (ε + o₁ sc) * Real.sqrt (Fintype.card σ) =
        ε * Real.sqrt (Fintype.card σ) + o₁ sc * Real.sqrt (Fintype.card σ) := by ring
    rw [e]
    linarith
  have card_z_bound : 1 ≤ (Fintype.card σ : ℝ) * z := one_le_mul_of_one_le_of_one_le h_one_le_m coordinate_satisfies_H
  have h_one_le_mul_6 : 1 ≤ Real.sqrt (Fintype.card σ * z) := Real.one_le_sqrt.mpr card_z_bound
  have h_sigma_sq_eq : Real.sqrt (Fintype.card σ * z) ^ 2 = Fintype.card σ * z := Real.sq_sqrt (by linarith)
  have h_sqrt_card_le : Real.sqrt (Fintype.card σ * z) ≤ S₁ := by nlinarith
  have hH : Real.log (Fintype.card (Box q)) ≤ Real.sqrt (Fintype.card σ * z) ^ 2 := by
    rw [h_sigma_sq_eq]; exact box_card_log_bound hqz
  have hS₁ := sieve_card_bound.h_height_lower_bound_2
  have h_delta_nonneg_3 : 0 < radius_val := lt_of_lt_of_le (by positivity) sieve_card_bound.delta_lower_bound
  have h_theta_le_bound_2 : (θ : ℝ) ≤ 1 := by exact_mod_cast hθ
  have h_in_field_range := log_delta_s_bound_by_log_S hS₁ sieve_card_bound.delta_lower_bound sieve_card_bound.delta_le_one_3 h_one_le_mul_6 h_sqrt_card_le h_theta_le_bound_2
  have lam_ge_hundred := hundred_s_log_S_le_half_S hS₁ (by linarith) (le_of_eq_of_le h_sigma_sq_eq bounded_lie_approx)
  have hR : R ≤ S₁ := by linarith
  have hR' : R + 20 * θ * Real.sqrt (Fintype.card σ * z) * (1 + Real.log (Real.sqrt (Fintype.card σ * z) / radius_val)) + 1
      ≤ S₁ := by linarith
  have hD : D ≤ S / 10 ^ 9 := by linarith [sieve_card_bound.s_lower_bound_2]
  have log_height_rational_bound := predicate_theta_transform_bound sieve_card_bound θ (h_theta_le_bound_2.trans (by linarith)) h_one_le_mul_6 h_sqrt_card_le hH hR hR' hD s.rat
  have w_exists : shift_invariance_bounds (scale_tower θ s.y) (R + 100 * Real.sqrt (Fintype.card σ * z) * Real.log S₁)
      (D + S₁ ^ 6 * Real.log S) (o + 5 * radius_val) :=
    predicate_monotone_upper_predicate_height_bounds log_height_rational_bound (by linarith) le_rfl (by nlinarith)
  have h_scale_bound_9 : ∀ (Q' : σ → ℕ) [∀ α, NeZero (Q' α)], (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q' α) →
      (∀ α, lo ≤ Real.log (Q' α) ∧ Real.log (Q' α) ≤ U + 30 * Real.log sc.T) →
      ∀ α, Nonempty (w.field_sieve_data sc (Q' α) (approx_bound_fn h η P α)) ∧
        Nonempty (w.field_sieve_data sc (Q' α) (fun m μ => min (approx_bound_fn h η P α m μ) θ)) ∧
        Nonempty (w.field_sieve_data sc (Q' α) (fun m μ => approx_bound_fn h η P α m μ - θ)) ∧
        Nonempty (w.field_sieve_data sc (Q' α) ((1 / 2 : ℝ≥0) • (approx_bound_fn h η P α + fun m μ => min (approx_bound_fn h η P α m μ) θ))) := by
    intro Q' _ _ hQ' α
    have h1 := (hQ' α).1
    have h2 := (hQ' α).2
    show Nonempty (w.field_sieve_data sc (Q' α) ((P α).iterative_join h η)) ∧
      Nonempty (w.field_sieve_data sc (Q' α) (fun m μ => min ((P α).iterative_join h η m μ) θ)) ∧
      Nonempty (w.field_sieve_data sc (Q' α) (fun m μ => (P α).iterative_join h η m μ - θ)) ∧
      Nonempty (w.field_sieve_data sc (Q' α) ((1 / 2 : ℝ≥0) • ((P α).iterative_join h η + fun m μ => min ((P α).iterative_join h η m μ) θ)))
    refine ⟨(hsup _ (result_x α)).1 (Q' α) h1 h2, ?_, ?_, ?_⟩
    · rw [← indicator_bound_triple α]; exact (hsup _ (valid_encoding α)).1 (Q' α) h1 h2
    · rw [← h_height_bound_13 α]; exact (hsup _ (h_valid_encoding_9 α)).1 (Q' α) h1 h2
    · rw [← h_approx_set α]; exact (hsup _ (h_valid_encoding_4 α)).1 (Q' α) h1 h2
  have hfc : ∀ (n : ℕ) [NeZero n], lo ≤ Real.log n → Real.log n ≤ U + 30 * Real.log sc.T →
      ∀ α, ∃ ζ : structure_with_cell_distance_bound w sc n (fun m μ => min (approx_bound_fn h η P α m μ) θ), zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main ζ := by
    intro n _ h1 h2 α
    show ∃ ζ : structure_with_cell_distance_bound w sc n (fun m μ => min ((P α).iterative_join h η m μ) θ), zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main ζ
    rw [← indicator_bound_triple α]
    exact (hsup _ (valid_encoding α)).2 n (linarith_step.trans h1) h2
  have approx_eq : (fun α j μ => approx_bound_fn h η P α j μ - θ) = approx_bound_fn h η (subtract_threshold_admissible_function_sieve θ P) := by
    funext α
    exact (h_height_bound_13 α).symm
  have h_valuation_iff : ∀ δ : ℝ, zmod_equidistribution_main.lwe_rounding_error_bound sc (approx_bound_fn h η P) s.y lo U δ →
      zmod_equidistribution_main.lwe_rounding_error_bound sc (approx_bound_fn h η (subtract_threshold_admissible_function_sieve θ P)) (scale_tower θ s.y) lo (U - 10 * Real.log sc.T) (δ + o₁ sc) := by
    intro δ hδ
    have h1 := hca (w := w) (sc := sc) (σ := σ) (q := q) (p := approx_bound_fn h η P) (lo := lo) (U := U) (δ := δ) (θ := θ)
      hT threshold_x hU hθ h_log_upper_bound_4 mul_eq_zero_2 s.y h_scale_bound_9 hfc hδ
    rw [approx_eq] at h1
    exact mono_in_U_delta le_rfl (by linarith) h1
  exact ⟨{ ζ := greedy_basis_inductive_2, good := h_choice_6, y := scale_tower θ s.y, rat := w_exists, Z_satisfies_relation := box_extension_bound }, rfl, h_valuation_iff⟩

end spectral_character_approximation.canonical_submodule_pair
