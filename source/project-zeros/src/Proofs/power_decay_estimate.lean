module
public import Proofs.sieve_hypothesis_bundle
public import Proofs.sieve_main_estimate_3
public import Proofs.approximation_transfer_4
public import Proofs.indicator_error_bound
public import Proofs.independence_norm_bounds
public import Proofs.box_lift_integral_sums
public import Proofs.shear_matrix_equidistribution
public import Proofs.product_metric_decomp

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.main_estimate

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.cone_evaluation_bounds

theorem pow_pow_two {T : ℝ} (hT : 0 ≤ T) (a : ℝ) : (T ^ a) ^ 2 = T ^ (2 * a) := by
  rw [← Real.rpow_natCast (T ^ a) 2, ← Real.rpow_mul hT]
  congr 1
  push_cast
  ring

theorem power_decay_inequality_main_estimate {T L : ℝ} (hT : 1 ≤ T) (l_pos : 0 ≤ L) (hL : 2 * L ≤ T ^ (1 / 1000 : ℝ)) :
    (T ^ (-((1 / 3 : ℝ) ^ 6))) ^ 2 * L ≤ (T ^ (-((1 / 3 : ℝ) ^ 7))) ^ 2 := by
  have valuation_subring_integral : 0 < T := lt_of_lt_of_le one_pos hT
  rw [pow_pow_two valuation_subring_integral.le, pow_pow_two valuation_subring_integral.le]
  have hL' : L ≤ T ^ (1 / 1000 : ℝ) := by
    have := Real.rpow_nonneg valuation_subring_integral.le (1 / 1000 : ℝ)
    linarith
  calc T ^ (2 * -((1 / 3 : ℝ) ^ 6)) * L ≤ T ^ (2 * -((1 / 3 : ℝ) ^ 6)) * T ^ (1 / 1000 : ℝ) :=
        mul_le_mul_of_nonneg_left hL' (Real.rpow_nonneg valuation_subring_integral.le _)
    _ = T ^ (2 * -((1 / 3 : ℝ) ^ 6) + 1 / 1000) := (Real.rpow_add valuation_subring_integral _ _).symm
    _ ≤ T ^ (2 * -((1 / 3 : ℝ) ^ 7)) := Real.rpow_le_rpow_of_exponent_le hT (by norm_num)

def main_estimate_proposition : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, ∀ {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}
    {Θ z lo U h_real_value US zc : ℝ} {integral_fixed_point_structure Q select_dimension : ℕ} [NeZero integral_fixed_point_structure] [NeZero Q] [NeZero select_dimension] {R₀ : ℕ},
    large_params_struct h η β r k₀ → main_hypothesis_bundle_main_sieve_estimate c Θ w sc h η β r Φ k₀ z lo U h_real_value US zc 0 0 0 0 0 →
    4 ^ ceiling_step_count β r * (ceiling_step_count β r + 1) * sc.T ^ 10 * Q ≤ integral_fixed_point_structure → sc.T ^ C * select_dimension ≤ Q → zc ≤ Real.log select_dimension →
    10 * sc.Y ^ sc.n * sc.T ^ 2 ≤ sc.τ * Q → h_real_value ≤ Real.log integral_fixed_point_structure → Real.log integral_fixed_point_structure ≤ US → 2 * Real.log integral_fixed_point_structure ≤ sc.T ^ (1 / 1000 : ℝ) → h_real_value ≤ Real.log Q →
    scaled_height h * total_step_count β r * sc.G ^ 2 + 2 ≤ R₀ → (R₀ : ℝ) ≤ sc.G ^ 4 →
    ∀ J : ∀ x : integral_section_main Φ β r, w.field_sieve_data sc integral_fixed_point_structure ((compute_weighted_sum (β := β) h η k₀ x).iterative_join h η),
      ∀ (B' : product_finite_type → canonical_submodule_pair.Box fun _ : integral_section_main Φ β r => Q) (Z : product_finite_type → canonical_submodule_pair.Box fun _ : integral_section_main Φ β r => select_dimension),
        uniform_random_variable (fun o => (B' o, Z o)) →
          inner_product_form ((combine_box_elements h Q R₀ (approximation_data_field_sieve_construction.iInf_mem_x fun x => (J x).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)).Y (fun o => zmod_shift_add (B' o) (Z o)))
                              (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B') ≤
            C * zmod_equidistribution_main.sieve_decay_power sc 7 * (Fintype.card (integral_section_main Φ β r) : ℝ)

theorem main_estimate_proved : main_estimate_proposition := by
  classical
  obtain ⟨c₁, hK1⟩ := main_approximation_existence.v_exists_c_main_estimate
  obtain ⟨c₂, hK2⟩ := main_approximation_existence.main_approximation_existence_2
  obtain ⟨c₃, C₃, h_one_le_pow_2⟩ := main_approximation_existence.main_error_bound_existence
  refine ⟨max c₁ (max c₂ c₃), max C₃ 2, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U h_real_value US zc integral_fixed_point_structure Q select_dimension _ _ _ R₀ hN hR bounded_section_degree quotient_group_bound coeff_complex_height_bound hY h_inv_n_pos h_inv_sq_pos log_two_half h_exponent_bound_2
    hR₁ hR₂ J B' Z hu
  have hR1 := hR.mono (le_max_left c₁ (max c₂ c₃))
  have valuation_compat := hR.mono ((le_max_left c₂ c₃).trans (le_max_right c₁ (max c₂ c₃)))
  have valuation_compat_expansion := hR.mono ((le_max_right c₂ c₃).trans (le_max_right c₁ (max c₂ c₃)))
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith [sc.sc_T_lower_bound]
  have hS : main_approximation_existence.parameter_structure_modular_frame_parameters β r sc h_real_value US integral_fixed_point_structure Q := ⟨bounded_section_degree, h_inv_n_pos, h_inv_sq_pos, log_two_half, hY⟩
  have h_dim_bound_5 : sc.T ^ C₃ * select_dimension ≤ Q :=
    le_trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le analytic_approx (le_max_left _ _))
      (Nat.cast_nonneg _)) quotient_group_bound
  obtain ⟨h_approx_field, h_step_mean⟩ := hK1 hN hR1 h_inv_n_pos h_inv_sq_pos J
  have hB := hK2 hN valuation_compat hS hR₁ hR₂ J h_approx_field h_step_mean
  set sQ := main_approximation_existence.zmod_product_reindex β r Φ Q with h_s_q_le_eta
  set sq := main_approximation_existence.zmod_product_reindex β r Φ select_dimension with hsq
  have hpi : uniform_random_variable (fun o (α : Φ × Fin (r + 1)) => (sQ (B' o) α, sq (Z o) α)) :=
    matrix_word_data.composition_preserves_property_predicate_height_bounds (matrix_word_data.equiv_is_valid ((sQ.prodCongr sq).trans
      (Equiv.arrowProdEquivProdArrow (Φ × Fin (r + 1)) (fun _ => canonical_submodule_pair.Box fun _ : Unit × Fin (ceiling_step_count β r + 1) => Q)
        (fun _ => canonical_submodule_pair.Box fun _ : Unit × Fin (ceiling_step_count β r + 1) => select_dimension)).symm)) _ hu
  obtain ⟨h_product_bound_7, hind⟩ := (indep_pi_iff (E := fun α o => (sQ (B' o) α, sq (Z o) α))).1 hpi
  obtain ⟨hB', -, -⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hu
  have hsB : uniform_random_variable fun o => sQ (B' o) := matrix_word_data.composition_preserves_property_predicate_height_bounds (matrix_word_data.equiv_is_valid sQ) _ hB'
  obtain ⟨h_indep_pi_2, h_pi_indep⟩ := (indep_pi_iff (E := fun α o => sQ (B' o) α)).1 hsB
  have hX : uniform_random_variable fun o => zmod_shift_add (B' o) (Z o) := matrix_word_data.composition_preserves_property_predicate_height_bounds global_zeta_properties.box_pair_to_product_map _ hu
  set F := kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B' with hF
  have factorization_eq_2 : kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => sQ (B' o)) = F := by
    have hk : Setoid.ker (fun o => sQ (B' o)) = Setoid.ker B' :=
      Setoid.ext fun a b => by
        show sQ (B' a) = sQ (B' b) ↔ B' a = B' b
        exact sQ.injective.eq_iff
    rw [hF]
    unfold kernel_quotient_path_construction
    rw [hk]
  have hFf : span_of_finset_pairwise Finset.univ (fun α => kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => sQ (B' o) α)) = F := by
    rw [additive_combinatorics_sieve.product_of_local_spaces w.A h_pi_indep fun α => (h_indep_pi_2 α).1]
    exact factorization_eq_2
  set x : Φ × Fin (r + 1) → w.A.M.F := fun α =>
    (main_approximation_existence.block_diagonal_matrix_house_bound_infrastructure h η β r k₀ Q h_approx_field α).Y fun o => zmod_shift_add (sQ (B' o) α) (sq (Z o) α) with hx
  set f : Φ × Fin (r + 1) → w.A.M.F := fun α => kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => sQ (B' o) α) with hf
  have hxc : ∀ α, x α ∈ zero_valued_set w.A (fun o => (sQ (B' o) α, sq (Z o) α)) := fun α => by
    have h_all_in_k0 : uniform_random_variable fun o => zmod_shift_add (sQ (B' o) α) (sq (Z o) α) :=
      matrix_word_data.composition_preserves_property_predicate_height_bounds global_zeta_properties.box_pair_to_product_map _ (h_product_bound_7 α)
    exact ⟨((main_approximation_existence.block_diagonal_matrix_house_bound_infrastructure h η β r k₀ Q h_approx_field α).fix _ h_all_in_k0).mono
        (independent_family_measure.loc_composed_measurable (fun o => (sQ (B' o) α, sq (Z o) α)) fun p => zmod_shift_add p.1 p.2),
      (main_approximation_existence.block_diagonal_matrix_house_bound_infrastructure h η β r k₀ Q h_approx_field α).mean _ h_all_in_k0⟩
  have hfc : ∀ α, f α ∈ zero_valued_set w.A (fun o => (sQ (B' o) α, sq (Z o) α)) := fun α =>
    ⟨(W_Z_satisfies_predicate (h_indep_pi_2 α).1).mono (independent_family_measure.loc_composed_measurable (fun o => (sQ (B' o) α, sq (Z o) α)) Prod.fst),
      matrix_word_data.tow_mean_of_local_zero _ (h_indep_pi_2 α).1⟩
  have hsplit : inner_product_form (span_of_finset_pairwise Finset.univ x) F = ∑ α, inner_product_form (x α) (f α) := by
    rw [← hFf]
    exact zmod_equidistribution_main.independence_norm_misc.prod_sum_2 hind hxc hfc
  set N : ℕ := Fintype.card (Φ × Fin (r + 1)) with hN'
  set M : ℕ := Fintype.card (integral_section_main Φ β r) with hM
  have w_pos_seven : 0 ≤ zmod_equidistribution_main.sieve_decay_power sc 7 := Real.rpow_nonneg (by linarith) _
  have h_approx_bound_15 : 0 ≤ zmod_equidistribution_main.sieve_decay_power sc 6 := Real.rpow_nonneg (by linarith) _
  have h_reindex : inner_product_form (span_of_finset_pairwise Finset.univ x) F ≤ N * zmod_equidistribution_main.sieve_decay_power sc 7 := by
    rw [hsplit]
    calc ∑ α, inner_product_form (x α) (f α) ≤ ∑ _α : Φ × Fin (r + 1), zmod_equidistribution_main.sieve_decay_power sc 7 :=
          Finset.sum_le_sum fun α _ => h_one_le_pow_2 hN valuation_compat_expansion hS h_exponent_bound_2 h_dim_bound_5 coeff_complex_height_bound h_approx_field α (fun o => sQ (B' o) α)
            (fun o => sq (Z o) α) (h_product_bound_7 α)
      _ = N * zmod_equidistribution_main.sieve_decay_power sc 7 := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hG : (matrix_word_data.preimage_2 (main_approximation_existence.zmod_product_reindex β r Φ Q) (matrix_word_data.equiv_is_valid (main_approximation_existence.zmod_product_reindex β r Φ Q))
      (approximation_data_field_sieve_construction.iInf_mem_x fun α => main_approximation_existence.block_diagonal_matrix_house_bound_infrastructure h η β r k₀ Q h_approx_field α)).Y (fun o => zmod_shift_add (B' o) (Z o)) = span_of_finset_pairwise Finset.univ x := rfl
  have hd := hB _ hX
  rw [hG] at hd
  have habs := abs_le.1 (normed_smul_metric_space.cross_inner_product_approx F
    ((combine_box_elements h Q R₀ (approximation_data_field_sieve_construction.iInf_mem_x fun x => (J x).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)).Y (fun o => zmod_shift_add (B' o) (Z o)))
    (span_of_finset_pairwise Finset.univ x))
  rw [inner_symm_normed_cone_structure F, inner_symm_normed_cone_structure F] at habs
  have q_pos_3 : (0 : ℝ) < Q := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne Q))
  have h_kernel_norm_sq : norm_from_origin F ^ 2 = (M : ℝ) * Real.log Q := by
    rw [hF, norm_sq_W_eq_H (W := w.A.toadmissible_structure_entropy_decomposition_determinant) hB'.1, uniform_random_variable.H hB', Fintype.card_pi]
    simp only [ZMod.card, Finset.prod_const, Finset.card_univ]
    rw [Nat.cast_pow, Real.log_pow]
  have h_q_le_fixed : (Q : ℝ) ≤ integral_fixed_point_structure := by
    have a := one_le_pow₀ (show (1 : ℝ) ≤ 4 by norm_num) (n := ceiling_step_count β r)
    have b : (1 : ℝ) ≤ (ceiling_step_count β r : ℝ) + 1 := by linarith [(Nat.cast_nonneg (ceiling_step_count β r) : (0 : ℝ) ≤ _)]
    have c := one_le_pow₀ analytic_approx (n := 10)
    exact le_trans (le_mul_of_one_le_left (Nat.cast_nonneg _)
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le a b) c)) bounded_section_degree
  have l_pos : 0 ≤ Real.log Q := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne Q))
  have hL : 2 * Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := le_trans (by linarith [Real.log_le_log q_pos_3 h_q_le_fixed]) log_two_half
  have hnum := power_decay_inequality_main_estimate analytic_approx l_pos hL
  have hM2 : (M : ℝ) ≤ (M : ℝ) ^ 2 := by
    rcases Nat.eq_zero_or_pos M with h0 | h0
    · simp [h0]
    · have : (1 : ℝ) ≤ M := by exact_mod_cast h0
      nlinarith
  have h_red : zmod_equidistribution_main.sieve_decay_power sc 6 * norm_from_origin F ≤ zmod_equidistribution_main.sieve_decay_power sc 7 * M := by
    have ha : 0 ≤ zmod_equidistribution_main.sieve_decay_power sc 6 * norm_from_origin F := mul_nonneg h_approx_bound_15 (norm_nonneg_normed_cone_structure_3 _)
    have hb : 0 ≤ zmod_equidistribution_main.sieve_decay_power sc 7 * M := mul_nonneg w_pos_seven (Nat.cast_nonneg _)
    refine (pow_le_pow_iff_left₀ ha hb two_ne_zero).1 ?_
    rw [mul_pow, h_kernel_norm_sq, mul_pow]
    have h7 : 0 ≤ zmod_equidistribution_main.sieve_decay_power sc 7 ^ 2 := sq_nonneg _
    calc zmod_equidistribution_main.sieve_decay_power sc 6 ^ 2 * ((M : ℝ) * Real.log Q) = (M : ℝ) * (zmod_equidistribution_main.sieve_decay_power sc 6 ^ 2 * Real.log Q) := by ring
      _ ≤ (M : ℝ) * zmod_equidistribution_main.sieve_decay_power sc 7 ^ 2 := mul_le_mul_of_nonneg_left hnum (Nat.cast_nonneg _)
      _ ≤ zmod_equidistribution_main.sieve_decay_power sc 7 ^ 2 * (M : ℝ) ^ 2 := by nlinarith
  have hNM : (N : ℝ) ≤ M := by
    have : N ≤ M := by
      simp only [hN', hM, Fintype.card_prod, Fintype.card_fin]
      exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    exact_mod_cast this
  have hdn : norm_from_origin F * dist ((combine_box_elements h Q R₀ (approximation_data_field_sieve_construction.iInf_mem_x fun x => (J x).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)).Y (fun o => zmod_shift_add (B' o) (Z o)))
      (span_of_finset_pairwise Finset.univ x) ≤ zmod_equidistribution_main.sieve_decay_power sc 6 * norm_from_origin F := by
    rw [mul_comm (zmod_equidistribution_main.sieve_decay_power sc 6)]
    exact mul_le_mul_of_nonneg_left hd (norm_nonneg_normed_cone_structure_3 _)
  have hC : 2 * (zmod_equidistribution_main.sieve_decay_power sc 7 * M) ≤ max C₃ 2 * zmod_equidistribution_main.sieve_decay_power sc 7 * M := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg w_pos_seven (Nat.cast_nonneg _))
  have hNe : (N : ℝ) * zmod_equidistribution_main.sieve_decay_power sc 7 ≤ zmod_equidistribution_main.sieve_decay_power sc 7 * M := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left hNM w_pos_seven
  linarith [habs.2]

end spectral_character_approximation.main_sieve_estimate.main_estimate
