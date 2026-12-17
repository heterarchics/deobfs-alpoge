module
public import Proofs.sieve_hypothesis_bundle
public import Proofs.sieve_main_estimate_3
public import Proofs.approximation_transfer_4
public import Proofs.approximate_triangle_lebesgue
public import Proofs.free_lattice_independence
public import Proofs.crt_foldr_sum_identity

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.density_increment_and_box_le

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.main_sieve_estimate

def density_increment_property : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, ∀ {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}
    {Θ z lo U h_real_value US zc : ℝ} {integral_fixed_point_structure Q Q₂ : ℕ} [NeZero integral_fixed_point_structure] [NeZero Q] [NeZero Q₂] {R₀ : ℕ},
    large_params_struct h η β r k₀ → main_hypothesis_bundle_main_sieve_estimate c Θ w sc h η β r Φ k₀ z lo U h_real_value US zc 0 0 0 0 0 →
    4 ^ ceiling_step_count β r * (ceiling_step_count β r + 1) * sc.T ^ 10 * Q ≤ integral_fixed_point_structure → h * sc.T ^ 2 * Q₂ ≤ Q → h_real_value ≤ Real.log integral_fixed_point_structure →
    Real.log integral_fixed_point_structure ≤ US → 2 * Real.log integral_fixed_point_structure ≤ sc.T ^ (1 / 1000 : ℝ) → zc ≤ Real.log Q₂ → h_real_value ≤ Real.log Q₂ → Real.log Q₂ ≤ US →
    10 * sc.Y ^ sc.n * sc.T ^ 2 ≤ sc.τ * Q₂ →
    scaled_height h * total_step_count β r * sc.G ^ 2 + 2 ≤ R₀ → (R₀ : ℝ) ≤ sc.G ^ 4 →
    ∀ J : ∀ x : integral_section_main Φ β r, w.field_sieve_data sc integral_fixed_point_structure ((compute_weighted_sum (β := β) h η k₀ x).iterative_join h η),
    ∀ J₂ : ∀ x : integral_section_main Φ β r, w.field_sieve_data sc Q₂ ((compute_scaled_config (β := β) h η k₀ x).iterative_join h η),
      Le zmod_shift_add (combine_box_elements h Q R₀ (approximation_data_field_sieve_construction.iInf_mem_x fun x => (J x).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)) (approximation_data_field_sieve_construction.iInf_mem_x fun x => (J₂ x).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)
        ((C * zmod_equidistribution_main.sieve_decay_power sc 6 + C * η * Real.sqrt (r * Θ)) * Real.sqrt (Fintype.card (integral_section_main Φ β r)))

theorem density_increment_property_holds : density_increment_property := by
  obtain ⟨c₁, hK1⟩ := main_approximation_existence.v_exists_c_main_estimate
  obtain ⟨c₂, hK2⟩ := main_approximation_existence.main_approximation_existence_2
  obtain ⟨h_witness_20, C₅, h_analytic_at_4⟩ := main_approximation_existence.main_lebesgue_measure_bound
  refine ⟨max c₁ (max c₂ h_witness_20), |C₅| + 2, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U h_real_value US zc integral_fixed_point_structure Q Q₂ _ _ _ R₀ hN hR bounded_section_degree hQ h_inv_n_pos h_inv_sq_pos log_two_half coeff_complex_height_bound h_coeff_bound_9 h_coeff_bound
    hY hR₁ hR₂ J J₂
  have hR1 := hR.mono (le_max_left c₁ (max c₂ h_witness_20))
  have valuation_compat := hR.mono ((le_max_left c₂ h_witness_20).trans (le_max_right c₁ (max c₂ h_witness_20)))
  have prop_preserved_equiv := hR.mono ((le_max_right c₂ h_witness_20).trans (le_max_right c₁ (max c₂ h_witness_20)))
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith [sc.sc_T_lower_bound]
  have h_approx_bound_15 : 0 ≤ zmod_equidistribution_main.sieve_decay_power sc 6 := Real.rpow_nonneg (by linarith) _
  have hΘ : 0 ≤ Θ := le_trans (Nat.cast_nonneg _) hR.ceiling_step_bound
  have r_le_theta : 0 ≤ (r : ℝ) * Θ := mul_nonneg (Nat.cast_nonneg _) hΘ
  have hη : 0 ≤ η := hN.h_eta_pos_4.le
  by_cases omega1_relation : Fintype.card (integral_section_main Φ β r) = 0
  · haveI : IsEmpty (integral_section_main Φ β r) := Fintype.card_eq_zero_iff.mp omega1_relation
    refine ⟨fun _ => ⟨fun a b _ => Subsingleton.elim a b, fun b => ⟨b, Subsingleton.elim _ _⟩⟩, fun A X _ => ?_⟩
    rw [show (fun o => zmod_shift_add (A o) (X o)) = A from funext fun o => Subsingleton.elim _ _, dist_self]
    simp [omega1_relation]
  have hM1 : (1 : ℝ) ≤ Real.sqrt (Fintype.card (integral_section_main Φ β r)) :=
    Real.sqrt_one.symm.le.trans (Real.sqrt_le_sqrt (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr omega1_relation))
  have norm_le_one_2 : (1 : ℝ) ≤ h := le_trans (one_le_pow₀ analytic_approx) hR.env.t_upper_bound
  have h_mem_t : (1 : ℝ) ≤ h * sc.T ^ 2 := one_le_mul_of_one_le_of_one_le norm_le_one_2 (one_le_pow₀ analytic_approx)
  have h_scaled_pow_le : (Q₂ : ℝ) ≤ Q := le_trans (le_mul_of_one_le_left (Nat.cast_nonneg _) h_mem_t) hQ
  have h_y_eq_2 : 10 * sc.Y ^ sc.n * sc.T ^ 2 ≤ sc.τ * Q := hY.trans (mul_le_mul_of_nonneg_left h_scaled_pow_le sc.tau_positive_2.le)
  have hS : main_approximation_existence.parameter_structure_modular_frame_parameters β r sc h_real_value US integral_fixed_point_structure Q := ⟨bounded_section_degree, h_inv_n_pos, h_inv_sq_pos, log_two_half, h_y_eq_2⟩
  obtain ⟨h_approx_field, h_step_mean⟩ := hK1 hN hR1 h_inv_n_pos h_inv_sq_pos J
  have hB := hK2 hN valuation_compat hS hR₁ hR₂ J h_approx_field h_step_mean
  have hL := fun α => h_analytic_at_4 hN prop_preserved_equiv hS hQ coeff_complex_height_bound h_coeff_bound_9 h_coeff_bound hY h_approx_field J₂ α
  have hc := matrix_word_data.le_equiv_reindex (matrix_word_data.le_map_index (matrix_word_data.le_pi_root_sum_square hL)
    (matrix_word_data.equiv_is_valid (main_approximation_existence.zmod_product_reindex β r Φ Q₂))) (main_approximation_existence.zmod_product_reindex β r Φ Q)
  have hc' : Le zmod_shift_add (matrix_word_data.preimage_2 (main_approximation_existence.zmod_product_reindex β r Φ Q) (matrix_word_data.equiv_is_valid (main_approximation_existence.zmod_product_reindex β r Φ Q))
      (approximation_data_field_sieve_construction.iInf_mem_x fun α => main_approximation_existence.block_diagonal_matrix_house_bound_infrastructure h η β r k₀ Q h_approx_field α))
      (matrix_word_data.preimage_2 (main_approximation_existence.zmod_product_reindex β r Φ Q₂) (matrix_word_data.equiv_is_valid (main_approximation_existence.zmod_product_reindex β r Φ Q₂))
        (approximation_data_field_sieve_construction.iInf_mem_x fun α => approximation_data_field_sieve_construction.iInf_mem_x fun b : Unit × Fin (ceiling_step_count β r + 1) => (J₂ (α, b.2)).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)) _ := hc
  have hn1 : corner_distance_structure (matrix_word_data.preimage_2 (main_approximation_existence.zmod_product_reindex β r Φ Q) (matrix_word_data.equiv_is_valid (main_approximation_existence.zmod_product_reindex β r Φ Q))
      (approximation_data_field_sieve_construction.iInf_mem_x fun α => main_approximation_existence.block_diagonal_matrix_house_bound_infrastructure h η β r k₀ Q h_approx_field α))
      (combine_box_elements h Q R₀ (approximation_data_field_sieve_construction.iInf_mem_x fun x => (J x).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)) (zmod_equidistribution_main.sieve_decay_power sc 6) := fun X hX => by
    rw [dist_comm]; exact hB X hX
  have hn2 : corner_distance_structure (matrix_word_data.preimage_2 (main_approximation_existence.zmod_product_reindex β r Φ Q₂) (matrix_word_data.equiv_is_valid (main_approximation_existence.zmod_product_reindex β r Φ Q₂))
      (approximation_data_field_sieve_construction.iInf_mem_x fun α => approximation_data_field_sieve_construction.iInf_mem_x fun b : Unit × Fin (ceiling_step_count β r + 1) => (J₂ (α, b.2)).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction))
      (approximation_data_field_sieve_construction.iInf_mem_x fun x => (J₂ x).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) 0 := fun X hX => by
    rw [dist_comm]
    exact normalization_structure.approximation_algebraic_identities.chinese_remainder_product_identity (q := fun _ : integral_section_main Φ β r => Q₂) (fun x => (J₂ x).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) X hX
  have hfin := matrix_word_data.le_approximate_triangle_y (matrix_word_data.le_approximate_triangle hc' hn1) hn2
  refine matrix_word_data.le_monotone_in_delta hfin ?_
  set error_bound : ℝ := C₅ * zmod_equidistribution_main.sieve_decay_power sc 6 + C₅ * η * Real.sqrt (r * Θ * (ceiling_step_count β r + 1)) with eq_def_x
  set N : ℕ := Fintype.card (Φ × Fin (r + 1)) with hN'
  have hMN : (Fintype.card (integral_section_main Φ β r) : ℝ) = (N : ℝ) * ((ceiling_step_count β r : ℝ) + 1) := by
    simp only [hN', Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hsum : Real.sqrt (∑ _α : Φ × Fin (r + 1), error_bound ^ 2) = Real.sqrt N * |error_bound| := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq_eq_abs]
  rw [hsum]
  have hu1 : (1 : ℝ) ≤ Real.sqrt ((ceiling_step_count β r : ℝ) + 1) :=
    Real.sqrt_one.symm.le.trans (Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) (ceiling_step_count β r)]))
  have hsq : Real.sqrt (r * Θ * (ceiling_step_count β r + 1)) = Real.sqrt (r * Θ) * Real.sqrt ((ceiling_step_count β r : ℝ) + 1) :=
    Real.sqrt_mul r_le_theta _
  have b_mem_m : Real.sqrt (Fintype.card (integral_section_main Φ β r)) = Real.sqrt N * Real.sqrt ((ceiling_step_count β r : ℝ) + 1) := by
    rw [hMN, Real.sqrt_mul (Nat.cast_nonneg _)]
  have quadratic_form_real_part_nonnegativity : 0 ≤ Real.sqrt N := Real.sqrt_nonneg _
  have hNM : Real.sqrt N ≤ Real.sqrt (Fintype.card (integral_section_main Φ β r)) := by
    rw [b_mem_m]; exact le_mul_of_one_le_right quadratic_form_real_part_nonnegativity hu1
  have ha0 : 0 ≤ Real.sqrt ((r : ℝ) * Θ) := Real.sqrt_nonneg _
  have habs : |error_bound| ≤ |C₅| * zmod_equidistribution_main.sieve_decay_power sc 6 + |C₅| * (η * (Real.sqrt (r * Θ) * Real.sqrt ((ceiling_step_count β r : ℝ) + 1))) := by
    have hpos : 0 ≤ zmod_equidistribution_main.sieve_decay_power sc 6 + η * (Real.sqrt (r * Θ) * Real.sqrt ((ceiling_step_count β r : ℝ) + 1)) := by positivity
    have : error_bound = C₅ * (zmod_equidistribution_main.sieve_decay_power sc 6 + η * (Real.sqrt (r * Θ) * Real.sqrt ((ceiling_step_count β r : ℝ) + 1))) := by
      rw [eq_def_x, hsq]; ring
    rw [this, abs_mul, abs_of_nonneg hpos, mul_add]
  have f1 := mul_le_mul_of_nonneg_left habs quadratic_form_real_part_nonnegativity
  have f2 : Real.sqrt N * (|C₅| * zmod_equidistribution_main.sieve_decay_power sc 6) ≤ Real.sqrt (Fintype.card (integral_section_main Φ β r)) * (|C₅| * zmod_equidistribution_main.sieve_decay_power sc 6) :=
    mul_le_mul_of_nonneg_right hNM (mul_nonneg (abs_nonneg _) h_approx_bound_15)
  have swap_first_second_components : Real.sqrt N * (|C₅| * (η * (Real.sqrt (r * Θ) * Real.sqrt ((ceiling_step_count β r : ℝ) + 1)))) =
      |C₅| * η * Real.sqrt (r * Θ) * Real.sqrt (Fintype.card (integral_section_main Φ β r)) := by
    rw [b_mem_m]; ring
  have pair_four_eq_and : zmod_equidistribution_main.sieve_decay_power sc 6 ≤ zmod_equidistribution_main.sieve_decay_power sc 6 * Real.sqrt (Fintype.card (integral_section_main Φ β r)) := le_mul_of_one_le_right h_approx_bound_15 hM1
  have pair_five_eq_ex : 0 ≤ η * Real.sqrt (r * Θ) * Real.sqrt (Fintype.card (integral_section_main Φ β r)) := by positivity
  have G_property_6 : 0 ≤ zmod_equidistribution_main.sieve_decay_power sc 6 * Real.sqrt (Fintype.card (integral_section_main Φ β r)) := by positivity
  nlinarith [f1, f2, swap_first_second_components, pair_four_eq_and, pair_five_eq_ex, G_property_6, abs_nonneg C₅]

end spectral_character_approximation.main_sieve_estimate.density_increment_and_box_le
