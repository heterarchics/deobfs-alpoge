module

public import Proofs.component_vector_construction
public import Proofs.vanishing_height_bound
public import Proofs.sieve_norm_bounds
public import Proofs.combined_jacobian_construction

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace spectral_character_approximation

open additive_combinatorics_sieve additive_combinatorics_sieve.Field entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace rational_approximation_existence_2

theorem diophantine_approximation_on_variety (hH : additive_combinatorics_sieve.Field.field_galois_approximation.uniform_nonempty_property L) :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ threshold_n : ℕ, c₀ ≤ threshold_n → ∀ (scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (tendsto_to_zero_transverse_tendsto : sieve_data_spectral_character_approximation L β₀ A a c B) (R : full_sieve_construction tendsto_to_zero_transverse_tendsto K₀ Q cH scalar_multiple_of_set_sequence threshold_n cubic_degree_bound_bounded_height_framework), x₀ ≤ tendsto_to_zero_transverse_tendsto.x →
    ∀ (X : R.irreducible_complex_representation_data → product_finite_type → vec_mod_q tendsto_to_zero_transverse_tendsto.w.D tendsto_to_zero_transverse_tendsto.q) (full_theorem_hypotheses_bundle : Fin tendsto_to_zero_transverse_tendsto.I → product_finite_type → vec_mod_q tendsto_to_zero_transverse_tendsto.w.D R.q'), R.independence_condition_independence_sieve_construction X full_theorem_hypotheses_bundle →
    ∃ z : tendsto_to_zero_transverse_tendsto.w.W.M.F, tendsto_to_zero_transverse_tendsto.w.IsRat z (R.Z ^ 2) (tendsto_to_zero_transverse_tendsto.I * tendsto_to_zero_transverse_tendsto.h / 4) ∧ dist z (secondary_component_vector R X) ≤ tendsto_to_zero_transverse_tendsto.x ^ (-12 : ℝ) := by
  intro β₀ A a K₀ Q cH
  obtain ⟨c₁, h₁⟩ := vanishing_and_height_bound_2.vanishing_and_height_bound hH β₀ A a K₀ Q cH
  refine ⟨c₁, fun threshold_n h_cubic_bound_9 scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c B => ?_⟩
  obtain ⟨x₁, hx₁⟩ := h₁ threshold_n h_cubic_bound_9 scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c B
  refine ⟨max x₁ (max 1 (40 * (2 * |(a + 12) * (cH : ℝ) + 10 * (a + 8)| + 5))),
    fun tendsto_to_zero_transverse_tendsto R hx X full_theorem_hypotheses_bundle h_encard_le => ?_⟩
  haveI := tendsto_to_zero_transverse_tendsto.q_ne_zero_2
  have hcol := hx₁ tendsto_to_zero_transverse_tendsto R (le_trans (le_max_left _ _) hx) X full_theorem_hypotheses_bundle h_encard_le
  have hx1 : (1 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hxK : 40 * (2 * |(a + 12) * (cH : ℝ) + 10 * (a + 8)| + 5) ≤ tendsto_to_zero_transverse_tendsto.x :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  have ha := R.a_nonneg
  have transition_matrix_existence : 0 ≤ (a + 12) * (cH : ℝ) + 10 * (a + 8) := by positivity
  rw [abs_of_nonneg transition_matrix_existence] at hxK
  set k : ℝ := (a + 12) * (cH : ℝ) + 10 * (a + 8) with hk
  set K : ℝ := 2 * k + 5 with hK
  have hK0 : 0 < K := by positivity
  have hx0 : 0 < tendsto_to_zero_transverse_tendsto.x := by linarith
  have hpc : (R.chain_module_at_index : ℝ) ≤ 2 * k * tendsto_to_zero_transverse_tendsto.x + 4 := R.degree_monotone_circuit_complexity_encoding transition_matrix_existence hx1 R.q_le_two_x
  have hI1 : (1 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.I := by exact_mod_cast R.I_pos
  have x1_div_a_le_s : (1 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.x ^ a := Real.one_le_rpow hx1 ha
  have hxa : tendsto_to_zero_transverse_tendsto.x ^ (a + 1) = tendsto_to_zero_transverse_tendsto.x ^ a * tendsto_to_zero_transverse_tendsto.x := Real.rpow_add_one hx0.ne' a
  have hN : ((tendsto_to_zero_transverse_tendsto.I * R.chain_module_at_index + 1 : ℕ) : ℝ) ≤ K * tendsto_to_zero_transverse_tendsto.x ^ (a + 1) := by
    push_cast
    rw [hxa]
    have hp : (R.chain_module_at_index : ℝ) ≤ (2 * k + 4) * tendsto_to_zero_transverse_tendsto.x := by nlinarith
    have h1 := mul_le_mul tendsto_to_zero_transverse_tendsto.principal_ideal_in_integral_closure hp (Nat.cast_nonneg _) (by positivity)
    have h2 : 1 ≤ tendsto_to_zero_transverse_tendsto.x ^ a * tendsto_to_zero_transverse_tendsto.x := one_le_mul_of_one_le_of_one_le x1_div_a_le_s hx1
    nlinarith [h1, h2]
  have hN1 : (1 : ℝ) ≤ ((tendsto_to_zero_transverse_tendsto.I * R.chain_module_at_index + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 _
  have hR1 : (1 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.x ^ ((a + 12) * (cH + 1)) := Real.one_le_rpow hx1 (by positivity)
  have hypothesis_15 : tendsto_to_zero_transverse_tendsto.x ^ (4 * (a + 30) + k) ≤ R.Z := by
    have zero_character_bounded_denominator : tendsto_to_zero_transverse_tendsto.x ^ k ≤ (R.q₀ : ℝ) := R.analytic_closure_bound
    have integral_valued_implies_bounded_denominator : (1 : ℝ) ≤ R.q₀ := le_trans (Real.one_le_rpow hx1 transition_matrix_existence) zero_character_bounded_denominator
    have hg : 10 * Fintype.card (L ≃ₐ[ℚ] L) ≠ 0 := by positivity
    have h_eq_q : (R.q₀ : ℝ) ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) := le_self_pow₀ integral_valued_implies_bounded_denominator hg
    calc tendsto_to_zero_transverse_tendsto.x ^ (4 * (a + 30) + k) = tendsto_to_zero_transverse_tendsto.x ^ (4 * (a + 30)) * tendsto_to_zero_transverse_tendsto.x ^ k := Real.rpow_add hx0 _ _
      _ ≤ tendsto_to_zero_transverse_tendsto.x ^ (4 * (a + 30)) * (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) := by
          gcongr
          exact zero_character_bounded_denominator.trans h_eq_q
      _ = (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) * tendsto_to_zero_transverse_tendsto.x ^ (4 * (a + 30)) := mul_comm _ _
      _ ≤ R.Z := R.z_upper_bound
  have hS : ((tendsto_to_zero_transverse_tendsto.I * R.chain_module_at_index + 1 : ℕ) : ℝ) * (tendsto_to_zero_transverse_tendsto.x ^ ((a + 12) * (cH + 1)) + 2) ≤
      3 * K * tendsto_to_zero_transverse_tendsto.x ^ ((a + 12) * (cH + 1) + (a + 1)) := by
    rw [Real.rpow_add hx0]
    have h3 : tendsto_to_zero_transverse_tendsto.x ^ ((a + 12) * (cH + 1)) + 2 ≤ 3 * tendsto_to_zero_transverse_tendsto.x ^ ((a + 12) * (cH + 1)) := by linarith
    calc ((tendsto_to_zero_transverse_tendsto.I * R.chain_module_at_index + 1 : ℕ) : ℝ) * (tendsto_to_zero_transverse_tendsto.x ^ ((a + 12) * (cH + 1)) + 2)
        ≤ (K * tendsto_to_zero_transverse_tendsto.x ^ (a + 1)) * (3 * tendsto_to_zero_transverse_tendsto.x ^ ((a + 12) * (cH + 1))) :=
          mul_le_mul hN h3 (by positivity) (by positivity)
      _ = 3 * K * (tendsto_to_zero_transverse_tendsto.x ^ ((a + 12) * (cH + 1)) * tendsto_to_zero_transverse_tendsto.x ^ (a + 1)) := by ring
  have fourier_parity : (a + 12) * (cH + 1) + (a + 1) + 1 ≤ 4 * (a + 30) + k := by
    rw [hk]
    nlinarith
  have h_iter_le : 2 * (((tendsto_to_zero_transverse_tendsto.I * R.chain_module_at_index + 1 : ℕ) : ℝ) * (tendsto_to_zero_transverse_tendsto.x ^ ((a + 12) * (cH + 1)) + 2)) ≤ R.Z := by
    calc 2 * (((tendsto_to_zero_transverse_tendsto.I * R.chain_module_at_index + 1 : ℕ) : ℝ) * (tendsto_to_zero_transverse_tendsto.x ^ ((a + 12) * (cH + 1)) + 2))
        ≤ 6 * K * tendsto_to_zero_transverse_tendsto.x ^ ((a + 12) * (cH + 1) + (a + 1)) := by linarith
      _ ≤ tendsto_to_zero_transverse_tendsto.x * tendsto_to_zero_transverse_tendsto.x ^ ((a + 12) * (cH + 1) + (a + 1)) := by
          gcongr
          linarith
      _ = tendsto_to_zero_transverse_tendsto.x ^ ((a + 12) * (cH + 1) + (a + 1) + 1) := by
          rw [Real.rpow_add_one hx0.ne']
          ring
      _ ≤ tendsto_to_zero_transverse_tendsto.x ^ (4 * (a + 30) + k) := Real.rpow_le_rpow_of_exponent_le hx1 fourier_parity
      _ ≤ R.Z := hypothesis_15
  have z_lower_bound_2 : (100 : ℝ) ≤ R.Z := R.lower_bound_z
  have jac_det_field : (1 : ℝ) ≤ R.Z := by linarith
  set N' : ℝ := ((tendsto_to_zero_transverse_tendsto.I * R.chain_module_at_index + 1 : ℕ) : ℝ) with hN'
  set R₁ : ℝ := tendsto_to_zero_transverse_tendsto.x ^ ((a + 12) * (cH + 1)) with hR₁
  set S : ℝ := N' * (R₁ + 2) with h_s_def_2
  set B₁ : ℝ := tendsto_to_zero_transverse_tendsto.h * tendsto_to_zero_transverse_tendsto.x ^ (-(10 * a + 70)) with hB₁
  set e₀ : ℝ := tendsto_to_zero_transverse_tendsto.x ^ (-(2 * a + 20)) with he₀
  have h_power_bound_12 : R.Z ^ 100 ≤ tendsto_to_zero_transverse_tendsto.h :=
    le_trans (pow_le_pow_right₀ jac_det_field (by omega : 100 ≤ 10 * (scalar_multiple_of_set_sequence + cubic_degree_bound_bounded_height_framework) + 100)) R.sieve_height_bound
  have height_bound_with_discriminant_height_and_lattice_definitions : 0 ≤ tendsto_to_zero_transverse_tendsto.h := le_trans (pow_nonneg (by linarith) _) h_power_bound_12
  have z_fourth_power_bound : 16 * R.Z ^ 4 ≤ tendsto_to_zero_transverse_tendsto.h := by
    have r_z_pow_lower_bound : (16 : ℝ) ≤ R.Z ^ 96 := le_trans (by linarith) (le_self_pow₀ jac_det_field (by norm_num))
    have : 16 * R.Z ^ 4 ≤ R.Z ^ 100 := by
      calc 16 * R.Z ^ 4 ≤ R.Z ^ 96 * R.Z ^ 4 := mul_le_mul_of_nonneg_right r_z_pow_lower_bound (by positivity)
        _ = R.Z ^ 100 := by ring
    linarith
  have valuation_bound_submodule_2 : 0 ≤ N' := by linarith
  have hS0 : 0 < S := by positivity
  have h_contradiction : N' ≤ S := le_mul_of_one_le_right valuation_bound_submodule_2 (by linarith)
  have map_c4_c6 : S ≤ R.Z := by linarith
  have h_supported_by_k_2 : (1 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.w.supported_by_K_only := le_trans (by norm_num) tendsto_to_zero_transverse_tendsto.w.entropy_admissible.hundred
  have h_support_le_z : tendsto_to_zero_transverse_tendsto.w.supported_by_K_only ≤ R.Z := le_trans (le_self_pow₀ h_supported_by_k_2 (by norm_num)) R.bound_le_S
  have hxe : tendsto_to_zero_transverse_tendsto.x ^ (2 * a + 20) ≤ R.Z :=
    le_trans (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)) hypothesis_15
  have nonvanishing_log_representation : Real.log (2 * S / e₀) ≤ 2 * R.Z := by
    have log_height_division_bound : 2 * S / e₀ = 2 * S * tendsto_to_zero_transverse_tendsto.x ^ (2 * a + 20) := by
      rw [he₀, Real.rpow_neg hx0.le, div_inv_eq_mul]
    rw [log_height_division_bound]
    have hpos : 0 < 2 * S * tendsto_to_zero_transverse_tendsto.x ^ (2 * a + 20) := by positivity
    calc Real.log (2 * S * tendsto_to_zero_transverse_tendsto.x ^ (2 * a + 20)) ≤ Real.log (R.Z * R.Z) :=
          Real.log_le_log hpos (mul_le_mul h_iter_le hxe (by positivity) (by linarith))
      _ = Real.log R.Z + Real.log R.Z := Real.log_mul (by positivity) (by positivity)
      _ ≤ 2 * R.Z := by
          have := Real.log_le_sub_one_of_pos (show 0 < R.Z by linarith)
          linarith
  have h_ratio_bound_9 : tendsto_to_zero_transverse_tendsto.w.supported_by_K_only * N' * S * Real.log (2 * S / e₀) ≤ 2 * R.Z ^ 4 := by
    have h_nonneg_product_7 : 0 ≤ tendsto_to_zero_transverse_tendsto.w.supported_by_K_only * N' * S := mul_nonneg (mul_nonneg (by linarith) valuation_bound_submodule_2) hS0.le
    have h_support_bound_7 : tendsto_to_zero_transverse_tendsto.w.supported_by_K_only * N' * S ≤ R.Z * R.Z * R.Z :=
      mul_le_mul (mul_le_mul h_support_le_z (h_contradiction.trans map_c4_c6) valuation_bound_submodule_2 (by linarith)) map_c4_c6 hS0.le (by positivity)
    calc tendsto_to_zero_transverse_tendsto.w.supported_by_K_only * N' * S * Real.log (2 * S / e₀) ≤ tendsto_to_zero_transverse_tendsto.w.supported_by_K_only * N' * S * (2 * R.Z) :=
          mul_le_mul_of_nonneg_left nonvanishing_log_representation h_nonneg_product_7
      _ ≤ R.Z * R.Z * R.Z * (2 * R.Z) := mul_le_mul_of_nonneg_right h_support_bound_7 (by linarith)
      _ = 2 * R.Z ^ 4 := by ring
  have hNB : N' * B₁ ≤ tendsto_to_zero_transverse_tendsto.h / 8 := by
    have hxm : tendsto_to_zero_transverse_tendsto.x ^ (a + 1) * tendsto_to_zero_transverse_tendsto.x ^ (-(10 * a + 70)) ≤ tendsto_to_zero_transverse_tendsto.x⁻¹ := by
      rw [← Real.rpow_add hx0, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    have hKx : K * tendsto_to_zero_transverse_tendsto.x⁻¹ ≤ 1 / 8 := by
      rw [← div_eq_mul_inv, div_le_iff₀ hx0]
      linarith
    calc N' * B₁ ≤ (K * tendsto_to_zero_transverse_tendsto.x ^ (a + 1)) * (tendsto_to_zero_transverse_tendsto.h * tendsto_to_zero_transverse_tendsto.x ^ (-(10 * a + 70))) :=
          mul_le_mul_of_nonneg_right hN (mul_nonneg height_bound_with_discriminant_height_and_lattice_definitions (Real.rpow_nonneg hx0.le _))
      _ = tendsto_to_zero_transverse_tendsto.h * (K * (tendsto_to_zero_transverse_tendsto.x ^ (a + 1) * tendsto_to_zero_transverse_tendsto.x ^ (-(10 * a + 70)))) := by ring
      _ ≤ tendsto_to_zero_transverse_tendsto.h * (K * tendsto_to_zero_transverse_tendsto.x⁻¹) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hxm hK0.le) height_bound_with_discriminant_height_and_lattice_definitions
      _ ≤ tendsto_to_zero_transverse_tendsto.h * (1 / 8) := mul_le_mul_of_nonneg_left hKx height_bound_with_discriminant_height_and_lattice_definitions
      _ = tendsto_to_zero_transverse_tendsto.h / 8 := by ring
  have hH : N' * B₁ + tendsto_to_zero_transverse_tendsto.w.supported_by_K_only * N' * S * Real.log (2 * S / e₀) ≤ tendsto_to_zero_transverse_tendsto.I * tendsto_to_zero_transverse_tendsto.h / 4 := by
    have : tendsto_to_zero_transverse_tendsto.h / 4 ≤ tendsto_to_zero_transverse_tendsto.I * tendsto_to_zero_transverse_tendsto.h / 4 := by nlinarith
    linarith
  have he0 : 0 < e₀ := Real.rpow_pos_of_pos hx0 _
  have delta_index_eq : e₀ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith)
  have h_sum_bound_3 : 20 * N' * e₀ ≤ tendsto_to_zero_transverse_tendsto.x ^ (-12 : ℝ) := by
    have h_pow_ineq_2 : tendsto_to_zero_transverse_tendsto.x ^ (a + 1) * tendsto_to_zero_transverse_tendsto.x ^ (-(2 * a + 20)) ≤ tendsto_to_zero_transverse_tendsto.x ^ (-12 : ℝ) * tendsto_to_zero_transverse_tendsto.x⁻¹ := by
      rw [← Real.rpow_add hx0, ← Real.rpow_neg_one, ← Real.rpow_add hx0]
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    have h_pow_le_pow_48 : 20 * K * tendsto_to_zero_transverse_tendsto.x⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one hx0]
      linarith
    have hx12 : 0 ≤ tendsto_to_zero_transverse_tendsto.x ^ (-12 : ℝ) := Real.rpow_nonneg hx0.le _
    calc 20 * N' * e₀ ≤ 20 * (K * tendsto_to_zero_transverse_tendsto.x ^ (a + 1)) * tendsto_to_zero_transverse_tendsto.x ^ (-(2 * a + 20)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN (by norm_num)) he0.le
      _ = 20 * K * (tendsto_to_zero_transverse_tendsto.x ^ (a + 1) * tendsto_to_zero_transverse_tendsto.x ^ (-(2 * a + 20))) := by ring
      _ ≤ 20 * K * (tendsto_to_zero_transverse_tendsto.x ^ (-12 : ℝ) * tendsto_to_zero_transverse_tendsto.x⁻¹) := mul_le_mul_of_nonneg_left h_pow_ineq_2 (by positivity)
      _ = tendsto_to_zero_transverse_tendsto.x ^ (-12 : ℝ) * (20 * K * tendsto_to_zero_transverse_tendsto.x⁻¹) := by ring
      _ ≤ tendsto_to_zero_transverse_tendsto.x ^ (-12 : ℝ) * 1 := mul_le_mul_of_nonneg_left h_pow_le_pow_48 hx12
      _ = tendsto_to_zero_transverse_tendsto.x ^ (-12 : ℝ) := mul_one _
  have exists_e_one : ∀ V : ℝ, ∃ e₁ : ℝ, 0 < e₁ ∧ V / e₁ ^ 3 ≤ tendsto_to_zero_transverse_tendsto.sc.ω.Λ := by
    intro V
    have hΛ := tendsto_to_zero_transverse_tendsto.sc.ω.h_lambda_positive
    refine ⟨max 1 (|V| / tendsto_to_zero_transverse_tendsto.sc.ω.Λ), lt_of_lt_of_le one_pos (le_max_left _ _), ?_⟩
    have he1 : (1 : ℝ) ≤ max 1 (|V| / tendsto_to_zero_transverse_tendsto.sc.ω.Λ) := le_max_left _ _
    have h_ratio_bound_6 : max 1 (|V| / tendsto_to_zero_transverse_tendsto.sc.ω.Λ) ≤ max 1 (|V| / tendsto_to_zero_transverse_tendsto.sc.ω.Λ) ^ 3 := le_self_pow₀ he1 (by norm_num)
    have h_diff_on_entries : |V| ≤ tendsto_to_zero_transverse_tendsto.sc.ω.Λ * max 1 (|V| / tendsto_to_zero_transverse_tendsto.sc.ω.Λ) := by
      have := le_max_right 1 (|V| / tendsto_to_zero_transverse_tendsto.sc.ω.Λ)
      rw [div_le_iff₀ hΛ] at this
      linarith
    rw [div_le_iff₀ (pow_pos (by linarith) 3)]
    have := mul_le_mul_of_nonneg_left h_ratio_bound_6 hΛ.le
    linarith [le_abs_self V]
  obtain ⟨e₁, he₁, hΛ⟩ := exists_e_one ((Fintype.card tendsto_to_zero_transverse_tendsto.w.D : ℝ) *
    (8 * S * N' ^ 3 * (N' * B₁ + tendsto_to_zero_transverse_tendsto.w.supported_by_K_only * N' * S * Real.log (2 * S / e₀))))
  obtain ⟨⟨z, hz, det_nonzero⟩, -⟩ := tendsto_to_zero_transverse_tendsto.w.approximate_linear_combination_bound (Finset.univ : Finset (Fin tendsto_to_zero_transverse_tendsto.I × Fin R.chain_module_at_index))
    (N := tendsto_to_zero_transverse_tendsto.I * R.chain_module_at_index + 1) (by simp) (Nat.le_add_left 1 _)
    (fun bi => R.ℛ.sieve_map_definition (galois_indicator_family tendsto_to_zero_transverse_tendsto.a₀ (R.S (.inr bi))) tendsto_to_zero_transverse_tendsto.q (X (.inr bi))) (fun _ => 1) tendsto_to_zero_transverse_tendsto.sc.ω
    tendsto_to_zero_transverse_tendsto.transcendental_adjoin_dedekind_finite.field_sieve_condition.2.1 (R₀ := R₁) (B₀ := B₁) (e₀ := e₀) (e₁ := e₁) (S := S)
    (fun i _ => (hcol i).1) (fun i _ => (hcol i).2) (fun _ _ => le_rfl) hR1
    (mul_nonneg height_bound_with_discriminant_height_and_lattice_definitions (Real.rpow_nonneg hx0.le _)) he0 delta_index_eq he₁ h_s_def_2 hΛ
  refine ⟨z, ⟨hz.fin, hz.mean, hz.range.mono (h_iter_le.trans (le_self_pow₀ jac_det_field (by norm_num))), hz.ht.trans hH⟩, ?_⟩
  have hy : secondary_component_vector R X = span_of_finset_pairwise Finset.univ fun bi : Fin tendsto_to_zero_transverse_tendsto.I × Fin R.chain_module_at_index =>
      (1 : ℝ≥0) • R.ℛ.sieve_map_definition (galois_indicator_family tendsto_to_zero_transverse_tendsto.a₀ (R.S (.inr bi))) tendsto_to_zero_transverse_tendsto.q (X (.inr bi)) := by
    simp only [one_smul]
    rfl
  rw [hy]
  exact det_nonzero.trans h_sum_bound_3

end rational_approximation_existence_2

end spectral_character_approximation

end
