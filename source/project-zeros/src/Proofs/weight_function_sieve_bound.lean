module

public import Proofs.sieve_cone_convolution_2
public import Proofs.galois_conjugate
public import Proofs.binomial_interpolation_bounds
public import Proofs.truncated_sequence_weights

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section

namespace spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.main_sieve_estimates.weight_function_bounds_2
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.binomial_matrix_interpolation_properties

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem single_function_weight_bound (g : ℤ → ℕ) (h η : ℝ) (j : ℕ) (μ : ℝ) :
    grid_function_type.iterative_join (grid_function_type.exists_J_prime_halved g) h η j μ ≤ 1 := by
  unfold grid_function_type.iterative_join grid_function_type.exists_J_prime_halved
  split_ifs <;> simp

theorem multi_function_weight_bound {N k M : ℕ} (f : Fin N → ℤ → ℕ) (h η : ℝ) (β : Fin N × Fin k × Fin M) (j : ℕ) (μ : ℝ) :
    weight_function_for_triple f h η β j μ ≤ 1 := by
  rcases binary_valued_function_binomial_matrix_interpolation_properties f h η β j μ with h0 | h1
  · rw [h0]; exact zero_le_one
  · rw [h1]

theorem per_index_weight_bound {N k : ℕ} (f : Fin N → ℤ → ℕ) (h η : ℝ) (t : Fin N) (j : ℕ) (μ : ℝ) :
    weight_function_sum_over_finite (n := k) f h η t j μ ≤ k := by
  unfold weight_function_sum_over_finite
  simp only [Finset.sum_apply]
  calc ∑ c : Fin k, grid_function_type.iterative_join (grid_function_type.exists_J_prime_halved fun x => f t x - (c : ℕ)) h η j μ
        ≤ ∑ _c : Fin k, (1 : ℝ≥0) := Finset.sum_le_sum fun c _ => single_function_weight_bound _ _ _ _ _
    _ = k := by simp

theorem cardinality_product_lower_bound {N k M r G : ℕ} (hN : 1 ≤ N) (hk : 1 ≤ k) (hM : 1 ≤ M) (hG : 1 ≤ G) :
    r + k ≤ N * (k * M) * (r + 1) * G := by
  have h1 : k ≤ N * (k * M) := by
    calc k = 1 * (k * 1) := by ring
      _ ≤ N * (k * M) := by gcongr
  calc r + k ≤ k * (r + 1) := by nlinarith
    _ ≤ N * (k * M) * (r + 1) := by gcongr
    _ = N * (k * M) * (r + 1) * 1 := by ring
    _ ≤ N * (k * M) * (r + 1) * G := by gcongr

omit [IsGalois ℚ L] in
theorem card_bound_implies_rk_le_S {N k M r : ℕ} {S : ℝ}
    (hcard : (Fintype.card (((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S)
    (β : Fin N × Fin k × Fin M) : (r : ℝ) + k ≤ S := by
  simp only [Fintype.card_prod, Fintype.card_fin] at hcard
  have hG : 1 ≤ Fintype.card (L ≃ₐ[ℚ] L) := Fintype.card_pos_iff.2 ⟨AlgEquiv.refl⟩
  have := cardinality_product_lower_bound (r := r) (Fin.pos β.1) (Fin.pos β.2.1) (Fin.pos β.2.2) hG
  calc (r : ℝ) + k = ((r + k : ℕ) : ℝ) := by push_cast; ring
    _ ≤ _ := by exact_mod_cast this
    _ ≤ S := hcard

theorem nnreal_cast_bound {r : ℕ} {h μ : ℝ} (hh : 0 < h) (h1 : h ≤ μ) (h2 : μ ≤ 1.4 * h) (i : Fin (r + 1)) :
    ((r : ℝ) / 2 + (1 - 2 * μ / (3 * h)) * spectral_character_approximation.cone_evaluation_bounds.density_x r i).toNNReal ≤ (r : ℝ≥0) := by
  have hx1 : 2 * μ / (3 * h) ≤ 1 := by
    rw [div_le_one (by positivity)]; norm_num at h2; linarith
  have hx0 : 0 ≤ 2 * μ / (3 * h) := div_nonneg (by linarith) (by positivity)
  have hi : (0 : ℝ) ≤ ((i : ℕ) : ℝ) := Nat.cast_nonneg _
  have hr : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg _
  rw [Real.toNNReal_le_iff_le_coe, NNReal.coe_natCast]
  unfold spectral_character_approximation.cone_evaluation_bounds.density_x
  nlinarith [mul_nonneg (sub_nonneg.2 hx1) hi, mul_nonneg hx0 hr]

theorem nonzero_weight_mu_range (hW : additive_combinatorics_sieve.prime_interval_and_condition_prop) {ω : prime_weight_structure} {n k N M : ℕ} {f : Fin N → ℤ → ℕ} {β₀ h η : ℝ}
    (hw : parameter_conditions ω n k f β₀ h η) {P : Nat.Primes} (hP : P ∈ ω.S) (β : Fin N × Fin k × Fin M) (j : ℕ) (μ : ℝ)
    (kernel_nonzero_2 : weight_function_for_triple f h η β j μ ≠ 0) : 0 ≤ μ ∧ μ ≤ 2 * h := by
  obtain ⟨-, h1, h2⟩ := slice_nonzero_mu_bounds hW hw hP β j μ kernel_nonzero_2
  have hh : 0 < h := hw.1
  norm_num at h2
  constructor <;> linarith

theorem sieve_bound_divisor_coefficient (w : main_construction_data_additive_combinatorics_sieve L) {ω : prime_weight_structure} {S : ℝ} {n N k M r : ℕ} (f : Fin N → ℤ → ℕ) (h η : ℝ)
    {c₀ : ℝ≥0} (h_c0_le_one_2 : c₀ ≤ 1)
    (hcard : (Fintype.card (((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S)
    {β₀ : ℝ} (h_ball_bound_2 : parameter_conditions ω n k f β₀ h η) (h_remaining_assumption : ∀ P ∈ ω.S, (n : ℝ) * Real.log ((P : ℕ) : ℝ) ≤ S) :
    bounded_coefficient_condition_additive_combinatorics_sieve ω S n fun _ (ν : (Fin N × Fin k × Fin M) × Fin (r + 1) × w.D) =>
      c₀ • quaternion_lie_algebra_lift (n := k) f h η r ν.1 ν.2.1 := by
  have hD : Fintype.card w.D = Fintype.card (L ≃ₐ[ℚ] L) := by
    rw [← Module.finrank_eq_card_basis w.b, Fintype.card_eq_nat_card (α := L ≃ₐ[ℚ] L),
      IsGalois.card_aut_eq_finrank]
  refine ⟨fun P _ => ⟨fun α => ?_, fun α m μ => ?_⟩, ?_, fun P hP => h_remaining_assumption P hP⟩
  · exact scalar_mult_preserves_condition_scalar_mult_equiv_constructions (interpolation_preserves_property_binomial_matrix_interpolation_properties (satisfies_property_binomial_matrix_interpolation_properties_2 h_ball_bound_2 α.1) (satisfies_property_binomial_matrix_interpolation_properties_3 h_ball_bound_2 α.1.1) α.2.1) c₀
  · have boolean_component_weight : (c₀ • quaternion_lie_algebra_lift (n := k) f h η r α.1 α.2.1) m μ ≤ (r : ℝ≥0) + k := by
      rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul]
      refine (mul_le_of_le_one_left zero_le h_c0_le_one_2).trans ?_
      simp only [quaternion_lie_algebra_lift, weight_function_linear]
      have hb := multi_function_weight_bound f h η α.1 m μ
      have hs : ((r - (α.2.1 : ℕ) : ℕ) : ℝ≥0) ≤ r := by exact_mod_cast Nat.sub_le r _
      exact add_le_add ((mul_le_of_le_one_right zero_le hb).trans hs) (per_index_weight_bound f h η α.1.1 m μ)
    calc ((c₀ • quaternion_lie_algebra_lift (n := k) f h η r α.1 α.2.1) m μ : ℝ) ≤ (((r : ℝ≥0) + k : ℝ≥0) : ℝ) := by
          exact_mod_cast boolean_component_weight
      _ = (r : ℝ) + k := by push_cast; ring
      _ ≤ S := card_bound_implies_rk_le_S hcard α.1
  · calc (Fintype.card ((Fin N × Fin k × Fin M) × Fin (r + 1) × w.D) : ℝ)
        = (Fintype.card (((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) : ℝ) := by
          simp only [Fintype.card_prod, Fintype.card_fin, hD]; push_cast; ring
      _ ≤ S := hcard

theorem sieve_bound_automorphism_coefficient (hW : additive_combinatorics_sieve.prime_interval_and_condition_prop) {ω : prime_weight_structure} {S : ℝ} {n N k M r : ℕ} (f : Fin N → ℤ → ℕ) (h η : ℝ)
    {c₀ : ℝ≥0} (h_c0_le_one_2 : c₀ ≤ 1)
    (hcard : (Fintype.card (((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S)
    {β₀ : ℝ} (h_ball_bound_2 : parameter_conditions ω n k f β₀ h η) (h_remaining_assumption : ∀ P ∈ ω.S, (n : ℝ) * Real.log ((P : ℕ) : ℝ) ≤ S) :
    bounded_coefficient_condition_additive_combinatorics_sieve ω S n fun _ (ν : ((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) =>
      c₀ • combined_weight_element_with_hbar (n := k) f h η r h ν.1.1 ν.1.2 := by
  have hh : 0 < h := h_ball_bound_2.1
  refine ⟨fun P hP => ⟨fun α => ?_, fun α m μ => ?_⟩, hcard, fun P hP => h_remaining_assumption P hP⟩
  · exact scalar_mult_preserves_condition_scalar_mult_equiv_constructions (interpolation_preserves_condition hh (satisfies_property_binomial_matrix_interpolation_properties_2 h_ball_bound_2 α.1.1) (satisfies_property_binomial_matrix_interpolation_properties_3 h_ball_bound_2 α.1.1.1)
      (fun j μ kernel_nonzero_2 => nonzero_weight_mu_range hW h_ball_bound_2 hP α.1.1 j μ kernel_nonzero_2) α.1.2) c₀
  · have boolean_component_weight : (c₀ • combined_weight_element_with_hbar (n := k) f h η r h α.1.1 α.1.2) m μ ≤ (r : ℝ≥0) + k := by
      rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul]
      refine (mul_le_of_le_one_left zero_le h_c0_le_one_2).trans ?_
      simp only [combined_weight_element_with_hbar, weight_function_adjusted]
      rw [add_comm (r : ℝ≥0)]
      refine add_le_add (per_index_weight_bound f h η α.1.1.1 m μ) ?_
      rcases binary_valued_function_binomial_matrix_interpolation_properties f h η α.1.1 m μ with h0 | h1
      · rw [h0, mul_zero]; exact zero_le
      · obtain ⟨-, hμ1, d_pow_ineq⟩ := slice_nonzero_mu_bounds hW h_ball_bound_2 hP α.1.1 m μ (by rw [h1]; exact one_ne_zero)
        rw [h1, mul_one]; exact nnreal_cast_bound hh hμ1 d_pow_ineq α.1.2
    calc ((c₀ • combined_weight_element_with_hbar (n := k) f h η r h α.1.1 α.1.2) m μ : ℝ) ≤ (((r : ℝ≥0) + k : ℝ≥0) : ℝ) := by
          exact_mod_cast boolean_component_weight
      _ = (r : ℝ) + k := by push_cast; ring
      _ ≤ S := card_bound_implies_rk_le_S hcard α.1.1

end spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.main_sieve_estimates.weight_function_bounds_2
