module
public import Proofs.field_sieve_construction

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field

namespace main_construction_data_additive_combinatorics_sieve
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : main_construction_data_additive_combinatorics_sieve L)

def field_approximation_condition_field_sieve_construction (ω : prime_weight_structure) (Y : ℕ) (ζ : ℝ) : Prop :=
  ω.frame_prop_condition Y ζ ∧ w.monotone_predicate_le ω ∧ ∃ (m₀ : ℕ) (H : 𝓞 L) (𝔞 : Ideal (𝓞 L)), 0 < m₀ ∧ (m₀ : ℝ) ≤ w.supported_by_K_only ∧
    Ideal.absNorm 𝔞 = Y ∧ (∀ x ∈ 𝔞, H ∣ (m₀ : 𝓞 L) * x) ∧
    (∀ φ : L →+* ℂ, (Y : ℝ) ^ ((1 : ℝ) / Fintype.card w.D) ≤ w.supported_by_K_only * ‖φ (H : L)‖ ∧
      ‖φ (H : L)‖ ≤ w.supported_by_K_only * (Y : ℝ) ^ ((1 : ℝ) / Fintype.card w.D)) ∧
    ∀ P ∈ ω.S, w.gamma_existence_2 P 1 H ≠ 0 ∧ ∃ u : 𝓞 L,
      NumberField.house (u : L) ≤ ζ * (Y : ℝ) ^ ((1 : ℝ) / Fintype.card w.D) ∧
      w.gamma_existence_2 P 1 (H + (m₀ : 𝓞 L) * u) = 0 ∧ w.gamma_existence_2 P 2 (H + (m₀ : 𝓞 L) * u) ≠ 0

theorem field_approximation_condition_field_sieve_construction.mono {ω : prime_weight_structure} {Y : ℕ} {ζ ζ' : ℝ} (hζ : ζ ≤ ζ') (h : w.field_approximation_condition_field_sieve_construction ω Y ζ) :
    w.field_approximation_condition_field_sieve_construction ω Y ζ' := by
  obtain ⟨hT, hIn, m₀, H, 𝔞, h0, hm, hN, hdvd, h_next_component, hP⟩ := h
  refine ⟨fun P h_weighted_homog_sum => ⟨(hT P h_weighted_homog_sum).1, (hT P h_weighted_homog_sum).2.trans ?_⟩, hIn, m₀, H, 𝔞, h0, hm, hN, hdvd, h_next_component,
    fun P h_weighted_homog_sum => ?_⟩
  · exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  · obtain ⟨kernel_nonzero, u, hu, h1, h2⟩ := hP P h_weighted_homog_sum
    exact ⟨kernel_nonzero, u, hu.trans (mul_le_mul_of_nonneg_right hζ (Real.rpow_nonneg (Nat.cast_nonneg _) _)), h1, h2⟩

theorem field_approximation_condition_field_sieve_construction.uniform_entry_bound {ω : prime_weight_structure} {Y : ℕ} {ζ : ℝ} (h : w.field_approximation_condition_field_sieve_construction ω Y ζ) : ω.frame_prop_condition Y ζ := h.1

theorem field_approximation_condition_field_sieve_construction.omega_is_valid {ω : prime_weight_structure} {Y : ℕ} {ζ : ℝ} (h : w.field_approximation_condition_field_sieve_construction ω Y ζ) : w.monotone_predicate_le ω := h.2.1

def scaled_approximation_condition_field_sieve_construction (c : ℕ) (sc : sieve_parameter_context) (g : Parameters) (T' : ℝ) : Prop :=
  field_setup c sc g T' ∧ w.field_approximation_condition_field_sieve_construction sc.ω ⌊sc.lo⌋₊ (T' ^ c)⁻¹ ∧ w.supported_by_K_only ^ 10 ≤ T'

def full_approximation_property_field_sieve_construction (c : ℕ) (sc : sieve_parameter_context) (g : Parameters) : Prop := parameter_constraints_main_result_estimates c sc g ∧ w.scaled_approximation_condition_field_sieve_construction c sc g sc.T

theorem scaled_approximation_condition_field_sieve_construction.property_downward_in_c {c c' : ℕ} {sc : sieve_parameter_context} {g : Parameters} {T' : ℝ} (hW : w.scaled_approximation_condition_field_sieve_construction c sc g T') (hT : 1 ≤ T')
    (hc : c' ≤ c) : w.scaled_approximation_condition_field_sieve_construction c' sc g T' := by
  obtain ⟨⟨h1, h2, h3, h4, h5, reduction_coordinate_height_dichotomy, h7, z_sub_x_ne_zero⟩, h_height_bound_lin, supported_by_k_3⟩ := hW
  have hβ : 1 ≤ g.β := (one_le_pow₀ hT).trans h3
  have beta_in_t : 1 ≤ g.β * T' := one_le_mul_of_one_le_of_one_le hβ hT
  have p1 : T' ^ c' ≤ T' ^ c := pow_le_pow_right₀ hT hc
  have p2 : (g.β * T') ^ c' ≤ (g.β * T') ^ c := pow_le_pow_right₀ beta_in_t hc
  have hinv : (T' ^ c)⁻¹ ≤ (T' ^ c')⁻¹ := inv_anti₀ (by positivity) p1
  refine ⟨⟨h1, h2, p1.trans h3, p2.trans h4, p2.trans h5, reduction_coordinate_height_dichotomy, fun P hP => ?_, z_sub_x_ne_zero⟩, field_approximation_condition_field_sieve_construction.mono w hinv h_height_bound_lin, supported_by_k_3⟩
  obtain ⟨hl, hr⟩ := h7 P hP
  refine ⟨hl, hr.trans ?_⟩
  gcongr

end main_construction_data_additive_combinatorics_sieve

end additive_combinatorics_sieve.Field.field_galois_approximation
