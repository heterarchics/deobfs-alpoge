module
public import Proofs.galois_sieve_estimate_2
public import Proofs.monotone_bounds_galois_counting
public import Proofs.iterated_sqrt_log_decay
public import Proofs.truncated_error_approx

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field

namespace filtration_data_field_galois_approximation

def galois_counting_condition {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : main_construction_data_additive_combinatorics_sieve L) (ω : prime_weight_structure) (S l : ℝ)
    (e : ℝ → ℝ≥0) (β : L ≃ₐ[ℚ] L) (q : ℕ) [NeZero q] (B err : ℝ) : Prop :=
  w.compatibility_condition_extension_data_boundedness ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => zero_or_gamma_selector fun μ => e (μ / l)) β (fun _ => q) B err

theorem galois_counting_iteration_step (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] :
    ∃ c : ℕ, ∀ (w : main_construction_data_additive_combinatorics_sieve L) (ω : prime_weight_structure) (β : L ≃ₐ[ℚ] L) (S G AuxiliaryDataStructure l B err : ℝ) (k b q q₀ : ℕ) [NeZero q]
    [NeZero q₀] (e : ℝ → ℝ≥0),
    w.ultrafilter_growth_data ω S G → w.supported_by_K_only ≤ AuxiliaryDataStructure → 2 ≤ AuxiliaryDataStructure → AuxiliaryDataStructure ^ c ≤ S → Real.log S ≤ AuxiliaryDataStructure → (∀ P ∈ ω.S, Real.log P ≤ AuxiliaryDataStructure) →
    S ^ 60 ≤ l → l ^ 2 ≤ G → additive_combinatorics_sieve.filtration_data_field_galois_approximation.error_function_conditions l e → (∀ P ∈ ω.S, l ^ 2 ≤ P) → 3 ≤ k → (k : ℝ) ≤ AuxiliaryDataStructure ^ 2 →
    (∀ P ∈ ω.S, 8 * (P : ℝ) * S ^ 21 ≤ b) → Real.log b ≤ 30 * AuxiliaryDataStructure → b ^ 4 ≤ q →
    Real.log q ≤ S ^ (1 / 4 : ℝ) → B ≤ l * S → err ≤ S ^ (-(1 / 2) : ℝ) → q₀ = Nat.sqrt q * b →
    galois_counting_condition w ω S l e β q₀ B err →
    galois_counting_condition w ω S l (upper_bound_function_additive_combinatorics_sieve k e) β q
      (B + Real.log (Nat.sqrt q) * (2 * (l * ∫ x, (upper_bound_function_additive_combinatorics_sieve k e x : ℝ)) - l * ∫ x, (e x : ℝ)) + l * AuxiliaryDataStructure ^ c)
      (err + 10 / S) := by
  obtain ⟨c, hc⟩ := additive_combinatorics_sieve.Field.field_galois_approximation.galois_field_main_estimate L
  refine ⟨c, fun w ω β S G AuxiliaryDataStructure l B err k b q q₀ _ _ e hreg supported_by_k_3 hL hLc hS hP hl rat_smul_apply he h_root_subfield k_at_least_three algebra_map_mem_2 hb hbL hbq hq hB
    h_sum_bound_3 hq₀ h => ?_⟩
  have hS0 : (0 : ℝ) < S := by linarith [hreg.1.1]
  have h_last_bound_3 : 0 < l := lt_of_lt_of_le (by positivity) hl
  obtain ⟨hem, he1, hex, transcendence_linear_dependence_from_unique_derivation⟩ := he
  have h_sum_elim_eq : (fun μ => additive_combinatorics_sieve.filtration_data_field_galois_approximation.scaled_density l e μ / l.toNNReal) = fun μ => e (μ / l) :=
    funext (additive_combinatorics_sieve.filtration_data_field_galois_approximation.scaled_density_div_l h_last_bound_3 e)
  have h_option_elim_eq_2 : (fun μ => upper_bound_function_additive_combinatorics_sieve k (additive_combinatorics_sieve.filtration_data_field_galois_approximation.scaled_density l e) μ / l.toNNReal) = fun μ => upper_bound_function_additive_combinatorics_sieve k e (μ / l) := by
    rw [additive_combinatorics_sieve.filtration_data_field_galois_approximation.scaled_density_commutes_with_approx h_last_bound_3]; exact funext (additive_combinatorics_sieve.filtration_data_field_galois_approximation.scaled_density_div_l h_last_bound_3 _)
  have hmeas : Measurable (additive_combinatorics_sieve.filtration_data_field_galois_approximation.scaled_density l e) := by
    unfold additive_combinatorics_sieve.filtration_data_field_galois_approximation.scaled_density
    exact measurable_const.mul (hem.comp (measurable_id.div_const l))
  have homogeneous_poly_eval_bound_galois_valuation_analytic_structure : ∀ μ, (additive_combinatorics_sieve.filtration_data_field_galois_approximation.scaled_density l e μ : ℝ) ≤ l := fun μ => by
    have := he1 (μ / l)
    simp only [additive_combinatorics_sieve.filtration_data_field_galois_approximation.scaled_density, NNReal.coe_mul, Real.coe_toNNReal l h_last_bound_3.le]
    nlinarith [(e (μ / l)).2, NNReal.coe_le_coe.mpr this]
  have h_mu_bound_2 : ∀ μ, 0 ≤ μ → (additive_combinatorics_sieve.filtration_data_field_galois_approximation.scaled_density l e μ : ℝ) ≤ μ := fun μ hμ => by
    have := hex (μ / l) (div_nonneg hμ h_last_bound_3.le)
    simp only [additive_combinatorics_sieve.filtration_data_field_galois_approximation.scaled_density, NNReal.coe_mul, Real.coe_toNNReal l h_last_bound_3.le]
    calc l * (e (μ / l) : ℝ) ≤ l * (μ / l) := mul_le_mul_of_nonneg_left this h_last_bound_3.le
      _ = μ := by field_simp
  have hsupp : ∀ μ, additive_combinatorics_sieve.filtration_data_field_galois_approximation.scaled_density l e μ ≠ 0 → μ ∈ Set.Icc 1 (2 * l) := fun μ hμ => by
    have kernel_nonzero_2 : e (μ / l) ≠ 0 := fun h0 => hμ (by simp [additive_combinatorics_sieve.filtration_data_field_galois_approximation.scaled_density, h0])
    obtain ⟨h1, h2⟩ := transcendence_linear_dependence_from_unique_derivation _ kernel_nonzero_2
    constructor
    · exact (div_le_div_iff_of_pos_right h_last_bound_3).mp h1
    · have := (div_le_iff₀ h_last_bound_3).mp h2; linarith
  have opaque_X_property_from_group_data : w.compatibility_condition_extension_data_boundedness ω S 1 (fun (_ : Nat.Primes) (_ : Unit) =>
      zero_or_gamma_selector fun μ => additive_combinatorics_sieve.filtration_data_field_galois_approximation.scaled_density l e μ / l.toNNReal) β (fun _ => q₀) B err := by
    rw [h_sum_elim_eq]; exact h
  have h1 := hc w ω β S G AuxiliaryDataStructure l B err k b q q₀ (additive_combinatorics_sieve.filtration_data_field_galois_approximation.scaled_density l e) hreg supported_by_k_3 hL hLc hS hP hl rat_smul_apply hmeas homogeneous_poly_eval_bound_galois_valuation_analytic_structure h_mu_bound_2
    hsupp h_root_subfield k_at_least_three algebra_map_mem_2 hb hbL hbq hq hB h_sum_bound_3 hq₀ opaque_X_property_from_group_data
  rw [h_option_elim_eq_2] at h1
  unfold galois_counting_condition
  refine additive_combinatorics_sieve.Field.field_galois_approximation.filtration_data_field_galois_approximation.monotone_sieve_error_approximation w h1 (le_of_eq ?_) le_rfl
  rw [additive_combinatorics_sieve.filtration_data_field_galois_approximation.scaled_density_commutes_with_approx h_last_bound_3, additive_combinatorics_sieve.filtration_data_field_galois_approximation.scaled_density_integral h_last_bound_3, additive_combinatorics_sieve.filtration_data_field_galois_approximation.scaled_density_integral h_last_bound_3]
  field_simp

end filtration_data_field_galois_approximation

end additive_combinatorics_sieve.Field.field_galois_approximation
