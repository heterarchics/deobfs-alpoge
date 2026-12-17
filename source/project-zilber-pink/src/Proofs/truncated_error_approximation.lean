module
public import Proofs.smooth_number_sieve
public import Proofs.scaled_density_approx
public import Proofs.iterated_sqrt_log_decay

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
namespace chain_of_boxes
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

def galois_counting_condition (w : main_construction_data_additive_combinatorics_sieve) (ω : prime_weight_structure) (S l : ℝ) (e : ℝ → ℝ≥0) (q : ℕ) [NeZero q] (B err : ℝ) : Prop :=
  w.compatibility_condition_extension_data_boundedness ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => zero_or_gamma_selector fun μ => e (μ / l)) (fun _ => q) B err

def error_function_conditions (l : ℝ) (e : ℝ → ℝ≥0) : Prop :=
  Measurable e ∧ (∀ x, e x ≤ 1) ∧ (∀ x, 0 ≤ x → (e x : ℝ) ≤ x) ∧ ∀ x, e x ≠ 0 → x ∈ Set.Icc (1 / l) 2

theorem error_function_conditions.upper_bound_function_additive_combinatorics_sieve {l : ℝ} {e : ℝ → ℝ≥0} (h : error_function_conditions l e) (k : ℕ) : error_function_conditions l (upper_bound_function_additive_combinatorics_sieve k e) := by
  obtain ⟨hm, h1, hx, hs⟩ := h
  refine ⟨measurable_op_k k hm, fun x => (approx_le_density k e x).trans (h1 x),
    fun x hx0 => (NNReal.coe_le_coe.mpr (approx_le_density k e x)).trans (hx x hx0), fun x kernel_nonzero => hs x ?_⟩
  intro h0
  apply kernel_nonzero
  exact le_antisymm ((approx_le_density k e x).trans h0.le) (by positivity)

theorem error_function_conditions.iterate {l : ℝ} {e : ℝ → ℝ≥0} (h : error_function_conditions l e) (k n : ℕ) :
    error_function_conditions l ((additive_combinatorics_sieve.upper_bound_function_additive_combinatorics_sieve k)^[n] e) := by
  induction n generalizing e with
  | zero => exact h
  | succ n ih => rw [Function.iterate_succ_apply]; exact ih (h.upper_bound_function_additive_combinatorics_sieve k)

theorem galois_counting_iteration_step : ∃ c : ℕ, ∀ (w : main_construction_data_additive_combinatorics_sieve) (ω : prime_weight_structure) (S G L l B err : ℝ) (k b q q₀ : ℕ) [NeZero q]
    [NeZero q₀] (e : ℝ → ℝ≥0),
    ultrafilter_growth_data ω S G → 2 ≤ L → L ^ c ≤ S → Real.log S ≤ L → (∀ P ∈ ω.S, Real.log P ≤ L) →
    S ^ 60 ≤ l → l ^ 2 ≤ G → error_function_conditions l e → (∀ P ∈ ω.S, l ^ 2 ≤ P) → 3 ≤ k → (k : ℝ) ≤ L ^ 2 →
    (∀ P ∈ ω.S, 8 * (P : ℝ) * S ^ 21 ≤ b) → Real.log b ≤ 30 * L → b ^ 4 ≤ q →
    Real.log q ≤ S ^ (1 / 4 : ℝ) → B ≤ l * S → err ≤ S ^ (-(1 / 2) : ℝ) → q₀ = Nat.sqrt q * b →
    galois_counting_condition w ω S l e q₀ B err →
    galois_counting_condition w ω S l (upper_bound_function_additive_combinatorics_sieve k e) q
      (B + Real.log (Nat.sqrt q) * (2 * (l * ∫ x, (upper_bound_function_additive_combinatorics_sieve k e x : ℝ)) - l * ∫ x, (e x : ℝ)) + l * L ^ c)
      (err + 10 / S) := by
  obtain ⟨c, hc⟩ := galois_field_main_estimate
  refine ⟨c, fun w ω S G L l B err k b q q₀ _ _ e hreg hL hLc hS hP hl rat_smul_apply he h_root_subfield k_at_least_three algebra_map_mem_2 hb hbL hbq hq hB
    h_sum_bound_4 hq₀ h => ?_⟩
  have hS0 : (0 : ℝ) < S := by linarith [hreg.1]
  have h_last_bound_4 : 0 < l := lt_of_lt_of_le (by positivity) hl
  obtain ⟨hem, he1, hex, transcendence_linear_dependence_from_unique_derivation⟩ := he
  have h_sum_elim_eq : (fun μ => scaled_density l e μ / l.toNNReal) = fun μ => e (μ / l) := funext (scaled_density_div_l h_last_bound_4 e)
  have h_option_elim_eq : (fun μ => upper_bound_function_additive_combinatorics_sieve k (scaled_density l e) μ / l.toNNReal) = fun μ => upper_bound_function_additive_combinatorics_sieve k e (μ / l) := by
    rw [scaled_density_commutes_with_approx h_last_bound_4]; exact funext (scaled_density_div_l h_last_bound_4 _)
  have hmeas : Measurable (scaled_density l e) := by
    unfold scaled_density
    exact measurable_const.mul (hem.comp (measurable_id.div_const l))
  have homogeneous_poly_eval_bound_galois_valuation_analytic_structure : ∀ μ, (scaled_density l e μ : ℝ) ≤ l := fun μ => by
    have := he1 (μ / l)
    simp only [scaled_density, NNReal.coe_mul, Real.coe_toNNReal l h_last_bound_4.le]
    nlinarith [(e (μ / l)).2, NNReal.coe_le_coe.mpr this]
  have h_mu_bound_2 : ∀ μ, 0 ≤ μ → (scaled_density l e μ : ℝ) ≤ μ := fun μ hμ => by
    have := hex (μ / l) (div_nonneg hμ h_last_bound_4.le)
    simp only [scaled_density, NNReal.coe_mul, Real.coe_toNNReal l h_last_bound_4.le]
    calc l * (e (μ / l) : ℝ) ≤ l * (μ / l) := mul_le_mul_of_nonneg_left this h_last_bound_4.le
      _ = μ := by field_simp
  have hsupp : ∀ μ, scaled_density l e μ ≠ 0 → μ ∈ Set.Icc 1 (2 * l) := fun μ hμ => by
    have kernel_nonzero : e (μ / l) ≠ 0 := fun h0 => hμ (by simp [scaled_density, h0])
    obtain ⟨h1, h2⟩ := transcendence_linear_dependence_from_unique_derivation _ kernel_nonzero
    constructor
    · exact (div_le_div_iff_of_pos_right h_last_bound_4).mp h1
    · have := (div_le_iff₀ h_last_bound_4).mp h2; linarith
  have opaque_X_property_from_group_data : w.compatibility_condition_extension_data_boundedness ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => zero_or_gamma_selector fun μ => scaled_density l e μ / l.toNNReal)
      (fun _ => q₀) B err := by rw [h_sum_elim_eq]; exact h
  have h1 := hc w ω S G L l B err k b q q₀ (scaled_density l e) hreg hL hLc hS hP hl rat_smul_apply hmeas homogeneous_poly_eval_bound_galois_valuation_analytic_structure h_mu_bound_2 hsupp h_root_subfield k_at_least_three algebra_map_mem_2
    hb hbL hbq hq hB h_sum_bound_4 hq₀ opaque_X_property_from_group_data
  rw [h_option_elim_eq] at h1
  unfold galois_counting_condition
  refine monotone_sieve_error_approximation w h1 (le_of_eq ?_) le_rfl
  rw [scaled_density_commutes_with_approx h_last_bound_4, scaled_density_integral h_last_bound_4, scaled_density_integral h_last_bound_4]
  field_simp

end chain_of_boxes
end additive_combinatorics_sieve
