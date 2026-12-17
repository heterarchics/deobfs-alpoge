import Proofs.vanishing_finite_dim_bound
import Proofs.finite_dim_multiplier

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate
open main_multivariable_approximation (complex_vector_main_multivariable_approximation squared_norm_sum_main_multivariable_approximation)

namespace finite_dim_span_polynomial_bound

variable {X : Type} [TopologicalSpace X] {n : ℕ} {U : structure_with_polynomial_data X n}

theorem subset_shifted_level_set (upper_half_digit : covering_measure_properties) (hU : U.valid_branch_chart) (φ : X → ℝ) : U.cauchy_bounded_distance φ ⊆ U.adjoin_element_reduction_mod_p (φ + (n + 1 : ℝ) • U.α) := by
  rintro f ⟨hf, hz, C, hC⟩
  refine ⟨hf, hz, ?_⟩
  have hfin := (upper_half_digit n X U hU).2.2.2
  refine lt_of_le_of_lt ?_ (ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r := C)) hfin)
  unfold structure_with_polynomial_data.top_val
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun ξ => ?_
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun x => ?_
  have hx := hC x x.2.1
  have valuation_compat_4 : 0 ≤ C := nonneg_of_mul_nonneg_left ((sq_nonneg _).trans hx) (Real.exp_pos _)
  beta_reduce
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg _),
    ← ENNReal.ofReal_mul valuation_compat_4]
  refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right hx (Real.exp_pos _).le).trans_eq ?_)
  rw [mul_assoc, ← Real.exp_add]
  simp

private theorem exists_polynomial_degree_bound (deg_lex_monomial_order : covering_algebraic_closure_properties) (power_2 : weighted_bound_with_powers) (hU : U.valid_branch_chart) {φ : X → ℝ}
    (hφ : U.HasGoodLimit φ) : ∃ a b c e : ℕ, ∀ (s : ℝ) (k : ℕ), 0 ≤ s → s ≤ k → ∀ f ∈ U.adjoin_element_reduction_mod_p (s • φ),
      (fun x => MvPolynomial.eval (U.p x) U.Δ ^ (a * k + e) * f x) ∈ U.cauchy_bounded_distance (((b * k + c : ℕ) : ℝ) • U.α) := by
  obtain ⟨a, b, hab⟩ := polynomial_shift_degree_bound deg_lex_monomial_order hU hφ
  obtain ⟨e, c, valued_unique_under_divisibility⟩ := power_2 n X U Unit (fun _ => φ) hU fun _ => hφ
  refine ⟨a, b, c, e, fun s k hs hk f hf => ?_⟩
  have h := hab s k c hs hk _
    (valued_unique_under_divisibility (s • φ) (Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self ()))) f hf)
  simpa only [pow_add, mul_assoc] using h

private theorem binomial_coefficient_upper_bound_finite_dim_span_polynomial_bound (b c n : ℕ) {s : ℝ} (hs : 1 ≤ s) :
    ((b * ⌈s⌉₊ + c + n).choose n : ℝ) ≤ (2 * b + c + n) ^ n * s ^ n := by
  have hceil : (⌈s⌉₊ : ℝ) ≤ 2 * s := by linarith [Nat.ceil_lt_add_one (zero_le_one.trans hs)]
  have h : ((b * ⌈s⌉₊ + c + n).choose n : ℝ) ≤ ((b * ⌈s⌉₊ + c + n : ℕ) : ℝ) ^ n := by
    exact_mod_cast Nat.choose_le_pow _ _
  rw [← mul_pow]
  refine h.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ n)
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left hceil (Nat.cast_nonneg (α := ℝ) b),
    mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) c),
    mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) n)]

end finite_dim_span_polynomial_bound

theorem prop_implies_seven_hypotheses_main : chart_growth_implies_finiteness := by
  intro sh upper_half_digit deg_lex_monomial_order be power_2 j_sigma_mul_epsilon_sigma n X _ U hU
  have hα := finite_dim_span_polynomial_bound.finite_dim_span_bound sh upper_half_digit be j_sigma_mul_epsilon_sigma hU
  refine ⟨fun m => (hα m).2, fun φ hφ => ?_⟩
  obtain ⟨a, b, c, e, hadj⟩ := finite_dim_span_polynomial_bound.exists_polynomial_degree_bound deg_lex_monomial_order power_2 hU hφ
  obtain ⟨a', b', hbdd⟩ := finite_dim_span_polynomial_bound.polynomial_shift_degree_bound deg_lex_monomial_order hU hφ
  have hΔ : ∀ k : ℕ, ∀ x ∈ U.Ω, MvPolynomial.eval (U.p x) U.Δ ^ k ≠ 0 := fun k x hx => pow_ne_zero _ (hU.2.1 x hx)
  have adjoin_reduction_fn := fun f (hf : f ∈ U.adjoin_element_reduction_mod_p φ) => hadj 1 1 zero_le_one (by simp) f (by rwa [one_smul])
  have h_bdd := fun f (hf : f ∈ U.cauchy_bounded_distance φ) => hbdd 1 1 0 zero_le_one (by simp) f (by simpa using hf)
  refine ⟨(finite_dim_span_polynomial_bound.finite_dim_via_nonvanishing_multiplier (hΔ _) (fun f hf => hf.2.1) adjoin_reduction_fn (hα _).1).1,
    (finite_dim_span_polynomial_bound.finite_dim_via_nonvanishing_multiplier (hΔ _) (fun f hf => hf.2.1) h_bdd (hα _).1).1, ?_,
    finite_dim_span_polynomial_bound.subset_shifted_level_set upper_half_digit hU φ, U.max_fiber_cardinality * (2 * b + c + n) ^ n, fun s hs => ?_⟩
  · rintro f (hf | hf)
    · exact finite_dim_span_polynomial_bound.polynomial_weight_membership_implies_property hf.1 (adjoin_reduction_fn f hf)
    · exact finite_dim_span_polynomial_bound.polynomial_weight_membership_implies_property hf.1 (h_bdd f hf)
  · have h := (finite_dim_span_polynomial_bound.finite_dim_via_nonvanishing_multiplier (hΔ _) (fun f hf => hf.2.1)
      (hadj s ⌈s⌉₊ (zero_le_one.trans hs) (Nat.le_ceil s)) (hα _).1).2.trans (hα _).2
    calc (dim (U.adjoin_element_reduction_mod_p (s • φ)) : ℝ) ≤ U.max_fiber_cardinality * ((b * ⌈s⌉₊ + c + n).choose n : ℝ) := by exact_mod_cast h
      _ ≤ U.max_fiber_cardinality * ((2 * b + c + n) ^ n * s ^ n) :=
        mul_le_mul_of_nonneg_left (finite_dim_span_polynomial_bound.binomial_coefficient_upper_bound_finite_dim_span_polynomial_bound b c n hs) (Nat.cast_nonneg                 _)
      _ = _ := (mul_assoc _ _ _).symm

end bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate
