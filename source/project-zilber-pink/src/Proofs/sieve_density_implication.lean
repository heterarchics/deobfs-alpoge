module

public import Proofs.sieve_density_frobenius
public import Proofs.exponential_integral_bounds

@[expose] public section

namespace additive_combinatorics_sieve

open Real MeasureTheory Filter Topology NumberField

theorem sieve_density_implication {Γ : Type*} [Fintype Γ] {sh : Γ → ℕ → ℝ} (h_approx_cond_3 : valid_smoothing_weights sh)
    {𝒬 : Set ℕ} {δ : ℝ} (hδ : 0 < δ) (h_delta_prime_bound : δ ≤ 1 / 2) (h : sieve_inequality_with_initial_segment sh 𝒬 δ) :
    sieve_inequality_with_arbitrary_subset sh 𝒬 δ := by
  obtain ⟨h0, h1, -⟩ := h_approx_cond_3
  have h_shift_bound_6 : ∀ c p, sh c p ≤ 1 := fun c p =>
    (Finset.single_le_sum (fun c' _ => h0 c' p) (Finset.mem_univ c)).trans (h1 p)
  have log_4_le_3 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  obtain ⟨A, hA, hB⟩ := h
  refine ⟨A, hA, fun B => ?_⟩
  obtain ⟨C, hC⟩ := hB B
  refine ⟨C + 36 * Real.log 4, ?_⟩
  have hε : ∀ᶠ x : ℝ in atTop, x ^ (-δ) ≤ 1 / 2 :=
    (tendsto_rpow_neg_atTop hδ).eventually (ge_mem_nhds (by norm_num))
  filter_upwards [hC, hε, eventually_ge_atTop (2 : ℝ)] with x hc_quotient eps_bound_sum hx2 q hq h_coeff_bounded h_choose_property c S hS
  obtain ⟨Z, one_point_weighted_sum_probabilistic_independence_bounds, x', h_x_prime_exists, h_x_exists_3, bound_monotone_exponent⟩ := hc_quotient q hq h_coeff_bounded h_choose_property c
  set ε := x ^ (-δ) with set_eps
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hx0 : (0 : ℝ) < x := by linarith
  have hε0 : 0 ≤ ε := Real.rpow_nonneg hx0.le _
  have hxq : x ≤ (q : ℝ) := by
    have := Real.rpow_le_rpow_of_exponent_le hx1 hA
    rw [Real.rpow_one] at this
    linarith
  set X := (q : ℝ) * x with hX
  have hX1 : x ≤ X := by nlinarith
  have integral_valued_implies_bounded_denominator : 1 ≤ (q : ℝ) * (1 - ε) := by nlinarith
  have h_x_eq : x ≤ x' := by
    calc x ≤ x * ((q : ℝ) * (1 - ε)) := le_mul_of_one_le_right hx0.le integral_valued_implies_bounded_denominator
      _ = X * (1 - ε) := by rw [hX]; ring
      _ ≤ x' := h_x_prime_exists
  have x_prime_ge_one : 1 ≤ x' := hx1.trans h_x_eq
  have h_log_height_nonneg : 0 < x' := by linarith
  have h_log_height_nonneg_3 : 0 < X := by linarith
  have jac_det_field : 1 ≤ Z := by nlinarith
  rw [← Finset.sum_filter_add_sum_filter_not S (fun p => p ≤ ⌊Z⌋₊)]
  set S₁ := S.filter (fun p => p ≤ ⌊Z⌋₊) with filter_def_x
  set S₂ := S.filter (fun p => ¬ p ≤ ⌊Z⌋₊) with filter_large_primes
  have hS₁ : ∀ p ∈ S₁, p.Prime := fun p hp => hS p (Finset.mem_filter.1 hp).1
  have hS₂ : ∀ p ∈ S₂, p.Prime := fun p hp => hS p (Finset.mem_filter.1 hp).1
  have h_product_bound_4 : ∑ p ∈ S₂, sh c p * Real.log p *
      (integrated_cutoff_function (x / p) / x - integrated_cutoff_function (X / p) / X) ≤
      12 * Real.log 4 * X / Z := by
    calc ∑ p ∈ S₂, sh c p * Real.log p *
          (integrated_cutoff_function (x / p) / x - integrated_cutoff_function (X / p) / X)
        ≤ ∑ p ∈ S₂, Real.log p *
          (integrated_cutoff_function (x / p) / x - integrated_cutoff_function (X / p) / X) :=
          Finset.sum_le_sum fun p hp => by
            have hd := log_ratio_nonneg_subtraction hx1 hX1
              (p := (p : ℝ)) (by exact_mod_cast (hS₂ p hp).pos)
            rw [mul_assoc]
            exact mul_le_of_le_one_left (mul_nonneg (Real.log_natCast_nonneg p) hd) (h_shift_bound_6 c p)
      _ = ∫ v in Set.Ioi (Real.log x),
          (weighted_exponential_kernel (Real.log x) v - weighted_exponential_kernel (Real.log X) v) * log_sum_with_hinge S₂ v :=
          sum_log_ratio_equals_integral_difference (fun p hp => (hS₂ p hp).pos) hx1 hX1
      _ ≤ 12 * Real.log 4 * X / Z :=
          difference_integral_decay_bound hx1 hX1 jac_det_field (nonneg_additive_combinatorics_sieve_7 S₂)
            (fun v => (le_exp_bound_additive_combinatorics_sieve hS₂ v).trans (f_exp_le_log4_exp v)) fun v boolean_component_weight => by
              unfold log_sum_with_hinge
              refine Finset.sum_eq_zero fun p hp => ?_
              have prime_int_p : Z < p := Nat.lt_of_floor_lt (not_le.1 (Finset.mem_filter.1 hp).2)
              have hlt : Real.log Z < Real.log p := Real.log_lt_log (by linarith) prime_int_p
              rw [max_eq_right (by linarith), mul_zero]
  have hsplit : ∀ p ∈ S₁, sh c p * Real.log p *
      (integrated_cutoff_function (x / p) / x - integrated_cutoff_function (X / p) / X) =
      sh c p * Real.log p *
        (integrated_cutoff_function (x / p) / x - integrated_cutoff_function (x' / p) / x') +
      sh c p * Real.log p *
        (integrated_cutoff_function (x' / p) / x' - integrated_cutoff_function (X / p) / X) :=
    fun _ _ => by ring
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  have h_sum_eq_10 : ∑ p ∈ S₁, sh c p * Real.log p *
      (integrated_cutoff_function (x / p) / x - integrated_cutoff_function (x' / p) / x') ≤
      ∑ p ∈ Finset.Iic ⌊Z⌋₊ with p.Prime, sh c p * Real.log p *
        (integrated_cutoff_function (x / p) / x - integrated_cutoff_function (x' / p) / x') := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) (fun p hp _ => ?_)
    · simp only [Finset.mem_filter, Finset.mem_Iic]
      exact ⟨(Finset.mem_filter.1 hp).2, hS₁ p hp⟩
    · have hp := (Finset.mem_filter.1 hp).2
      exact mul_nonneg (mul_nonneg (h0 c p) (Real.log_natCast_nonneg p))
        (log_ratio_nonneg_subtraction hx1 h_x_eq (by exact_mod_cast hp.pos))
  have h_sum_expr : ∑ p ∈ S₁, sh c p * Real.log p *
      (integrated_cutoff_function (x' / p) / x' - integrated_cutoff_function (X / p) / X) ≤
      12 * Real.log 4 * (X - x') / x' := by
    calc ∑ p ∈ S₁, sh c p * Real.log p *
          (integrated_cutoff_function (x' / p) / x' - integrated_cutoff_function (X / p) / X)
        ≤ ∑ p ∈ S₁, Real.log p *
          (integrated_cutoff_function (x' / p) / x' - integrated_cutoff_function (X / p) / X) :=
          Finset.sum_le_sum fun p hp => by
            have hd := log_ratio_nonneg_subtraction x_prime_ge_one h_x_exists_3
              (p := (p : ℝ)) (by exact_mod_cast (hS₁ p hp).pos)
            rw [mul_assoc]
            exact mul_le_of_le_one_left (mul_nonneg (Real.log_natCast_nonneg p) hd) (h_shift_bound_6 c p)
      _ = ∫ v in Set.Ioi (Real.log x'),
          (weighted_exponential_kernel (Real.log x') v - weighted_exponential_kernel (Real.log X) v) * log_sum_with_hinge S₁ v :=
          sum_log_ratio_equals_integral_difference (fun p hp => (hS₁ p hp).pos) x_prime_ge_one h_x_exists_3
      _ ≤ 12 * Real.log 4 * (X - x') / x' :=
          integral_bound_additive_combinatorics_sieve x_prime_ge_one h_x_exists_3 (nonneg_additive_combinatorics_sieve_7 S₁)
            fun v => (le_exp_bound_additive_combinatorics_sieve hS₁ v).trans (f_exp_le_log4_exp v)
  have eps_bound_sum : x⁻¹ ≤ ε := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have valuation_product_bound : 12 * Real.log 4 * X / Z ≤ 12 * Real.log 4 * ε := by
    have hXZ : X ≤ ε * Z := by
      calc X = x⁻¹ * (X * x) := by field_simp
        _ ≤ x⁻¹ * X ^ 2 := by
            gcongr
            nlinarith
        _ ≤ ε * Z := mul_le_mul eps_bound_sum one_point_weighted_sum_probabilistic_independence_bounds (sq_nonneg _) hε0
    rw [mul_div_assoc]
    gcongr
    rw [div_le_iff₀ (by linarith)]
    exact hXZ
  have weight_product_bound : 12 * Real.log 4 * (X - x') / x' ≤ 24 * Real.log 4 * ε := by
    rw [div_le_iff₀ h_log_height_nonneg]
    have h2 : X - x' ≤ 2 * ε * x' := by nlinarith
    nlinarith
  have mv_poly_bounded : (C + 36 * Real.log 4) * ε = C * ε + 36 * Real.log 4 * ε := by ring
  linarith

end additive_combinatorics_sieve
