module
public import Proofs.additive_sieve_approximation
public import Proofs.error_amplification_sieve

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.normed_smul_metric_space

namespace analytic_bounds_and_entropy

theorem cone_ball {n j : ℕ} (hj : j ≤ n) {I : Set ℝ} (hI : MeasurableSet I) :
    decreasing_truncated_sequence_prop n (extract_fin_option j I) := by
  refine ⟨fun m => ?_, ⟨1, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · unfold extract_fin_option
    split_ifs
    · exact measurable_one.indicator hI
    · exact measurable_const
  · unfold extract_fin_option
    split_ifs
    · by_cases h : μ ∈ I <;> simp [Set.indicator, h]
    · simp
  · unfold extract_fin_option
    split_ifs with h1 h2 h2 <;> first | exact le_rfl | omega | exact zero_le _ | simp
  · unfold extract_fin_option
    simp [show ¬ m < j by omega]

theorem beta_exp_monotone_analytic_bounds_and_entropy (g : Parameters) {i i' : ℕ} (h : i < i') :
    g.β * Real.exp ((i + 1) * g.η) ≤ g.β * Real.exp (i' * g.η) := by
  have h1 : ((i : ℝ) + 1) ≤ i' := by exact_mod_cast h
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right h1 g.h_eta_pos_3.le)) g.beta_pos_x.le

theorem sieve_levels_disjoint (g : Parameters) {i i' : ℕ} {μ : ℝ} (h : μ ∈ g.scaled_indicator i) (h' : μ ∈ g.scaled_indicator i') :
    i = i' := by
  by_contra kernel_nonzero
  rcases Nat.lt_or_gt_of_ne kernel_nonzero with hlt | hlt
  · linarith [h.2, h'.1, beta_exp_monotone_analytic_bounds_and_entropy g hlt]
  · linarith [h.1, h'.2, beta_exp_monotone_analytic_bounds_and_entropy g hlt]

theorem sum_range_ite_eq_min_sub (b : ℕ → ℝ) (m : ℕ) : ∀ n, ∑ j ∈ Finset.range n,
    (if m < j + 1 then b j - b (j + 1) else 0) = b (min m n) - b n
  | 0 => by simp
  | n + 1 => by
    rw [Finset.sum_range_succ, sum_range_ite_eq_min_sub b m n]
    by_cases h : m < n + 1
    · simp only [h, ↓reduceIte]
      rw [min_eq_left (by omega), min_eq_left (by omega)]; ring
    · simp only [h, ↓reduceIte]
      rw [min_eq_right (by omega), min_eq_right (by omega)]; ring

theorem N_bounds {T : ℝ} {n K N : ℕ} (hT : 100 ≤ T) (hn : (n : ℝ) ≤ T) (hK : (K : ℝ) ≤ T)
    (hN : N = n * K + 1) : (1 : ℝ) ≤ N ∧ (N : ℝ) ≤ 2 * T ^ 2 := by
  have term_hjesdr : (N : ℝ) = n * K + 1 := by rw [hN]; push_cast; ring
  have h_norm_lower : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have h0K : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  rw [term_hjesdr]
  constructor
  · nlinarith [mul_nonneg h_norm_lower h0K]
  · nlinarith [mul_le_mul hn hK h0K (by linarith)]

theorem log_bound_analytic_bounds_and_entropy {T S : ℝ} {d c₁ : ℕ} (hT : 100 ≤ T) (hS1 : 1 ≤ S) (hS2 : S ≤ T ^ (d + 3)) :
    0 ≤ Real.log (2 * S * T ^ (c₁ + 4)) ∧ Real.log (2 * S * T ^ (c₁ + 4)) ≤ T ^ (d + c₁ + 8) := by
  have analytic_approx_3 : (1 : ℝ) ≤ T := by linarith
  have h1 : (1 : ℝ) ≤ T ^ (c₁ + 4) := one_le_pow₀ analytic_approx_3
  have integral_valued_implies_bounded_denominator : 1 ≤ 2 * S * T ^ (c₁ + 4) := by nlinarith
  refine ⟨Real.log_nonneg integral_valued_implies_bounded_denominator, ?_⟩
  calc Real.log (2 * S * T ^ (c₁ + 4)) ≤ 2 * S * T ^ (c₁ + 4) :=
        (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    _ ≤ 2 * T ^ (d + 3) * T ^ (c₁ + 4) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = 2 * T ^ (d + c₁ + 7) := by ring
    _ ≤ T * T ^ (d + c₁ + 7) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = T ^ (d + c₁ + 8) := by ring

theorem combined_expression_bound_analytic_bounds_and_entropy {T β N S L : ℝ} {d c₁ : ℕ} (hT : 100 ≤ T) (one_le_exp_beta : 1 ≤ β) (valuation_bound_submodule_2 : 0 ≤ N) (hN2 : N ≤ 2 * T ^ 2)
    (hs_nonneg : 0 ≤ S) (hS2 : S ≤ T ^ (d + 3)) (l_pos : 0 ≤ L) (hL : L ≤ T ^ (d + c₁ + 8)) :
    0 ≤ N * (β * T * T ^ d) + 2000 * N * S * L ∧
      N * (β * T * T ^ d) + 2000 * N * S * L ≤ β * T ^ (2 * d + c₁ + 16) := by
  have valuation_subring_integral : (0 : ℝ) < T := by linarith
  have analytic_approx_3 : (1 : ℝ) ≤ T := by linarith
  have beta_ne_zero : (0 : ℝ) < β := by linarith
  have mono : ∀ a b : ℕ, a ≤ b → T ^ a ≤ T ^ b := fun a b h => pow_le_pow_right₀ analytic_approx_3 h
  have one_le_h : N * (β * T * T ^ d) ≤ β * T ^ (2 * d + c₁ + 15) := by
    calc N * (β * T * T ^ d) ≤ (2 * T ^ 2) * (β * T * T ^ d) :=
          mul_le_mul_of_nonneg_right hN2 (by positivity)
      _ = β * (2 * T ^ (d + 3)) := by ring
      _ ≤ β * (T * T ^ (d + 3)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) beta_ne_zero.le
      _ = β * T ^ (d + 4) := by ring
      _ ≤ β * T ^ (2 * d + c₁ + 15) := mul_le_mul_of_nonneg_left (mono _ _ (by omega)) beta_ne_zero.le
  have h_coeff_vanishes_3 : 2000 * N * S * L ≤ T ^ (2 * d + c₁ + 15) := by
    calc 2000 * N * S * L ≤ 2000 * (2 * T ^ 2) * T ^ (d + 3) * T ^ (d + c₁ + 8) :=
          mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hN2 (by norm_num)) hS2 hs_nonneg (by positivity))
            hL l_pos (by positivity)
      _ = 4000 * T ^ (2 * d + c₁ + 13) := by ring
      _ ≤ T ^ 2 * T ^ (2 * d + c₁ + 13) := mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
      _ = T ^ (2 * d + c₁ + 15) := by ring
  have h3 : T ^ (2 * d + c₁ + 15) ≤ β * T ^ (2 * d + c₁ + 15) := le_mul_of_one_le_left (by positivity) one_le_exp_beta
  refine ⟨by positivity, ?_⟩
  calc N * (β * T * T ^ d) + 2000 * N * S * L ≤ β * T ^ (2 * d + c₁ + 15) * 2 := by linarith
    _ ≤ β * T ^ (2 * d + c₁ + 15) * T := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = β * T ^ (2 * d + c₁ + 16) := by ring

theorem binEntropy_upper_bound {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) :
    Real.binEntropy x ≤ 2 * Real.sqrt x + x := by
  rcases h0.eq_or_lt with h | hx
  · rw [← h]; simp
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  unfold Real.negMulLog
  have hr0 : 0 < Real.sqrt x := Real.sqrt_pos.2 hx
  have hrx : Real.sqrt x ^ 2 = x := Real.sq_sqrt h0
  have hA : -x * Real.log x ≤ 2 * Real.sqrt x := by
    have hl : Real.log x = 2 * Real.log (Real.sqrt x) := by
      conv_lhs => rw [← hrx]
      rw [Real.log_pow]; push_cast; ring
    have linear_le_tower : Real.log (Real.sqrt x)⁻¹ ≤ (Real.sqrt x)⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.2 hr0)
    rw [Real.log_inv] at linear_le_tower
    have hm : Real.sqrt x ^ 2 * (Real.sqrt x)⁻¹ = Real.sqrt x := by field_simp
    have hk := mul_le_mul_of_nonneg_left linear_le_tower (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt x ^ 2)
    have hx' : -x * (2 * Real.log (Real.sqrt x)) = 2 * Real.sqrt x ^ 2 * -Real.log (Real.sqrt x) := by
      rw [hrx]; ring
    rw [hl, hx']
    nlinarith [sq_nonneg (Real.sqrt x)]
  have hB : -(1 - x) * Real.log (1 - x) ≤ x := by
    have h1x : 0 < 1 - x := by linarith
    have inv_ne_top_2 : 1 - x ≠ 0 := h1x.ne'
    have linear_le_tower : Real.log (1 - x)⁻¹ ≤ (1 - x)⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.2 h1x)
    rw [Real.log_inv] at linear_le_tower
    have hk := mul_le_mul_of_nonneg_left linear_le_tower h1x.le
    have e : (1 - x) * ((1 - x)⁻¹ - 1) = x := by
      field_simp
      ring
    nlinarith
  linarith

theorem bound_on_exponential_sum {T τ τ' : ℝ} {c₁ : ℕ} (hT : 100 ≤ T) (h0 : 0 ≤ τ) (hτ : τ ≤ τ')
    (hτ' : τ' = (T ^ (4 * c₁ + 4))⁻¹) : 4 * mutual_info_fano_fintype (τ + τ') T ≤ (T ^ c₁)⁻¹ / 4 := by
  have valuation_subring_integral : 0 < T := by linarith
  set t := T⁻¹ with ht
  have height_of_finite_family_nonneg : 0 < t := inv_pos.2 valuation_subring_integral
  have htT : t * T = 1 := inv_mul_cancel₀ valuation_subring_integral.ne'
  have main_hypothesis_bundle_instance : t ≤ 1 / 100 := by nlinarith
  set s := t ^ c₁ with hs
  have hs0 : 0 < s := pow_pos height_of_finite_family_nonneg _
  have hs1 : s ≤ 1 := pow_le_one₀ height_of_finite_family_nonneg.le (by linarith)
  have h_mul_le_16 : (T ^ c₁)⁻¹ = s := by rw [hs, ht, inv_pow]
  have h_applied_14 : τ' = (s ^ 2 * t ^ 2) ^ 2 := by rw [hτ', ← inv_pow, hs, ht]; ring
  rw [h_mul_le_16]
  set x := τ + τ' with hx
  set u := s ^ 2 * t ^ 2 with hu
  have height_of_pair_u_one : t ^ 2 ≤ 1 / 10000 := by nlinarith
  have hu0 : 0 < u := by positivity
  have h_subset_7 : u ≤ s ^ 2 / 10000 := by
    have := mul_le_mul_of_nonneg_left height_of_pair_u_one (by positivity : (0 : ℝ) ≤ s ^ 2)
    rw [hu]; linarith
  have pfaffian_as_determinant_of_submatrix : s ^ 2 ≤ 1 := pow_le_one₀ hs0.le hs1
  have hu1 : u ≤ 1 / 10000 := by nlinarith
  have tau_nonneg_3 : 0 < τ' := by rw [h_applied_14]; positivity
  have hx0 : 0 ≤ x := by linarith
  have hx2 : x ≤ 2 * u ^ 2 := by linarith
  have matrix_right_inverse : u ^ 2 ≤ u := by nlinarith
  have hx1 : x < 1 := by nlinarith
  have h_binomial_expansion := binEntropy_upper_bound hx0 hx1
  have hsq : Real.sqrt x ≤ 2 * u := by
    rw [show 2 * u = Real.sqrt ((2 * u) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have h_prod_ne_zero : x * T ≤ 2 * s ^ 4 * t ^ 3 := by
    have h1 : x * T ≤ 2 * u ^ 2 * T := mul_le_mul_of_nonneg_right hx2 valuation_subring_integral.le
    have h2 : 2 * u ^ 2 * T = 2 * s ^ 4 * t ^ 3 * (t * T) := by rw [hu]; ring
    rw [h2, htT, mul_one] at h1
    exact h1
  have matrix_left_inverse : s ^ 4 * t ^ 3 ≤ u := by
    have h1 : s ^ 2 * t ≤ 1 := by nlinarith
    have h2 : s ^ 4 * t ^ 3 = u * (s ^ 2 * t) := by rw [hu]; ring
    rw [h2]; nlinarith
  have delta_bound_hypothesis : Real.binEntropy x + x * T ≤ (s / 16) ^ 2 := by
    have h_smul_four_a : (s / 16) ^ 2 = s ^ 2 / 256 := by ring
    rw [h_smul_four_a]; linarith
  have hf : mutual_info_fano_fintype x T ≤ s / 16 := by
    unfold mutual_info_fano_fintype
    rw [show s / 16 = Real.sqrt ((s / 16) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    exact Real.sqrt_le_sqrt delta_bound_hypothesis
  linarith

end analytic_bounds_and_entropy

end additive_combinatorics_sieve
