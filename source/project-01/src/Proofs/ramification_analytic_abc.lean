import Proofs.weighted_approximation_bounds_3
import Proofs.growth_norm_estimates

noncomputable section

open MeasureTheory MvPolynomial Metric Filter Topology bounded_height_framework_2 bounded_height_framework_2.main_multivariable_approximation

namespace ideal_saturation_main_theorems
namespace growth_bounds_and_analytic_estimates
variable {n : ℕ}

theorem lam_ge_1 (ξ : complex_vector_main_multivariable_approximation n) : 1 ≤ 1 + squared_norm_vector ξ := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)
theorem eval_denom_positive (Z : abelian_variety_data n) (a : ℕ) {q : complex_vector_main_multivariable_approximation n × ℂ} (h : q ∈ Z.matrix_factorization_consequence) : 0 < Z.distance_p1X_2L a q.1 :=
  pow_pos (div_pos (norm_pos_iff.2 h.2) (pow_pos (by linarith [lam_ge_1 q.1]) _)) _
theorem sub_2 {Z : abelian_variety_data n} {U U' : Set (complex_vector_main_multivariable_approximation n)} {t : complex_vector_main_multivariable_approximation n → ℂ} (h : Z.valid_local_branch U t) (o : IsOpen U') (s : U' ⊆ U) : Z.valid_local_branch U' t :=
  ⟨o, h.2.1.mono s, fun ξ m => h.2.2 ξ (s m)⟩
theorem triple_span_set (P : MvPolynomial (Fin n) ℂ) : Differentiable ℂ fun ξ : complex_vector_main_multivariable_approximation n => eval ξ P :=
  fun ξ => (AnalyticOnNhd.eval_mvPolynomial P ξ (Set.mem_univ _)).differentiableAt
theorem c_prime_is_valid {Z : abelian_variety_data n} {h : complex_vector_main_multivariable_approximation n × ℂ → ℂ} (a : Z.compatible_with_branches h) (k : ℕ) : Z.compatible_with_branches fun p => eval p.1 Z.field_sum_sq_bound ^ k * h p :=
  fun U t s => ((triple_span_set Z.field_sum_sq_bound).differentiableOn.fun_pow k).fun_mul (a U t s)

theorem height_aeval_T (z : full_assumptions_bundle_extended) (Z : abelian_variety_data n) (a : ℕ) : ∃ e : ℕ, ∀ (h : complex_vector_main_multivariable_approximation n × ℂ → ℂ) (A : ℝ) (j : ℕ), Z.compatible_with_branches h →
    Z.uniform_bounded_integral_estimate a (fun p => A + j * Real.log (1 + squared_norm_vector p.1)) h → ∃ S, ∀ p ∈ Z.matrix_factorization_consequence, ring_hom_from_pq S p = eval p.1 Z.field_sum_sq_bound ^ e * h p := by
  obtain ⟨E, E', p⟩ := z.pointwise n 0 0 a Z (fun _ => Polynomial.C (Z.field_sum_sq_bound ^ 0)) rfl
  obtain ⟨e, g⟩ := z.liouville_growth n Z
  refine ⟨e + E, fun h A j b c => ?_⟩
  obtain ⟨B, hB⟩ := p h _ 0 j A b c fun p _ => by simp
  obtain ⟨S, -, hS⟩ := g _ (c_prime_is_valid b E) ⟨1 + B, j + E', fun p m => by
    have x := hB p m
    have y := one_le_pow₀ (n := j + E') (lam_ge_1 p.1)
    rw [pow_zero, mul_one] at x
    nlinarith [sq_nonneg (‖eval p.1 Z.field_sum_sq_bound ^ E * h p‖ - 1), norm_nonneg (eval p.1 Z.field_sum_sq_bound ^ E * h p)]⟩
  exact ⟨S, fun p m => (hS p m).trans (by ring)⟩
end growth_bounds_and_analytic_estimates
open growth_bounds_and_analytic_estimates

theorem abc_to_vanishing_weight_divisibility : full_assumptions_bundle_extended → weighted_log_integral_bound → vanishing_weight_divisibility := fun z sg n c Z W π B ad lp subring_of_pairs => by
  obtain ⟨a, l, h, B₁, hh, ⟨q₀, m₀, ne⟩, ms⟩ := sg n (2 * n + 1) Z W ad
  obtain ⟨e, weight_sum_equals_fderiv_ratio⟩ := height_aeval_T z Z a
  obtain ⟨B', d, symmetry_condition, hd⟩ := function_growth_bounds Z.field_sum_sq_bound
  have mollified_bound := fun q (m : q ∈ Z.matrix_factorization_consequence) => bound' (Nat.succ_ne_zero (2 * n)) (ad.1 q m)
    (bound (2 * n + 1) (lam_ge_1 q.1) symmetry_condition (hd q.1) (subring_of_pairs q m))
  have K0 : 0 < ((|B| + B' ^ c) * B' ^ c) ^ (2 * n + 1) := by positivity
  generalize ((|B| + B' ^ c) * B' ^ c) ^ (2 * n + 1) = K at mollified_bound K0
  generalize (c + d * c + d * c) * (2 * n + 1) = k at mollified_bound
  generalize c * (2 * n + 1) = b at mollified_bound
  obtain ⟨S, hS⟩ := weight_sum_equals_fderiv_ratio _ (Real.log K) (k + l) (c_prime_is_valid hh b) ⟨B₁, fun U t s => le_trans (setLIntegral_mono' s.1.measurableSet fun ξ m => ENNReal.ofReal_le_ofReal
    (action_2 (eval_denom_positive Z a (s.2.2 ξ m)).le (lt_max_of_lt_right one_pos) (one_pos.trans_le (lam_ge_1 ξ)) K0 (mollified_bound _ (s.2.2 ξ m)).1)) (ms 1 one_pos U t s)⟩
  refine ⟨S, ⟨q₀, m₀, (hS _ m₀).trans_ne (mul_ne_zero (pow_ne_zero _ m₀.2) (mul_ne_zero (pow_ne_zero _ m₀.2) ne))⟩, fun q m w => ?_, fun hπ pos => ?_⟩
  · obtain ⟨a', ha⟩ := (z.analytic_solution_set n 0 0 Z Fin.elim0).2.2.exists
    obtain ⟨-, -, t, s, e', -⟩ := ha q m
    obtain ⟨y, _⟩ := q
    obtain rfl : t y = _ := e'
    have product_triple_homomorphism := eval_denom_positive Z a' m
    obtain ⟨C, hC⟩ := lp _ t s y (mem_ball_self product_triple_homomorphism) w
    have cn : Continuous fun ξ : complex_vector_main_multivariable_approximation n => squared_norm_vector ξ := by unfold squared_norm_vector; fun_prop
    have c1 : ContinuousAt (fun ξ => Z.distance_p1X_2L a ξ) y :=
      ((triple_span_set Z.field_sum_sq_bound).continuous.norm.continuousAt.div₀ ((cn.const_add 2).pow a).continuousAt (pow_pos (by linarith [lam_ge_1 y]) _).ne').pow a
    have c2 : ContinuousAt (fun ξ => h (ξ, t ξ)) y := (hh _ t s).continuousOn.continuousAt (ball_mem_nhds y product_triple_homomorphism)
    have matrix_divisibility_implies_subspace_preservation : ContinuousAt (fun ξ : complex_vector_main_multivariable_approximation n => (l : ℝ) * Real.log (1 + squared_norm_vector ξ)) y :=
      ((cn.const_add 1).continuousAt.log (one_pos.trans_le (lam_ge_1 y)).ne').const_mul _
    have four_element_fin_vector : ContinuousAt (fun ξ => Z.distance_p1X_2L a ξ * ‖h (ξ, t ξ)‖ ^ 2) y := c1.mul (c2.norm.pow 2)
    have g_at_base : 0 < Z.distance_p1X_2L a y := eval_denom_positive (q := (y, t y)) Z a m
    have : h (y, t y) = 0 := by
      by_contra ne
      have pair_zero_eq_eq : 0 < Z.distance_p1X_2L a y * ‖h (y, t y)‖ ^ 2 := mul_pos g_at_base (pow_pos (norm_pos_iff.2 ne) 2)
      refine scaled_map (B := B₁) (W := fun ξ => W (ξ, t ξ)) product_triple_homomorphism four_element_fin_vector matrix_divisibility_implies_subspace_preservation pair_zero_eq_eq hC fun r hr ε ε0 => ?_
      exact ms ε ε0 (ball y r) t (sub_2 s isOpen_ball (ball_subset_ball hr))
    rw [hS _ m, this, mul_zero, mul_zero]
  · obtain ⟨S', hS'⟩ := weight_sum_equals_fderiv_ratio (fun p => eval p.1 Z.field_sum_sq_bound ^ b * π p * h p) (Real.log K) (k + l) (fun U t s => (c_prime_is_valid hπ b U t s).fun_mul (hh U t s))
      ⟨B₁, fun U t s => lintegral_level_set_bound (W := fun ξ => W (ξ, t ξ)) (fun ξ m => pos _ (s.2.2 ξ m)) _ fun ε ε0 => by
        have o := (ad.2.2.1 U t s).isOpen_inter_preimage s.1 (isOpen_Ioi (a := ε))
        refine le_trans (setLIntegral_mono' o.measurableSet fun ξ m => ENNReal.ofReal_le_ofReal ?_) (ms ε ε0 _ t (sub_2 s o Set.inter_subset_left))
        refine action_2 (eval_denom_positive Z a (s.2.2 ξ m.1)).le (lt_max_of_lt_right ε0) (one_pos.trans_le (lam_ge_1 ξ)) K0 ?_
        rw [max_eq_left (le_of_lt m.2)]
        exact (mollified_bound _ (s.2.2 ξ m.1)).2⟩
    exact ⟨S', fun q m => by rw [hS' q m, hS q m]; ring⟩

end ideal_saturation_main_theorems
