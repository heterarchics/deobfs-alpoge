module
public import Proofs.galois_valuation_product
public import Proofs.weighted_integral_bounds
public import Proofs.energy_decomposition_bound_2
public import Proofs.zmod_lift_equidistribution

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace additive_combinatorics_sieve.Field.field_galois_approximation.norm_triangle_and_sieve_bound
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem norm_foldr_sum_triangle (w : main_construction_data_additive_combinatorics_sieve L) {σ : Type} (u : σ → w.W.M.F) (l : List σ) :
    p_adic_norm_formula ((l.map u).foldr (· ⊞₂ ·) 0) ≤ (l.map fun i => p_adic_norm_formula (u i)).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (entropy_decomposition_determinant.probabilistic_independence_bounds.weight_data_structure_analytic_structural_axioms.add_subadditive_norm _ _).trans (add_le_add le_rfl ih)

theorem norm_finset_sum_triangle (w : main_construction_data_additive_combinatorics_sieve L) {σ : Type} (s : Finset σ) (u : σ → w.W.M.F) :
    p_adic_norm_formula (span_of_finset_pairwise s u) ≤ ∑ i ∈ s, p_adic_norm_formula (u i) := by
  unfold span_of_finset_pairwise
  refine (norm_foldr_sum_triangle w u s.toList).trans (le_of_eq ?_)
  exact Finset.sum_map_toList s fun i => p_adic_norm_formula (u i)

theorem large_sieve_main_bound_norm_triangle_and_sieve_bound (w : main_construction_data_additive_combinatorics_sieve L) {sc : sieve_parameter_context} {q : ℕ} [NeZero q] {a : (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    (J : w.valuation_lifting sc q a) (ha : ∀ τ', a τ' = 0) {X : saturation_set → uniform_ball w.D q} (hX : proper_analytic_action_data X) {Γ : Type} [Fintype Γ]
    (Z : saturation_set → Γ) (one_point_weighted_sum_probabilistic_independence_bounds : Loc Z) (hcard : Real.log (Fintype.card Γ) ≤ sc.T) (he : sc.e ≤ (sc.T ^ 8)⁻¹)
    (hd : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ≤ sc.T) :
    fin_sum_inclusion (w.product_over_galois_family J X) (gamma_condition w.W Z) ≤ 1 / sc.T := by
  have h_sc_lower_bound : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have h_t_pos_2 : 0 < sc.T := by linarith
  have he0 : 0 ≤ sc.e := sc.chain_edge_lengths_positive.le
  have left_kernel_of_one_minus_eps : ∀ τ', p_adic_norm_formula ((J τ').Y X) ≤ √(100 * sc.e * sc.T) := by
    intro τ'
    have hg := main_construction_data_additive_combinatorics_sieve.field_sieve_data.squared_norm_approx_error_bound w (J τ') hX
    have h_val_bound_10 : weighted_integral_sum_additive_combinatorics_sieve sc.n (a τ') (a τ') = 0 := by rw [ha τ']; simp [weighted_integral_sum_additive_combinatorics_sieve]
    rw [h_val_bound_10, sub_zero] at hg
    rw [← Real.sqrt_sq (norm_nonneg_normed_cone_structure_3 ((J τ').Y X))]
    exact Real.sqrt_le_sqrt (le_trans (le_abs_self _) hg)
  have hM : p_adic_norm_formula (w.product_over_galois_family J X) ≤ sc.T * √(100 * sc.e * sc.T) := by
    unfold main_construction_data_additive_combinatorics_sieve.product_over_galois_family
    refine (norm_finset_sum_triangle w _ _).trans ?_
    refine (Finset.sum_le_sum fun τ' _ => left_kernel_of_one_minus_eps τ').trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hd (Real.sqrt_nonneg _)
  have hF : p_adic_norm_formula (gamma_condition w.W Z) ≤ √sc.T := by
    rw [← Real.sqrt_sq (norm_nonneg_normed_cone_structure_3 (gamma_condition w.W Z)), norm_sq_W_eq_H one_point_weighted_sum_probabilistic_independence_bounds]
    exact Real.sqrt_le_sqrt ((additive_combinatorics_sieve.entropy_upper_bound_log_card one_point_weighted_sum_probabilistic_independence_bounds).trans hcard)
  have h_ramification_tower : sc.e * sc.T ^ 8 ≤ 1 := by
    have := mul_le_mul_of_nonneg_right he (by positivity : (0 : ℝ) ≤ sc.T ^ 8)
    rwa [inv_mul_cancel₀ (by positivity)] at this
  have iterated_tower_bounds_3 : (100 : ℝ) ≤ sc.T ^ 2 := by nlinarith
  have key : 100 * sc.e * sc.T * sc.T ≤ (1 / sc.T ^ 2) ^ 2 := by
    rw [div_pow, one_pow, ← pow_mul, le_div_iff₀ (by positivity)]
    calc 100 * sc.e * sc.T * sc.T * sc.T ^ (2 * 2) = 100 * (sc.e * sc.T ^ 6) := by ring
      _ ≤ sc.T ^ 2 * (sc.e * sc.T ^ 6) := mul_le_mul_of_nonneg_right iterated_tower_bounds_3 (by positivity)
      _ = sc.e * sc.T ^ 8 := by ring
      _ ≤ 1 := h_ramification_tower
  have hs : √(100 * sc.e * sc.T) * √sc.T ≤ 1 / sc.T ^ 2 := by
    rw [← Real.sqrt_mul (by positivity)]
    calc √(100 * sc.e * sc.T * sc.T) ≤ √((1 / sc.T ^ 2) ^ 2) := Real.sqrt_le_sqrt key
      _ = 1 / sc.T ^ 2 := Real.sqrt_sq (by positivity)
  calc fin_sum_inclusion (w.product_over_galois_family J X) (gamma_condition w.W Z) ≤ |fin_sum_inclusion (w.product_over_galois_family J X) (gamma_condition w.W Z)| := le_abs_self _
    _ ≤ p_adic_norm_formula (w.product_over_galois_family J X) * p_adic_norm_formula (gamma_condition w.W Z) := inner_le_norm_mul_norm_normed_cone_structure_3 _ _
    _ ≤ (sc.T * √(100 * sc.e * sc.T)) * √sc.T :=
        mul_le_mul hM hF (norm_nonneg_normed_cone_structure_3 _) (by positivity)
    _ = sc.T * (√(100 * sc.e * sc.T) * √sc.T) := by ring
    _ ≤ sc.T * (1 / sc.T ^ 2) := mul_le_mul_of_nonneg_left hs h_t_pos_2.le
    _ = 1 / sc.T := by field_simp

end additive_combinatorics_sieve.Field.field_galois_approximation.norm_triangle_and_sieve_bound
