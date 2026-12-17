module

public import Proofs.lwe_rounding_error
public import Proofs.empty_placeholder
public import Proofs.shear_matrix_equidistribution
public import Proofs.bilinear_form_lower_bound
public import Proofs.independence_norm_bounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.zmod_equidistribution_main

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ}
  [∀ α, NeZero (q α)] {p : σ → ℕ → ℝ → ℝ≥0} {lo U δ : ℝ}

theorem lower_bound_inner_product (hT : sieve_condition sc) (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {g : σ → ℕ → ℝ → ℝ≥0} {height_cardinality_instances : ℝ} (h_sc_reaches : 1 ≤ height_cardinality_instances) (h_le_t_6 : height_cardinality_instances ≤ sc.T ^ (1 / 1000 : ℝ))
    (hgp : ∀ α, weighted_integral_sum_additive_combinatorics_sieve sc.n (p α) (p α) ≤ height_cardinality_instances ^ 2) (hgg : ∀ α, weighted_integral_sum_additive_combinatorics_sieve sc.n (g α) (g α) ≤ height_cardinality_instances ^ 2)
    (y : approximation_data_field_sieve_construction w (∀ α, ZMod (q α))) (h : lwe_rounding_error_bound sc p y lo U δ)
    (hy : ∀ X : product_finite_type → ∀ α, ZMod (q α), uniform_random_variable X → norm_from_origin (y.Y X) ≤ sc.T ^ (1 / 2 : ℝ))
    {Q : σ → ℕ} [∀ α, NeZero (Q α)] (hQ : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α)
    (hQl : ∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U) (pair_second_component : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (h_approx_cond_17 : ∀ α, w.field_sieve_data sc (Q α) (p α)) (approx_cond_one_point : ∀ α, w.field_sieve_data sc (Q α) (g α))
    {ζ : ∀ α, structure_with_cell_distance_bound w sc (q α) (g α)} (hζ : ∀ α, approximation_structure_zmod_equidistribution_main (ζ α)) {X : product_finite_type → ∀ α, ZMod (q α)} (hX : uniform_random_variable X) :
    ∑ α, weighted_integral_sum_additive_combinatorics_sieve sc.n (p α) (g α) - 10 * (δ + sieve_decay_level3 sc) * Fintype.card σ * height_cardinality_instances ≤
      inner_product_form (y.Y X) ((approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ α).toapproximation_data_field_sieve_construction).Y X) := by
  classical
  have hle := h Q hQ hQl h_approx_cond_17
  have key := main_bilinear_form_lower_bound hT hσ h_sc_reaches h_le_t_6 hgp hgg h_approx_cond_17 y hy hle hQ pair_second_component approx_cond_one_point hζ hX
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have he : sieve_decay_power sc 1 ≤ sieve_decay_level3 sc := by
    unfold sieve_decay_level3 sieve_decay_power
    exact Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
  have hc0 : 0 ≤ sieve_decay_level3 sc := by
    unfold sieve_decay_level3 sieve_decay_power
    exact Real.rpow_nonneg (by linarith) _
  have coroot_commutes_with_other_e : sieve_decay_power sc 1 ≤ 10 * sieve_decay_level3 sc * height_cardinality_instances := by nlinarith
  have hcard : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
  have h2 : sieve_decay_power sc 1 * Fintype.card σ ≤ 10 * sieve_decay_level3 sc * height_cardinality_instances * Fintype.card σ :=
    mul_le_mul_of_nonneg_right coroot_commutes_with_other_e hcard
  nlinarith

theorem upper_bound_deviation (hT : sieve_condition sc) (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {height_cardinality_instances : ℝ} (h_sc_reaches : 1 ≤ height_cardinality_instances) (h_le_t_6 : height_cardinality_instances ≤ sc.T ^ (1 / 1000 : ℝ))
    (hgp : ∀ α, weighted_integral_sum_additive_combinatorics_sieve sc.n (p α) (p α) ≤ height_cardinality_instances ^ 2)
    (y : approximation_data_field_sieve_construction w (∀ α, ZMod (q α))) (h : lwe_rounding_error_bound sc p y lo U δ)
    (hy : ∀ X : product_finite_type → ∀ α, ZMod (q α), uniform_random_variable X → norm_from_origin (y.Y X) ≤ sc.T ^ (1 / 2 : ℝ)) {e₀ : ℝ} (he₀ : 0 ≤ e₀) (h_ineq_10 : e₀ ≤ sc.T ^ (1 / 4 : ℝ))
    (hn : ∀ X : product_finite_type → ∀ α, ZMod (q α), uniform_random_variable X →
      norm_from_origin (y.Y X) ≤ √(∑ α, weighted_integral_sum_additive_combinatorics_sieve sc.n (p α) (p α)) + e₀)
    {Q : σ → ℕ} [∀ α, NeZero (Q α)] (hQ : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α)
    (hQl : ∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U) (pair_second_component : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (h_approx_cond_17 : ∀ α, w.field_sieve_data sc (Q α) (p α)) {ζ : ∀ α, structure_with_cell_distance_bound w sc (q α) (p α)} (hζ : ∀ α, approximation_structure_zmod_equidistribution_main (ζ α)) :
    corner_distance_structure y (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ α).toapproximation_data_field_sieve_construction)
      √(2 * e₀ * √(∑ α, weighted_integral_sum_additive_combinatorics_sieve sc.n (p α) (p α)) + e₀ ^ 2 + Fintype.card σ / sc.T +
        20 * (δ + sieve_decay_level3 sc) * Fintype.card σ * height_cardinality_instances) := by
  classical
  intro X hX
  have hip := lower_bound_inner_product hT hσ h_sc_reaches h_le_t_6 hgp hgp y h hy hQ hQl pair_second_component h_approx_cond_17 h_approx_cond_17 hζ hX
  have h_analytic_at_2 := (indep_pi_iff (E := fun α ω => X ω α)).1 hX
  have mZ : ∀ α, (ζ α).Y (fun o => X o α) ∈ zero_valued_set w.A (fun o => X o α) :=
    fun α => ⟨(ζ α).fix _ (h_analytic_at_2.1 α), (ζ α).mean _ (h_analytic_at_2.1 α)⟩
  have P : norm_from_origin ((approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ α).toapproximation_data_field_sieve_construction).Y X) ^ 2 =
      ∑ α, norm_from_origin ((ζ α).Y fun o => X o α) ^ 2 := by
    rw [← norm_sq_eq_sq_norm]
    simp only [← norm_sq_eq_sq_norm]
    exact independence_norm_misc.prod_sum_2 h_analytic_at_2.2 mZ mZ
  have reindex_valuation : ∀ α, norm_from_origin ((ζ α).Y fun o => X o α) ^ 2 ≤ weighted_integral_sum_additive_combinatorics_sieve sc.n (p α) (p α) + 1 / sc.T :=
    fun α => by linarith [(abs_le.1 ((hζ α).sq_norm_eq_integral_sq _ (h_analytic_at_2.1 α))).2]
  have hsum : norm_from_origin ((approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ α).toapproximation_data_field_sieve_construction).Y X) ^ 2 ≤
      ∑ α, weighted_integral_sum_additive_combinatorics_sieve sc.n (p α) (p α) + Fintype.card σ / sc.T := by
    rw [P]
    refine (Finset.sum_le_sum fun α _ => reindex_valuation α).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  have h_min_spec : 0 ≤ ∑ α, weighted_integral_sum_additive_combinatorics_sieve sc.n (p α) (p α) := by
    refine Finset.sum_nonneg fun α _ => Finset.sum_nonneg fun m _ => ?_
    refine MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun μ hμ => ?_
    exact div_nonneg (mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)) (le_of_lt hμ)
  set G := ∑ α, weighted_integral_sum_additive_combinatorics_sieve sc.n (p α) (p α) with hG
  have hs : √G ^ 2 = G := Real.sq_sqrt h_min_spec
  have hs0 : 0 ≤ √G := Real.sqrt_nonneg G
  have hny := hn X hX
  have hy0 := norm_nonneg_normed_cone_structure_3 (y.Y X)
  have norm_sq_bound_8 : norm_from_origin (y.Y X) ^ 2 ≤ G + 2 * e₀ * √G + e₀ ^ 2 := by nlinarith
  have hd := dist_sq_expansion_normed_cone_structure (y.Y X) ((approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ α).toapproximation_data_field_sieve_construction).Y X)
  have modular_difference_expression_derivative : dist (y.Y X) ((approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ α).toapproximation_data_field_sieve_construction).Y X) ^ 2 ≤
      2 * e₀ * √G + e₀ ^ 2 + Fintype.card σ / sc.T +
        20 * (δ + sieve_decay_level3 sc) * Fintype.card σ * height_cardinality_instances := by
    rw [hd]
    linarith
  exact (le_abs_self _).trans (Real.abs_le_sqrt modular_difference_expression_derivative)

end spectral_character_approximation.zmod_equidistribution_main
