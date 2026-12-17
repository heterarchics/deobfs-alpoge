module
public import Proofs.cone_max_gaussian_bounds
public import Proofs.cone_relation_decomposition
public import Proofs.cone_measure_decomposition
public import Proofs.cone_measure_decomposition_2
public import Proofs.cone_partition_approx
public import Proofs.cone_entropy_bound
public import Proofs.cone_variance_bounds
public import Proofs.cone_evaluation_bounds
public import Proofs.cone_membership_relations
public import Proofs.constant_function_average
public import Proofs.cone_integral_decompose
public import Proofs.cone_partition_bounds_2
public import Proofs.p_adic_grid_approximation

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve.approximation_error_and_energy_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve.Cone
open additive_combinatorics_sieve.Cone.cone_integral_insert_and_membership additive_combinatorics_sieve.Cone.cone_partition_and_integral_bounds

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : saturation_set → ZMod (p ^ n)}

variable {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} {Δ : Type} {Z : saturation_set → Δ} {y₀ : W.M.F} {v : OnePoint (ZMod p)}
  {L L' : saturation_set → ZMod (p ^ n)}

theorem dist_bound_via_finset_sum {M : finite_strict_complete_distance.{0} (positive_valuation_set p)} {N' : Finset (OnePoint (positive_valuation_set p))} {z z' : OnePoint (positive_valuation_set p) → M.F}
    {h h' η : linear_recurrence_and_polynomial_bounds p M} (H : martingale_type_via_monotone_linear_growth.quadratic_form_optimality_structure N' z h) (H' : martingale_type_via_monotone_linear_growth.quadratic_form_optimality_structure N' z' h') (hη : η.martingale_integrable)
    (hD : p_adic_norm_formula η ^ 2 ≤ martingale_type_via_monotone_linear_growth.filtered_ring_structure_witt_verschiebung_filtration N' z' η) :
    dist η h ≤ √(p_adic_norm_formula h' ^ 2 - p_adic_norm_formula η ^ 2) + ∑ v ∈ N', dist (z v) (z' v) := by
  have hs := H'.eval_mod_p_with_shift hη
  have h1 : dist η h' ≤ √(p_adic_norm_formula h' ^ 2 - p_adic_norm_formula η ^ 2) := Real.le_sqrt_of_sq_le (by linarith)
  have h2 := H.limit_is_lipschitz H'
  calc dist η h ≤ dist η h' + dist h' h := dist_triangle _ _ _
    _ ≤ _ := by rw [dist_comm h' h]; linarith

theorem energy_lower_bound_via_quadratic_form {M : finite_strict_complete_distance.{0} (positive_valuation_set p)} {N' : Finset (OnePoint (positive_valuation_set p))} {z z' : OnePoint (positive_valuation_set p) → M.F}
    {h h' η : linear_recurrence_and_polynomial_bounds p M} (H : martingale_type_via_monotone_linear_growth.quadratic_form_optimality_structure N' z h) (H' : martingale_type_via_monotone_linear_growth.quadratic_form_optimality_structure N' z' h') (hη : η.martingale_integrable) :
    h.digit_weighted_with_piecewise_gamma ≤ η.digit_weighted_with_piecewise_gamma + p_adic_norm_formula η * p_adic_norm_formula h' - p_adic_norm_formula h ^ 2 + (∑ v ∈ N', dist (z v) (z' v)) * p_adic_norm_formula h +
      (∑ v ∈ N', p_adic_norm_formula (z' v)) * dist η h := by
  have heq := H.eq
  have hle := H'.le η hη
  unfold martingale_type_via_monotone_linear_growth.filtered_ring_structure_witt_verschiebung_filtration at heq hle
  have hip : fin_sum_inclusion η h' ≤ p_adic_norm_formula η * p_adic_norm_formula h' := (le_abs_self _).trans (inner_le_norm_mul_norm_normed_cone_structure_3 _ _)
  have hc1 : ∀ v ∈ N', martingale_type_via_monotone_linear_growth.derivation_image v (z v) h ≤
      martingale_type_via_monotone_linear_growth.derivation_image v (z' v) η + dist (z v) (z' v) * p_adic_norm_formula h + p_adic_norm_formula (z' v) * dist η h := by
    intro v _
    have a1 := martingale_type_via_monotone_linear_growth.sup_norm_lipschitz_z h v (z v) (z' v)
    have a2 := martingale_type_via_monotone_linear_growth.eval_lipschitz_bound_evaluation_continuity_lipschitz h η v (z' v)
    rw [dist_comm h η] at a2
    linarith
  have hsum := Finset.sum_le_sum hc1
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul] at hsum
  linarith

theorem pointwise_bound_transfer {M : finite_strict_complete_distance.{0} (positive_valuation_set p)} {N' : Finset (OnePoint (positive_valuation_set p))} {z' : OnePoint (positive_valuation_set p) → M.F}
    {h h' η : linear_recurrence_and_polynomial_bounds p M} (H' : martingale_type_via_monotone_linear_growth.quadratic_form_optimality_structure N' z' h') (hη : η.martingale_integrable) (s : OnePoint (positive_valuation_set p))
    (x : M.F) {A : ℝ} (hA : p_adic_norm_formula η ^ 2 + A ≤ martingale_type_via_monotone_linear_growth.filtered_ring_structure_witt_verschiebung_filtration N' z' η + martingale_type_via_monotone_linear_growth.derivation_image s x η) :
    A - p_adic_norm_formula η * (p_adic_norm_formula h' - p_adic_norm_formula η) - p_adic_norm_formula x * dist η h ≤ martingale_type_via_monotone_linear_growth.derivation_image s x h := by
  have hle := H'.le η hη
  have hip : fin_sum_inclusion η h' ≤ p_adic_norm_formula η * p_adic_norm_formula h' := (le_abs_self _).trans (inner_le_norm_mul_norm_normed_cone_structure_3 _ _)
  have a2 := martingale_type_via_monotone_linear_growth.eval_lipschitz_bound_evaluation_continuity_lipschitz η h s x
  have e : p_adic_norm_formula η * (p_adic_norm_formula h' - p_adic_norm_formula η) = p_adic_norm_formula η * p_adic_norm_formula h' - p_adic_norm_formula η ^ 2 := by ring
  linarith

theorem approximation_error_bound_approximation_error_and_energy_bounds {a₁ a₂ : ℕ → ℝ → ℝ≥0} (_h₁ : decreasing_truncated_sequence_prop n a₁) (_h₂ : decreasing_truncated_sequence_prop n a₂) {δ : ℝ}
    (delta_lower_bound : 0 ≤ δ) (h : ∀ m, ∀ μ ∈ support_interval p, |(a₁ m μ : ℝ) - a₂ m μ| ≤ δ) :
    defect_log p n a₁ a₂ ≤ n * δ ^ 2 * (inverse_measure_on_Ico p).real Set.univ := by
  have := entropy_decomposition_determinant.module_map_teichmuller.orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition.p_adic_measure_is_finite (p := p)
  unfold defect_log
  have log_height_bound_2 : ∀ i ∈ Finset.range n,
      l2_distance_squared p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (a₁ i)) (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (a₂ i)) ≤ δ ^ 2 * (inverse_measure_on_Ico p).real Set.univ := by
    intro i _
    unfold l2_distance_squared
    have hle : ∀ μ, ((additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (a₁ i) μ : ℝ) - additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (a₂ i) μ) ^ 2 ≤ δ ^ 2 := by
      intro μ
      by_cases hμ : μ ∈ support_interval p
      · simp only [additive_combinatorics_sieve.predicate_monotone_in_radius_v2, Set.indicator_of_mem hμ]
        calc ((a₁ i μ : ℝ) - a₂ i μ) ^ 2 = |(a₁ i μ : ℝ) - a₂ i μ| ^ 2 := (sq_abs _).symm
          _ ≤ δ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (h i μ hμ) 2
      · simp only [additive_combinatorics_sieve.predicate_monotone_in_radius_v2, Set.indicator_of_notMem hμ]
        simp only [NNReal.coe_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
        positivity
    calc ∫ μ, ((additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (a₁ i) μ : ℝ) - additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (a₂ i) μ) ^ 2 ∂inverse_measure_on_Ico p ≤ ∫ _μ, δ ^ 2 ∂inverse_measure_on_Ico p :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => sq_nonneg _) (integrable_const _)
            (Filter.Eventually.of_forall hle)
      _ = δ ^ 2 * (inverse_measure_on_Ico p).real Set.univ := by rw [integral_const, smul_eq_mul, mul_comm]
  calc _ ≤ ∑ _i ∈ Finset.range n, δ ^ 2 * (inverse_measure_on_Ico p).real Set.univ := Finset.sum_le_sum log_height_bound_2
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

theorem perturbation_distance_sum_bound {a' c' : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} (ha : ∀ w, decreasing_truncated_sequence_prop n (a w))
    (hc : ∀ w, decreasing_truncated_sequence_prop n (c w)) (ha' : ∀ w, decreasing_truncated_sequence_prop n (a' w)) (hc' : ∀ w, decreasing_truncated_sequence_prop n (c' w))
    (hE : proper_analytic_action_data (pair_height_add E₁ E₂)) {δ : ℝ} (hδ : 0 ≤ δ)
    (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation : ∀ w m, ∀ μ ∈ support_interval p, |(a w m μ : ℝ) - a' w m μ| ≤ δ ∧ |(c w m μ : ℝ) - c' w m μ| ≤ δ) (y : W.M.F) :
    ∑ w ∈ N, dist (cone_construction_cone_evaluation_decomposition_2 S n (a w) (c w) E₁ E₂ w ⊞₂ y) (cone_construction_cone_evaluation_decomposition_2 S n (a' w) (c' w) E₁ E₂ w ⊞₂ y) ≤
      N.card * (√(2 * n * (inverse_measure_on_Ico p).real Set.univ) * δ) := by
  have house_one_le_one_house_function_and_theta_polynomials : ∀ w ∈ N, dist (cone_construction_cone_evaluation_decomposition_2 S n (a w) (c w) E₁ E₂ w ⊞₂ y) (cone_construction_cone_evaluation_decomposition_2 S n (a' w) (c' w) E₁ E₂ w ⊞₂ y) ≤
      √(2 * n * (inverse_measure_on_Ico p).real Set.univ) * δ := by
    intro w _
    refine (normed_smul_metric_space.shift_preserves_distance_orthogonal_shift_algebra _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    rw [show √(2 * n * (inverse_measure_on_Ico p).real Set.univ) * δ = √(2 * n * (inverse_measure_on_Ico p).real Set.univ * δ ^ 2) by
      rw [Real.sqrt_mul' _ (sq_nonneg δ), Real.sqrt_sq hδ]]
    apply Real.le_sqrt_of_sq_le
    rw [distance_formula_cone_pair_construction_and_distance S (ha w) (hc w) (ha' w) (hc' w) hE w]
    have h1 := approximation_error_bound_approximation_error_and_energy_bounds (ha w) (ha' w) hδ (fun m μ hμ => (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation w m μ hμ).1)
    have h2 := approximation_error_bound_approximation_error_and_energy_bounds (hc w) (hc' w) hδ (fun m μ hμ => (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation w m μ hμ).2)
    linarith
  calc _ ≤ ∑ _w ∈ N, √(2 * n * (inverse_measure_on_Ico p).real Set.univ) * δ := Finset.sum_le_sum house_one_le_one_house_function_and_theta_polynomials
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

theorem monotone_approx_difference_bound {a' c' : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0}
    (hac : ∀ w m, ∀ μ ∈ support_interval p, c w m μ ≤ a w m μ ∧ a w (m + 1) μ ≤ c w m μ)
    (a_le_c : ∀ w m, ∀ μ ∈ support_interval p, c' w m μ ≤ a' w m μ ∧ a' w (m + 1) μ ≤ c' w m μ) {δ : ℝ}
    (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation : ∀ w m, ∀ μ ∈ support_interval p, |(a w m μ : ℝ) - a' w m μ| ≤ δ ∧ |(c w m μ : ℝ) - c' w m μ| ≤ δ)
    (m : ℕ) {μ : ℝ} (hμ : μ ∈ support_interval p) :
    |(cone_upper_bound N a c m μ : ℝ) - cone_upper_bound N a' c' m μ| ≤ 2 * N.card * δ ∧
      |(cone_lower_bound_cone_evaluation_decomposition_2 N a c m μ : ℝ) - cone_lower_bound_cone_evaluation_decomposition_2 N a' c' m μ| ≤ 2 * N.card * δ := by
  set S := ∑ v ∈ N, (a v m μ + c v m μ) with h_s_def_3
  set S' := ∑ v ∈ N, (a' v m μ + c' v m μ) with filtered_set
  have hS : |(S : ℝ) - S'| ≤ N.card * (2 * δ) := by
    rw [h_s_def_3, filtered_set]
    push_cast
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ v ∈ N, |((a v m μ : ℝ) + c v m μ) - (a' v m μ + c' v m μ)| ≤ ∑ _v ∈ N, 2 * δ := by
          refine Finset.sum_le_sum fun v _ => ?_
          have h1 := (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation v m μ hμ).1
          have h2 := (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation v m μ hμ).2
          calc _ = |((a v m μ : ℝ) - a' v m μ) + ((c v m μ : ℝ) - c' v m μ)| := by ring_nf
            _ ≤ _ := (abs_add_le _ _).trans (by linarith)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hg : |(cone_defect_term N (a - c) m μ : ℝ) - cone_defect_term N (a' - c') m μ| ≤ N.card * (2 * δ) := by
    refine (cone_diff_lipschitz (a - c) (a' - c') m μ).trans ?_
    calc ∑ v ∈ N, |(((a - c) v m μ : ℝ≥0) : ℝ) - ((a' - c') v m μ : ℝ≥0)| ≤ ∑ _v ∈ N, 2 * δ := by
          refine Finset.sum_le_sum fun v _ => ?_
          simp only [Pi.sub_apply]
          rw [NNReal.coe_sub (hac v m μ hμ).1, NNReal.coe_sub (a_le_c v m μ hμ).1]
          have h1 := (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation v m μ hμ).1
          have h2 := (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation v m μ hμ).2
          calc _ = |((a v m μ : ℝ) - a' v m μ) - ((c v m μ : ℝ) - c' v m μ)| := by ring_nf
            _ ≤ _ := (abs_sub _ _).trans (by linarith)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  simp only [cone_upper_bound, cone_lower_bound_cone_evaluation_decomposition_2, additive_combinatorics_sieve.predicate_monotone_in_radius_v2, Set.indicator_of_mem hμ]
  rw [← h_s_def_3, ← filtered_set]
  set g := cone_defect_term N (a - c) m μ
  set g' := cone_defect_term N (a' - c') m μ
  constructor
  · rw [NNReal.coe_div, NNReal.coe_div, NNReal.coe_add, NNReal.coe_add]
    rw [show ((S : ℝ) + g) / ((2 : ℝ≥0) : ℝ) - ((S' : ℝ) + g') / ((2 : ℝ≥0) : ℝ) =
      (((S : ℝ) - S') + ((g : ℝ) - g')) / 2 by push_cast; ring]
    rw [abs_div, abs_two]
    have := abs_add_le ((S : ℝ) - S') ((g : ℝ) - g')
    linarith
  · rw [NNReal.coe_div, NNReal.coe_div, NNReal.coe_sub_def, NNReal.coe_sub_def]
    rw [show max ((S : ℝ) - g) 0 / ((2 : ℝ≥0) : ℝ) - max ((S' : ℝ) - g') 0 / ((2 : ℝ≥0) : ℝ) =
      (max ((S : ℝ) - g) 0 - max ((S' : ℝ) - g') 0) / 2 by push_cast; ring]
    rw [abs_div, abs_two]
    have h1 := abs_max_sub_max_le_abs ((S : ℝ) - g) ((S' : ℝ) - g') 0
    have h2 : |((S : ℝ) - g) - ((S' : ℝ) - g')| ≤ |(S : ℝ) - S'| + |(g : ℝ) - g'| := by
      rw [show ((S : ℝ) - g) - ((S' : ℝ) - g') = ((S : ℝ) - S') - ((g : ℝ) - g') by ring]
      exact abs_sub _ _
    linarith

theorem construction_distance_under_perturbation (hW : prime_interval_and_condition_prop) {a' c' : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0}
    (ha : ∀ w, decreasing_truncated_sequence_prop n (a w)) (hc : ∀ w, decreasing_truncated_sequence_prop n (c w))
    (hac : ∀ w m, ∀ μ ∈ support_interval p, c w m μ ≤ a w m μ ∧ a w (m + 1) μ ≤ c w m μ)
    (ha' : ∀ w, decreasing_truncated_sequence_prop n (a' w)) (hc' : ∀ w, decreasing_truncated_sequence_prop n (c' w))
    (a_le_c : ∀ w m, ∀ μ ∈ support_interval p, c' w m μ ≤ a' w m μ ∧ a' w (m + 1) μ ≤ c' w m μ)
    (hE : proper_analytic_action_data (pair_height_add E₁ E₂)) {δ : ℝ} (hδ : 0 ≤ δ)
    (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation : ∀ w m, ∀ μ ∈ support_interval p, |(a w m μ : ℝ) - a' w m μ| ≤ δ ∧ |(c w m μ : ℝ) - c' w m μ| ≤ δ)
    (s : OnePoint (ZMod p)) :
    dist (cone_construction_cone_evaluation_decomposition_2 S n (cone_upper_bound N a c) (cone_lower_bound_cone_evaluation_decomposition_2 N a c) E₁ E₂ s) (cone_construction_cone_evaluation_decomposition_2 S n (cone_upper_bound N a' c') (cone_lower_bound_cone_evaluation_decomposition_2 N a' c') E₁ E₂ s) ≤
      √(2 * n * (inverse_measure_on_Ico p).real Set.univ) * (2 * N.card * δ) := by
  have hA := cone_upper_sum_in_cone (N := N) hW ha hc hac
  have hC := cone_lower_sum_in_cone (N := N) hW ha hc hac
  have hA' := cone_upper_sum_in_cone (N := N) hW ha' hc' a_le_c
  have hC' := cone_lower_sum_in_cone (N := N) hW ha' hc' a_le_c
  rw [show √(2 * n * (inverse_measure_on_Ico p).real Set.univ) * (2 * N.card * δ) =
      √(2 * n * (inverse_measure_on_Ico p).real Set.univ * (2 * N.card * δ) ^ 2) by
    rw [Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (by positivity)]]
  apply Real.le_sqrt_of_sq_le
  rw [distance_formula_cone_pair_construction_and_distance S hA hC hA' hC' hE s]
  have h1 := approximation_error_bound_approximation_error_and_energy_bounds hA hA' (by positivity) (fun m μ hμ => (monotone_approx_difference_bound hac a_le_c nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation m hμ).1)
  have h2 := approximation_error_bound_approximation_error_and_energy_bounds hC hC' (by positivity) (fun m μ hμ => (monotone_approx_difference_bound hac a_le_c nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation m hμ).2)
  nlinarith

end additive_combinatorics_sieve.approximation_error_and_energy_bounds
