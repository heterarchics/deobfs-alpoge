module

public import Proofs.sieve_hypothesis_bundle
public import Proofs.locality_smoothed_measure
public import Proofs.equidistribution_height_bound
public import Proofs.finite_sum_convex_fubini
public import Proofs.rational_approximation_construction
public import Proofs.valuation_norm_bounds
public import Proofs.additive_combinatorics_sieve_4
public import Proofs.cone_divergence_independence

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.weighted_indicator_approximation

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

private theorem box_index_bound (β : ℝ) (r : ℕ) (l : Fin (ceiling_step_count β r + 1)) : normalized_level_factor β r l ≤ 1 := by
  unfold normalized_level_factor total_step_count
  apply div_le_one_of_le₀ _ (by positivity)
  exact Nat.cast_le.mpr (by omega)

private def scale_j_by_nonneg_real {sc : sieve_parameter_context} {Q : ℕ} [NeZero Q] {a : ℕ → ℝ → ℝ≥0} (J : w.field_sieve_data sc Q a) (c : ℝ≥0)
    (hc : c ≤ 1) : w.field_sieve_data sc Q (fun m μ => c * a m μ) where
  Y X := c • J.Y X
  eqv := (approximation_data_field_sieve_construction.smul c J.toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction).eqv
  mean := (approximation_data_field_sieve_construction.smul c J.toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction).mean
  fix := (approximation_data_field_sieve_construction.smul c J.toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction).fix
  approx X hX := w.scalar_mult_preserves_additive_combinatorics_sieve (J.approx X hX) hc (by linarith [sc.sc_T_lower_bound, sc.t_upper_bound])
  names X hX := by
    have hc' : (c : ℝ) ≤ 1 := by exact_mod_cast hc
    refine prime_weight_structure.weight_exception_sum_bound.mono sc.ω (J.names X hX) le_rfl fun P _ hP E hE => ?_
    rw [matroid_structure_entropy_decomposition_determinant_3.commutes_with_smul, w.scalar_mul_rational_approximation_construction P J.iterative_join c hE.1, normed_smul_metric_space.dist_smul_nnreal]
    exact (mul_le_of_le_one_left dist_nonneg hc').trans (hP E hE)
  iterative_join := J.iterative_join.smul c
  le_one m μ := (mul_le_of_le_one_left (by positivity) hc).trans (J.le_one m μ)
  supp m μ h := J.supp m μ fun h0 => h (by rw [h0, mul_zero])
  hat := J.hat
  log_q_le_t := J.log_q_le_t

private theorem box_congruence_equiv {sc : sieve_parameter_context} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {β : ℝ} {r : ℕ} {Q : ℕ}
    [NeZero Q] {st : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.field_sieve_data sc Q (st α))
    (X : product_finite_type → canonical_submodule_pair.Box fun _ : integral_section_main Φ β r => Q) (hX : uniform_random_variable X) :
    (lift_scaled_box (β := β) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)).Y X =
      (approximation_data_field_sieve_construction.iInf_mem_x fun x : integral_section_main Φ β r =>
        (scale_j_by_nonneg_real (J x.1) (normalized_level_factor β r x.2) (box_index_bound β r x.2)).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction).Y X := by
  classical
  have exponent_bound_2 : ∀ x : integral_section_main Φ β r, uniform_random_variable fun o => X o x := fun x => independent_projection_additive_combinatorics_sieve (X := fun x o => X o x) hX x
  have hind : mutually_independent fun (x : integral_section_main Φ β r) (o : product_finite_type) => X o x := (indep_pi_iff.mp hX).2
  obtain ⟨K, hK, hmem, -⟩ := exists_normed_set_containing_family hind
    (x := fun x : integral_section_main Φ β r => normalized_level_factor β r x.2 • (J x.1).Y fun o => X o x) fun x =>
      ⟨zero_norm_implies_special_property ((scale_j_by_nonneg_real (J x.1) (normalized_level_factor β r x.2) (box_index_bound β r x.2)).mean _ (exponent_bound_2 x)),
        (scale_j_by_nonneg_real (J x.1) (normalized_level_factor β r x.2) (box_index_bound β r x.2)).fix _ (exponent_bound_2 x)⟩
  show span_of_finset_pairwise Finset.univ (fun l => normalized_level_factor β r l • span_of_finset_pairwise Finset.univ fun α => (J α).Y fun o => X o (α, l)) =
    span_of_finset_pairwise Finset.univ fun x : integral_section_main Φ β r => normalized_level_factor β r x.2 • (J x.1).Y fun o => X o x
  rw [finite_sum_fubini hK _ hmem]
  simp only [smul_sum_commute]

theorem product_j_satisfies_bound {sc : sieve_parameter_context} (hT : zmod_equidistribution_main.sieve_condition sc) {Φ : Type} [Fintype Φ] [DecidableEq Φ] {β : ℝ} {r : ℕ}
    {Q : ℕ} [NeZero Q] {st : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.field_sieve_data sc Q (st α))
    (hM : (Fintype.card (integral_section_main Φ β r) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) (pair_second_component : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ))
    {S : ℝ} (hS : Fintype.card (integral_section_main Φ β r) * Real.log Q ≤ S) :
    valuation_ordering_property (lift_scaled_box (β := β) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)) S 8
      (zmod_equidistribution_main.sieve_decay_power sc 1 * Real.sqrt (Fintype.card (integral_section_main Φ β r))) := by
  classical
  have hS' : ∑ _x : integral_section_main Φ β r, Real.log ((fun _ : integral_section_main Φ β r => Q) _x) ≤ S := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; exact hS
  have infimum_related_value := zmod_equidistribution_main.product_equidistribution_bound hT hM (Q := fun _ : integral_section_main Φ β r => Q) (fun _ => pair_second_component)
    (fun x : integral_section_main Φ β r => scale_j_by_nonneg_real (J x.1) (normalized_level_factor β r x.2) (box_index_bound β r x.2)) hS'
  intro X X' hX hX' τ g_nonzero_tau hτ1 hpr
  rw [box_congruence_equiv J X hX, box_congruence_equiv J X' hX']
  exact infimum_related_value X X' hX hX' τ g_nonzero_tau hτ1 hpr

end spectral_character_approximation.main_sieve_estimate.weighted_indicator_approximation
