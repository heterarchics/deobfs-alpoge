module

public import Proofs.spectral_approximation_main
public import Proofs.equidistribution_approximation_bounds
import Proofs.independent_family_props

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.equidistribution_approximation_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field spectral_character_approximation.main_structure_spectral_character_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem product_metric_lipschitz_equidistribution_approximation_bounds {X : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] {ι : Type}
    (s : Finset ι) (u v : ι → X) : dist (span_of_finset_pairwise s u) (span_of_finset_pairwise s v) ≤ ∑ i ∈ s, dist (u i) (v i) := by
  unfold span_of_finset_pairwise
  rw [← Finset.sum_map_toList]
  induction s.toList with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (op_lipschitz _ _ _ _).trans (add_le_add le_rfl ih)

theorem stability_under_perturbation : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ {ν : Type} [Fintype ν] [DecidableEq ν] (m r : ℕ) (a : ν → bounded_measurable_function L) (q q' : ν → ℕ)
      [∀ i, NeZero (q i)] [∀ i, NeZero (q' i)] (X : ∀ i, product_finite_type → vec_mod_q E.w.D (q i))
      (X' : ∀ i, product_finite_type → vec_mod_q E.w.D (q' i)), (Fintype.card ν : ℝ) ≤ E.Z ^ κ →
      (∀ i, E.parameter_size_constraints_complexity_degree_bounds m (a i) (q i)) → (∀ i, E.parameter_size_constraints_complexity_degree_bounds m (a i) (q' i)) → (∀ i, E.closeness_condition m r (E.Z ^ k')⁻¹ (a i)) →
      (∀ i, E.good_norm_condition m r (q i)) → (∀ i, E.good_norm_condition m r (q' i)) → E.family_independence X → E.family_independence X' →
      (∀ i, probability_x (fun o => E.lift_to_power r (X i) o ≠ E.lift_to_power r (X' i) o) ≤ E.sc.τ / 8) →
      dist (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 a q X)) (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 a q' X')) ≤ (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c₀, hc₀⟩ := approximation_of_sum_by_average (L := L) κ (k + 2)
  refine ⟨κ + k + 2, c₀, ?_⟩
  intro E hE ν _ _ m r a q q' _ _ X X' hν h_good_regime param_size_bound chi_exists depth_bound_hypothesis h_left_kernel_5 left_kernel_of_one_minus_eps hJ' hpr
  have norm_sum_pos : 0 < E.Z := lt_of_lt_of_le (by norm_num) E.lower_bound_z
  have h1 := hc₀ E hE m a q X hν h_good_regime left_kernel_of_one_minus_eps
  have h2 := hc₀ E hE m a q' X' hν param_size_bound hJ'
  have hU : ∀ i, uniform_random_variable (X i) := ((entropy_decomposition_determinant.probabilistic_independence_bounds.indep_pi_iff (E := X)).mp left_kernel_of_one_minus_eps).1
  have hU' : ∀ i, uniform_random_variable (X' i) := ((entropy_decomposition_determinant.probabilistic_independence_bounds.indep_pi_iff (E := X')).mp hJ').1
  have hmid : dist (span_of_finset_pairwise Finset.univ fun i => E.eval_S (a i) (q i) (X i))
      (span_of_finset_pairwise Finset.univ fun i => E.eval_S (a i) (q' i) (X' i)) ≤
        (Fintype.card ν : ℝ) * (E.Z ^ (κ + k + 2))⁻¹ := by
    refine (product_metric_lipschitz_equidistribution_approximation_bounds _ _ _).trans ?_
    calc ∑ i, dist (E.eval_S (a i) (q i) (X i)) (E.eval_S (a i) (q' i) (X' i))
        ≤ ∑ _i : ν, (E.Z ^ (κ + k + 2))⁻¹ :=
          Finset.sum_le_sum fun i _ =>
            chi_exists i (q i) (q' i) (X i) (X' i) (depth_bound_hypothesis i) (h_left_kernel_5 i) (hU i) (hU' i) (hpr i)
      _ = (Fintype.card ν : ℝ) * (E.Z ^ (κ + k + 2))⁻¹ := by simp
  set t : ℝ := (E.Z ^ k)⁻¹ with ht
  have height_of_finite_family_nonneg : 0 ≤ t := by positivity
  have transfer_prop_a : (E.Z ^ (k + 2))⁻¹ = t * (E.Z ^ 2)⁻¹ := by rw [ht, pow_add, mul_inv]
  have degree_le_x : (E.Z ^ (κ + k + 2))⁻¹ = (E.Z ^ κ)⁻¹ * (E.Z ^ (k + 2))⁻¹ := by
    rw [show κ + k + 2 = κ + (k + 2) by ring, pow_add, mul_inv]
  have hcard : (Fintype.card ν : ℝ) * (E.Z ^ κ)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv]
    exact (div_le_one (pow_pos norm_sum_pos κ)).mpr hν
  have h_dist_bound_23 : (Fintype.card ν : ℝ) * (E.Z ^ (κ + k + 2))⁻¹ ≤ (E.Z ^ (k + 2))⁻¹ := by
    rw [degree_le_x, ← mul_assoc]
    calc (Fintype.card ν : ℝ) * (E.Z ^ κ)⁻¹ * (E.Z ^ (k + 2))⁻¹ ≤ 1 * (E.Z ^ (k + 2))⁻¹ :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = (E.Z ^ (k + 2))⁻¹ := one_mul _
  have hZ2 : 3 * (E.Z ^ 2)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (by positivity)]
    nlinarith [E.lower_bound_z]
  have key : 3 * (E.Z ^ (k + 2))⁻¹ ≤ t := by
    rw [transfer_prop_a]
    calc 3 * (t * (E.Z ^ 2)⁻¹) = t * (3 * (E.Z ^ 2)⁻¹) := by ring
      _ ≤ t * 1 := mul_le_mul_of_nonneg_left hZ2 height_of_finite_family_nonneg
      _ = t := mul_one t
  rw [dist_comm] at h2
  calc dist (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 a q X)) (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 a q' X'))
      ≤ dist (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 a q X)) (span_of_finset_pairwise Finset.univ fun i => E.eval_S (a i) (q i) (X i)) +
          dist (span_of_finset_pairwise Finset.univ fun i => E.eval_S (a i) (q i) (X i))
            (span_of_finset_pairwise Finset.univ fun i => E.eval_S (a i) (q' i) (X' i)) +
          dist (span_of_finset_pairwise Finset.univ fun i => E.eval_S (a i) (q' i) (X' i)) (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 a q' X')) :=
        dist_triangle4 _ _ _ _
    _ ≤ (E.Z ^ (k + 2))⁻¹ + (E.Z ^ (k + 2))⁻¹ + (E.Z ^ (k + 2))⁻¹ := by
        gcongr
        exact hmid.trans h_dist_bound_23
    _ = 3 * (E.Z ^ (k + 2))⁻¹ := by ring
    _ ≤ t := key

end spectral_character_approximation.equidistribution_approximation_bounds

end
