module

public import Proofs.padic_evaluation_bounds
public import Proofs.coprime_distance_reduction

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space
namespace euclidean_step_telescoping_bounds
open adelic_structure matrix_step_filtration_foundations
variable {A : adelic_structure} (d : entropy_structure A) {k : ℕ} (E : bounded_matrix_family A k) {p : ℤ × ℤ} (ν : geometric_data A) {𝔓 : Fin k → Finset Nat.Primes}

theorem chain_antitone (hc : IsCoprime p.1 p.2) (hp : E.twisted_all_steps_in_complement (int_pair_to_rat_pair p)) (hd : Pairwise fun v w => Disjoint (𝔓 v) (𝔓 w))
    (hν : ∀ v, Disjoint (𝔓 v) ν.supp) (j : ℕ) :
    d.degree_plus_weighted_log ν (E.step_infimum_submodule (j + 1)) - d.degree_plus_weighted_log ν (E.step_infimum_submodule j) + finite_strict_complete_distance.log_cubed_bound (E.step_infimum_submodule j) * ht p - 2 * entropy_bound_m (2 * j + 1) +
      (∑ v, (E.R v - (E.z v).step_mean) * ∑ ℓ ∈ 𝔓 v, padicValInt ℓ (E.u v p) * Real.log ℓ) *
        finite_strict_complete_distance.log_cubed_bound ((E.support_pair (int_pair_to_rat_pair p)).step (E.total_rank_sum - j)) -
      ∑ v, ∑ ℓ ∈ 𝔓 v, Real.log ℓ * A.local_weight_at_prime ℓ ((E.support_pair (int_pair_to_rat_pair p)).step (E.total_rank_sum - j))
        ((A.pl ℓ).scale_selection ((padicValInt ℓ (E.u v p) : ℝ≥0) • E.z v)) -
      d.atom_2 (E.step_infimum_submodule (j + 1)) (pair_to_monomial_matrix p (j + 1)) ≤ d.degree_plus_weighted_log ν ((E.support_pair (int_pair_to_rat_pair p)).step (E.total_rank_sum - j)) := by
  classical
  have atom_2 := d.height_lower_bound_height_and_prime_bounds ν (pair_to_monomial_matrix p (j + 1)) (mass_le_height_of_z_bound _ E.fin (j + 1)) (Finset.univ.biUnion 𝔓)
    ((Finset.disjoint_biUnion_left _ _ _).2 fun v _ => hν v)
  have div := distance_reduction_coprime d ν hc (mass_le_height_of_z_bound _ E.fin j)
  have tau := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => Finset.sum_le_sum fun ℓ (_ : ℓ ∈ 𝔓 v) =>
    mul_le_mul_of_nonneg_left (specific_volume_bound_with_padic_valuation ℓ E d hp v (j + 1)) (Real.log_natCast_nonneg ℓ)
  rw [Finset.sum_biUnion fun v _ w _ h => hd h, euclidean_step_recurrence E hp, euclidean_step_equals_sequence_step E hp] at atom_2
  simp only [euclidean_step_equals_sequence_step E hp, mul_sub (Real.log _), Finset.sum_sub_distrib] at tau
  have main : (∑ v, (E.R v - (E.z v).step_mean) * ∑ ℓ ∈ 𝔓 v, padicValInt ℓ (E.u v p) * Real.log ℓ) *
      finite_strict_complete_distance.log_cubed_bound ((E.support_pair (int_pair_to_rat_pair p)).step (E.total_rank_sum - j)) = ∑ v, ∑ ℓ ∈ 𝔓 v, Real.log ℓ *
        ((E.R v - (E.z v).step_mean) * padicValInt ℓ (E.u v p) * finite_strict_complete_distance.log_cubed_bound ((E.support_pair (int_pair_to_rat_pair p)).step (E.total_rank_sum - j))) := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun ℓ _ => by ring
  linarith

theorem max_coeff_sum_le (hc : IsCoprime p.1 p.2) (hp : E.twisted_all_steps_in_complement (int_pair_to_rat_pair p)) (hd : Pairwise fun v w => Disjoint (𝔓 v) (𝔓 w))
    (hν : ∀ v, Disjoint (𝔓 v) ν.supp) (V : ℕ → ℝ)
    (hV : ∀ j < 2 * E.total_rank_sum, d.atom_2 (E.step_infimum_submodule (j + 1)) (pair_to_monomial_matrix p (j + 1)) ≤
      j * ht p * finite_strict_complete_distance.log_cubed_bound ((E.support_pair (int_pair_to_rat_pair p)).step (E.total_rank_sum - j)) + V j + 3 * entropy_bound_m (4 * E.total_rank_sum + 1)) :
    d.degree_plus_weighted_log ν (E.step_infimum_submodule (2 * E.total_rank_sum)) + ht p * (norm_from_origin (E.support_pair (int_pair_to_rat_pair p)) ^ 2 - E.total_rank_sum ^ 2) +
      (E.total_rank_sum + (E.support_pair (int_pair_to_rat_pair p)).step_mean) * ∑ v, (E.R v - (E.z v).step_mean) * ∑ ℓ ∈ 𝔓 v, padicValInt ℓ (E.u v p) * Real.log ℓ -
      200 * E.total_rank_sum ^ 2 * Real.log (2 * E.total_rank_sum) ≤
    ∑ v, ∑ ℓ ∈ 𝔓 v, A.local_log_bilinear_form ℓ (E.u v p) (E.support_pair (int_pair_to_rat_pair p)) (E.z v) + ∑ j ∈ Finset.range (2 * E.total_rank_sum), V j -
      d.deficiency_minus_weighted_log ν (E.support_pair (int_pair_to_rat_pair p)) := by
  have int := stepped_point_is_nonzero E hp
  set y := E.support_pair (int_pair_to_rat_pair p)
  set L := ∑ v, (E.R v - (E.z v).step_mean) * ∑ ℓ ∈ 𝔓 v, padicValInt ℓ (E.u v p) * Real.log ℓ
  set b := fun j : ℕ => ∑ v, ∑ ℓ ∈ 𝔓 v, Real.log ℓ * A.local_weight_at_prime ℓ (y.step (E.total_rank_sum - j))
    ((A.pl ℓ).scale_selection ((padicValInt ℓ (E.u v p) : ℝ≥0) • E.z v)) with hb
  have steps : ∑ j ∈ Finset.range (2 * E.total_rank_sum), ((d.degree_plus_weighted_log ν (E.step_infimum_submodule (j + 1)) - d.degree_plus_weighted_log ν (E.step_infimum_submodule j)) +
      ht p * (finite_strict_complete_distance.log_cubed_bound (E.step_infimum_submodule j) - j * finite_strict_complete_distance.log_cubed_bound (y.step (E.total_rank_sum - j))) + finite_strict_complete_distance.log_cubed_bound (y.step (E.total_rank_sum - j)) * L -
      5 * entropy_bound_m (4 * E.total_rank_sum + 1)) ≤ ∑ j ∈ Finset.range (2 * E.total_rank_sum), (b j + V j + d.degree_plus_weighted_log ν (y.step (E.total_rank_sum - j))) :=
    Finset.sum_le_sum fun j hj => by
      have hj := Finset.mem_range.1 hj
      linarith [chain_antitone d E ν hc hp hd hν j, hV j hj, scaled_c0_times_lambda_sq_is_monotone (show 2 * j + 1 ≤ 4 * E.total_rank_sum + 1 by omega)]
  have existence_of_good_assignment : ∑ j ∈ Finset.range (2 * E.total_rank_sum), b j = ∑ v, ∑ ℓ ∈ 𝔓 v, A.local_log_bilinear_form ℓ (E.u v p) y (E.z v) := by
    rw [hb, Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_comm.trans (Finset.sum_congr rfl fun ℓ _ => ?_)
    rw [local_log_bilinear_form, local_bilinear_decomposition ℓ int _ ((A.pl ℓ).norm_map_lipschitz_and_bilinear_bounds _ 0).2.1, ← Finset.mul_sum,
      sum_Ioc_eq_range_shift _ fun a => A.local_weight_at_prime ℓ (y.step a) _]
  have height : ∑ j ∈ Finset.range (2 * E.total_rank_sum), d.degree_plus_weighted_log ν (y.step (E.total_rank_sum - j)) = -d.deficiency_minus_weighted_log ν y := by
    rw [d.defect_as_finite_sum ν (mass_le_height_all_rational_points _ E.fin _) int, neg_neg, sum_Ioc_eq_range_shift _ fun a => d.degree_plus_weighted_log ν (y.step a)]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib _ fun _ => 5 * entropy_bound_m _, ← Finset.mul_sum,
    ← Finset.sum_mul] at steps
  rw [Finset.sum_range_sub fun j => d.degree_plus_weighted_log ν (E.step_infimum_submodule j), matroid_structure_entropy_decomposition_determinant_2.Sub.submodule_eq_of_isEmpty (E.step_infimum_submodule 0) ⊥, d.degree_bot_eq_zero_height_and_prime_bounds_3,
    step_difference_sum_sq_identity E hp, entropy_sum_identity int, existence_of_good_assignment, height, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at steps
  linarith [two_r_times_five_phi_bound E.total_rank_sum]

theorem d_difference_trivial_bound (hc : IsCoprime p.1 p.2) (hp : E.twisted_all_steps_in_complement (int_pair_to_rat_pair p)) {j : ℕ} (hj : j < 2 * E.total_rank_sum) :
    d.atom_2 (E.step_infimum_submodule (j + 1)) (pair_to_monomial_matrix p (j + 1)) ≤
      j * ht p * finite_strict_complete_distance.log_cubed_bound ((E.support_pair (int_pair_to_rat_pair p)).step (E.total_rank_sum - j)) + 0 + 3 * entropy_bound_m (4 * E.total_rank_sum + 1) := by
  have atom_2 := distance_bound_iterated_coprime d hc (mass_le_height_of_z_bound _ E.fin (j + 1))
  rw [euclidean_step_equals_sequence_step E hp] at atom_2
  linarith [scaled_c0_times_lambda_sq_is_monotone (show j + 2 ≤ 4 * E.total_rank_sum + 1 by omega), nonneg_entropy_decomposition_determinant_3 (4 * E.total_rank_sum + 1)]

theorem d_difference_refined_bound (hp : E.twisted_all_steps_in_complement (int_pair_to_rat_pair p)) {v : Fin k} (boolean_component_weight : E.degree_shifted_map v = 1) (h : p.1.natAbs < p.2.natAbs) {j : ℕ}
    (hj : j < 2 * E.total_rank_sum) :
    d.atom_2 (E.step_infimum_submodule (j + 1)) (pair_to_monomial_matrix p (j + 1)) ≤ j * ht p * finite_strict_complete_distance.log_cubed_bound ((E.support_pair (int_pair_to_rat_pair p)).step (E.total_rank_sum - j)) +
      (d.entropy_with_trivial_index (step_submodule_from_function (E.z v) (E.R v)) (power_matrix_unit_fin (p.2 / p.1) (E.R v)) ((E.support_pair (int_pair_to_rat_pair p)).step (E.total_rank_sum - j)) -
        finite_strict_complete_distance.log_cubed_bound ((E.support_pair (int_pair_to_rat_pair p)).step (E.total_rank_sum - j)) * (E.R v * Real.log |((p.2 / p.1 : ℚ) : ℝ)|)) +
      3 * entropy_bound_m (4 * E.total_rank_sum + 1) := by
  have h₀ : p.1 ≠ 0 := by simpa [bounded_matrix_family.u, boolean_component_weight] using euclidean_value_nonzero E hp v
  have range : E.R v ≤ E.total_rank_sum := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
  have atom_2 := distance_bound_refined_coprime d h₀ h (E.fin v) (E.int v) (mass_le_height_of_z_bound _ E.fin (j + 1)) (step_bound_at_unit_value E boolean_component_weight _)
  rw [euclidean_step_equals_sequence_step E hp] at atom_2
  linarith [scaled_c0_times_lambda_sq_is_monotone (show 2 * E.R v + 1 + (j + 1) ≤ 4 * E.total_rank_sum + 1 by omega)]

theorem sum_identity {y : A.M.F} {R' : ℕ} (hy : is_step_function_matrix_step_filtration_foundations y R') (z : A.M.F) (R : ℕ) (x : ℚ) :
    ∑ j ∈ Finset.range (2 * R'), (d.entropy_with_trivial_index (step_submodule_from_function z R) (power_matrix_unit_fin x R) (y.step (R' - j)) -
      finite_strict_complete_distance.log_cubed_bound (y.step (R' - j)) * (R * Real.log |(x : ℝ)|)) =
    d.cross_entropy_sum y z R' R x - (R' + y.step_mean) * ((R - z.step_mean) * Real.log |(x : ℝ)|) := by
  rw [entropy_structure.cross_entropy_sum, sum_Ioc_eq_range_shift _ fun a => d.entropy_with_trivial_index (step_submodule_from_function z R) (power_matrix_unit_fin x R) (y.step a) -
    finite_strict_complete_distance.log_cubed_bound (y.step a) * (z.step_mean * Real.log |(x : ℝ)|)]
  simp only [Finset.sum_sub_distrib, ← Finset.sum_mul, entropy_sum_identity hy]
  ring

end euclidean_step_telescoping_bounds
end entropy_decomposition_determinant
