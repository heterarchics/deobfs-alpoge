module

public import Proofs.sieve_approximation_bounds_4
import Proofs.adjugate_matrix_submodule
import Proofs.permutation_matrix_submodule_eval
import Proofs.step_function_lattice_metric

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant
namespace sieve_approximation_bounds
open normed_smul_metric_space matroid_structure_entropy_decomposition_determinant_3 matrix_step_filtration_foundations
variable {A : matroid_structure_entropy_decomposition_determinant_3} (d : entropy_structure A) {k : ℕ} (E : bounded_matrix_family A k) {p : ℤ × ℤ}

theorem degree_as_sum_of_steps_sieve_approximation_bounds_3 (hp : IsCoprime p.1 p.2) : d.D (E.mk_step_function_data.support_pair (int_pair_to_rat_pair p)) =
    ∑ j ∈ Finset.range (2 * E.total_rank_sum), -d.deg ((E.mk_step_function_data.support_pair (int_pair_to_rat_pair p)).step (E.total_rank_sum - j)) := by
  have h0 := coprime_pair_nonzero_in_field_sieve_approximation_bounds_3_3 ℚ hp
  rw [← d.trivial_equals_D, d.height_as_finite_sum_of_step (y := E.mk_step_function_data.support_pair (int_pair_to_rat_pair p)) _ (mass_evaluation_preserves_property _ E.fin h0) (E.bound_at_infinity h0),
    matrix_submodule_construction.sum_Ioc_reindex_matrix_submodule_construction_3 E.total_rank_sum fun a => d.degree_plus_weighted_log (geometric_data.triv A) ((E.mk_step_function_data.support_pair (int_pair_to_rat_pair p)).step a),
    ← Finset.sum_neg_distrib]
  simp only [d.trivial_degree_equals_deg]

theorem dist_xi_zeta_bound (hp : IsCoprime p.1 p.2) {P : Nat.Primes} (E' : polynomial_tools E P) :
    dist (A.field_map P (E.mk_step_function_data.support_pair (int_pair_to_rat_pair p))) (E'.1.mk_step_function_data.support_pair (p.1, p.2)) ^ 2 ≤
      4 * E.total_rank_sum * ∑ j ∈ Finset.range (2 * E.total_rank_sum),
        valued_lattice.D1_lt_d (A.red P ((E.mk_step_function_data.support_pair (int_pair_to_rat_pair p)).step (E.total_rank_sum - j)))
          ((E'.1.mk_step_function_data.support_pair (p.1, p.2)).step (E.total_rank_sum - j)) := by
  set x := A.field_map P (E.mk_step_function_data.support_pair (int_pair_to_rat_pair p))
  set y := E'.1.mk_step_function_data.support_pair (p.1, p.2)
  have hx : step_function_is_staircase x 1 E.total_rank_sum := preserved_under_map_submodule_elimination_and_entropy P (bounded_at_one_iff.2 (E.bound_at_infinity (coprime_pair_nonzero_in_field_sieve_approximation_bounds_3_3 ℚ hp)))
  have hy : step_function_is_staircase y 1 E.total_rank_sum := degree_preserved_under_substructure E E' ▸ bounded_at_one_iff.2 (E'.1.bound_at_infinity (coprime_pair_nonzero_in_field_sieve_approximation_bounds_3_3 _ hp))
  have mean : x.step_mean = y.step_mean := by
    rw [matroid_structure_entropy_decomposition_determinant_3.restriction_preserves_invariants, E.equals_sum (p := int_pair_to_rat_pair p) (coprime_pair_nonzero_in_field_sieve_approximation_bounds_3_3 ℚ hp),
      E'.1.equals_sum (coprime_pair_nonzero_in_field_sieve_approximation_bounds_3_3 _ hp)]
    simp only [E'.2.2.1, matroid_structure_entropy_decomposition_determinant_3.restriction_preserves_invariants]
  have int := integral_of_step_function_via_riemann_sum one_pos (r := E.total_rank_sum) (f := fun a => valued_lattice.rel (x.step a) (y.step a))
    (fun a => by rw [hx.1 a, hy.1 a]) (fun a ha => by
      simp [hx.scaled_component_has.low a (by linarith), hy.scaled_component_has.low a (by linarith), valued_lattice.rel])
    (fun a ha => by
      simp [hx.scaled_component_has.high a (by linarith), hy.scaled_component_has.high a (by linarith), valued_lattice.rel])
  have key := (step_function_structure_entropy_decomposition_determinant.distance_bound_by_relative_integral hx.scaled_component_has hy.scaled_component_has).1
  simp only [step_function_structure_entropy_decomposition_determinant.integral_abs_difference_equals_twice_relative_integral mean, int, one_mul, mul_one] at key
  rw [matrix_submodule_construction.sum_Ioc_reindex_matrix_submodule_construction_3 E.total_rank_sum fun a => valued_lattice.rel (x.step a) (y.step a), ← mul_assoc,
    show (2 : ℝ) * E.total_rank_sum * 2 = 4 * E.total_rank_sum by ring] at key
  exact key.trans (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun j _ => valued_lattice.rel_le_modular_lattice_metric _ _) (by positivity))

theorem clamped_count_upper_bound {C₀ C : ℝ} (h₀ : 0 ≤ C₀) (hC : 16 * C₀ + 416 ≤ C) (p : ℤ × ℤ) :
    2 * (2 * E.total_rank_sum * threshold_time d E C₀ p) ≤ d.local_height_error_bound C E p := by
  have hS : 0 ≤ ∑ v, d.D (E.z v) := Finset.sum_nonneg fun v _ => d.nonneg_D_when_N_zero (E.fin v)
  have hh := ht_nonneg_sieve_approximation_bounds_3 p
  have hR : 0 ≤ (E.total_rank_sum : ℝ) := Nat.cast_nonneg _
  have hL : 0 ≤ Real.log (2 * E.H * (E.total_rank_sum + 1)) := by exact_mod_cast Real.log_natCast_nonneg _
  have l_nonneg : Real.log (2 * E.H * E.total_rank_sum) ≤ Real.log (2 * E.H * (E.total_rank_sum + 1)) := by
    rcases (Nat.zero_le (2 * E.H * E.total_rank_sum)).eq_or_lt with h | h
    · rw [show (2 * E.H * E.total_rank_sum : ℝ) = 0 by exact_mod_cast h.symm, Real.log_zero]; exact hL
    · exact Real.log_le_log (by exact_mod_cast h) (by gcongr; linarith)
  simp only [threshold_time, pred_B, entropy_structure.local_height_error_bound]
  nlinarith [mul_le_mul_of_nonneg_left l_nonneg (by positivity : 0 ≤ C₀ * E.total_rank_sum ^ 3 * (2 * E.total_rank_sum + 1)),
    mul_nonneg (mul_nonneg h₀ (pow_nonneg hR 2)) hL, mul_nonneg (pow_nonneg hR 3) hL,
    mul_nonneg hR hS, mul_nonneg (pow_nonneg hR 4) hh, mul_nonneg (pow_nonneg hR 3) hh,
    mul_nonneg (pow_nonneg hR 2) hS, mul_nonneg (mul_nonneg h₀ (pow_nonneg hR 4)) hL,
    mul_nonneg (pow_nonneg hR 4) hL, mul_nonneg hR hh, mul_nonneg (pow_nonneg hR 2) hh,
    mul_nonneg (pow_nonneg hR 2) hL, mul_nonneg hR hL, mul_nonneg h₀ hL]

theorem degree_bound_with_error_terms {C₀ C : ℝ} (h₀ : 0 ≤ C₀) (combined_subspace : d.sieve_decomposition_property C₀) (hC : 16 * C₀ + 416 ≤ C)
    (hp : IsCoprime p.1 p.2) : d.D (E.mk_step_function_data.support_pair (int_pair_to_rat_pair p)) ≤ d.local_height_error_bound C E p ∧
    ∃ err : Nat.Primes → ℝ, (∀ P, 0 ≤ err P) ∧
      (∀ s : Finset Nat.Primes, ∑ P ∈ s, err P * Real.log P ≤ d.local_height_error_bound C E p) ∧
      ∀ P (E' : matrix_step_function_data_structure (A.res P).M k), E.matrix_family_local_compat P E' →
        dist (A.field_map P (E.mk_step_function_data.support_pair (int_pair_to_rat_pair p))) (E'.mk_step_function_data.support_pair (p.1, p.2)) ^ 2 ≤ 4 * E.total_rank_sum * err P := by
  let ε (j : ℕ) := if h : j < 2 * E.total_rank_sum then (epsilon_existence_for_coprime_step d E combined_subspace hp h).choose else 0
  have tr : ∀ j ∈ Finset.range (2 * E.total_rank_sum), sub_approximation_data d ((E.mk_step_function_data.support_pair (int_pair_to_rat_pair p)).step (E.total_rank_sum - j))
      (fun P (E' : polynomial_tools E P) => (E'.1.mk_step_function_data.support_pair (p.1, p.2)).step (E.total_rank_sum - j)) (ε j) (threshold_time d E C₀ p) :=
    fun j hj => by
      rw [Finset.mem_range] at hj; simpa [ε, hj] using (epsilon_existence_for_coprime_step d E combined_subspace hp hj).choose_spec
  have total := clamped_count_upper_bound d E h₀ hC p
  have count : ∑ _j ∈ Finset.range (2 * E.total_rank_sum), threshold_time d E C₀ p = 2 * E.total_rank_sum * threshold_time d E C₀ p := by simp
  have hD : d.D (E.mk_step_function_data.support_pair (int_pair_to_rat_pair p)) ≤ 2 * E.total_rank_sum * threshold_time d E C₀ p :=
    degree_as_sum_of_steps_sieve_approximation_bounds_3 d E hp ▸ count ▸ Finset.sum_le_sum fun j hj => (tr j hj).lower_bound_degree
  have h_eventually : 0 ≤ d.D (E.mk_step_function_data.support_pair (int_pair_to_rat_pair p)) := d.nonneg_D_when_N_zero (mass_evaluation_preserves_property _ E.fin (coprime_pair_nonzero_in_field_sieve_approximation_bounds_3_3 ℚ hp))
  refine ⟨by linarith, fun P => 2 * ∑ j ∈ Finset.range (2 * E.total_rank_sum), ε j P,
    fun P => mul_nonneg zero_le_two (Finset.sum_nonneg fun j hj => (tr j hj).nonneg P), fun s => ?_,
    fun P E' h_k_exists_2 => (dist_xi_zeta_bound E hp ⟨E', h_k_exists_2⟩).trans ?_⟩
  · calc _ = 2 * ∑ j ∈ Finset.range (2 * E.total_rank_sum), ∑ P ∈ s, ε j P * Real.log P := by
          simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]; exact Finset.sum_comm
      _ ≤ _ := by linarith [(Finset.sum_le_sum fun j hj => (tr j hj).sum_beta_bound s).trans_eq count]
  · simp only [Finset.mul_sum]
    exact Finset.sum_le_sum fun j hj =>
      mul_le_mul_of_nonneg_left ((tr j hj).Z_satisfies_relation P ⟨E', h_k_exists_2⟩) (by positivity)

end sieve_approximation_bounds
end entropy_decomposition_determinant
