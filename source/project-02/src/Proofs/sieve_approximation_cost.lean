module

public import Proofs.elliptic_mass_height
public import Proofs.sieve_approximation_bounds
import Proofs.transition_matrix_sieve
import Proofs.submodule_relation_properties_2

@[expose] public section

open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant
namespace sieve_approximation_bounds
open adelic_structure matrix_step_filtration_foundations

theorem bound_log_quadratic {n H m : ℕ} (hn : n ≤ 4 * m ^ 2) (hm : 1 ≤ m) (hH : 1 ≤ H) :
    entropy_bound_m n ≤ 12 * m ^ 2 * Real.log (2 * H * m) := by
  have hm' : (1 : ℝ) ≤ m := Nat.one_le_cast.2 hm
  have h_apply_27 : (1 : ℝ) ≤ H := Nat.one_le_cast.2 hH
  have sigma_tendsto_at_top : (2 * m : ℝ) ≤ 2 * H * m := by nlinarith
  have log : Real.log (2 * (4 * m ^ 2 : ℕ)) ≤ 3 * Real.log (2 * H * m) := by
    rw [show (3 : ℝ) = (3 : ℕ) by norm_num, ← Real.log_pow]
    refine Real.log_le_log (by positivity) (le_trans ?_ (pow_le_pow_left₀ (by positivity) sigma_tendsto_at_top 3))
    rw [mul_pow]
    push_cast
    linarith [pow_le_pow_right₀ hm' (show 2 ≤ 3 by norm_num)]
  refine (scaled_c0_times_lambda_sq_is_monotone hn).trans ((mul_le_mul_of_nonneg_left log (Nat.cast_nonneg _)).trans_eq ?_)
  push_cast
  ring

theorem ht_nonneg_height_degree_bounds_3 (p : ℤ × ℤ) : 0 ≤ ht p := Real.log_natCast_nonneg _

theorem sum_of_counting_terms_bound {j R H : ℕ} (hj : j < 2 * R) (hH : 1 ≤ H) (p : ℤ × ℤ) :
    lift_scale_factor ((j + 1) * (j + 1 + 2 * R - (j + 1) + 1)) (j + 1 + 2 * R) 1 +
        lift_scale_factor (j + 1 + (j + 1 + 2 * R)) (j + 1 + 2 * R) ((2 * H) ^ (2 * R)) +
        lift_scale_factor (j + 1 + (j + 1 + 2 * R)) (j + 1) 1 + lift_scale_factor (j + 1) 1 ((max p.1.natAbs p.2.natAbs : ℕ) ^ j) ≤
      104 * (R + 1) ^ 2 * Real.log (2 * H * (R + 1)) + 2 * (R + 1) * ht p := by
  have h_apply_27 : (1 : ℝ) ≤ H := Nat.one_le_cast.2 hH
  have hR : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have hj' : (j : ℝ) + 1 ≤ 2 * R := by exact_mod_cast hj
  have error_term_def : ∀ n ≤ 4 * (R + 1) ^ 2, entropy_bound_m n ≤ 12 * (R + 1) ^ 2 * Real.log (2 * H * (R + 1)) := fun n hn => by
    exact_mod_cast bound_log_quadratic hn (Nat.le_add_left 1 R) hH
  have sq : ∀ n : ℕ, n ≤ 10 * R → n ≤ 4 * (R + 1) ^ 2 := fun n hn => by nlinarith
  have m₁ := error_term_def ((j + 1) * (j + 1 + 2 * R - (j + 1) + 1) + (j + 1 + 2 * R)) (by
    rw [Nat.add_sub_cancel_left]
    nlinarith)
  have m₂ := error_term_def _ (sq (j + 1 + (j + 1 + 2 * R) + (j + 1 + 2 * R)) (by omega))
  have m₃ := error_term_def _ (sq (j + 1 + (j + 1 + 2 * R) + (j + 1)) (by omega))
  have m₄ := error_term_def _ (sq (j + 1 + 1) (by omega))
  have polynomial_product_over_places : (j + 1 + 2 * R) * (2 * R) * Real.log (2 * H) ≤ 8 * (R + 1) ^ 2 * Real.log (2 * H * (R + 1)) :=
    mul_le_mul (by nlinarith) (Real.log_le_log (by positivity) (by nlinarith)) (Real.log_nonneg (by linarith))
      (by positivity)
  have ev : j * ht p ≤ 2 * (R + 1) * ht p := mul_le_mul_of_nonneg_right (by linarith) (ht_nonneg_height_degree_bounds_3 p)
  simp only [lift_scale_factor, Real.log_one, Real.log_pow, ← ht.eq_1]
  push_cast
  linarith

variable {A : adelic_structure} (d : entropy_structure A) {k : ℕ} (E : bounded_matrix_family A k)

abbrev valuation_compatibility_lattice_reduction_main (P : Nat.Primes) : Type := {E' : matrix_step_function_data_structure (A.res P).M k // E.compatible_restriction_predicate P E'}

def lift_to_extended_index (C : ℝ) : ℝ := ∑ v, d.D (E.z v) + C * E.total_rank_sum ^ 2 * Real.log (2 * E.H * E.total_rank_sum)

theorem existence_of_approximation_bound_sieve_approximation_bounds_3 {C : ℝ} (hC : d.sieve_decomposition_property C) {e : ℕ} (he : e ≤ 2 * E.total_rank_sum + 1) (hR : 1 ≤ E.total_rank_sum) :
    ∃ ε, sieve_data_structure_sieve_approximation_bounds_3 d (E.atom_collection e) (fun P (E' : valuation_compatibility_lattice_reduction_main E P) => E'.1.atom_collection e) ε (2 * lift_to_extended_index d E C) := by
  obtain ⟨deg, δ, nonneg, sum, of_target⟩ := hC E e he hR
  rw [Finset.sum_neg_distrib] at deg
  refine ⟨δ, to_property_of_E E.tomatrix_step_function_data_structure E.fin e, nonneg, fun s => ?_, fun P E' => ?_⟩
  · rw [lift_to_extended_index]
    linarith [sum s]
  · rw [valued_lattice.dist_comm_modular_lattice_metric_2, finite_strict_complete_distance.dist_eq_rank_sub (reduction_mass_monotone E P E'.1 E'.2 e), A.preserves_lattice_configuration_box_element]
    linarith [of_target P E'.1 E'.2, nonneg P]

theorem nonzero_mod_p_eventually (K : Type) [Field K] {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2) : ((p.1 : K), (p.2 : K)) ≠ 0 :=
  fun h => (hp.map (Int.castRingHom K)).ne_zero_or_ne_zero.elim (· (congrArg Prod.fst h)) (· (congrArg Prod.snd h))

theorem splitting_field_degree_preserved {P : Nat.Primes} (E' : valuation_compatibility_lattice_reduction_main E P) : E'.1.total_rank_sum = E.total_rank_sum := by rw [matrix_step_function_data_structure.total_rank_sum, E'.2.2.2, matrix_step_function_data_structure.total_rank_sum]

def step_three (C : ℝ) (p : ℤ × ℤ) : ℝ := (2 * E.total_rank_sum + 1) * (2 * lift_to_extended_index d E C) +
  (104 * (E.total_rank_sum + 1) ^ 2 * Real.log (2 * E.H * (E.total_rank_sum + 1)) + 2 * (E.total_rank_sum + 1) * ht p)

theorem existence_of_step_approximation {C : ℝ} (hC : d.sieve_decomposition_property C) {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2) {j : ℕ} (hj : j < 2 * E.total_rank_sum) :
    ∃ ε, sieve_data_structure_sieve_approximation_bounds_3 d ((E.mk_step_function_data.ef (int_pair_to_rat_pair p)).step (E.total_rank_sum - j))
      (fun P (E' : valuation_compatibility_lattice_reduction_main E P) => (E'.1.mk_step_function_data.ef (p.1, p.2)).step (E.total_rank_sum - j)) ε (step_three d E C p) := by
  have hR : 1 ≤ E.total_rank_sum := by omega
  have hH := matrix_submodule_construction.height_at_least_one_height_and_prime_bounds E hR
  have size : (1 : ℝ) ≤ (2 * E.H) ^ (2 * E.total_rank_sum) := one_le_pow₀ (by linarith [(Nat.one_le_cast (α := ℝ)).2 hH])
  have height : (1 : ℝ) ≤ (max p.1.natAbs p.2.natAbs : ℕ) ^ j := one_le_pow₀ (Nat.one_le_cast.2 (by
    rcases hp.ne_zero_or_ne_zero with h | h
    exacts [le_max_of_le_left (Int.natAbs_pos.2 h), le_max_of_le_right (Int.natAbs_pos.2 h)]))
  obtain ⟨_, start⟩ := existence_of_approximation_bound_sieve_approximation_bounds_3 d E hC (e := j + 1) (by omega) hR
  obtain ⟨_, middle⟩ := ((start.power_two_le_n _).mapped_sub _ le_rfl (denominator_bound_transition (j + 1) (j + 1 + 2 * E.total_rank_sum))).reindex_T _ size
    (matrix_denominator_bound E (j + 1) _)
  have valuation_subring_triple_property := middle.mapped_sub _ height (matrix_norm_bound_power_max p j)
  rw [int_pair_to_rat_pair, step_bound_via_submodule E.tomatrix_step_function_data_structure E.cast (nonzero_mod_p_eventually ℚ hp) hj]
  refine ⟨_, (valuation_subring_triple_property.congr fun P E' => ?_).mono ?_⟩
  · have step := step_bound_via_submodule E'.1 E'.2.1 (nonzero_mod_p_eventually _ hp) (j := j) (by rwa [splitting_field_degree_preserved])
    rwa [E'.2.2.2, splitting_field_degree_preserved] at step
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
  have count : ((j + 1 + 2 * E.total_rank_sum - (j + 1) + 1 : ℕ) : ℝ) = 2 * E.total_rank_sum + 1 := by
    rw [Nat.add_sub_cancel_left]
    push_cast
    rfl
  rw [step_three, count]
  linarith [sum_of_counting_terms_bound hj hH p]

end sieve_approximation_bounds
end entropy_decomposition_determinant
