module

public import Proofs.sieve_approximation_cost
import Proofs.adjugate_truncation_surjectivity
import Proofs.matrix_det_submodule_weight
import Proofs.modular_lattice_step_metric

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant
namespace sieve_approximation_bounds
open normed_smul_metric_space adelic_structure matrix_step_filtration_foundations
variable {A : adelic_structure} (d : entropy_structure A) {k : ℕ} (E : bounded_matrix_family A k) {p : ℤ × ℤ}

theorem degree_as_sum_of_step_degrees (hp : IsCoprime p.1 p.2) :
    d.D (E.horner_eval.ef (int_pair_to_rat_pair p)) = ∑ j ∈ Finset.range (2 * E.is_real_vector), -d.deg ((E.horner_eval.ef (int_pair_to_rat_pair p)).step (E.is_real_vector - j)) := by
  have ne := nonzero_mod_p_eventually ℚ hp
  have sum := d.defect_as_finite_sum (geometric_data.triv A) (mass_le_height_of_rational_point E.tomatrix_step_function_data_structure E.fin ne) (E.ratio_bound_at_origin ne)
  simp only [d.trivial_defect_eq_D, d.trivial_degree_eq_deg] at sum
  rw [Finset.sum_neg_distrib, ← matrix_submodule_construction.sum_Ioc_eq_sum_fin _ fun a => d.deg ((E.horner_eval.ef (int_pair_to_rat_pair p)).step a)]
  exact sum

theorem dist_xi_zeta_bound (hp : IsCoprime p.1 p.2) {P : Nat.Primes} (E' : GoodValuationFamily E P) :
    dist (A.fiber_map_x P (E.horner_eval.ef (int_pair_to_rat_pair p))) (E'.1.horner_eval.ef (p.1, p.2)) ^ 2 ≤ 4 * E.is_real_vector * ∑ j ∈ Finset.range (2 * E.is_real_vector),
      valued_lattice.discr_abs_ge_one (A.red P ((E.horner_eval.ef (int_pair_to_rat_pair p)).step (E.is_real_vector - j))) ((E'.1.horner_eval.ef (p.1, p.2)).step (E.is_real_vector - j)) := by
  have ne : int_pair_to_rat_pair p ≠ 0 := nonzero_mod_p_eventually ℚ hp
  have ne' := nonzero_mod_p_eventually (algebraic_closure_zmod P) hp
  have hx : step_function_is_staircase (A.fiber_map_x P (E.horner_eval.ef (int_pair_to_rat_pair p))) 1 E.is_real_vector := preservation_of_height_condition P (bounded_iff.2 (E.ratio_bound_at_origin ne))
  have hy : step_function_is_staircase (E'.1.horner_eval.ef (p.1, p.2)) 1 E.is_real_vector := bounded_iff.2 (splitting_field_degree_preserved E E' ▸ E'.1.ratio_bound_at_origin ne')
  have mean : (A.fiber_map_x P (E.horner_eval.ef (int_pair_to_rat_pair p))).step_mean = (E'.1.horner_eval.ef (p.1, p.2)).step_mean := by
    simp only [E.euclidean_sequence_length_sum ne, E'.1.euclidean_sequence_length_sum ne', E'.2.2.1, map_preserves_lattice_configuration_box_element_3]
  have law := (step_function_structure_entropy_decomposition_determinant.dist_squared_bound_by_copair_integral hx.exists_bounded hy.exists_bounded).1
  rw [step_function_structure_entropy_decomposition_determinant.integral_abs_diff_copair mean, integral_step_function_as_sum_entropy_decomposition_determinant one_pos (r := E.is_real_vector) (fun a => by rw [← hx.1, ← hy.1])
    (fun a ha => valued_lattice.rel_eq_zero_of_le_modular_lattice_metric (by rw [hy.exists_bounded.low a (mul_one (E.is_real_vector : ℝ) ▸ ha)]; exact le_top))
    (fun a ha => valued_lattice.rel_eq_zero_of_le_modular_lattice_metric (by rw [hx.2.2 a (mul_one (E.is_real_vector : ℝ) ▸ ha)]; exact bot_le))] at law
  simp only [one_mul, mul_one] at law
  rw [matrix_submodule_construction.sum_Ioc_eq_sum_fin _ fun a =>
    valued_lattice.rel ((A.fiber_map_x P (E.horner_eval.ef (int_pair_to_rat_pair p))).step a) ((E'.1.horner_eval.ef (p.1, p.2)).step a)] at law
  refine (law.trans_eq (by ring)).trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) (by positivity))
  exact valued_lattice.rel_le_graded_stable_part _ _

theorem power_bound_U_sixty {C₀ C : ℝ} (h₀ : 0 ≤ C₀) (hC : 16 * C₀ + 416 ≤ C) (p : ℤ × ℤ) :
    2 * (2 * E.is_real_vector * step_three d E C₀ p) ≤ d.local_height_error_bound C E p := by
  have hD : 0 ≤ ∑ v, d.D (E.z v) := Finset.sum_nonneg fun v _ => d.depth_nonnegative (E.fin v)
  have hh := ht_nonneg_height_degree_bounds_3 p
  have hL : 0 ≤ Real.log (2 * E.H * (E.is_real_vector + 1)) := by exact_mod_cast Real.log_natCast_nonneg (2 * E.H * (E.is_real_vector + 1))
  rw [entropy_structure.local_height_error_bound, step_three, lift_to_extended_index]
  rcases Nat.eq_zero_or_pos E.is_real_vector with hR | hR
  · have : 0 ≤ C := by linarith
    simp only [hR, Nat.cast_zero, mul_zero, zero_mul] at hL ⊢
    positivity
  have hH : (1 : ℝ) ≤ E.H := Nat.one_le_cast.2 (matrix_submodule_construction.height_at_least_one_height_and_prime_bounds E hR)
  have hR' : (1 : ℝ) ≤ E.is_real_vector := Nat.one_le_cast.2 hR
  have log : Real.log (2 * E.H * E.is_real_vector) ≤ Real.log (2 * E.H * (E.is_real_vector + 1)) :=
    Real.log_le_log (by positivity) (by nlinarith)
  have log_nonneg_6 : 0 ≤ Real.log (2 * E.H * E.is_real_vector) := Real.log_nonneg (by nlinarith)
  generalize ∑ v, d.D (E.z v) = D, Real.log (2 * E.H * E.is_real_vector) = L₀, Real.log (2 * E.H * (E.is_real_vector + 1)) = L,
    ht p = h at *
  generalize (E.is_real_vector : ℝ) = R at *
  calc 2 * (2 * R * ((2 * R + 1) * (2 * (D + C₀ * R ^ 2 * L₀)) + (104 * (R + 1) ^ 2 * L + 2 * (R + 1) * h)))
      ≤ 2 * (2 * (R + 1) * ((2 * (R + 1)) * (2 * (D + C₀ * (R + 1) ^ 2 * L)) +
        (104 * ((R + 1) * (R + 1) ^ 2) * L + 2 * ((R + 1) * (R + 1) ^ 2) * h))) := by
        gcongr <;> nlinarith
    _ = (R + 1) ^ 2 * (16 * D + (R + 1) ^ 2 * ((16 * C₀ + 416) * L + 8 * h)) := by ring
    _ ≤ (R + 1) ^ 2 * (C * D + (R + 1) ^ 2 * (C * L + C * h)) := by gcongr <;> linarith
    _ = _ := by ring

theorem degree_and_error_decomposition {C₀ C : ℝ} (h₀ : 0 ≤ C₀) (norm_tuple : d.sieve_decomposition_property C₀) (hC : 16 * C₀ + 416 ≤ C)
    (hp : IsCoprime p.1 p.2) : d.D (E.horner_eval.ef (int_pair_to_rat_pair p)) ≤ d.local_height_error_bound C E p ∧
    ∃ err : Nat.Primes → ℝ, (∀ P, 0 ≤ err P) ∧
      (∀ s : Finset Nat.Primes, ∑ P ∈ s, err P * Real.log P ≤ d.local_height_error_bound C E p) ∧
      ∀ P (E' : matrix_step_function_data_structure (A.res P).M k), E.ring_hom_on_valuation_subring P E' →
        dist (A.fiber_map_x P (E.horner_eval.ef (int_pair_to_rat_pair p))) (E'.horner_eval.ef (p.1, p.2)) ^ 2 ≤ 4 * E.is_real_vector * err P := by
  choose! ε valuation_subring_triple_property using fun j (hj : j ∈ Finset.range (2 * E.is_real_vector)) => existence_of_step_approximation d E norm_tuple hp (Finset.mem_range.1 hj)
  have total : ∀ {f : ℕ → ℝ}, (∀ j ∈ Finset.range (2 * E.is_real_vector), f j ≤ step_three d E C₀ p) →
      2 * ∑ j ∈ Finset.range (2 * E.is_real_vector), f j ≤ d.local_height_error_bound C E p := fun {f} hf => by
    have sum := Finset.sum_le_card_nsmul _ _ _ hf
    rw [Finset.card_range, nsmul_eq_mul, Nat.cast_mul, Nat.cast_two] at sum
    linarith [power_bound_U_sixty d E h₀ hC p]
  refine ⟨?_, fun P => 2 * ∑ j ∈ Finset.range (2 * E.is_real_vector), ε j P,
    fun P => mul_nonneg zero_le_two (Finset.sum_nonneg fun j hj => (valuation_subring_triple_property j hj).nonneg P), fun s => ?_,
    fun P E' h => (dist_xi_zeta_bound E hp ⟨E', h⟩).trans ?_⟩
  · have LT_no_boundary_negative_pair := total fun j hj => (valuation_subring_triple_property j hj).sieve_data_neg_degree_le_beta
    rw [← degree_as_sum_of_step_degrees d E hp] at LT_no_boundary_negative_pair
    linarith [d.depth_nonnegative (mass_le_height_of_rational_point E.tomatrix_step_function_data_structure E.fin (show int_pair_to_rat_pair p ≠ 0 from nonzero_mod_p_eventually ℚ hp))]
  · simp only [mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact total fun j hj => (valuation_subring_triple_property j hj).norm_finset_sum_le_padic_norm_bounds_and_embeddings s
  · refine mul_le_mul_of_nonneg_left (le_of_le_of_eq ?_ (Finset.mul_sum ..).symm) (by positivity)
    exact Finset.sum_le_sum fun j hj => (valuation_subring_triple_property j hj).of_target P ⟨E', h⟩

end sieve_approximation_bounds
end entropy_decomposition_determinant
