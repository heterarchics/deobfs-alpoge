module

public import Proofs.sieve_mass_height_bound
public import Proofs.sieve_approximation_bounds
import Proofs.distinguished_poly_submodule
import Proofs.submodule_relation_props

@[expose] public section

open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant
namespace sieve_approximation_bounds
open matroid_structure_entropy_decomposition_determinant_3 matrix_step_filtration_foundations

theorem entropy_bound_log_upper {n H m : ℕ} (hn : n ≤ 4 * m ^ 2) (hm : 1 ≤ m) (hH : 1 ≤ H) :
    entropy_bound_m n ≤ 12 * m ^ 2 * Real.log (2 * H * m) := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h1 : Real.log (2 * (4 * m ^ 2 : ℕ)) ≤ Real.log ((2 * m) ^ 3) :=
    Real.log_le_log (by positivity) (by push_cast; nlinarith)
  have h2 : Real.log (2 * m) ≤ Real.log (2 * H * m) :=
    Real.log_le_log (by positivity) (by nlinarith [(by exact_mod_cast hH : (1 : ℝ) ≤ H)])
  rw [Real.log_pow] at h1
  refine (entropy_bound_m_is_monotone hn).trans ?_
  unfold entropy_bound_m
  push_cast at h1 ⊢
  nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg (m : ℝ)),
    mul_le_mul_of_nonneg_left h2 (sq_nonneg (m : ℝ))]
theorem ht_nonneg_height_degree_bounds_3 (p : ℤ × ℤ) : 0 ≤ ht p := by
  exact Real.log_natCast_nonneg _
theorem sum_of_bound {j R H : ℕ} (hj : j < 2 * R) (hH : 1 ≤ H) (p : ℤ × ℤ) :
    lift_scale_factor ((j + 1) * (j + 1 + 2 * R - (j + 1) + 1)) (j + 1 + 2 * R) 1 +
        lift_scale_factor (j + 1 + (j + 1 + 2 * R)) (j + 1 + 2 * R) ((2 * H) ^ (2 * R)) +
        lift_scale_factor (j + 1 + (j + 1 + 2 * R)) (j + 1) 1 +
        lift_scale_factor (j + 1) 1 ((max p.1.natAbs p.2.natAbs : ℕ) ^ j) ≤
      104 * (R + 1) ^ 2 * Real.log (2 * H * (R + 1)) + 2 * (R + 1) * ht p := by
  have key := fun n (hn : n ≤ 4 * (R + 1) ^ 2) => entropy_bound_log_upper hn (by omega) hH
  have e1 := key ((j + 1) * (j + 1 + 2 * R - (j + 1) + 1) + (j + 1 + 2 * R))
    (by rw [Nat.add_sub_cancel_left]; nlinarith)
  have e2 := key (j + 1 + (j + 1 + 2 * R) + (j + 1 + 2 * R)) (by nlinarith)
  have g_inverse_lipschitz := key (j + 1 + (j + 1 + 2 * R) + (j + 1)) (by nlinarith)
  have eventually_property_c_at_top := key (j + 1 + 1) (by nlinarith)
  have h_approx_bound_22 := ht_nonneg_height_degree_bounds_3 p
  have h_apply_11 : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have h_last_bound_4 : 0 ≤ Real.log (2 * H) := Real.log_nonneg (by linarith)
  have l_ne_one : Real.log (2 * H) ≤ Real.log (2 * H * ((R : ℝ) + 1)) :=
    Real.log_le_log (by positivity) (by nlinarith)
  have hc : ((j + 1 + 2 * R : ℕ) : ℝ) * (2 * R) ≤ 8 * ((R : ℝ) + 1) ^ 2 := by
    exact_mod_cast (by nlinarith : (j + 1 + 2 * R) * (2 * R) ≤ 8 * (R + 1) ^ 2)
  have t2 := mul_le_mul hc l_ne_one h_last_bound_4 (by positivity)
  have opaque_implication_3 := mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : j ≤ 2 * (R + 1)) :
    (j : ℝ) ≤ 2 * ((R : ℝ) + 1)) h_approx_bound_22
  simp only [lift_scale_factor, Real.log_one, mul_zero, zero_add, Nat.cast_pow, Real.log_pow, Nat.cast_one,
    one_mul]
  unfold ht at h_approx_bound_22 opaque_implication_3 ⊢
  push_cast at e1 e2 g_inverse_lipschitz eventually_property_c_at_top hc t2 opaque_implication_3 h_approx_bound_22 ⊢
  nlinarith
variable {A : matroid_structure_entropy_decomposition_determinant_3} (d : entropy_structure A) {k : ℕ} (E : bounded_matrix_family A k)

abbrev approximable_by_witness (P : Nat.Primes) : Type := {E' : matrix_step_function_data_structure (A.res P).M k // E.matrix_family_local_compat P E'}

def lift_to_extended_index (C : ℝ) : ℝ := ∑ v, d.D (E.z v) + C * E.is_real_vector ^ 2 * Real.log (2 * E.H * E.is_real_vector)

theorem epsilon_existence_for_degree_bound {C : ℝ} (hC : d.sieve_decomposition_property C) {e : ℕ} (he : e ≤ 2 * E.is_real_vector + 1) (hR : 1 ≤ E.is_real_vector) :
    ∃ ε, sub_approximation_data d (E.atom_collection e) (fun P (E' : approximable_by_witness E P) => E'.1.atom_collection e) ε (2 * lift_to_extended_index d E C) := by
  obtain ⟨total_coeff_degree, δ, h_delta_nonneg_3, h_comp_witness, hδ⟩ := hC E e he hR
  refine ⟨δ, field_element_membership E.tomatrix_step_function_data_structure E.fin e, h_delta_nonneg_3, fun s => ?_, fun P E' => ?_⟩
  · have := h_comp_witness s
    rw [Finset.sum_neg_distrib] at total_coeff_degree
    unfold lift_to_extended_index
    linarith
  · have le := reduction_degree_bound E P E'.1 E'.2 e
    simp only [valued_lattice.D1_lt_d, finite_strict_complete_distance.val_unfold, sup_eq_right.2 le, inf_eq_left.2 le, A.preserves_lattice_configuration_box_element]
    linarith [hδ P E'.1 E'.2, h_delta_nonneg_3 P]
theorem nonvanishing_mod_p_eventually (K : Type) [Field K] {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2) :
    ((p.1 : K), (p.2 : K)) ≠ 0 := by
  intro h
  simp only [Prod.mk_eq_zero] at h
  obtain ⟨a, b, hab⟩ := hp
  simpa [h] using congrArg (Int.cast : ℤ → K) hab
theorem degree_preserved_under_substructure {P : Nat.Primes} (E' : approximable_by_witness E P) : E'.1.is_real_vector = E.is_real_vector := by
  simp only [matrix_step_filtration_foundations.matrix_step_function_data_structure.is_real_vector, E'.2.2.2]
def threshold_time (C : ℝ) (p : ℤ × ℤ) : ℝ := (2 * E.is_real_vector + 1) * (2 * lift_to_extended_index d E C) +
  (104 * (E.is_real_vector + 1) ^ 2 * Real.log (2 * E.H * (E.is_real_vector + 1)) + 2 * (E.is_real_vector + 1) * ht p)

theorem epsilon_existence_for_coprime_step {C : ℝ} (hC : d.sieve_decomposition_property C) {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2) {j : ℕ}
    (hj : j < 2 * E.is_real_vector) :
    ∃ ε, sub_approximation_data d ((E.prime_power_vanishing.box_sum_over_finite_set (imag_det_def p)).step (E.is_real_vector - j))
      (fun P (E' : approximable_by_witness E P) => (E'.1.prime_power_vanishing.box_sum_over_finite_set (p.1, p.2)).step (E.is_real_vector - j)) ε (threshold_time d E C p) := by
  have hR : 1 ≤ E.is_real_vector := by omega
  have hH := matrix_submodule_construction.H_at_least_one E hR
  have hM : (1 : ℝ) ≤ ((max p.1.natAbs p.2.natAbs : ℕ) : ℝ) ^ j :=
    one_le_pow₀ (Nat.one_le_cast.2 (Nat.pos_of_ne_zero fun h => by
      simp_all [not_isCoprime_zero_zero]))
  obtain ⟨ε, h0⟩ := epsilon_existence_for_degree_bound d E hC (e := j + 1) (by omega) hR
  obtain ⟨ε', h2⟩ := ((h0.nsmul_2 _).g_S_bound (integral_scaling_preserves_relation (j + 1) (j + 1 + 2 * E.is_real_vector)) le_rfl
    (denominator_bound_shift _ _)).preimage_2 (poly_coeff_matrix_matrix_step_filtration_foundations (prod_matrix_entry_pow E.parameterized_level_map E.R) (j + 1) (j + 1 + 2 * E.is_real_vector))
    (one_le_pow₀ (by norm_cast; omega)) (denominator_bound_height E _ _)
  have L := sum_of_bound hj hH p
  rw [show imag_det_def p = ((p.1 : ℚ), (p.2 : ℚ)) from rfl,
    step_valuation_identity E.tomatrix_step_function_data_structure E.cast (sieve_approximation_bounds.nonvanishing_mod_p_eventually ℚ hp) hj]
  refine ⟨_, ((h2.g_S_bound (row_vector_from_pair p (j + 1)) hM (lattice_point_in_scaled_ball p j)).mono ?_).congr fun P E' => ?_⟩
  · simp only [threshold_time, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit,
      Nat.add_sub_cancel_left] at L ⊢
    push_cast at L ⊢
    linarith
  · have h_matrix_eq := degree_preserved_under_substructure E E'
    have := step_valuation_identity E'.1 E'.2.1 (sieve_approximation_bounds.nonvanishing_mod_p_eventually _ hp) (h_matrix_eq ▸ hj)
    rw [E'.2.2.2, h_matrix_eq] at this
    exact this
end sieve_approximation_bounds
end entropy_decomposition_determinant
