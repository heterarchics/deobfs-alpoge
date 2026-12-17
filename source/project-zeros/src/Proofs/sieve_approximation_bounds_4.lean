module

public import Proofs.sieve_mass_height_bound
public import Proofs.sieve_approximation_bounds_2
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
theorem ht_nonneg_sieve_approximation_bounds_3 (p : ℤ × ℤ) : 0 ≤ ht p := by
  exact Real.log_natCast_nonneg _
theorem sum_of_bound {j R H : ℕ} (hj : j < 2 * R) (hH : 1 ≤ H) (p : ℤ × ℤ) :
    ev_join_meet_defect ((j + 1) * (j + 1 + 2 * R - (j + 1) + 1)) (j + 1 + 2 * R) 1 +
        ev_join_meet_defect (j + 1 + (j + 1 + 2 * R)) (j + 1 + 2 * R) ((2 * H) ^ (2 * R)) +
        ev_join_meet_defect (j + 1 + (j + 1 + 2 * R)) (j + 1) 1 +
        ev_join_meet_defect (j + 1) 1 ((max p.1.natAbs p.2.natAbs : ℕ) ^ j) ≤
      104 * (R + 1) ^ 2 * Real.log (2 * H * (R + 1)) + 2 * (R + 1) * ht p := by
  have key := fun n (hn : n ≤ 4 * (R + 1) ^ 2) => entropy_bound_log_upper hn (by omega) hH
  have e1 := key ((j + 1) * (j + 1 + 2 * R - (j + 1) + 1) + (j + 1 + 2 * R))
    (by rw [Nat.add_sub_cancel_left]; nlinarith)
  have e2 := key (j + 1 + (j + 1 + 2 * R) + (j + 1 + 2 * R)) (by nlinarith)
  have eval_rename_sum_inr_eq_aeval_map := key (j + 1 + (j + 1 + 2 * R) + (j + 1)) (by nlinarith)
  have bounded_rational_projection_from_linear_map := key (j + 1 + 1) (by nlinarith)
  have h_approx_bound_24 := ht_nonneg_sieve_approximation_bounds_3 p
  have h_apply_3 : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have h_last_bound_3 : 0 ≤ Real.log (2 * H) := Real.log_nonneg (by linarith)
  have l_ne_one : Real.log (2 * H) ≤ Real.log (2 * H * ((R : ℝ) + 1)) :=
    Real.log_le_log (by positivity) (by nlinarith)
  have hc : ((j + 1 + 2 * R : ℕ) : ℝ) * (2 * R) ≤ 8 * ((R : ℝ) + 1) ^ 2 := by
    exact_mod_cast (by nlinarith : (j + 1 + 2 * R) * (2 * R) ≤ 8 * (R + 1) ^ 2)
  have t2 := mul_le_mul hc l_ne_one h_last_bound_3 (by positivity)
  have symplectic_action_implies_matrix_en := mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : j ≤ 2 * (R + 1)) :
    (j : ℝ) ≤ 2 * ((R : ℝ) + 1)) h_approx_bound_24
  simp only [ev_join_meet_defect, Real.log_one, mul_zero, zero_add, Nat.cast_pow, Real.log_pow, Nat.cast_one,
    one_mul]
  unfold ht at h_approx_bound_24 symplectic_action_implies_matrix_en ⊢
  push_cast at e1 e2 eval_rename_sum_inr_eq_aeval_map bounded_rational_projection_from_linear_map hc t2 symplectic_action_implies_matrix_en h_approx_bound_24 ⊢
  nlinarith
variable {A : matroid_structure_entropy_decomposition_determinant_3} (d : entropy_structure A) {k : ℕ} (E : bounded_matrix_family A k)

abbrev polynomial_tools (P : Nat.Primes) : Type := {E' : matrix_step_function_data_structure (A.res P).M k // E.matrix_family_local_compat P E'}

def pred_B (C : ℝ) : ℝ := ∑ v, d.D (E.z v) + C * E.total_rank_sum ^ 2 * Real.log (2 * E.H * E.total_rank_sum)

theorem epsilon_existence_for_degree_bound {C : ℝ} (hC : d.sieve_decomposition_property C) {e : ℕ} (he : e ≤ 2 * E.total_rank_sum + 1) (hR : 1 ≤ E.total_rank_sum) :
    ∃ ε, sub_approximation_data d (E.step_infimum_submodule e) (fun P (E' : polynomial_tools E P) => E'.1.step_infimum_submodule e) ε (2 * pred_B d E C) := by
  obtain ⟨total_coeff_degree, δ, h_delta_nonneg_3, h_comp_witness, hδ⟩ := hC E e he hR
  refine ⟨δ, field_element_membership E.tomatrix_step_function_data_structure E.fin e, h_delta_nonneg_3, fun s => ?_, fun P E' => ?_⟩
  · have := h_comp_witness s
    rw [Finset.sum_neg_distrib] at total_coeff_degree
    unfold pred_B
    linarith
  · have le := reduction_degree_bound E P E'.1 E'.2 e
    simp only [valued_lattice.D1_lt_d, finite_strict_complete_distance.val_unfold, sup_eq_right.2 le, inf_eq_left.2 le, A.preserves_lattice_configuration_box_element]
    linarith [hδ P E'.1 E'.2, h_delta_nonneg_3 P]
theorem coprime_pair_nonzero_in_field_sieve_approximation_bounds_3_3 (K : Type) [Field K] {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2) :
    ((p.1 : K), (p.2 : K)) ≠ 0 := by
  intro h
  simp only [Prod.mk_eq_zero] at h
  obtain ⟨a, b, hab⟩ := hp
  simpa [h] using congrArg (Int.cast : ℤ → K) hab
theorem degree_preserved_under_substructure {P : Nat.Primes} (E' : polynomial_tools E P) : E'.1.total_rank_sum = E.total_rank_sum := by
  simp only [matrix_step_filtration_foundations.matrix_step_function_data_structure.total_rank_sum, E'.2.2.2]
def threshold_time (C : ℝ) (p : ℤ × ℤ) : ℝ := (2 * E.total_rank_sum + 1) * (2 * pred_B d E C) +
  (104 * (E.total_rank_sum + 1) ^ 2 * Real.log (2 * E.H * (E.total_rank_sum + 1)) + 2 * (E.total_rank_sum + 1) * ht p)

theorem epsilon_existence_for_coprime_step {C : ℝ} (hC : d.sieve_decomposition_property C) {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2) {j : ℕ}
    (hj : j < 2 * E.total_rank_sum) :
    ∃ ε, sub_approximation_data d ((E.mk_step_function_data.support_pair (int_pair_to_rat_pair p)).step (E.total_rank_sum - j))
      (fun P (E' : polynomial_tools E P) => (E'.1.mk_step_function_data.support_pair (p.1, p.2)).step (E.total_rank_sum - j)) ε (threshold_time d E C p) := by
  have hR : 1 ≤ E.total_rank_sum := by omega
  have hH := matrix_submodule_construction.H_at_least_one E hR
  have hM : (1 : ℝ) ≤ ((max p.1.natAbs p.2.natAbs : ℕ) : ℝ) ^ j :=
    one_le_pow₀ (Nat.one_le_cast.2 (Nat.pos_of_ne_zero fun h => by
      simp_all [not_isCoprime_zero_zero]))
  obtain ⟨ε, h0⟩ := epsilon_existence_for_degree_bound d E hC (e := j + 1) (by omega) hR
  obtain ⟨ε', h2⟩ := ((h0.nsmul_2 _).g_S_bound (integral_scaling_preserves_relation (j + 1) (j + 1 + 2 * E.total_rank_sum)) le_rfl
    (denominator_bound_shift _ _)).preimage_2 (poly_coeff_matrix_matrix_step_filtration_foundations (prod_matrix_entry_pow E.parameterized_level_map E.R) (j + 1) (j + 1 + 2 * E.total_rank_sum))
    (one_le_pow₀ (by norm_cast; omega)) (denominator_bound_height E _ _)
  have L := sum_of_bound hj hH p
  rw [show int_pair_to_rat_pair p = ((p.1 : ℚ), (p.2 : ℚ)) from rfl,
    step_valuation_identity E.tomatrix_step_function_data_structure E.cast (sieve_approximation_bounds.coprime_pair_nonzero_in_field_sieve_approximation_bounds_3_3 ℚ hp) hj]
  refine ⟨_, ((h2.g_S_bound (row_vector_from_pair p (j + 1)) hM (lattice_point_in_scaled_ball p j)).mono ?_).congr fun P E' => ?_⟩
  · simp only [threshold_time, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit,
      Nat.add_sub_cancel_left] at L ⊢
    push_cast at L ⊢
    linarith
  · have h_matrix_eq := degree_preserved_under_substructure E E'
    have := step_valuation_identity E'.1 E'.2.1 (sieve_approximation_bounds.coprime_pair_nonzero_in_field_sieve_approximation_bounds_3_3 _ hp) (h_matrix_eq ▸ hj)
    rw [E'.2.2.2, h_matrix_eq] at this
    exact this
end sieve_approximation_bounds
end entropy_decomposition_determinant
