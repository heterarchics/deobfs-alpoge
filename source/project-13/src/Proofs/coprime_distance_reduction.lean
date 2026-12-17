module

public import Proofs.coprime_matrix_submodule
public import Proofs.submodule_height_bounds
import Proofs.empty_module_6

@[expose] public section

open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant
namespace euclidean_step_telescoping_bounds
open adelic_structure matrix_step_filtration_foundations matroid_structure_entropy_decomposition_determinant_2.Sub
variable {A : adelic_structure} (d : entropy_structure A) {p : ℤ × ℤ}

theorem coprime_pair_max_nat_abs_ge_one (h : IsCoprime p.1 p.2) : 1 ≤ max p.1.natAbs p.2.natAbs := by
  by_contra hlt
  have h₁ : p.1 = 0 := by omega
  have h₂ : p.2 = 0 := by omega
  rw [h₁, h₂] at h
  exact not_isCoprime_zero_zero h

theorem ht_eq_log_abs_when_first_smaller (h : p.1.natAbs < p.2.natAbs) : ht p = Real.log |(p.2 : ℝ)| := by
  rw [ht, max_eq_right h.le, Nat.cast_natAbs, Int.cast_abs]

theorem matrix_norm_bound_power_max (p : ℤ × ℤ) (j : ℕ) :
    matrix_bounded_by_entropy_decomposition_determinant (pair_to_monomial_matrix (int_pair_to_rat_pair p) (j + 1)) (((max p.1.natAbs p.2.natAbs : ℕ) : ℝ) ^ j) := fun _ i => by
  have h₁ : |(p.1 : ℝ)| ≤ (max p.1.natAbs p.2.natAbs : ℕ) := by
    rw [← Int.cast_abs, ← Nat.cast_natAbs]
    exact_mod_cast le_max_left _ _
  have h₂ : |(p.2 : ℝ)| ≤ (max p.1.natAbs p.2.natAbs : ℕ) := by
    rw [← Int.cast_abs, ← Nat.cast_natAbs]
    exact_mod_cast le_max_right _ _
  have split : j = i + (j + 1 - 1 - i) := by omega
  conv_rhs => rw [split, pow_add]
  simp only [pair_to_monomial_matrix, int_pair_to_rat_pair, Rat.cast_mul, Rat.cast_pow, Rat.cast_intCast, abs_mul, abs_pow]
  gcongr

theorem distance_reduction_coprime (ν : geometric_data A) (h : IsCoprime p.1 p.2) {e : ℕ} {S : A.M.Sub (Fin e)} (hS : A.sub_module_closure_inductive S) :
    d.degree_plus_weighted_log ν (mapped_sub (bidiagonal_matrix p.2 (-p.1) e) S) ≤ d.degree_plus_weighted_log ν S - finite_strict_complete_distance.log_cubed_bound S * ht p + 2 * entropy_bound_m (2 * e + 1) := by
  obtain ⟨s, hs⟩ := coprime_matrix_left_inverse_exists h.symm.neg_right e
  have div := d.almost_leq_div hS h
  rw [← Int.cast_neg, ← map_coprime_matrix_embedding, d.degree_coe_int_eq hS, d.degree_of_right_inverse ν hs hS] at div
  linarith

theorem distance_bound_iterated_coprime (h : IsCoprime p.1 p.2) {j : ℕ} {S : A.M.Sub (Fin (j + 1))} (hS : A.sub_module_closure_inductive S) :
    d.atom_2 S (pair_to_monomial_matrix p (j + 1)) ≤ j * ht p * finite_strict_complete_distance.log_cubed_bound (mapped_sub (pair_to_monomial_matrix p (j + 1)) S) + 2 * entropy_bound_m (j + 2) := by
  have pos : (0 : ℝ) < (max p.1.natAbs p.2.natAbs : ℕ) := by exact_mod_cast coprime_pair_max_nat_abs_ge_one h
  have K := d.d_upper_bound hS (pow_pos pos j) (matrix_norm_bound_power_max p j)
  rw [← map_pair_embedding_commutes, d.degree_coe_int_eq hS, Real.log_pow, Fintype.card_fin, Fintype.card_unit] at K
  rw [ht]
  linarith

def totower_data_probabilistic_independence_bounds (s : ℚ) (R e : ℕ) : Matrix (Fin (2 * R + 1)) (Fin e) ℚ :=
  fun i j => if (i : ℕ) = 2 * R - j then s ^ (j - 2 * R) else 0

theorem anti_diagonal_matrix_norm_one {s : ℚ} (hs : |s| ≤ 1) (R e : ℕ) : matrix_bounded_by_entropy_decomposition_determinant (totower_data_probabilistic_independence_bounds s R e) 1 := fun i j => by
  rw [totower_data_probabilistic_independence_bounds]
  split_ifs
  · exact_mod_cast (abs_pow s _).trans_le (pow_le_one₀ (abs_nonneg s) hs)
  · simp

theorem step_map_matrix_norm_bound {z : A.M.F} {R : ℕ} (hz : is_step_function_matrix_step_filtration_foundations z R) (s : ℚ) (e : ℕ) :
    (singletons_iInf fun j : Fin e => z.step (R - j)).map (totower_data_probabilistic_independence_bounds s R e) ≤ step_submodule_from_function z R := by
  rintro _ ⟨x, hx, rfl⟩
  refine (pi_sub_mem_iff _ _).2 fun i => single_col_in_submodule fun j => ?_
  rw [totower_data_probabilistic_independence_bounds]
  split_ifs with h
  · refine Submodule.smul_mem _ _ ?_
    rcases le_total (j : ℕ) (2 * R) with hj | hj
    · rw [h, Nat.cast_sub hj, show ((2 * R : ℕ) : ℝ) - j - R = R - j by push_cast; ring]
      exact (pi_sub_mem_iff _ _).1 hx j
    · rw [h, Nat.sub_eq_zero_of_le hj, Nat.cast_zero, zero_sub, hz.2.1]
      exact top_sub_contains_all _
  · rw [zero_smul]
    exact Submodule.zero_mem _

theorem coprime_pair_matrix_decomposition {a b : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) (R j : ℕ) : pair_to_monomial_matrix (a, b) (j + 1) =
    (b ^ j * (a / b) ^ R) • (power_matrix_unit_fin (b / a) R * totower_data_probabilistic_independence_bounds (a / b) R (j + 1)) := by
  ext u i
  have hi : (i : ℕ) ≤ j := Nat.lt_succ_iff.1 i.2
  have hs : a / b ≠ 0 := div_ne_zero ha hb
  have entry : (power_matrix_unit_fin (b / a) R * totower_data_probabilistic_independence_bounds (a / b) R (j + 1)) u i = (a / b) ^ ((i : ℤ) - R) := by
    rw [Matrix.mul_apply, Finset.sum_eq_single ⟨2 * R - i, by omega⟩
      (fun l _ hl => by rw [totower_data_probabilistic_independence_bounds, ite_eq_right fun e => hl (Fin.ext e), mul_zero]) (by simp),
      power_matrix_unit_fin, totower_data_probabilistic_independence_bounds, ite_eq_left rfl, ← inv_div a b, inv_zpow', ← zpow_natCast, ← zpow_add₀ hs]
    congr 1
    simp only
    omega
  rw [Matrix.smul_apply, entry, smul_eq_mul, mul_assoc, ← zpow_natCast (a / b) R, ← zpow_add₀ hs, add_sub_cancel,
    zpow_natCast, pair_to_monomial_matrix, add_tsub_cancel_right, div_pow, pow_sub₀ _ hb hi]
  ring

theorem distance_bound_refined_coprime (h₀ : p.1 ≠ 0) (h : p.1.natAbs < p.2.natAbs) {z : A.M.F} {R : ℕ} (fin : A.finite_step_range_condition z)
    (hz : is_step_function_matrix_step_filtration_foundations z R) {j : ℕ} {S : A.M.Sub (Fin (j + 1))} (hS : A.sub_module_closure_inductive S)
    (le : S ≤ singletons_iInf fun i : Fin (j + 1) => z.step (R - i)) :
    d.atom_2 S (pair_to_monomial_matrix p (j + 1)) ≤
      (j * ht p - R * Real.log |((p.2 / p.1 : ℚ) : ℝ)|) * finite_strict_complete_distance.log_cubed_bound (mapped_sub (pair_to_monomial_matrix p (j + 1)) S) +
      d.entropy_with_trivial_index (step_submodule_from_function z R) (power_matrix_unit_fin (p.2 / p.1) R) (mapped_sub (pair_to_monomial_matrix p (j + 1)) S) + 3 * entropy_bound_m (2 * R + 1 + (j + 1)) := by
  have ha : (p.1 : ℚ) ≠ 0 := Int.cast_ne_zero.2 h₀
  have hb : (p.2 : ℚ) ≠ 0 := Int.cast_ne_zero.2 (by omega)
  have hs : |(p.1 / p.2 : ℚ)| ≤ 1 := by
    rw [abs_div, div_le_one (abs_pos.2 hb), ← Int.cast_abs, ← Int.cast_abs, Int.cast_le,
      ← Int.natCast_natAbs, ← Int.natCast_natAbs, Nat.cast_le]
    exact h.le
  have inf := d.height_comparison_with_map (truncation_is_valid fin R) hS (t := power_matrix_unit_fin (p.2 / p.1) R) (t' := pair_to_monomial_matrix (int_pair_to_rat_pair p) (j + 1))
    (mul_ne_zero (pow_ne_zero j hb) (pow_ne_zero R (div_ne_zero ha hb))) (anti_diagonal_matrix_norm_one hs R _)
    ((sub_map_mono _ le).trans (step_map_matrix_norm_bound hz _ _))
    (by rw [← coprime_pair_matrix_decomposition ha hb, int_pair_to_rat_pair, sub_self, sub_comap_zero]; exact le_top)
  have log : Real.log |((p.2 ^ j * (p.1 / p.2) ^ R : ℚ) : ℝ)| =
      j * ht p - R * Real.log |((p.2 / p.1 : ℚ) : ℝ)| := by
    have ha' : (p.1 : ℝ) ≠ 0 := by exact_mod_cast ha
    have hb' : (p.2 : ℝ) ≠ 0 := by exact_mod_cast hb
    push_cast
    simp only [ht_eq_log_abs_when_first_smaller h, Real.log_abs, Real.log_mul (pow_ne_zero j hb') (pow_ne_zero R (div_ne_zero ha' hb')),
      Real.log_pow, Real.log_div ha' hb', Real.log_div hb' ha']
    ring
  rw [log, ← map_pair_embedding_commutes, d.degree_coe_int_eq hS, Fintype.card_fin, Fintype.card_fin] at inf
  linarith

theorem step_bound_at_unit_value {k : ℕ} (E : bounded_matrix_family A k) {v : Fin k} (h : E.degree_shifted_map v = 1) (e : ℕ) :
    E.atom_collection e ≤ singletons_iInf fun j : Fin e => (E.z v).step (E.R v - j) := by
  refine (iInf_le _ v).trans_eq ?_
  rw [E.cast, ← map_gl_matrix_embedding, h, charpoly_one_x, matrix_map_int_to_ring, Matrix.map_one _ Int.cast_zero Int.cast_one, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_one]

theorem log_inequality_bound_padic_matrix_height_bounds_2 (R : ℕ) : (2 * R : ℕ) * (5 * entropy_bound_m (4 * R + 1)) ≤ 200 * (R : ℝ) ^ 2 * Real.log (2 * R) := by
  rcases R.eq_zero_or_pos with rfl | hR
  · simp
  have h : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have h₁ : Real.log (2 * (4 * R + 1)) ≤ 4 * Real.log (2 * R) := by
    have : (R : ℝ) ≤ R ^ 4 := le_self_pow₀ h (by norm_num)
    calc Real.log (2 * (4 * R + 1)) ≤ Real.log ((2 * R) ^ 4) := Real.log_le_log (by positivity) (by linarith)
      _ = 4 * Real.log (2 * R) := by rw [Real.log_pow]; norm_num
  have h₂ : entropy_bound_m (4 * R + 1) ≤ 5 * R * (4 * Real.log (2 * R)) := by
    rw [entropy_bound_m, show ((4 * R + 1 : ℕ) : ℝ) = 4 * R + 1 by push_cast; ring]
    exact mul_le_mul (by linarith) h₁ (Real.log_nonneg (by linarith)) (by positivity)
  push_cast
  nlinarith

end euclidean_step_telescoping_bounds
end entropy_decomposition_determinant
