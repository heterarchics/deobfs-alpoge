module
public import Proofs.coprime_matrix_submodule
public import Proofs.height_sublattice_bounds
import Proofs.empty_module_8

@[expose] public section

open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant
namespace euclidean_step_telescoping_bounds
open matroid_structure_entropy_decomposition_determinant_3 matrix_step_filtration_foundations matroid_structure_entropy_decomposition_determinant_4.Sub
variable {A : matroid_structure_entropy_decomposition_determinant_3} (d : entropy_structure A) {p : ℤ × ℤ}

theorem coprime_pair_max_natAbs_ge_one_euclidean_step_telescoping_bounds (h : IsCoprime p.1 p.2) : 1 ≤ max p.1.natAbs p.2.natAbs := by
  by_contra
  exact not_isCoprime_zero_zero (by rwa [show p.1 = 0 by omega, show p.2 = 0 by omega] at h)

theorem ht_eq_log_abs_when_first_smaller (h : p.1.natAbs < p.2.natAbs) : ht p = Real.log |(p.2 : ℝ)| := by
  rw [ht, max_eq_right h.le, Nat.cast_natAbs, Int.cast_abs]

theorem lattice_point_in_scaled_ball (p : ℤ × ℤ) (j : ℕ) :
    matrix_bounded_by_entropy_decomposition_determinant (row_vector_from_pair (int_pair_to_rat_pair p) (j + 1)) (((max p.1.natAbs p.2.natAbs : ℕ) : ℝ) ^ j) := by
  intro _ i
  have le : ∀ x : ℤ, x.natAbs ≤ max p.1.natAbs p.2.natAbs → |(x : ℝ)| ≤ (max p.1.natAbs p.2.natAbs : ℕ) :=
    fun x hx => by rw [← Int.cast_abs, ← Nat.cast_natAbs]; exact_mod_cast hx
  simp only [row_vector_from_pair, int_pair_to_rat_pair, Rat.cast_mul, Rat.cast_pow, Rat.cast_intCast, abs_mul, abs_pow, Nat.add_sub_cancel]
  refine (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (le _ (le_max_left _ _)) _)
    (pow_le_pow_left₀ (abs_nonneg _) (le _ (le_max_right _ _)) _) (by positivity) (by positivity)).trans_eq ?_
  rw [← pow_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.1 i.2)]

theorem height_drop_after_step (ν : geometric_data A) (h : IsCoprime p.1 p.2) {e : ℕ} {S : A.M.Sub (Fin e)} (hS : A.sub_module_closure_inductive S) :
    d.degree_plus_weighted_log ν (g_S_bound (bidiagonal_matrix p.2 (-p.1) e) S) ≤ d.degree_plus_weighted_log ν S - finite_strict_complete_distance.is_pow_of_succ S * ht p + 2 * entropy_bound_m (2 * e + 1) := by
  obtain ⟨s, hs⟩ := coprime_matrix_left_inverse h.symm.neg_right e
  have split := d.degree_right_inverse_formula ν hs hS
  have low := d.approx_le_div hS h
  rw [← Int.cast_neg, ← int_to_field_shift_map, d.height_coe_integer_matrix hS] at low
  linarith

theorem height_bound_stepped_submodule (h : IsCoprime p.1 p.2) {j : ℕ} {S : A.M.Sub (Fin (j + 1))} (hS : A.sub_module_closure_inductive S) :
    d.lub_value S (row_vector_from_pair p (j + 1)) ≤ j * ht p * finite_strict_complete_distance.is_pow_of_succ (g_S_bound (row_vector_from_pair p (j + 1)) S) + 2 * entropy_bound_m (j + 2) := by
  have pos : (0 : ℝ) < ((max p.1.natAbs p.2.natAbs : ℕ) : ℝ) ^ j := pow_pos (by exact_mod_cast coprime_pair_max_natAbs_ge_one_euclidean_step_telescoping_bounds h) _
  have up := d.height_upper_bound_height_and_prime_bounds hS pos (lattice_point_in_scaled_ball p j)
  rw [← int_to_field_companion_map, d.height_coe_integer_matrix hS, Real.log_pow, Fintype.card_fin, Fintype.card_unit] at up
  rw [ht]
  linarith

def toflat_sequence (s : ℚ) (R e : ℕ) : Matrix (Fin (2 * R + 1)) (Fin e) ℚ :=
  fun i j => if (i : ℕ) = 2 * R - j then s ^ (j - 2 * R) else 0

theorem to_bounded_by_one {s : ℚ} (hs : |s| ≤ 1) (R e : ℕ) : matrix_bounded_by_entropy_decomposition_determinant (toflat_sequence s R e) 1 := by
  have hs' : |(s : ℝ)| ≤ 1 := by rw [← Rat.cast_abs]; exact_mod_cast hs
  intro i j
  simp only [toflat_sequence]
  split_ifs
  · rw [Rat.cast_pow, abs_pow]
    exact pow_le_one₀ (abs_nonneg _) hs'
  · simp

theorem step_map_bounded_by_weight {z : A.M.F} {R : ℕ} (hz : is_step_function_matrix_step_filtration_foundations z R) (s : ℚ) (e : ℕ) :
    (singletons_iInf fun j : Fin e => z.step (R - j)).map (toflat_sequence s R e) ≤ step_submodule_from_function z R := by
  refine matroid_structure_entropy_decomposition_determinant_4.Sub.sub_le_iff_mem.2 fun y hy => ?_
  obtain ⟨x, hx, rfl⟩ := matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists.1 hy
  rw [matrix_step_filtration_foundations.pi_mem_iff_forall] at hx
  refine (matrix_step_filtration_foundations.pi_mem_iff_forall _ _).2 fun i => scalar_matrix_membership fun j => ?_
  simp only [toflat_sequence]
  split_ifs with hij
  · refine Submodule.smul_mem _ _ ?_
    by_cases hj : (j : ℕ) ≤ 2 * R
    · have : ((i : ℕ) : ℝ) - R = R - (j : ℕ) := by
        rw [hij, Nat.cast_sub hj]
        push_cast
        ring
      rw [this]
      exact hx j
    · have : (i : ℕ) = 0 := by omega
      rw [this, Nat.cast_zero, zero_sub, hz.2.1]
      exact matroid_structure_entropy_decomposition_determinant_4.Sub.mem_top_submodule_lattice_operations_2 _
  · rw [zero_smul]
    exact Submodule.zero_mem _

theorem lattice_step_decomposition {a b : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) (R j : ℕ) : row_vector_from_pair (a, b) (j + 1) =
    (b ^ j * (a / b) ^ R) • (power_matrix_unit_fin (b / a) R * toflat_sequence (a / b) R (j + 1)) := by
  have hx : a / b ≠ 0 := div_ne_zero ha hb
  ext _ k
  have hk : (k : ℕ) ≤ j := Nat.lt_succ_iff.1 k.2
  simp only [row_vector_from_pair, Matrix.smul_apply, Matrix.mul_apply, power_matrix_unit_fin, toflat_sequence, smul_eq_mul, mul_ite, mul_zero]
  rw [Finset.sum_eq_single ⟨2 * R - k, by omega⟩ (fun i _ hi => by simp only [ne_eq, Fin.ext_iff] at hi; simp [hi])
    (fun h => absurd (Finset.mem_univ _) h)]
  simp only [↓reduceIte]
  have lhs : a ^ (k : ℕ) * b ^ (j - k) = b ^ j * (a / b) ^ (k : ℕ) := by
    rw [div_pow, show b ^ j = b ^ (k : ℕ) * b ^ (j - k) by rw [← pow_add, Nat.add_sub_cancel' hk]]
    field_simp
  rw [Nat.add_sub_cancel, lhs, ← inv_div a b, inv_zpow', ← zpow_natCast (a / b) R, ← zpow_natCast (a / b) (k - 2 * R),
    ← zpow_natCast (a / b) k, mul_assoc, ← zpow_add₀ hx, ← zpow_add₀ hx]
  congr 2
  omega

theorem height_bound_with_log_correction_euclidean_step_telescoping_bounds (h₀ : p.1 ≠ 0) (h : p.1.natAbs < p.2.natAbs) {z : A.M.F} {R : ℕ} (fin : A.finite_step_range_condition z)
    (hz : is_step_function_matrix_step_filtration_foundations z R) {j : ℕ} {S : A.M.Sub (Fin (j + 1))} (hS : A.sub_module_closure_inductive S)
    (le : S ≤ singletons_iInf fun i : Fin (j + 1) => z.step (R - i)) :
    d.lub_value S (row_vector_from_pair p (j + 1)) ≤
      (j * ht p - R * Real.log |((p.2 / p.1 : ℚ) : ℝ)|) * finite_strict_complete_distance.is_pow_of_succ (g_S_bound (row_vector_from_pair p (j + 1)) S) +
      d.entropy_with_trivial_index (step_submodule_from_function z R) (power_matrix_unit_fin (p.2 / p.1) R) (g_S_bound (row_vector_from_pair p (j + 1)) S) + 3 * entropy_bound_m (2 * R + 1 + (j + 1)) := by
  have h₂ : p.2 ≠ 0 := fun e => by rw [e] at h; simp at h
  have a0 : (p.1 : ℚ) ≠ 0 := Int.cast_ne_zero.2 h₀
  have index_three : (p.2 : ℚ) ≠ 0 := Int.cast_ne_zero.2 h₂
  have small : |(p.1 : ℚ) / p.2| ≤ 1 := by
    rw [abs_div, div_le_one (abs_pos.2 index_three), ← Int.cast_abs, ← Int.cast_abs, Int.cast_le, Int.abs_eq_natAbs,
      Int.abs_eq_natAbs]
    exact_mod_cast h.le
  have q0 : (p.2 : ℚ) ^ j * ((p.1 : ℚ) / p.2) ^ R ≠ 0 := mul_ne_zero (pow_ne_zero _ index_three) (pow_ne_zero _ (div_ne_zero a0 index_three))
  have up := d.height_sublattice_matrix_bound (t := power_matrix_unit_fin ((p.2 : ℚ) / p.1) R) (t' := row_vector_from_pair (int_pair_to_rat_pair p) (j + 1)) (lattice_construction_is_lattice fin R)
    hS q0 (to_bounded_by_one small R (j + 1)) ((matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ le).trans (step_map_bounded_by_weight hz _ _))
    (by rw [show int_pair_to_rat_pair p = ((p.1 : ℚ), (p.2 : ℚ)) from rfl, lattice_step_decomposition a0 index_three, sub_self, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_zero_eq_top]; exact le_top)
  rw [← int_to_field_companion_map, d.height_coe_integer_matrix hS, Fintype.card_fin, Fintype.card_fin] at up
  have nonvanishing_log_representation : Real.log |(((p.2 : ℚ) ^ j * ((p.1 : ℚ) / p.2) ^ R : ℚ) : ℝ)| =
      j * ht p - R * Real.log |((p.2 / p.1 : ℚ) : ℝ)| := by
    have a1 : |(p.1 : ℝ)| ≠ 0 := abs_ne_zero.2 (Int.cast_ne_zero.2 h₀)
    have choice_2_aI1_n1_le_k0_2T : |(p.2 : ℝ)| ≠ 0 := abs_ne_zero.2 (Int.cast_ne_zero.2 h₂)
    rw [ht_eq_log_abs_when_first_smaller h]
    push_cast
    rw [abs_mul, abs_pow, abs_pow, abs_div, abs_div, Real.log_mul (pow_ne_zero _ choice_2_aI1_n1_le_k0_2T) (pow_ne_zero _ (div_ne_zero a1 choice_2_aI1_n1_le_k0_2T)),
      Real.log_pow, Real.log_pow, Real.log_div a1 choice_2_aI1_n1_le_k0_2T, Real.log_div choice_2_aI1_n1_le_k0_2T a1]
    ring
  rw [nonvanishing_log_representation] at up
  linarith

theorem ext_class_step_bound {k : ℕ} (E : bounded_matrix_family A k) {v : Fin k} (h : E.parameterized_level_map v = 1) (e : ℕ) :
    E.step_infimum_submodule e ≤ singletons_iInf fun j : Fin e => (E.z v).step (E.R v - j) := by
  have hg : E.g v = 1 := by rw [E.cast v, h, matrix_map_int_to_ring, Matrix.map_one Int.cast Int.cast_zero Int.cast_one]
  refine (iInf_le _ v).trans ?_
  rw [hg, matrix_fn_identity, matroid_structure_entropy_decomposition_determinant_4.Sub.map_one_eq_self]

theorem real_inequality_bound_log_real_inequality_bounds (R : ℕ) : (2 * R : ℕ) * (5 * entropy_bound_m (4 * R + 1)) ≤ 200 * (R : ℝ) ^ 2 * Real.log (2 * R) := by
  rcases Nat.eq_zero_or_pos R with rfl | hR
  · simp [entropy_bound_m]
  have geometric_fiber_pullbacks : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have relative_measure_of_cell_submodule : 0 ≤ Real.log (2 * R) := Real.log_nonneg (by linarith)
  have h_zero_smul : 0 ≤ Real.log (2 * ((4 * R + 1 : ℕ) : ℝ)) := Real.log_nonneg (by push_cast; linarith)
  have analytic_coordinate_subalgebra : Real.log (2 * ((4 * R + 1 : ℕ) : ℝ)) ≤ 4 * Real.log (2 * R) := by
    rw [show (4 : ℝ) * Real.log (2 * R) = Real.log ((2 * R) ^ 4) by rw [Real.log_pow]; norm_num]
    refine Real.log_le_log (by positivity) ?_
    push_cast
    nlinarith [mul_le_mul geometric_fiber_pullbacks geometric_fiber_pullbacks zero_le_one (by linarith : (0 : ℝ) ≤ R)]
  simp only [entropy_bound_m]
  push_cast at h_zero_smul analytic_coordinate_subalgebra ⊢
  nlinarith [mul_le_mul_of_nonneg_left analytic_coordinate_subalgebra (by positivity : (0 : ℝ) ≤ 10 * R * (4 * R + 1)),
    mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ R - 1) (by linarith : (0 : ℝ) ≤ R)) relative_measure_of_cell_submodule]

end euclidean_step_telescoping_bounds
end entropy_decomposition_determinant
