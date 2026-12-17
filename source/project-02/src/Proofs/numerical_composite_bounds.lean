import Proofs.flat_one_index_poly

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.Flat.One.flat_one_degree_and_value_bounds
open MvPolynomial height_bound_monomial_system bounded_height_framework.height_bound_framework bounded_height_framework.height_bound_framework.step_case

theorem exponent_lt {r : ℕ} (f : combinatorial_data_structure r) : f.e ≤ r ^ 2 := by
  obtain ⟨j, _ | i⟩ := f
  · exact Nat.le_self_pow two_ne_zero r
  · exact i.2

theorem in_A_2 {r : ℕ} (q : move_type r) : 0 < masked_perturbed_ratio_flat_main_constructions r q ∧ masked_perturbed_ratio_flat_main_constructions r q ≤ 12 * r ^ 2 + 9 := by
  have h := Nat.le_self_pow two_ne_zero r
  rcases q with i | ⟨⟨j, _ | i⟩, s⟩
  · exact ⟨one_pos, by show 1 ≤ _; omega⟩
  · fin_cases s
    · show 0 < 1 ∧ 1 ≤ _; omega
    · show 0 < 2 ∧ 2 ≤ _; omega
    · show 0 < r + 1 ∧ r + 1 ≤ _; omega
  · have := i.2
    fin_cases s
    · show 0 < 4 ∧ 4 ≤ _; omega
    · show 0 < 8 * ((i : ℕ) + 1) + 9 ∧ 8 * ((i : ℕ) + 1) + 9 ≤ _; omega
    · show 0 < 12 * ((i : ℕ) + 1) + 8 ∧ 12 * ((i : ℕ) + 1) + 8 ≤ _; omega

theorem degree_constraints (t : ℕ) : 324 ≤ digit_weight t ^ 2 ∧
    spectral_decomposition_core (half_power_of_two 3 (composite_bound_at_three_flat_one_main t)) * composite_bound_at_three_flat_one_main t ≤ bound_s_l_m (shifted_composite_expr 3) (composite_bound_at_three_flat_one_main t) (half_power_of_two 3 (composite_bound_at_three_flat_one_main t)) ∧
    bound_s_l_m (shifted_composite_expr 3) (composite_bound_at_three_flat_one_main t) (half_power_of_two 3 (composite_bound_at_three_flat_one_main t)) ≤ bound_m_times_base (shifted_composite_expr 3) (composite_bound_at_three_flat_one_main t) (half_power_of_two 3 (composite_bound_at_three_flat_one_main t)) ∧
    1 ≤ bound_m_times_base (shifted_composite_expr 3) (composite_bound_at_three_flat_one_main t) (half_power_of_two 3 (composite_bound_at_three_flat_one_main t)) ∧
    20 * digit_weight t ^ 2 * bound_m_times_base (shifted_composite_expr 3) (composite_bound_at_three_flat_one_main t) (half_power_of_two 3 (composite_bound_at_three_flat_one_main t)) ≤ frame_degree t := by
  refine ⟨Nat.pow_le_pow_left (show 18 ≤ digit_weight t by unfold digit_weight q_t_bound; omega) 2,
    Nat.mul_le_mul (Nat.le_mul_of_pos_left _ two_pos) (Nat.le_add_right _ _), Nat.le_mul_of_pos_left _ (Nat.succ_pos _),
    ?_, Nat.le_add_right _ _⟩
  unfold bound_m_times_base bound_s_l_m spectral_decomposition_core shifted_composite_expr
  exact Nat.succ_le_of_lt (by positivity)

theorem twenty_f_sq_le_g (t : ℕ) : 20 * digit_weight t ^ 2 ≤ frame_degree t :=
  (Nat.le_mul_of_pos_right _ (degree_constraints t).2.2.2.1).trans (degree_constraints t).2.2.2.2

theorem leading_exponent_weight_max (t : ℕ) (q : move_type (digit_weight t)) : 0 < masked_perturbed_ratio_flat_main_constructions (digit_weight t) q ∧ masked_perturbed_ratio_flat_main_constructions (digit_weight t) q ≤ frame_degree t := by
  have h₁ := in_A_2 q
  have h₂ := twenty_f_sq_le_g t
  have h₃ := (degree_constraints t).1
  omega

theorem composite_bound_at_three_flat_one_degree_and_value_bounds (t : ℕ) : bound_m_times_base (shifted_composite_expr 3) (composite_bound_at_three_flat_one_main t) (half_power_of_two 3 (composite_bound_at_three_flat_one_main t)) ≤ frame_degree t :=
  (Nat.le_mul_of_pos_left _ (by have := (degree_constraints t).1; omega)).trans (degree_constraints t).2.2.2.2

theorem fraction_subtraction_inequality (t : ℕ) (f : combinatorial_data_structure (digit_weight t)) : f.modified_energy_functional (shifted_composite_expr 3) (composite_bound_at_three_flat_one_main t) (half_power_of_two 3 (composite_bound_at_three_flat_one_main t)) ≤ frame_degree t := by
  obtain ⟨-, h₁, h₂, -, h₃⟩ := degree_constraints t
  refine ((Nat.sub_le _ _).trans (Nat.mul_le_mul_left _ ((Nat.sub_le _ _).trans
    (Nat.mul_le_mul_right _ ((Nat.sub_le _ _).trans (exponent_lt f)))))).trans (le_trans ?_ h₃)
  rw [mul_left_comm]
  exact Nat.mul_le_mul (Nat.le_mul_of_pos_left _ (by norm_num)) (h₁.trans h₂)

private theorem monomial_coeff_abs_le_one {ι : Type} (s a : ι →₀ ℕ) {c : ℤ} (hc : |c| ≤ 1) : |(monomial s c).coeff a| ≤ 1 := by
  classical
  rw [coeff_monomial]
  split_ifs
  · exact hc
  · simp

theorem power_degree_bound_predicate (t : ℕ) (q : move_type (digit_weight t)) {n : ℕ} (hn : n ≤ frame_degree t) :
    period_matrix_structure (frame_degree t) (masked_perturbed_ratio_flat_main_constructions (digit_weight t)) (X q ^ n) (n * masked_perturbed_ratio_flat_main_constructions (digit_weight t) q) := by
  refine ⟨(totalDegree_X_pow q n).trans_le hn, fun a => ?_, (isWeightedHomogeneous_X ℤ _ q).pow n, ?_⟩
  · rw [X_pow_eq_monomial]
    exact (monomial_coeff_abs_le_one _ a (by simp)).trans (one_le_pow₀ one_le_two)
  · rw [sq]
    exact Nat.mul_le_mul hn (leading_exponent_weight_max t q).2

theorem field_element_degree_bound_predicate (t : ℕ) (f : combinatorial_data_structure (digit_weight t)) :
    period_matrix_structure (frame_degree t) (masked_perturbed_ratio_flat_main_constructions (digit_weight t)) f.constraint_vector (f.masked_perturbed_ratio_flat_main_constructions 2 + 1) := by
  have h₁ := twenty_f_sq_le_g t
  have h₂ := (degree_constraints t).1
  have h₃ := exponent_lt f
  have h₄ : f.masked_perturbed_ratio_flat_main_constructions 2 ≤ 12 * digit_weight t ^ 2 + 9 := (in_A_2 (.inr (f, 2))).2
  have hw : f.e * f.masked_perturbed_ratio_flat_main_constructions 0 + f.masked_perturbed_ratio_flat_main_constructions 1 = f.masked_perturbed_ratio_flat_main_constructions 2 + 1 := by
    obtain ⟨j, _ | i⟩ := f
    · show digit_weight t * 1 + 2 = digit_weight t + 1 + 1
      omega
    · show (i + 1 : ℕ) * 4 + (8 * (i + 1 : ℕ) + 9) = 12 * (i + 1 : ℕ) + 8 + 1
      omega
  have hrel : f.constraint_vector = monomial (Finsupp.single (.inr (f, 2)) 1 + Finsupp.single (.inl 1) 1) 1 +
      monomial (Finsupp.single (.inr (f, 2)) 1 + Finsupp.single (.inl 0) 1) (-punctured_nhdb_image_power f.1) +
      monomial (Finsupp.single (.inr (f, 0)) f.e + Finsupp.single (.inr (f, 1)) 1) (-1) := by
    simp only [combinatorial_data_structure.constraint_vector, line_chart, monomial_single_add, ← C_mul_X_pow_eq_monomial, map_neg, map_one, eq_intCast,
      Int.cast_one]
    ring
  have bounded_integral_power_and_root : |-punctured_nhdb_image_power f.1| ≤ 1 := by
    generalize f.1 = j
    fin_cases j <;> simp [punctured_nhdb_image_power]
  have total_coeff_degree : ∀ (x y : move_type (digit_weight t)) (i : ℕ) (c : ℤ), i + 1 ≤ frame_degree t →
      (monomial (Finsupp.single x i + Finsupp.single y 1) c).totalDegree ≤ frame_degree t := fun x y i c h =>
    (totalDegree_monomial_le _ _).trans (by
      rw [Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl, Finsupp.sum_single_index rfl,
        Finsupp.sum_single_index rfl]
      exact h)
  have hhom : ∀ (x y : move_type (digit_weight t)) (i : ℕ) (c : ℤ), i * masked_perturbed_ratio_flat_main_constructions (digit_weight t) x + masked_perturbed_ratio_flat_main_constructions (digit_weight t) y = f.masked_perturbed_ratio_flat_main_constructions 2 + 1 →
      (monomial (Finsupp.single x i + Finsupp.single y 1) c).IsWeightedHomogeneous (masked_perturbed_ratio_flat_main_constructions (digit_weight t)) (f.masked_perturbed_ratio_flat_main_constructions 2 + 1) :=
    fun x y i c h => isWeightedHomogeneous_monomial _ _ _ (by
      rw [map_add, Finsupp.weight_single, Finsupp.weight_single, smul_eq_mul, one_smul, h])
  rw [hrel]
  refine ⟨(totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans
      (max_le (total_coeff_degree _ _ _ _ (by omega)) (total_coeff_degree _ _ _ _ (by omega)))) (total_coeff_degree _ _ _ _ (by omega))), fun a => ?_,
    ((hhom _ _ _ _ (by rw [one_mul]; rfl)).add (hhom _ _ _ _ (by rw [one_mul]; rfl))).add (hhom _ _ _ _ hw),
    le_trans (by omega) (Nat.le_self_pow two_ne_zero _)⟩
  rw [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Finsupp.add_apply]
  refine (abs_add_three _ _ _).trans ((add_le_add (add_le_add (monomial_coeff_abs_le_one _ a (by simp))
    (monomial_coeff_abs_le_one _ a bounded_integral_power_and_root)) (monomial_coeff_abs_le_one _ a (by simp))).trans ?_)
  exact le_trans (by norm_num) (pow_le_pow_right₀ one_le_two (show 2 ≤ frame_degree t by omega))

end bounded_height_framework.Flat.One.flat_one_degree_and_value_bounds
