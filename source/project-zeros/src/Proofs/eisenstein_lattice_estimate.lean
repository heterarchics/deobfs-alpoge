module

public import Proofs.block_diagonal_determinant
import Proofs.submodule_reindex_swap

@[expose] public section

open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant
namespace eisenstein_lattice_construction
open matroid_structure_entropy_decomposition_determinant_3 matroid_structure_entropy_decomposition_determinant_4.Sub Matrix
variable {A : matroid_structure_entropy_decomposition_determinant_3} {y z : A.M.F} {R₀ R₁ e : ℕ}

def matrix_row_entry (x : ℚ) (R₀ e j : ℕ) : Matrix (Fin (2 * R₀ + 1)) (Fin e) ℚ := of fun k i =>
  if k.1 = 2 * R₀ - i.1 then i.1.choose j / 2 ^ e * x⁻¹ ^ (i.1 - 2 * R₀) else 0
def scaling (c x : ℚ) (R₀ e j : ℕ) : ℚ := 2 ^ e * c ^ ((e : ℤ) - 1 - j) * x ^ ((j : ℤ) - R₀)

theorem matrix_construction_bounded_by_one {x : ℚ} (hx : 1 ≤ x) (j : ℕ) : matrix_bounded_by_entropy_decomposition_determinant (matrix_row_entry x R₀ e j) 1 := by
  intro k i
  simp only [matrix_row_entry, of_apply]
  split_ifs
  · have h : |(i.1.choose j / 2 ^ e * x⁻¹ ^ (i.1 - 2 * R₀) : ℚ)| ≤ 1 := by
      rw [abs_of_nonneg (by positivity)]
      exact mul_le_one₀ ((div_le_one (by positivity)).2 <| by
        exact_mod_cast (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right two_pos i.2.le))
        (by positivity)
        (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hx))
    exact_mod_cast h
  · simp
theorem map_bound_by (hy : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y R₀) (x : ℚ) (j : ℕ) :
    (galois_equivariance_basis_repr y R₀ e).map (matrix_row_entry x R₀ e j) ≤ step_submodule_from_function y R₀ := by
  refine sup_map_matrix_inequality fun k i hk => ?_
  have hk' : k.1 = 2 * R₀ - i.1 := by
    by_contra h
    exact hk (by simp [matrix_row_entry, h])
  rcases le_or_gt i.1 (2 * R₀) with h | h
  · refine le_of_eq (congrArg _ ?_)
    rw [hk', Nat.cast_sub h]
    push_cast
    ring
  · rw [show ((k.1 : ℕ) : ℝ) - R₀ = -R₀ by rw [hk', Nat.sub_eq_zero_of_le h.le]; simp, hy.2.1]
    exact le_top
theorem factorization_eisenstein_lattice_construction {a c : ℚ} (ha : a ≠ 0) (hc : c ≠ 0) {q : ℕ} (h : q ≤ e) (j : Fin q) (i : Fin e) :
    truncated_binomial_matrix a c q e j i =
      scaling c (c / a) R₀ e j * (power_matrix_unit_fin (c / a) R₀ * matrix_row_entry (c / a) R₀ e j) () i := by
  have hx : (c / a : ℚ) ≠ 0 := div_ne_zero hc ha
  rw [truncated_binomial_entry_formula h, Matrix.mul_apply,
    Finset.sum_eq_single ⟨2 * R₀ - i.1, by omega⟩ (fun k _ hk => by
      simp only [matrix_row_entry, of_apply]
      rw [if_neg fun h' => hk (Fin.ext h'), mul_zero]) (by simp)]
  simp only [power_matrix_unit_fin, matrix_row_entry, of_apply, if_true]
  rcases lt_or_ge i.1 j with hij | hij
  · rw [Nat.choose_eq_zero_of_lt hij]
    simp
  rw [mul_left_comm ((c / a) ^ (_ : ℤ)), inv_pow, ← zpow_natCast (c / a) (i.1 - 2 * R₀),
    ← _root_.zpow_neg, ← zpow_add₀ hx, scaling, mul_mul_mul_comm, ← zpow_add₀ hx,
    show (e : ℤ) - 1 - j = ((e - 1 - i.1 + (i.1 - j) : ℕ) : ℤ) by omega,
    show ((j : ℕ) : ℤ) - R₀ + (((2 * R₀ - i.1 : ℕ) : ℤ) - R₀ + -((i.1 - 2 * R₀ : ℕ) : ℤ)) =
      -((i.1 - j : ℕ) : ℤ) by omega, _root_.zpow_neg, zpow_natCast, zpow_natCast, div_pow]
  field_simp
  ring
theorem log_formula_eisenstein_lattice_construction {a c : ℕ} (ha : 0 < a) (hc : 0 < c) (j : ℕ) : Real.log (scaling c (c / a) R₀ e j) =
    e * Real.log 2 + (e - 1 - j) * Real.log c + (j - R₀) * Real.log (c / a) := by
  rw [scaling]
  push_cast
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_zpow, Real.log_zpow]
  push_cast
  ring
variable (d : entropy_structure A) {Γ : A.M.Sub (Fin e)}

theorem main_lattice_estimate {a c : ℕ} (ha : 0 < a) (hac : a ≤ c) (he : 2 * R₁ ≤ e) (hΓ : A.sub_module_closure_inductive Γ)
    (successor_x : A.finite_step_range_condition y) (hy : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y R₀) (cubic_polynomial_log_height_main_inequality : A.finite_step_range_condition z) (le : Γ ≤ galois_equivariance_basis_repr y R₀ e)
    (top : Γ.map (truncated_binomial_matrix (a : ℚ) c (2 * R₁) e) ⊔ matrix_step_filtration_foundations.reverse_window_sequence z R₁ = ⊤) {m : ℝ}
    (h_entropy_bound_5 : d.entropy_adjusted_by_matrix (step_submodule_from_function y R₀) (power_matrix_unit_fin (c / a) R₀) ≤ y.step_mean * Real.log (c / a) + m) :
    ∃ q : ℚ, 0 < q ∧
    d.entropy_adjusted_by_matrix (add_bounded_sub_properties Γ (matrix_step_filtration_foundations.reverse_window_sequence z R₁)) (fromCols (truncated_binomial_matrix (a : ℚ) c (2 * R₁) e) (q • 1)) -
        finite_strict_complete_distance.is_pow_of_succ (matrix_step_filtration_foundations.reverse_window_sequence z R₁) * Real.log q ≤
      ∑ j, sub_mod_rank z R₁ j *
          (e * Real.log 2 + (e - 1 - j) * Real.log c - (R₀ - j - y.step_mean) * Real.log (c / a)) -
        d.cross_entropy_sum z y R₁ R₀ (c / a) + 2 * R₁ * (m + 3 * entropy_bound_m (4 * R₀ + 3)) +
        3 * entropy_bound_m ((2 * R₀ + 2) * (2 * R₁) + (e + 2 * R₁)) := by
  have hc : 0 < c := ha.trans_le hac
  have hx1 : (1 : ℚ) ≤ c / a := (one_le_div (by positivity)).2 (by exact_mod_cast hac)
  have eval2_homogeneous_scaling_compatible_embedding_lifting (j : Fin (2 * R₁)) : 0 < scaling c (c / a) R₀ e j := by
    unfold scaling
    positivity
  obtain ⟨q, hq, hn⟩ := unique_index (power_matrix_unit_fin (c / a) R₀) eval2_homogeneous_scaling_compatible_embedding_lifting
  refine ⟨q, hq, ?_⟩
  have h_regulator_bound := lattice_construction_is_lattice successor_x R₀
  have ht := sub_module_map_is_top hy (zero_lt_one.trans_le hx1).ne'
  have hU (j : Fin (2 * R₁)) : A.sub_module_closure_inductive (z.step (R₁ - j)) := cubic_polynomial_log_height_main_inequality.2 _
  have diagonal_product := determinant_upper_bound_multi_block d hΓ h_regulator_bound ht hU (q := q) (ne_of_gt <| eval2_homogeneous_scaling_compatible_embedding_lifting ·) (matrix_construction_bounded_by_one hx1 ·)
    (fun _ => (sub_map_mono _ le).trans (map_bound_by hy _ _))
    (factorization_eisenstein_lattice_construction (by positivity) (by positivity) he)
    (by rw [sub_map_fromCols_eq_sup, map_smul_eq_map hq.ne'.isUnit, matroid_structure_entropy_decomposition_determinant_4.Sub.map_one_eq_self]; exact top)
  simp only [Fintype.card_fin] at diagonal_product
  rw [show 2 * R₀ + 1 + 1 = 2 * R₀ + 2 by omega] at diagonal_product
  rw [entropy_structure.cross_entropy_sum]
  set S₀ := step_submodule_from_function y R₀
  set t := power_matrix_unit_fin (c / a) R₀
  have almost_everywhere_combined_bound : ∀ j : Fin (2 * R₁),
      d.entropy_adjusted_by_matrix (add_bounded_sub_properties S₀ (z.step (R₁ - j))) (fromCols (scaling c (c / a) R₀ e j • t) (q • 1)) ≤
      sub_mod_rank z R₁ j *
          (e * Real.log 2 + (e - 1 - j) * Real.log c - (R₀ - j - y.step_mean) * Real.log (c / a)) -
        (d.entropy_with_trivial_index S₀ t (z.step (R₁ - j)) - finite_strict_complete_distance.is_pow_of_succ (z.step (R₁ - j)) * (y.step_mean * Real.log (c / a))) +
        finite_strict_complete_distance.is_pow_of_succ (z.step (R₁ - j)) * Real.log q + (m + 3 * entropy_bound_m (4 * R₀ + 3)) := fun j => by
    have h := determinant_upper_bound_single_block d h_regulator_bound ht (hU j) (eval2_homogeneous_scaling_compatible_embedding_lifting j) hq (hn j)
    rw [Fintype.card_fin, show 2 * (2 * R₀ + 1) + 1 = 4 * R₀ + 3 by ring, log_formula_eisenstein_lattice_construction ha hc] at h
    rw [sub_mod_rank]
    linear_combination h + h_entropy_bound_5
  have key := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => almost_everywhere_combined_bound j
  rw [sum_Ioc_reindex_matrix_submodule_construction_3 R₁ fun s : ℝ =>
    d.entropy_with_trivial_index S₀ t (z.step s) - finite_strict_complete_distance.is_pow_of_succ (z.step s) * (y.step_mean * Real.log |((c / a : ℚ) : ℝ)|)]
  simp only [matrix_step_filtration_foundations.reverse_window_sequence, matrix_step_filtration_foundations.card_pi_unit_eq_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_mul] at key ⊢
  push_cast [abs_of_nonneg (by positivity : (0 : ℝ) ≤ c / a)] at key ⊢
  linarith
end eisenstein_lattice_construction
end entropy_decomposition_determinant
