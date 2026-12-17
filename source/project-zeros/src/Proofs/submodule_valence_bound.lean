module
public import Proofs.evaluation_subspace_matrix
public import Proofs.upper_triangular_power_product
public import Proofs.house_bound_infrastructure
public import Proofs.submodule_pad_reindex
public import Proofs.series_coefficient_truncation
public import Proofs.step_valuation_extension
public import Proofs.rank_extension_decomposition
public import Proofs.rat_integral_step_formula
public import Proofs.step_projection_volume

@[expose] public section

noncomputable section
open MeasureTheory Polynomial
open scoped BigOperators NumberField NNReal ENNReal

namespace spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.evaluation_subspace_2

open entropy_decomposition_determinant additive_combinatorics_sieve additive_combinatorics_sieve.Field normed_smul_metric_space

namespace galois_compositum_lift
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : masking_structure L) {k : ℕ}

theorem equals_submodule_valence (E : h.matrix_family_structure k) (R : ℕ) (hz : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (E.z v) R) :
    combined_subspace h E E.z R = submodule_step_entropy_bounds.sub_infimum E (fun _ => 1) (R : ℤ) (matrix_dim k R) := by
  rw [eq_infimum h E E.z R hz]
  simp only [submodule_step_entropy_bounds.sub_infimum, submodule_step_entropy_bounds.sub_step, subspace_from_step_function, Nat.cast_one, mul_one]

theorem of_family_with_E (E : h.matrix_family_structure k) (R : ℕ) (hz : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (E.z v) R) : h.W.sub_module_closure_inductive (full_subspace h E E.z R) := by
  have hw : h.W.sub_module_closure_inductive (combined_subspace h E E.z R) := by
    rw [equals_submodule_valence h E R hz]
    exact submodule_step_entropy_bounds.valuation_of_construction E _ _ _
  unfold full_subspace
  exact matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.comap _ hw

theorem submodule_to_unit_step_function_formula (E : h.matrix_family_structure k) (h₀ : E.twisted_all_steps_in_complement (0, 1)) (R : ℕ)
    (hz : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (E.z v) (R * (fun _ : Fin k => 1) v)) {r i : ℕ} (hi : i < r) :
    submodule_step_entropy_bounds.chain_equals h i (submodule_step_entropy_bounds.sub_infimum E (fun _ => 1) (R : ℤ) r) =
      (E.support_pair (0, 1)).step (((k * R : ℕ) : ℝ) - ((r - 1 - i : ℕ) : ℝ)) := by
  have hte := submodule_step_entropy_bounds.shift_decrement_index E h₀ (fun _ => 1) (R : ℤ) (e := r) (i := i) hi.le
  have hf := submodule_step_entropy_bounds.rank_extension_step_decomposition.step_equals_submodule_map E h₀ (fun _ => 1) R hz (r - 1 - i)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hf
  rw [mul_comm R k] at hf
  have hr : r - 1 - i + 1 = r - i := by omega
  rw [hr] at hf
  rw [hf]
  simp only [submodule_step_entropy_bounds.chain_equals, hte, submodule_step_entropy_bounds.toF_eq_identity]

theorem sum_equals_negative_valence (E : h.matrix_family_structure k) (h₀ : E.twisted_all_steps_in_complement (0, 1)) (R : ℕ) (hz : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (E.z v) R) :
    ∑ i ∈ Finset.range (matrix_dim k R), h.normalized_degree (submodule_step_entropy_bounds.chain_equals h i (full_subspace h E E.z R)) = -h.rat_integral_def (E.support_pair (0, 1)) := by
  let E' : h.matrix_family_structure k := { E with R := fun _ => R, int := hz }
  have h₀' : E'.twisted_all_steps_in_complement (0, 1) := h₀
  have last_component_7 : E'.support_pair (0, 1) = E.support_pair (0, 1) := submodule_step_entropy_bounds.rank_extension_step_decomposition.extend_preserves_rank_extension_step_decomposition E (fun _ => R) hz h₀
  have h_matrix_eq : E'.total_rank_sum = k * R := by simp [E', matrix_step_filtration_foundations.matrix_step_function_data_structure.total_rank_sum]
  have h_approx_bound_24 := field_error_bound_existence.step_sum_formula h E' (p := ((0 : L), (1 : L))) (by simp)
  rw [matrix_step_filtration_foundations.matrix_step_function_data_structure.step_id_on_valid E'.tomatrix_step_function_data_structure h₀', last_component_7, h_matrix_eq] at h_approx_bound_24
  have coordinate_satisfies_H : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (E.z v) (R * (fun _ : Fin k => 1) v) := fun v => by simpa using hz v
  have hgr : ∀ i ∈ Finset.range (matrix_dim k R), h.normalized_degree (submodule_step_entropy_bounds.chain_equals h i (full_subspace h E E.z R)) =
      h.normalized_degree ((E.support_pair (0, 1)).step (((k * R : ℕ) : ℝ) - ((matrix_dim k R - 1 - i : ℕ) : ℝ))) := by
    intro i hi
    rw [component_equality h E h₀ E.z R i, equals_submodule_valence h E R hz, submodule_to_unit_step_function_formula h E h₀ R coordinate_satisfies_H (Finset.mem_range.1 hi)]
  have h_approx_7 := Finset.sum_range_reflect
    (fun j : ℕ => h.normalized_degree ((E.support_pair (0, 1)).step (((k * R : ℕ) : ℝ) - ((j : ℕ) : ℝ)))) (matrix_dim k R)
  try dsimp only at h_approx_7
  rw [Finset.sum_congr rfl hgr, h_approx_7, h_approx_bound_24, Finset.sum_neg_distrib, neg_neg]
  rw [show matrix_dim k R = 2 * (k * R) by unfold matrix_dim; ring]

theorem real_inequality_bound_log_real_inequality_bounds (k R : ℕ) (hR : 1 ≤ R) :
    ((matrix_dim k R : ℕ) : ℝ) * (Nat.clog 2 (matrix_dim k R) : ℝ) * Real.log 2 ≤
      2 * k * (1 + Real.log (2 * k + 1) / Real.log 2) * R * Real.log (2 * R) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [matrix_dim]
  have linear_le_tower : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have from_membership : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have l_eq_x : Real.log 2 ≤ Real.log (2 * R) := Real.log_le_log (by norm_num) (by linarith)
  have hlk : 0 ≤ Real.log (2 * k + 1) := Real.log_nonneg (by linarith)
  have h_re_diff_le_norm : ((matrix_dim k R : ℕ) : ℝ) = 2 * k * R := by simp [matrix_dim]
  have norm_inv_two_real_le_one : 1 < matrix_dim k R := by
    unfold matrix_dim
    rw [mul_assoc]
    have := Nat.mul_le_mul hk hR
    omega
  have hc : (Nat.clog 2 (matrix_dim k R) : ℝ) * Real.log 2 ≤ Real.log (2 * (2 * k * R)) := by
    have hp := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) norm_inv_two_real_le_one
    have house_pow_le_pow_house : 2 ^ Nat.clog 2 (matrix_dim k R) ≤ 2 * matrix_dim k R := by
      rcases Nat.eq_zero_or_pos (Nat.clog 2 (matrix_dim k R)) with h0 | h0
      · rw [h0]; omega
      · have he : Nat.clog 2 (matrix_dim k R) = (Nat.clog 2 (matrix_dim k R)).pred + 1 := (Nat.succ_pred_eq_of_pos h0).symm
        rw [he, pow_succ]
        omega
    have h_house_pow_le : (2 : ℝ) ^ Nat.clog 2 (matrix_dim k R) ≤ 2 * (2 * k * R) := by
      rw [← h_re_diff_le_norm]; exact_mod_cast house_pow_le_pow_house
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) h_house_pow_le
  have h_log_four : Real.log (2 * (2 * k * R)) ≤ (1 + Real.log (2 * k + 1) / Real.log 2) * Real.log (2 * R) := by
    have hsplit : Real.log (2 * (2 * (k : ℝ) * R)) = Real.log (2 * k) + Real.log (2 * R) := by
      rw [← Real.log_mul (by linarith) (by linarith)]; congr 1; ring
    have degree_le_x : Real.log (2 * (k : ℝ)) ≤ Real.log (2 * k + 1) := Real.log_le_log (by linarith) (by linarith)
    have hq : Real.log (2 * k + 1) ≤ Real.log (2 * k + 1) / Real.log 2 * Real.log (2 * R) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ linear_le_tower]
      exact mul_le_mul_of_nonneg_left l_eq_x hlk
    have hex : (1 + Real.log (2 * k + 1) / Real.log 2) * Real.log (2 * R) =
        Real.log (2 * R) + Real.log (2 * k + 1) / Real.log 2 * Real.log (2 * R) := by ring
    rw [hsplit, hex]
    linarith
  calc ((matrix_dim k R : ℕ) : ℝ) * (Nat.clog 2 (matrix_dim k R) : ℝ) * Real.log 2
      = (2 * k * R) * ((Nat.clog 2 (matrix_dim k R) : ℝ) * Real.log 2) := by rw [h_re_diff_le_norm]; ring
    _ ≤ (2 * k * R) * ((1 + Real.log (2 * k + 1) / Real.log 2) * Real.log (2 * R)) :=
        mul_le_mul_of_nonneg_left (hc.trans h_log_four) (by positivity)
    _ = 2 * k * (1 + Real.log (2 * k + 1) / Real.log 2) * R * Real.log (2 * R) := by ring

end galois_compositum_lift

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : masking_structure L)

theorem valence_upper_bound_with_constant (k H : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (E : h.matrix_family_structure k), E.H ≤ H → E.twisted_all_steps_in_complement (0, 1) → ∀ R : ℕ, 1 ≤ R →
    (∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (E.z v) R) →
      h.rat_integral_def (E.support_pair (0, 1)) ≤ -h.normalized_degree (full_subspace h E E.z R) + C * R * Real.log (2 * R) := by
  refine ⟨2 * k * (1 + Real.log (2 * k + 1) / Real.log 2), ?_, fun E _ h₀ R hR hz => ?_⟩
  · have linear_le_tower : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hlk : 0 ≤ Real.log (2 * (k : ℝ) + 1) := Real.log_nonneg (by linarith)
    have hq := div_nonneg hlk linear_le_tower.le
    exact mul_nonneg (by linarith) (by linarith)
  · have hsum := galois_compositum_lift.sum_equals_negative_valence h E h₀ R hz
    have threshold_le_u := submodule_step_entropy_bounds.pad_reindex_submodule_split.entropy_coordinate_lower_bound (galois_compositum_lift.of_family_with_E h E R hz)
    have hm := galois_compositum_lift.real_inequality_bound_log_real_inequality_bounds k R hR
    rw [hsum] at threshold_le_u
    linarith

end spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.evaluation_subspace_2
