module
public import Proofs.nonzero_pair_finite_step
public import Proofs.step_sum_formula
public import Proofs.step_function_integral_2
public import Proofs.field_house_bound

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant normed_smul_metric_space katet_metric_space probabilistic_independence_bounds

namespace masking_structure
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : masking_structure L)

theorem existence_of_threshold_field_ext_reduction_map : ∃ c : ℝ, ∀ supported_by_K_only ≥ c, h.global_error_decomposition_with_budget supported_by_K_only := by
  obtain ⟨c1, hc1, h_pos_zero_two⟩ := field_error_bound_existence.field_house_bound_existence h
  refine ⟨2 * c1, fun supported_by_K_only supported_by_k_3 => ?_⟩
  intro k E p Hp hp hHp h1 h2
  obtain ⟨ε, hε⟩ := h_pos_zero_two E p Hp hp hHp h1 h2
  have hH : (1 : ℝ) ≤ E.H := by exact_mod_cast E.one_le
  have r_nonneg : (0 : ℝ) ≤ E.is_real_vector := Nat.cast_nonneg _
  have h_log_height_nonneg_3 : 0 ≤ ∑ v, h.conductor_sum (E.z v) + ((E.is_real_vector : ℝ) + 1) ^ 2 * Real.log (2 * E.H * ((E.is_real_vector : ℝ) + 1)) +
      ((E.is_real_vector : ℝ) + 1) * Real.log Hp := by
    have a : 0 ≤ ∑ v, h.conductor_sum (E.z v) := Finset.sum_nonneg fun v _ => h.functional_nonneg (E.fin v)
    have b : 0 ≤ Real.log (2 * E.H * ((E.is_real_vector : ℝ) + 1)) := Real.log_nonneg (by nlinarith)
    have c : 0 ≤ Real.log Hp := Real.log_nonneg (by exact_mod_cast hHp)
    have : 0 ≤ ((E.is_real_vector : ℝ) + 1) ^ 2 * Real.log (2 * E.H * ((E.is_real_vector : ℝ) + 1)) := mul_nonneg (by positivity) b
    have : 0 ≤ ((E.is_real_vector : ℝ) + 1) * Real.log Hp := mul_nonneg (by positivity) c
    linarith
  have v_le_bound_expr : ((2 * E.is_real_vector : ℕ) : ℝ) * field_error_bound_existence.sum_abs_finset h c1 E Hp ≤ h.error_budget_field_ext_reduction_map supported_by_K_only E Hp := by
    unfold field_error_bound_existence.sum_abs_finset masking_structure.error_budget_field_ext_reduction_map
    set X := ∑ v, h.conductor_sum (E.z v) + ((E.is_real_vector : ℝ) + 1) ^ 2 * Real.log (2 * E.H * ((E.is_real_vector : ℝ) + 1)) +
      ((E.is_real_vector : ℝ) + 1) * Real.log Hp
    have hc : 2 * c1 ≤ supported_by_K_only := supported_by_k_3
    have hn : (0 : ℝ) ≤ ((E.is_real_vector : ℝ) + 1) ^ 2 * X := mul_nonneg (by positivity) h_log_height_nonneg_3
    have hcast : ((2 * E.is_real_vector : ℕ) : ℝ) = 2 * (E.is_real_vector : ℝ) := by push_cast; ring
    rw [hcast]
    have h3 : 2 * (E.is_real_vector : ℝ) * (c1 * ((E.is_real_vector : ℝ) + 1) * X) ≤ 2 * c1 * (((E.is_real_vector : ℝ) + 1) ^ 2 * X) := by
      have := mul_nonneg (mul_nonneg hc1 (by positivity : (0 : ℝ) ≤ (E.is_real_vector : ℝ) + 1)) h_log_height_nonneg_3
      nlinarith
    calc 2 * (E.is_real_vector : ℝ) * (c1 * ((E.is_real_vector : ℝ) + 1) * X) ≤ 2 * c1 * (((E.is_real_vector : ℝ) + 1) ^ 2 * X) := h3
      _ ≤ supported_by_K_only * (((E.is_real_vector : ℝ) + 1) ^ 2 * X) := mul_le_mul_of_nonneg_right hc hn
      _ = supported_by_K_only * ((E.is_real_vector : ℝ) + 1) ^ 2 * X := by ring
  have hP : ((p.1 : L), (p.2 : L)) ≠ 0 := by
    intro h0
    apply hp
    have e1 : (p.1 : L) = 0 := congrArg Prod.fst h0
    have e2 : (p.2 : L) = 0 := congrArg Prod.snd h0
    exact Prod.ext (by exact_mod_cast e1) (by exact_mod_cast e2)
  refine ⟨field_error_bound_existence.nonzero_pair_satisfies_finite_step_condition h E p hp, ?_, ?_⟩
  · rw [field_error_bound_existence.step_sum_formula h E hP]
    refine le_trans ?_ v_le_bound_expr
    calc ∑ j ∈ Finset.range (2 * E.is_real_vector), -h.normalized_degree ((E.prime_power_vanishing.box_sum_over_finite_set ((p.1 : L), (p.2 : L))).step (E.is_real_vector - j))
        ≤ ∑ _j ∈ Finset.range (2 * E.is_real_vector), field_error_bound_existence.sum_abs_finset h c1 E Hp :=
          Finset.sum_le_sum fun j hj => (hε j (Finset.mem_range.1 hj)).2.2.1
      _ = ((2 * E.is_real_vector : ℕ) : ℝ) * field_error_bound_existence.sum_abs_finset h c1 E Hp := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  · refine ⟨fun q => ∑ j ∈ Finset.range (2 * E.is_real_vector), ε j q,
      fun q => Finset.sum_nonneg fun j hj => (hε j (Finset.mem_range.1 hj)).1 q, fun s => ?_,
      fun q E' hE hq => ?_⟩
    · refine le_trans ?_ v_le_bound_expr
      calc ∑ q ∈ s, (∑ j ∈ Finset.range (2 * E.is_real_vector), ε j q) * h.normalized_log_norm_field_ext_galois_submodule q
          = ∑ j ∈ Finset.range (2 * E.is_real_vector), ∑ q ∈ s, ε j q * h.normalized_log_norm_field_ext_galois_submodule q := by
            simp_rw [Finset.sum_mul]
            exact Finset.sum_comm
        _ ≤ ∑ _j ∈ Finset.range (2 * E.is_real_vector), field_error_bound_existence.sum_abs_finset h c1 E Hp :=
            Finset.sum_le_sum fun j hj => (hε j (Finset.mem_range.1 hj)).2.1 s
        _ = ((2 * E.is_real_vector : ℕ) : ℝ) * field_error_bound_existence.sum_abs_finset h c1 E Hp := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    · refine le_trans (field_error_bound_existence.dist_squared_step_bound h E p q E' hE hq) ?_
      have r_ge_four : (0 : ℝ) ≤ 4 * E.is_real_vector := by positivity
      refine mul_le_mul_of_nonneg_left ?_ r_ge_four
      exact Finset.sum_le_sum fun j hj => (hε j (Finset.mem_range.1 hj)).2.2.2 q E' hE hq

end masking_structure

end additive_combinatorics_sieve.Field
