module
public import Proofs.step_count_height_bounds
public import Proofs.tensor_solution_construction
public import Proofs.step_function_properties
public import Proofs.piecewise_weight_profile
public import Proofs.exponential_grid_cost_bounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.cone_evaluation_bounds

open lattice_approximation_constructions

variable {h η β : ℝ} {r : ℕ} {k₀ : ℤ}

private theorem exp_step_bracket {h η μ : ℝ} (hh : 0 < h) (hη : 0 < η) (hμ : 0 < μ) :
    h * Real.exp (((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) * η) < μ ∧
      μ ≤ h * Real.exp ((((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) + 1) * η) := by
  have h1 : ((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) < Real.log (μ / h) / η := by
    push_cast; linarith [Int.ceil_lt_add_one (Real.log (μ / h) / η)]
  have h2 : Real.log (μ / h) / η ≤ ((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) + 1 := by
    push_cast; linarith [Int.le_ceil (Real.log (μ / h) / η)]
  have obtain_component : 0 < μ / h := div_pos hμ hh
  constructor
  · have e : ((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) * η < Real.log (μ / h) := by
      have := mul_lt_mul_of_pos_right h1 hη
      rwa [div_mul_cancel₀ _ hη.ne'] at this
    have := Real.exp_lt_exp.mpr e
    rw [Real.exp_log obtain_component] at this
    calc h * Real.exp (((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) * η) < h * (μ / h) :=
          mul_lt_mul_of_pos_left this hh
      _ = μ := by field_simp
  · have e : Real.log (μ / h) ≤ (((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) + 1) * η := by
      have := mul_le_mul_of_nonneg_right h2 hη.le
      rwa [div_mul_cancel₀ _ hη.ne'] at this
    have := Real.exp_le_exp.mpr e
    rw [Real.exp_log obtain_component] at this
    calc μ = h * (μ / h) := by field_simp
      _ ≤ h * Real.exp ((((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) + 1) * η) :=
          mul_le_mul_of_nonneg_left this hh.le

private theorem step_function_measurable_step_function_properties_3 (P : grid_function_type) (h η : ℝ) (j : ℕ) : Measurable (P.iterative_join h η j) := by
  unfold grid_function_type.iterative_join
  refine Measurable.ite (measurableSet_Ioi : MeasurableSet (Set.Ioi (0 : ℝ))) ?_ measurable_const
  exact (measurable_of_countable fun z : ℤ => P j (z - 1)).comp
    (Int.measurable_ceil.comp ((Real.measurable_log.comp (measurable_id.div_const h)).div_const η))

private theorem max_div_lipschitz (X Y D : ℝ) (hD : 0 < D) : |max X 0 / D - max (Y / D) 0| ≤ |X - Y| / D := by
  have e : max X 0 / D = max (X / D) 0 := by rw [← max_div_div_right hD.le, zero_div]
  rw [e]
  calc |max (X / D) 0 - max (Y / D) 0| ≤ |X / D - Y / D| := abs_max_sub_max_le_abs _ _ _
    _ = |X - Y| / D := by rw [← sub_div, abs_div, abs_of_pos hD]

private theorem min_expression_perturbation_bound {a b c μ ν R l ρ η : ℝ} (ha : 0 < a) (hR : 0 < R) (hρ : R ≤ ρ) (h_last_bound_3 : 0 ≤ l)
    (l_eq_x : l ≤ R) (hμν : μ ≤ ν) (hν : ν - μ ≤ 2 * η * μ) (h_supp : μ ≤ 3 * a) (hη : 0 ≤ η) :
    |(3 * a * (c + R * b / 2) + max 0 (6 * min (a * b) μ - 3 * a * b - 2 * μ) * (R / 2 - l)) -
      (3 * a * (c + R * b / 2) + max 0 (6 * min (a * b) ν - 3 * a * b - 2 * ν) * (R / 2 - l))| /
      (3 * a * ρ) ≤ 10 * η := by
  have h_delta_bound_3 : 0 < ρ := lt_of_lt_of_le hR hρ
  set g₁ := max 0 (6 * min (a * b) μ - 3 * a * b - 2 * μ) with hg₁
  set g₂ := max 0 (6 * min (a * b) ν - 3 * a * b - 2 * ν) with hg₂
  have hm1 : min (a * b) μ ≤ min (a * b) ν := min_le_min_left _ hμν
  have exponential_inverse_for_level_two : min (a * b) ν ≤ min (a * b) μ + (ν - μ) := by
    rw [← min_add_add_right]
    exact min_le_min (by linarith) (by linarith)
  have hg : |g₁ - g₂| ≤ 8 * (ν - μ) := by
    rw [hg₁, hg₂, max_comm 0, max_comm 0]
    refine le_trans (abs_max_sub_max_le_abs _ _ _) ?_
    rw [abs_le]
    constructor <;> linarith
  have hl : |R / 2 - l| ≤ R / 2 := by
    rw [abs_le]
    constructor <;> linarith
  rw [div_le_iff₀ (by positivity)]
  have e : (3 * a * (c + R * b / 2) + g₁ * (R / 2 - l)) - (3 * a * (c + R * b / 2) + g₂ * (R / 2 - l)) =
      (g₁ - g₂) * (R / 2 - l) := by ring
  rw [e, abs_mul]
  have h1 : |g₁ - g₂| * |R / 2 - l| ≤ 8 * (ν - μ) * (R / 2) :=
    mul_le_mul hg hl (abs_nonneg _) (by linarith)
  have h2 : 8 * (ν - μ) * (R / 2) ≤ 8 * (2 * η * μ) * (R / 2) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have h3 := mul_nonneg (mul_nonneg hη hR.le) (sub_nonneg.mpr h_supp)
  have h4 := mul_le_mul_of_nonneg_left hρ (by positivity : (0 : ℝ) ≤ 24 * η * a)
  have h5 := mul_nonneg (mul_nonneg hη ha.le) h_delta_bound_3.le
  nlinarith

theorem normalized_difference_bound (hN : large_params_struct h η β r k₀) {ω : grid_function_type} (hω : ∀ j k, ω j k ≤ 1) (i : Fin (ceiling_step_count β r + 1)) (j : ℕ) {μ : ℝ}
    (hμ : μ ∈ large_mu_set (scaled_height h)) (hμ' : μ ≤ 3 * scaled_height h) :
    |(tensor_entry_construction (ceiling_step_count β r) (scaled_height h) (ω.iterative_join h η) (grid_function_type.iterative_join (fun j k => (r : ℝ≥0) * ω j k) h η) i j μ : ℝ) /
        (3 * scaled_height h * total_step_count β r) - ((map_to_nnreal h η β r ω (fun j k => (r : ℝ≥0) * ω j k) i).iterative_join h η j μ : ℝ)| ≤ 10 * η := by
  have hh := hN.h_pos
  have hη := hN.h_eta_pos_4
  have ha : 0 < scaled_height h := by unfold scaled_height; positivity
  have hμ0 : 0 < μ := lt_of_lt_of_le (by positivity) (show (0.76 : ℝ) * scaled_height h ≤ μ from hμ)
  obtain ⟨-, t2⟩ := exp_step_bracket hh hη hμ0
  have t1 := (exp_step_bracket hh hη hμ0).1
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hN.h_r_ge_one_2
  have hR : (0 : ℝ) < ceiling_step_count β r := by
    have h_div_le_self : (0 : ℝ) < 60 * (r : ℝ) / β := div_pos (by linarith) hN.beta_pos_x
    exact Nat.cast_pos.mpr (Nat.ceil_pos.mpr h_div_le_self)
  have hρ : (ceiling_step_count β r : ℝ) ≤ total_step_count β r := by unfold total_step_count; push_cast; linarith
  have i_le_k_pow13 : ((i : ℕ) : ℝ) ≤ ceiling_step_count β r := by exact_mod_cast Nat.lt_succ_iff.mp i.2
  have eta_le_one : η ≤ 1 := by linarith [hN.eta_bound_7, hN.beta_bound_4]
  have exp_nilpotent_intertiner : Real.exp η - 1 ≤ 2 * η := by
    have := Real.abs_exp_sub_one_le (x := η) (by rw [abs_of_pos hη]; exact eta_le_one)
    rw [abs_of_pos hη] at this
    exact le_trans (le_abs_self _) this
  have hν : h * Real.exp ((((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) + 1) * η) - μ ≤ 2 * η * μ := by
    have e : h * Real.exp ((((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) + 1) * η) =
        h * Real.exp (((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) * η) * Real.exp η := by
      rw [mul_assoc, ← Real.exp_add]
      ring_nf
    rw [e]
    have m1 := mul_le_mul_of_nonneg_right t1.le (Real.exp_pos η).le
    have double_poly_map := mul_le_mul_of_nonneg_left exp_nilpotent_intertiner hμ0.le
    nlinarith
  simp only [tensor_entry_construction, Set.indicator_of_mem hμ, grid_function_type.iterative_join, if_pos hμ0, map_to_nnreal, calculate_ratio_term, exponential_scale, correction_term_lattice_approximation_constructions, cone_evaluation_bounds.density_x,
    Real.coe_toNNReal']
  exact le_trans (max_div_lipschitz _ _ _ (mul_pos (mul_pos (by norm_num) ha) (lt_of_lt_of_le hR hρ)))
    (min_expression_perturbation_bound ha hR hρ (Nat.cast_nonneg _) i_le_k_pow13 t2 hν hμ' hη.le)

def upper_bound_function_main_sieve_estimate (h η β : ℝ) (r : ℕ) (k₀ : ℤ) (i : ℕ) : cone_evaluation_bounds.mono_data (ceiling_step_count β r) := fun l j μ =>
  Real.toNNReal (3 * scaled_height h * total_step_count β r) * (conditional_transform h η β r k₀ (sieve_construction_estimates.op_a r η k₀ i) l).iterative_join h η j μ +
    (if j < r then (exponential_interval_set h η k₀).indicator (fun _ => Real.toNNReal (30 * scaled_height h * total_step_count β r * η)) μ else 0)

theorem main_existence_theorem_main_sieve_estimate_2 (hN : large_params_struct h η β r k₀) {p n : ℕ} [Fact p.Prime] {lo : ℝ} (hlo : 2 ≤ lo)
    (hp : 3 * scaled_height h ≤ p * lo) (hrn : r ≤ n) (h_log_ratio : lo ≤ h * Real.exp (k₀ * η))
    (complex_structure_sq : ∀ μ ∈ exponential_interval_set h η k₀, μ ∈ entropy_decomposition_determinant.module_map_teichmuller.open_interval_one_to_p p) (i : ℕ) :
    ∃ L : tensor_parameter_structure p n, (L.a : ℝ) = scaled_height h ∧ L.lo = lo ∧ L.integral_closure_level_bounds = r ∧
      L.b = (conditional_selector h η β r k₀ (sieve_construction_estimates.op_a r η k₀ i)).iterative_join h η ∧
      L.c = (conditional_weight_function h η β r k₀ (sieve_construction_estimates.op_a r η k₀ i)).iterative_join h η ∧
      measurable_set_condition_lattice_approximation_constructions L (exponential_interval_set h η k₀) ∧ cone_evaluation_bounds.all_satisfy_predicate n (upper_bound_function_main_sieve_estimate h η β r k₀ i) ∧
      (∀ l j μ, μ ∈ large_mu_set L.a → tensor_entry_construction (ceiling_step_count β r) L.a L.b L.c l j μ ≤ upper_bound_function_main_sieve_estimate h η β r k₀ i l j μ) ∧
      (∀ l j μ, μ ∉ large_mu_set L.a → upper_bound_function_main_sieve_estimate h η β r k₀ i l j μ = upper_bound_function_main_sieve_estimate h η β r k₀ i 0 j μ) ∧
      (∀ j μ, (L.c j μ : ℝ) ≤ 2 * r) ∧
      (∀ j μ, μ ∉ large_mu_set L.a → j < L.integral_closure_level_bounds → L.c 0 μ ≠ 0 →
        3 * L.a * ((2 * r : ℝ) + ceiling_step_count β r / 2) + μ * ceiling_step_count β r / 2 ≤ upper_bound_function_main_sieve_estimate h η β r k₀ i 0 j μ) := by
  obtain ⟨L, ha, h_beta_sq_le_lo, hD, hb, hc, ideal_restriction_norm_bound, norm_inv_two_complex_le_one⟩ := step_function_properties.existence_of_lattice_with_bounded_coefficients hN hlo hp hrn h_log_ratio complex_structure_sq i
  refine ⟨L, ha, h_beta_sq_le_lo, hD, hb, hc, ideal_restriction_norm_bound, step_function_properties.property_step_function_properties_3 hN hrn i, ?_, ?_, norm_inv_two_complex_le_one, ?_⟩
  · intro l j μ hμ
    rw [ha] at hμ
    rw [ha, hb, hc]
    exact step_function_properties.coefficient_bound_by_grid hN i l j hμ
  · intro l j μ hμ
    rw [ha] at hμ
    exact step_function_properties.constant_outside_support hN i l j hμ
  · intro j μ hμ hj hc0
    rw [ha] at hμ ⊢
    rw [hc] at hc0
    rw [hD] at hj
    exact step_function_properties.lower_bound_outside_support hN i j hμ hj hc0

theorem existence_of_lattice_with_constraints (hN : large_params_struct h η β r k₀) {p n : ℕ} [Fact p.Prime] {lo : ℝ} (hlo : 2 ≤ lo)
    (hp : 3 * scaled_height h ≤ p * lo) (hrn : r ≤ n) (h_log_ratio : lo ≤ 6 / 5 * h)
    (complex_structure_sq : ∀ μ, 6 / 5 * h < μ → μ ≤ 8 / 5 * h → μ ∈ entropy_decomposition_determinant.module_map_teichmuller.open_interval_one_to_p p) {ω : grid_function_type}
    (hst : ∀ j k, (ω j k : ℝ) ≤ r * ((ω j k : ℝ) - ω (j + 1) k)) (hω : ∀ j k, ω j k ≤ 1)
    (hr : ∀ j k, r ≤ j → ω j k = 0) (hb : ∀ j k, ¬ sieve_construction_estimates.exp_in_range_condition η k → ω j k = 0) :
    ∃ L : tensor_parameter_structure p n, (L.a : ℝ) = scaled_height h ∧ L.lo = lo ∧ L.integral_closure_level_bounds = r ∧ L.b = ω.iterative_join h η ∧
      L.c = grid_function_type.iterative_join (fun j k => (r : ℝ≥0) * ω j k) h η := by
  have hh := hN.h_pos
  have hη := hN.h_eta_pos_4
  have ha : 0 < scaled_height h := by unfold scaled_height; positivity
  have finrank_pos_4 : (0 : ℝ) < r := by exact_mod_cast hN.h_r_ge_one_2
  have hanti : ∀ j k, ω (j + 1) k ≤ ω j k := by
    intro j k
    by_contra hc
    push_neg at hc
    have hc' : (ω j k : ℝ) < ω (j + 1) k := by exact_mod_cast hc
    have := mul_neg_of_pos_of_neg finrank_pos_4 (sub_neg.mpr hc')
    linarith [hst j k, NNReal.coe_nonneg (ω j k)]
  have hsupp : ∀ P : grid_function_type, (∀ j k, P j k ≠ 0 → ω j k ≠ 0) →
      ∀ j μ, P.iterative_join h η j μ ≠ 0 → lo < μ ∧ μ ∈ entropy_decomposition_determinant.module_map_teichmuller.open_interval_one_to_p p := by
    intro P hP j μ kernel_nonzero_2
    unfold grid_function_type.iterative_join at kernel_nonzero_2
    split_ifs at kernel_nonzero_2 with hμ
    · obtain ⟨t1, t2⟩ := exp_step_bracket hh hη hμ
      have hib : sieve_construction_estimates.exp_in_range_condition η (⌈Real.log (μ / h) / η⌉ - 1) := by
        by_contra hnb
        exact hP _ _ kernel_nonzero_2 (hb _ _ hnb)
      obtain ⟨hb1, hb2⟩ := hib
      have m1 := mul_le_mul_of_nonneg_left hb1 hh.le
      have double_poly_map := mul_le_mul_of_nonneg_left hb2 hh.le
      have e1 : 6 / 5 * h < μ := by linarith
      have e2 : μ ≤ 8 / 5 * h := by linarith
      exact ⟨lt_of_le_of_lt h_log_ratio e1, complex_structure_sq μ e1 e2⟩
    · exact absurd rfl kernel_nonzero_2
  have h_a_pos : (0 : ℝ≥0) < ⟨scaled_height h, ha.le⟩ :=
    NNReal.coe_pos.mp (show (0 : ℝ) < ((⟨scaled_height h, ha.le⟩ : ℝ≥0) : ℝ) from ha)
  refine ⟨tensor_parameter_structure.mk ⟨scaled_height h, ha.le⟩ lo r (ω.iterative_join h η) (grid_function_type.iterative_join (fun j k => (r : ℝ≥0) * ω j k) h η)
      h_a_pos hlo hp hrn ?_ ?_ ?_ ?_ ?_ ?_, rfl, rfl, rfl, rfl, rfl⟩
  · refine ⟨step_function_measurable_step_function_properties_3 _ _ _, ⟨1, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
    · unfold grid_function_type.iterative_join
      split_ifs
      exacts [hω _ _, zero_le_one]
    · unfold grid_function_type.iterative_join
      split_ifs
      exacts [hanti _ _, le_rfl]
    · funext μ
      unfold grid_function_type.iterative_join
      split_ifs
      exacts [hr _ _ hj, rfl]
  · refine ⟨step_function_measurable_step_function_properties_3 _ _ _, ⟨r, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
    · unfold grid_function_type.iterative_join
      split_ifs
      exacts [mul_le_of_le_one_right (by positivity) (hω _ _), by positivity]
    · unfold grid_function_type.iterative_join
      split_ifs
      exacts [mul_le_mul_of_nonneg_left (hanti _ _) (by positivity), le_rfl]
    · funext μ
      unfold grid_function_type.iterative_join
      split_ifs
      · show (r : ℝ≥0) * ω j _ = 0
        rw [hr _ _ hj, mul_zero]
      · rfl
  · intro j μ
    unfold grid_function_type.iterative_join
    split_ifs
    exacts [hω _ _, zero_le_one]
  · exact hsupp ω fun j k h => h
  · exact hsupp _ fun j k kernel_nonzero_2 h0 => kernel_nonzero_2 (by rw [h0, mul_zero])
  · intro j μ
    unfold grid_function_type.iterative_join
    split_ifs
    · rw [← NNReal.coe_le_coe]
      push_cast
      linarith [hst j (⌈Real.log (μ / h) / η⌉ - 1)]
    · simp

end spectral_character_approximation.main_sieve_estimate
