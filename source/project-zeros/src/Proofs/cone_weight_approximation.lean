module

public import Proofs.box_approximation_construction
public import Proofs.sieve_hypothesis_bundle
public import Proofs.weight_predicate_preservation
public import Proofs.geometric_grid_partition
public import Proofs.cone_eval_mod_p
public import Proofs.cone_distance_bounds_2
public import Proofs.cone_module_symmetry_averaging
public import Proofs.sieve_property_bounds
public import Proofs.entropy_interval_bounds
public import Proofs.p_adic_grid_measure

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.main_sieve_estimate.main_approximation_existence.approximation_vector_distance_bound
open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.main_sieve_estimate spectral_character_approximation.main_sieve_estimate.main_approximation_existence

namespace cone_weight_and_summability_bounds

theorem monotone_torsion_free_submodule_injectivity {m n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop m a) (hmn : m ≤ n) : decreasing_truncated_sequence_prop n a :=
  ⟨ha.1, ha.2.1, ha.2.2.1, fun k hk => ha.2.2.2 k (hmn.trans hk)⟩

def truncated_indicator_bound (h η : ℝ) (r : ℕ) (k₀ : ℤ) : ℕ → ℝ → ℝ≥0 := fun j μ =>
  if j < r then (exponential_interval_set h η k₀).indicator (fun _ => Real.toNNReal (10 * η)) μ else 0

theorem indicator_set_measurable (h η : ℝ) (k₀ : ℤ) : MeasurableSet (exponential_interval_set h η k₀) := by
  have : exponential_interval_set h η k₀ = Set.Ioc (h * Real.exp (k₀ * η)) (h * Real.exp (log_two_over_eta_ceil η * η)) := by
    ext μ; rfl
  rw [this]
  exact measurableSet_Ioc

theorem cone_weight_bound (h η : ℝ) {r n : ℕ} (k₀ : ℤ) (hrn : r ≤ n) : decreasing_truncated_sequence_prop n (truncated_indicator_bound h η r k₀) := by
  refine ⟨fun j => ?_, ⟨Real.toNNReal (10 * η), fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · unfold truncated_indicator_bound
    split_ifs
    · exact (measurable_const.indicator (indicator_set_measurable h η k₀))
    · exact measurable_const
  · unfold truncated_indicator_bound
    split_ifs
    · exact Set.indicator_le_self' (fun _ _ => by positivity) μ
    · positivity
  · unfold truncated_indicator_bound
    by_cases h1 : j + 1 < r
    · rw [if_pos h1, if_pos (by omega)]
    · rw [if_neg h1]; positivity
  · funext μ
    unfold truncated_indicator_bound
    rw [if_neg (by omega)]
    rfl

theorem real_val_log_inequality (p : ℕ) [Fact p.Prime] {h η Θ : ℝ} {k₀ : ℤ} (hh : 0 < h) (hη : 0 < η)
    (hΘ : Real.exp (-(k₀ * η)) ≤ Θ) (h_defect_lower_bound : 1 ≤ Θ) :
    (inverse_measure_on_Ico p).real (exponential_interval_set h η k₀) ≤ Real.log 2 + η + Real.log Θ := by
  set A := h * Real.exp (k₀ * η) with hA
  set B := h * Real.exp (log_two_over_eta_ceil η * η) with hB
  have h_poly_coeff_nonneg : 0 < A := by positivity
  have h_cast_nonneg_4 : 0 < Θ := lt_of_lt_of_le (Real.exp_pos _) hΘ
  have log_bound_15 : -(k₀ * η) ≤ Real.log Θ := by
    have := Real.log_le_log (Real.exp_pos _) hΘ
    rwa [Real.log_exp] at this
  have hk : (log_two_over_eta_ceil η : ℝ) * η < Real.log 2 + η := by
    have h1 : (log_two_over_eta_ceil η : ℝ) < Real.log 2 / η + 1 := Int.ceil_lt_add_one _
    have h2 := mul_lt_mul_of_pos_right h1 hη
    rw [add_mul, div_mul_cancel₀ _ hη.ne', one_mul] at h2
    exact h2
  have hsub : exponential_interval_set h η k₀ ⊆ Set.Icc A B := fun μ hμ => ⟨hμ.1.le, hμ.2⟩
  have hfin : inverse_measure_on_Ico p (Set.Icc A B) ≠ ⊤ := measure_ne_top _ _
  have hmono : (inverse_measure_on_Ico p).real (exponential_interval_set h η k₀) ≤ (inverse_measure_on_Ico p).real (Set.Icc A B) :=
    measureReal_mono hsub hfin
  by_cases hAB : A ≤ B
  · have hI := additive_combinatorics_sieve.galois_valuation_construction.entropy_bound_interval p h_poly_coeff_nonneg hAB
    have nonvanishing_log_representation : Real.log (B / A) = (log_two_over_eta_ceil η : ℝ) * η - k₀ * η := by
      rw [hA, hB, mul_div_mul_left _ _ hh.ne', ← Real.exp_sub, Real.log_exp]
    have hr : (inverse_measure_on_Ico p).real (Set.Icc A B) ≤ Real.log (B / A) := by
      have hnn : 0 ≤ Real.log (B / A) := Real.log_nonneg ((one_le_div h_poly_coeff_nonneg).2 hAB)
      rw [measureReal_def]
      calc ((inverse_measure_on_Ico p) (Set.Icc A B)).toReal ≤ (ENNReal.ofReal (Real.log (B / A))).toReal :=
            ENNReal.toReal_mono ENNReal.ofReal_ne_top hI
        _ = Real.log (B / A) := ENNReal.toReal_ofReal hnn
    linarith
  · push_neg at hAB
    have hempty : exponential_interval_set h η k₀ = ∅ := by
      ext μ
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hμ
      have := lt_of_lt_of_le hμ.1 hμ.2
      linarith
    rw [hempty, measureReal_empty]
    have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h3 : 0 ≤ Real.log Θ := Real.log_nonneg h_defect_lower_bound
    linarith

theorem cone_sum_bound_cone_weight_and_summability_bounds (p : ℕ) [Fact p.Prime] {n : ℕ} (a : ℕ → ℝ → ℝ≥0) {h η : ℝ} {r : ℕ} {k₀ : ℤ}
    (hη : 0 < η) (hrn : r ≤ n) :
    additive_combinatorics_sieve.Cone.defect_log p n (a + truncated_indicator_bound h η r k₀) a ≤ r * ((10 * η) ^ 2 * (inverse_measure_on_Ico p).real (exponential_interval_set h η k₀)) := by
  unfold additive_combinatorics_sieve.Cone.defect_log
  have log_height_bound : ∀ m ∈ Finset.range n, entropy_decomposition_determinant.module_map_teichmuller.l2_distance_squared p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p ((a + truncated_indicator_bound h η r k₀) m)) (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (a m)) ≤
      if m < r then (10 * η) ^ 2 * (inverse_measure_on_Ico p).real (exponential_interval_set h η k₀) else 0 := by
    intro m _
    set c : ℝ := if m < r then (10 * η) ^ 2 else 0 with hc
    have hc0 : 0 ≤ c := by rw [hc]; split_ifs <;> positivity
    have existence_special_eigenvector : ∀ μ, (((additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p ((a + truncated_indicator_bound h η r k₀) m)) μ : ℝ) - (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (a m)) μ) ^ 2 ≤
        (exponential_interval_set h η k₀).indicator (fun _ => c) μ := by
      intro μ
      by_cases complex_structure_sq : μ ∈ entropy_decomposition_determinant.module_map_teichmuller.open_interval_one_to_p p
      · have e1 : additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p ((a + truncated_indicator_bound h η r k₀) m) μ = a m μ + truncated_indicator_bound h η r k₀ m μ := by
          simp [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, Set.indicator_apply, complex_structure_sq]
        have e2 : additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (a m) μ = a m μ := by simp [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, Set.indicator_apply, complex_structure_sq]
        rw [e1, e2]
        push_cast
        rw [add_sub_cancel_left]
        by_cases hw : μ ∈ exponential_interval_set h η k₀
        · by_cases hm : m < r
          · simp [truncated_indicator_bound, hm, hw, Set.indicator_apply, hc, Real.coe_toNNReal _ (by positivity : (0 : ℝ) ≤ 10 * η)]
          · simp [truncated_indicator_bound, hm, hw, Set.indicator_apply, hc]
        · simp [truncated_indicator_bound, hw, Set.indicator_apply]
      · have e1 : additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p ((a + truncated_indicator_bound h η r k₀) m) μ = 0 := by simp [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, Set.indicator_apply, complex_structure_sq]
        have e2 : additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (a m) μ = 0 := by simp [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, Set.indicator_apply, complex_structure_sq]
        rw [e1, e2]
        simp only [NNReal.coe_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero,   not_false_eq_true, zero_pow]
        exact Set.indicator_nonneg (fun _ _ => hc0) μ
    unfold entropy_decomposition_determinant.module_map_teichmuller.l2_distance_squared
    have hint : Integrable (fun μ => (exponential_interval_set h η k₀).indicator (fun _ => c) μ) (inverse_measure_on_Ico p) :=
      (integrable_const c).indicator (indicator_set_measurable h η k₀)
    have hle := integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => sq_nonneg _) hint
      (Filter.Eventually.of_forall existence_special_eigenvector)
    rw [integral_indicator_const _ (indicator_set_measurable h η k₀), smul_eq_mul] at hle
    refine hle.trans ?_
    rw [hc]
    split_ifs
    · rw [mul_comm]
    · simp
  calc ∑ m ∈ Finset.range n, entropy_decomposition_determinant.module_map_teichmuller.l2_distance_squared p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p ((a + truncated_indicator_bound h η r k₀) m)) (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (a m)) ≤
        ∑ m ∈ Finset.range n, (if m < r then (10 * η) ^ 2 * (inverse_measure_on_Ico p).real (exponential_interval_set h η k₀) else 0) :=
        Finset.sum_le_sum log_height_bound
    _ = r * ((10 * η) ^ 2 * (inverse_measure_on_Ico p).real (exponential_interval_set h η k₀)) := by
      rw [← Finset.sum_filter]
      have hf : (Finset.range n).filter (fun m => m < r) = Finset.range r := by
        ext m; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [hf, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

end cone_weight_and_summability_bounds

open cone_weight_and_summability_bounds in
theorem approximation_error_bound_approximation_vector_distance_bound : ∃ c : ℕ, ∀ {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {k₀ : ℤ} {Θ z lo U h_real_value US zc : ℝ},
    large_params_struct h η β r k₀ → main_hypothesis_bundle_main_sieve_estimate c Θ w sc h η β r Φ k₀ z lo U h_real_value US zc 0 0 0 0 0 →
    ∀ P ∈ sc.ω.S, ∀ i : ℕ, ∀ E : product_finite_type → Unit × Fin (ceiling_step_count β r + 1) → ZMod ((P : ℕ) ^ sc.n), uniform_random_variable E →
      dist ((((3 : ℕ) : ℝ≥0) * scaled_product_as_nonneg_real h β r)⁻¹ •
          sieve_equidistribution.conditional_main_term (w := w) P sc.n (fun _ : Unit => upper_bound_function_main_sieve_estimate h η β r k₀ i) E (some 0))
        (sieve_equidistribution.conditional_main_term (w := w) P sc.n (fun _ : Unit => fun l => (conditional_transform h η β r k₀ (sieve_construction_estimates.op_a r η k₀ i) l).iterative_join h η) E
          (some 0)) ≤
        10 * η * Real.sqrt (r * Θ * (ceiling_step_count β r + 1)) := by
  classical
  refine ⟨0, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U h_real_value US zc hN hR P _ i E hE
  have hh := hN.h_pos
  have hη := hN.h_eta_pos_4
  have hβ := hN.beta_pos_x
  have hr1 := hN.h_r_ge_one_2
  have eta_upper_bound_4 : η ≤ 1 / 2000 := by have := hN.eta_bound_7; have := hN.beta_bound_4; linarith
  have h_eta_le : η ≤ 1 / 50 := by linarith
  have h_theta_lower : 20 ≤ Θ := by
    have h1 : 20 ≤ 1 / β := by rw [le_div_iff₀ hβ]; linarith [hN.beta_bound_4]
    linarith [hR.inv_beta_le_theta]
  have hrn : r ≤ sc.n := hR.r_le
  have h_algebra_map_eq : 0 ≤ 10 * η * Real.sqrt (r * Θ * (ceiling_step_count β r + 1)) := by positivity
  by_cases h7 : 7 ≤ (P : ℕ)
  swap
  · have h0 : ∀ a : Unit → mono_data (ceiling_step_count β r), sieve_equidistribution.conditional_main_term (w := w) P sc.n a E (some 0) = 0 := by
      intro a; unfold sieve_equidistribution.conditional_main_term; simp only [h7, ↓reduceDIte]
    rw [h0, h0]
    change norm_from_origin _ ≤ _
    rw [normed_smul_metric_space.norm_smul_nnreal]
    have : norm_from_origin (0 : (w.core P).W'.M.F) = 0 := dist_self _
    rw [this, mul_zero]
    exact h_algebra_map_eq
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  set S := w.sys P h7 with hS
  set Z : product_finite_type → Fin (ceiling_step_count β r + 1) → ZMod ((P : ℕ) ^ sc.n) := fun o l => E o ((), l) with z_def_4
  have one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z :=
    independent_family_measure.indep_equiv_map hE (Equiv.arrowCongr (Equiv.punitProd (Fin (ceiling_step_count β r + 1))) (Equiv.refl _))
  have hT : ∀ a : mono_data (ceiling_step_count β r), sieve_equidistribution.conditional_main_term (w := w) P sc.n (fun _ : Unit => a) E (some 0) =
      cone_family_by_option_int S sc.n a Z (some 0) := by
    intro a
    unfold sieve_equidistribution.conditional_main_term
    simp only [h7, ↓reduceDIte]
    simp [span_of_finset_pairwise, op_zero_right, hS, z_def_4]
  set s : mono_data (ceiling_step_count β r) := fun l => (conditional_transform h η β r k₀ (sieve_construction_estimates.op_a r η k₀ i) l).iterative_join h η with hs
  set b : mono_data (ceiling_step_count β r) := fun _ => truncated_indicator_bound h η r k₀ with hb
  have h_mul_le_26 : all_satisfy_predicate sc.n s := fun l => monotone_torsion_free_submodule_injectivity (spectral_character_approximation.canonical_submodule_pair.geometric_grid_existence.partition_grid_properties _
    (predicate_preservation_via_indexed_construction hN i (Nat.lt_succ_iff.1 l.isLt)) hh hη h_eta_le).1 hrn
  have h_ball_bound_3 : all_satisfy_predicate sc.n b := fun _ => cone_weight_bound h η k₀ hrn
  have cone_property : all_satisfy_predicate sc.n (s + b) := fun l => additive_combinatorics_sieve.sieve_property_bounds.cone_property_additive (h_mul_le_26 l) (h_ball_bound_3 l)
  have hρ : (0 : ℝ) < (total_step_count β r : ℝ) := by
    unfold total_step_count; exact_mod_cast (by omega : 0 < ceiling_step_count β r + 2 * r)
  have height_of_finite_family_nonneg : (0 : ℝ) < scaled_height h * total_step_count β r := by unfold scaled_height; positivity
  set bound_on_bind_one_pow_lie_lattice_entry_bounds : ℝ≥0 := ((3 : ℕ) : ℝ≥0) * scaled_product_as_nonneg_real h β r with max_coefficient_norm
  have h_bound_eq_scaled : (bound_on_bind_one_pow_lie_lattice_entry_bounds : ℝ) = 3 * (scaled_height h * total_step_count β r) := by
    rw [max_coefficient_norm, NNReal.coe_mul, scaled_product_as_nonneg_real, Real.coe_toNNReal _ height_of_finite_family_nonneg.le]; push_cast; ring
  have h_lattice_ne_zero : bound_on_bind_one_pow_lie_lattice_entry_bounds ≠ 0 := by
    intro h0
    have := congrArg (fun x : ℝ≥0 => (x : ℝ)) h0
    simp only [h_bound_eq_scaled, NNReal.coe_zero] at this
    linarith
  have hm : upper_bound_function_main_sieve_estimate h η β r k₀ i = bound_on_bind_one_pow_lie_lattice_entry_bounds • (s + b) := by
    have h_arith_eq : 0 ≤ 3 * scaled_height h * (total_step_count β r : ℝ) := by nlinarith [height_of_finite_family_nonneg]
    have scaled_height_nonneg : 0 ≤ 30 * scaled_height h * (total_step_count β r : ℝ) * η := by have := mul_pos height_of_finite_family_nonneg hη; nlinarith
    have ten_n_le_u : 0 ≤ 10 * η := by linarith
    funext l j μ
    apply NNReal.eq
    by_cases hj : j < r <;> by_cases hw : μ ∈ exponential_interval_set h η k₀ <;>
      simp [upper_bound_function_main_sieve_estimate, hs, hb, truncated_indicator_bound, hj, hw, Set.indicator_apply, h_bound_eq_scaled, max_eq_left h_arith_eq, max_eq_left scaled_height_nonneg,
        max_eq_left ten_n_le_u] <;> first | ring1 | exact Or.inl (by ring) | exact Or.inl trivial
  have h_applied_8 : all_satisfy_predicate sc.n (upper_bound_function_main_sieve_estimate h η β r k₀ i) := by
    rw [hm]; exact fun l => additive_combinatorics_sieve.galois_sieve_regularity.cone_scalar_mul_invariant (cone_property l) bound_on_bind_one_pow_lie_lattice_entry_bounds
  have hL : bound_on_bind_one_pow_lie_lattice_entry_bounds⁻¹ • cone_family_by_option_int S sc.n (upper_bound_function_main_sieve_estimate h η β r k₀ i) Z (some 0) = cone_family_by_option_int S sc.n (s + b) Z (some 0) := by
    rw [← linear_in_first_arg S h_applied_8 bound_on_bind_one_pow_lie_lattice_entry_bounds⁻¹ one_point_weighted_sum_probabilistic_independence_bounds, hm, smul_smul, inv_mul_cancel₀ h_lattice_ne_zero, one_smul]
  rw [hT, hT, hL]
  have hd := spectral_character_approximation.cone_evaluation_bounds.binomial_matrix_interpolation_properties.dist_sq_cone_sum S one_point_weighted_sum_probabilistic_independence_bounds cone_property h_mul_le_26 (some 0)
  have h_ball_bound_2 := real_val_log_inequality (P : ℕ) hh hη hR.exp_neg_keta_le_three_pow (by linarith)
  have h_log_neg_2 : Real.log 2 + η + Real.log Θ ≤ Θ := by
    have h1 := Real.log_le_sub_one_of_pos (by linarith : 0 < Θ)
    have h2 := Real.log_two_lt_d9
    linarith
  have height_bound_bilinear : ∀ l, additive_combinatorics_sieve.Cone.defect_log (P : ℕ) sc.n ((s + b) l) (s l) ≤ (r : ℝ) * ((10 * η) ^ 2 * Θ) := by
    intro l
    have h1 : additive_combinatorics_sieve.Cone.defect_log (P : ℕ) sc.n ((s + b) l) (s l) ≤
        r * ((10 * η) ^ 2 * (inverse_measure_on_Ico (P : ℕ)).real (exponential_interval_set h η k₀)) :=
      cone_sum_bound_cone_weight_and_summability_bounds (P : ℕ) (s l) hη hrn
    refine h1.trans ?_
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h_ball_bound_2.trans h_log_neg_2) (sq_nonneg _))
      (Nat.cast_nonneg _)
  have hsum : dist (cone_family_by_option_int S sc.n (s + b) Z (some 0)) (cone_family_by_option_int S sc.n s Z (some 0)) ^ 2 ≤
      (10 * η) ^ 2 * (r * Θ * (ceiling_step_count β r + 1)) := by
    rw [hd]
    calc ∑ l, additive_combinatorics_sieve.Cone.defect_log (P : ℕ) sc.n ((s + b) l) (s l) ≤ ∑ _l : Fin (ceiling_step_count β r + 1), (r : ℝ) * ((10 * η) ^ 2 * Θ) :=
          Finset.sum_le_sum fun l _ => height_bound_bilinear l
      _ = (10 * η) ^ 2 * (r * Θ * (ceiling_step_count β r + 1)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
  have habs := Real.abs_le_sqrt hsum
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)] at habs
  exact (le_abs_self _).trans habs

end spectral_character_approximation.main_sieve_estimate.main_approximation_existence.approximation_vector_distance_bound
