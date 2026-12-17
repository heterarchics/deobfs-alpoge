module
public import Proofs.entropy_step_convolution_2
public import Proofs.entropy_degree_bounds
public import Proofs.height_limit_bound
import Proofs.permutation_matrix_submodule_eval
import Proofs.entropy_gaussian_bounds
import Proofs.padic_val_log_sum

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
namespace entropy_structure
open matroid_structure_entropy_decomposition_determinant_3
variable {A : matroid_structure_entropy_decomposition_determinant_3} (d : entropy_structure A) {y z : A.M.F} {δ R : ℝ} {ι κ : Type} [Fintype ι] [Fintype κ]
private theorem log_prime_nonneg_height_and_prime_bounds (ℓ : Nat.Primes) : 0 ≤ Real.log ℓ :=
  Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le)
private theorem tsum_single_prime_indicator (ℓ : Nat.Primes) (X : Nat.Primes → ℝ) :
    ∑' mirror_pair_fn, (if mirror_pair_fn = ℓ then (-1 : ℝ) else 0) * X mirror_pair_fn = -X ℓ := by
  rw [tsum_eq_single ℓ fun b hb => by simp [hb]]
  simp
private theorem step_function_radius_nonneg (hy : step_function_is_staircase y δ R) : 0 ≤ R := by
  by_contra hR
  have h := congrArg valued_lattice.val (hy.2.1.symm.trans (hy.2.2 (-R) (by linarith)))
  have hm : valued_lattice.val (⊤ : A.M.Sub Unit) = 1 := finite_strict_complete_distance.val_eq_M_val.trans A.mass
  rw [valued_complete_lattice.val_bot, hm] at h
  exact one_ne_zero h

theorem degree_step_integrable_height_and_prime_bounds_3 (h : A.finite_step_range_condition y) : Integrable fun a => d.deg (y.step a) :=
  step_function_structure_entropy_decomposition_determinant.step_function_character_composition_integrable h.1 (fun S => d.deg S) d.degree_bot_eq_zero_height_and_prime_bounds_2 d.degree_top_eq_zero_height_and_prime_bounds_2
theorem nonneg_D_when_N_zero (h : A.finite_step_range_condition y) : 0 ≤ d.D y :=
  neg_nonneg.2 (integral_nonpos fun a => d.nonpos _ (h.2 a))
theorem diameter_of_zero_is_zero : d.D 0 = 0 := by
  simp [D, step_function_structure_entropy_decomposition_determinant.zero_step_in_distinguished_subset, apply_ite d.deg, degree_top_eq_zero_height_and_prime_bounds_2, degree_bot_eq_zero_height_and_prime_bounds_2]
theorem degree_of_dual_neg {S : A.M.Sub Unit} : d.D (step_function_structure_entropy_decomposition_determinant.of_submodule S) = -d.deg S := by
  have : (fun a => d.deg ((step_function_structure_entropy_decomposition_determinant.of_submodule S).step a)) = (Set.Ioc 0 1).indicator fun _ => d.deg S := by
    ext a
    simp only [step_function_structure_entropy_decomposition_determinant.indicator_step_value, Set.indicator_apply, Set.mem_Ioc]
    by_cases h0 : a ≤ 0
    · simp [h0, not_lt.2 h0, degree_top_eq_zero_height_and_prime_bounds_2]
    · by_cases h1 : a ≤ 1 <;> simp [h0, h1, lt_of_not_ge h0, degree_bot_eq_zero_height_and_prime_bounds_2]
  simp [D, this, integral_indicator_const _ measurableSet_Ioc]
theorem degree_invariant_under_torsor (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (h : A.finite_step_range_condition y) : d.D (A.toadmissible_structure_entropy_decomposition_determinant.cyclic_permutation g y) = d.D y := by
  simp only [D, admissible_structure_entropy_decomposition_determinant.step_commutes_with_group_action_admissible_group_action, d.act g _ (h.2 _)]
theorem degree_smul_scaling_height_and_prime_bounds_3 (ξ : ℝ≥0) (c : ℝ) (y : A.M.F) : d.D ((ξ • y).translate_step c) = ξ * d.D y := by
  rw [show d.D ((ξ • y).translate_step c) = d.D (ξ • y) from
    congrArg Neg.neg (integral_sub_right_eq_self (fun a => d.deg ((ξ • y).step a)) c)]
  rcases eq_or_ne ξ 0 with rfl | hξ
  · rw [normed_smul_metric_space.zero_smul', diameter_of_zero_is_zero, NNReal.coe_zero, zero_mul]
  · simp only [D, step_function_structure_entropy_decomposition_determinant.smul_step_eq_apply hξ]
    rw [Measure.integral_comp_div (fun a => d.deg (y.step a)) (ξ : ℝ), NNReal.abs_eq, smul_eq_mul, mul_neg]
theorem exists_depth_n_exact_extension (h : A.finite_step_range_condition y) (hδ : 0 < δ) : ∃ θ ∈ Set.Ico 0 δ, d.D (y.quantize_step δ θ hδ) ≤ d.D y := by
  obtain ⟨θ, hθ, hle⟩ := step_function_structure_entropy_decomposition_determinant.exists_theta_reducing_integral h.1 hδ (fun S => -d.deg S) (by simp [degree_bot_eq_zero_height_and_prime_bounds_2]) (by simp [degree_top_eq_zero_height_and_prime_bounds_2])
    fun a => neg_nonneg.2 (d.nonpos _ (h.2 a))
  exact ⟨θ, hθ, by simpa only [D, integral_neg] using hle⟩
theorem degree_truncation_bound_height_and_prime_bounds_3 (h : A.finite_step_range_condition y) (a : ℝ≥0) : d.D (y.is_rat_trunc a) ≤ d.D y := by
  simp only [D, neg_le_neg_iff]
  refine integral_mono (d.degree_step_integrable_height_and_prime_bounds_3 h) (d.degree_step_integrable_height_and_prime_bounds_3 (h.is_rat_trunc a)) fun b => ?_
  simp only [step_function_structure_entropy_decomposition_determinant.restrict_step_eq_ite]
  split_ifs <;> simp [degree_top_eq_zero_height_and_prime_bounds_2, degree_bot_eq_zero_height_and_prime_bounds_2, d.nonpos _ (h.2 b)]
theorem eventually_property_height_and_prime_bounds_4 : ∀ᶠ C in atTop, d.bounded_approximation_property_height_and_prime_bounds C := by
  filter_upwards [eventually_ge_atTop ((3 + 4 * √fourth_moment_standard_gaussian) * Real.pi)] with C hC x δ θ hδ a hx
  have hσ : 0 ≤ x.norm := (A.toadmissible_structure_entropy_decomposition_determinant.F_d_vanishes hx).2 ▸ norm_nonneg_normed_cone_structure_3 _
  have reduce_polynomial_identity_to_S : ∀ b, (((A.F x).quantize_step δ θ hδ).is_rat_trunc a).step b = ⊤ ∨ (((A.F x).quantize_step δ θ hδ).is_rat_trunc a).step b = ⊥ ∨
      ∃ b', |b' - b| ≤ δ ∧ (((A.F x).quantize_step δ θ hδ).is_rat_trunc a).step b = (A.F x).step b' := by
    intro b
    simp only [step_function_structure_entropy_decomposition_determinant.restrict_step_eq_ite, step_function_structure_entropy_decomposition_determinant.ceil_shift_step_eq]
    split_ifs
    · exact .inl rfl
    · refine .inr (.inr ⟨_, ?_, rfl⟩)
      have e : δ * ((b - θ) / δ) = b - θ := mul_div_cancel₀ _ hδ.ne'
      have h1 := mul_le_mul_of_nonneg_left (Int.le_ceil ((b - θ) / δ)) hδ.le
      have h2 := mul_lt_mul_of_pos_left (Int.ceil_lt_add_one ((b - θ) / δ)) hδ
      rw [abs_le]
      constructor <;> linarith
    · exact .inr (.inl rfl)
  have fin : A.finite_step_range_condition (((A.F x).quantize_step δ θ hδ).is_rat_trunc a) := ⟨step_function_structure_entropy_decomposition_determinant.has_finite_step_range _ θ hδ a, fun b => by
    rcases reduce_polynomial_identity_to_S b with e | e | ⟨b', -, e⟩ <;> rw [e]
    exacts [matroid_structure_entropy_decomposition_determinant_3.top_submodule_is_good, matroid_structure_entropy_decomposition_determinant_3.bottom_submodule_is_good, matroid_structure_entropy_decomposition_determinant_3.base_case_is_good ⟨x, b', hx, rfl⟩]⟩
  refine ⟨fin, ?_⟩
  have hs : 0 < x.norm + δ := by linarith
  have hle : d.D (((A.F x).quantize_step δ θ hδ).is_rat_trunc a) ≤
      ∫ b, (3 + 4 * √fourth_moment_standard_gaussian) * (1 + (b / (x.norm + δ)) ^ 2)⁻¹ := by
    rw [D, ← integral_neg]
    refine integral_mono (d.degree_step_integrable_height_and_prime_bounds_3 fin).neg ((lorentzian_integrable hs).const_mul _) fun b => ?_
    have hpos : 0 ≤ (3 + 4 * √fourth_moment_standard_gaussian) * (1 + (b / (x.norm + δ)) ^ 2)⁻¹ := by positivity
    rcases reduce_polynomial_identity_to_S b with e | e | ⟨b', hb, e⟩
    · rw [e, degree_top_eq_zero_height_and_prime_bounds_2, neg_zero]
      exact hpos
    · rw [e, degree_bot_eq_zero_height_and_prime_bounds_2, neg_zero]
      exact hpos
    · have h1 := d.step _ ⟨x, b', hx, rfl⟩
      rw [A.toadmissible_structure_entropy_decomposition_determinant.step_norm_identity hx] at h1
      have h2 := bin_entropy_rational_decay_bound hσ hδ hb
      rw [e]
      linarith
  rw [integral_const_mul, lorentzian_integral_equals_pi_s hs] at hle
  rw [(A.toadmissible_structure_entropy_decomposition_determinant.F_d_vanishes hx).2]
  have := mul_le_mul_of_nonneg_right hC hs.le
  linarith
theorem uniform_measure_on_symmetric_interval : ∀ᶠ C in atTop, d.joint_deficiency_lower_bound C := by
  filter_upwards [eventually_ge_atTop 96] with C hC y z δ R hδ hR successor_x cubic_polynomial_log_height_main_inequality hy hz
  have hL : 0 ≤ R * Real.log (2 * R / δ) :=
    mul_nonneg (hδ.le.trans hR) (Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith))
  have key := d.subadditivity_integral_with_weights hδ hR successor_x cubic_polynomial_log_height_main_inequality hy hz (fun S => d.deg S) d.degree_bot_eq_zero_height_and_prime_bounds_2 d.degree_top_eq_zero_height_and_prime_bounds_2 (fun ℓ => Real.log ℓ) 1
    (fun ℓ => by simp [abs_of_nonneg (log_prime_nonneg_height_and_prime_bounds ℓ)]) 4 (by norm_num)
    fun S S' hS hS' => by simpa using d.sup_subspace_bound hS hS'
  have := mul_le_mul_of_nonneg_right hC hL
  simp only [joint_deficiency, D]
  linarith

include d in
theorem bilinear_form_subadditivity_height_and_prime_bounds (hδ : 0 < δ) (successor_x : A.finite_step_range_condition y) (cubic_polynomial_log_height_main_inequality : A.finite_step_range_condition z) (hy : step_function_is_staircase y δ R) (hz : step_function_is_staircase z δ R)
    (ℓ : Nat.Primes) (n : A.X ℓ) (hn : (A.pl ℓ).lub_value n = 0) :
    (A.pl ℓ).b y n + (A.pl ℓ).b z n - A.Sub_scaled ℓ y z ≤ (A.pl ℓ).b (y ⊞₂ z) n := by
  have key := d.subadditivity_integral_with_weights hδ (le_max_right R δ) successor_x cubic_polynomial_log_height_main_inequality (hy.monotone_in_R_step_function_discretization (le_max_left R δ))
    (hz.monotone_in_R_step_function_discretization (le_max_left R δ)) (fun S => A.local_weight_at_prime ℓ S n) (matroid_structure_entropy_decomposition_determinant_3.trivial_submodule_eval_zero ℓ n) (matroid_structure_entropy_decomposition_determinant_3.eval_zero_of_pl_zero ℓ hn)
    (fun mirror_pair_fn => if mirror_pair_fn = ℓ then -1 else 0) (1 / Real.log 2) (fun mirror_pair_fn => ?_) 0 le_rfl fun S S' hS hS' => ?_
  · simp only [tsum_single_prime_indicator, mul_zero, sub_zero] at key
    rw [matroid_structure_entropy_decomposition_determinant_3.eval_integral_formula ℓ successor_x.1 hn, matroid_structure_entropy_decomposition_determinant_3.eval_integral_formula ℓ cubic_polynomial_log_height_main_inequality.1 hn,
      matroid_structure_entropy_decomposition_determinant_3.eval_integral_formula ℓ (successor_x.box cubic_polynomial_log_height_main_inequality).1 hn]
    linarith
  · have h2 : Real.log 2 ≤ Real.log mirror_pair_fn := Real.log_le_log two_pos (by exact_mod_cast mirror_pair_fn.2.two_le)
    split_ifs
    · rw [abs_neg, abs_one, one_div, inv_mul_eq_div, le_div_iff₀ (Real.log_pos one_lt_two), one_mul]
      exact h2
    · rw [abs_zero]
      positivity
  · simp only [tsum_single_prime_indicator]
    linarith [matroid_structure_entropy_decomposition_determinant_3.eval_submodular_inequality_submodule_elimination_and_entropy ℓ d hS hS' n]
include d in
theorem projection_distance_and_join_bound (hδ : 0 < δ) (successor_x : A.finite_step_range_condition y) (cubic_polynomial_log_height_main_inequality : A.finite_step_range_condition z) (hy : step_function_is_staircase y δ R) (hz : step_function_is_staircase z δ R) (P : Nat.Primes) :
    dist (A.field_map P (y ⊞₂ z)) (A.field_map P y ⊞₂ A.field_map P z) ^ 2 ≤ 8 * R * A.Sub_scaled P y z ∧
      inner_product_form (A.field_map P y) (A.field_map P z) ≤ inner_product_form y z + 4 * R * A.Sub_scaled P y z := by
  have hR := step_function_radius_nonneg hy
  have hl := mul_le_mul_of_nonneg_left (d.integral_abs_diff_bound hδ successor_x cubic_polynomial_log_height_main_inequality hy hz P) (by linarith : 0 ≤ 2 * (R + R))
  obtain ⟨h1, h2⟩ := step_function_structure_entropy_decomposition_determinant.distance_bound_by_relative_integral (matroid_structure_entropy_decomposition_determinant_3.preserved_under_map_submodule_elimination_and_entropy P (step_function_is_staircase.box hδ hy hz)).scaled_component_has
    (step_function_is_staircase.box hδ (matroid_structure_entropy_decomposition_determinant_3.preserved_under_map_submodule_elimination_and_entropy P hy) (matroid_structure_entropy_decomposition_determinant_3.preserved_under_map_submodule_elimination_and_entropy P hz)).scaled_component_has
  have e1 := norm_sq_expansion y z
  have e2 := norm_sq_expansion (A.field_map P y) (A.field_map P z)
  rw [matroid_structure_entropy_decomposition_determinant_3.map_preserves_lattice_configuration_box_element_4, matroid_structure_entropy_decomposition_determinant_3.map_preserves_lattice_configuration_box_element_4] at e2
  rw [matroid_structure_entropy_decomposition_determinant_3.map_preserves_lattice_configuration_box_element_4] at h2
  constructor <;> linarith

variable (ν : geometric_data A) {S : A.M.Sub ι}
include d in
theorem nonneg_height_and_prime_bounds_3 (ℓ : Nat.Primes) (t : Matrix κ ι ℤ) (hS : A.sub_module_closure_inductive S) (n : A.X ℓ) :
    0 ≤ A.local_correction_term_submodule_elimination_and_entropy ℓ t S n := by
  have hK : (A.pl ℓ).T.is_admissible_sub (A.stab_preserved_under ℓ S ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 t ⊥) := by
    rw [← matroid_structure_entropy_decomposition_determinant_3.eq_inf_x]
    exact (A.approx_dual_basis ℓ _).1
  have := (A.pl ℓ).T.height_bound_under_map_shift_lift_convexity (n := n.pt.1) t (A.approx_dual_basis ℓ S).1 hK (A.approx_dual_basis ℓ (matroid_structure_entropy_decomposition_determinant_3.g_S_bound t S)).1
    (A.homomorphism_commutes_with_map ℓ t S) (matroid_structure_entropy_decomposition_determinant_3.finite_implies_measure_finite ℓ (d.summable t S hS)) n.pt.2
  rw [← matroid_structure_entropy_decomposition_determinant_3.eq_inf_x] at this
  simp only [matroid_structure_entropy_decomposition_determinant_3.local_correction_term_submodule_elimination_and_entropy, matroid_structure_entropy_decomposition_determinant_3.local_weight_at_prime, matroid_structure_entropy_decomposition_determinant_3.local_relative_measure]
  linarith
theorem _root_.entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_3.vanishes_for_inverse_height_and_prime_bounds_3 [DecidableEq ι] (ℓ : Nat.Primes) {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ}
    (h : s * t = 1) (S : A.M.Sub ι) (n : A.X ℓ) : A.local_correction_term_submodule_elimination_and_entropy ℓ t S n = 0 := by
  simp [matroid_structure_entropy_decomposition_determinant_3.local_correction_term_submodule_elimination_and_entropy, matroid_structure_entropy_decomposition_determinant_3.eq_measure_toReal, matroid_structure_entropy_decomposition_determinant_3.measure_right_inverse_eq_zero ℓ h, matroid_structure_entropy_decomposition_determinant_3.left_inverse_kills_submodule h, matroid_structure_entropy_decomposition_determinant_3.trivial_submodule_eval_zero,
    matroid_structure_entropy_decomposition_determinant_3.eval_invariant_under_matrix_change ℓ h]
theorem degree_formula_decomposition (t : Matrix κ ι ℤ) (hS : A.sub_module_closure_inductive S) :
    d.lub_value S t = d.degree_plus_weighted_log ν S - d.degree_plus_weighted_log ν (psi_bot_comap t S) - d.degree_plus_weighted_log ν (matroid_structure_entropy_decomposition_determinant_3.g_S_bound t S) +
      (∑ ℓ ∈ ν.supp, Real.log ℓ * A.local_correction_term_submodule_elimination_and_entropy ℓ t S (ν.n ℓ) +
        ∑' ℓ : {ℓ : Nat.Primes // ℓ ∉ ν.supp}, Real.log ℓ.1 * A.local_relative_measure ℓ.1 t S) := by
  have h2 := (matroid_structure_entropy_decomposition_determinant_3.summable_log_primes_times (d.summable t S hS)).sum_add_tsum_compl (s := ν.supp)
  change _ + ∑' ℓ : {ℓ : Nat.Primes // ℓ ∉ ν.supp}, _ = _ at h2
  simp only [lub_value, degree_plus_weighted_log, matroid_structure_entropy_decomposition_determinant_3.delta_i, matroid_structure_entropy_decomposition_determinant_3.local_correction_term_submodule_elimination_and_entropy, ← h2, mul_add, mul_sub, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  ring
theorem degree_lower_bound_partial_sum (t : Matrix κ ι ℤ) (hS : A.sub_module_closure_inductive S) (s : Finset Nat.Primes) (hs : Disjoint s ν.supp) :
    d.degree_plus_weighted_log ν S - d.degree_plus_weighted_log ν (psi_bot_comap t S) - d.degree_plus_weighted_log ν (matroid_structure_entropy_decomposition_determinant_3.g_S_bound t S) + ∑ ℓ ∈ s, Real.log ℓ * A.local_relative_measure ℓ t S ≤
      d.lub_value S t := by
  have hsum := matroid_structure_entropy_decomposition_determinant_3.summable_log_primes_times (d.summable t S hS)
  have h1 := hsum.sum_le_tsum (ν.supp ∪ s) fun ℓ _ =>
    mul_nonneg (log_prime_nonneg_height_and_prime_bounds ℓ) (by rw [matroid_structure_entropy_decomposition_determinant_3.eq_measure_toReal]; exact ENNReal.toReal_nonneg)
  rw [Finset.sum_union hs.symm] at h1
  have h2 := Finset.sum_le_sum fun ℓ (_ : ℓ ∈ ν.supp) => mul_le_mul_of_nonneg_left
    (d.nonneg_height_and_prime_bounds_3 ℓ t hS (ν.n ℓ)) (log_prime_nonneg_height_and_prime_bounds ℓ)
  simp only [matroid_structure_entropy_decomposition_determinant_3.local_correction_term_submodule_elimination_and_entropy, mul_zero, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_const_zero] at h2
  simp only [degree_plus_weighted_log, lub_value, matroid_structure_entropy_decomposition_determinant_3.delta_i] at h1 ⊢
  linarith
theorem trivial_degree_equals_deg (S : A.M.Sub ι) : d.degree_plus_weighted_log (geometric_data.triv A) S = d.deg S := by
  simp [degree_plus_weighted_log, geometric_data.triv]
theorem trivial_equals_D (y : A.M.F) : d.corrected_integral_def (geometric_data.triv A) y = d.D y := by
  simp [corrected_integral_def, geometric_data.triv]
theorem degree_bot_is_zero : d.degree_plus_weighted_log ν (⊥ : A.M.Sub ι) = 0 := by
  simp [degree_plus_weighted_log, degree_bot_eq_zero_height_and_prime_bounds_2, matroid_structure_entropy_decomposition_determinant_3.trivial_submodule_eval_zero]
theorem degree_top_is_zero : d.degree_plus_weighted_log ν (⊤ : A.M.Sub ι) = 0 := by
  simp [degree_plus_weighted_log, degree_top_eq_zero_height_and_prime_bounds_2, matroid_structure_entropy_decomposition_determinant_3.eval_zero_of_pl_zero _ (ν.lub_value _)]
theorem degree_right_inverse_formula [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1) (hS : A.sub_module_closure_inductive S) :
    d.lub_value S t = d.degree_plus_weighted_log ν S - d.degree_plus_weighted_log ν (matroid_structure_entropy_decomposition_determinant_3.g_S_bound t S) := by
  simp [lub_value, degree_plus_weighted_log, matroid_structure_entropy_decomposition_determinant_3.left_inverse_kills_submodule h, degree_bot_eq_zero_height_and_prime_bounds_2, matroid_structure_entropy_decomposition_determinant_3.eval_invariant_under_matrix_change _ h, matroid_structure_entropy_decomposition_determinant_3.delta_i, matroid_structure_entropy_decomposition_determinant_3.eq_measure_toReal,
    matroid_structure_entropy_decomposition_determinant_3.measure_right_inverse_eq_zero _ h]
theorem degree_additive_on_subspaces {S' : A.M.Sub κ} (hS : A.sub_module_closure_inductive S) (hS' : A.sub_module_closure_inductive S') :
    d.degree_plus_weighted_log ν (add_bounded_sub_properties S S') = d.degree_plus_weighted_log ν S + d.degree_plus_weighted_log ν S' := by
  simp only [degree_plus_weighted_log, d.sum_submodule S S' hS hS', matroid_structure_entropy_decomposition_determinant_3.eval_add_submodule_elimination_and_entropy, mul_add, Finset.sum_add_distrib]
  ring
theorem degree_of_direct_sum_decomposition {U : ι → A.M.Sub Unit} (h : ∀ j, A.sub_module_closure_inductive (U j)) :
    d.degree_plus_weighted_log ν (matrix_step_filtration_foundations.singletons_iInf U) = ∑ j, d.degree_plus_weighted_log ν (U j) := by
  simp only [degree_plus_weighted_log, d.degree_union_sum h, matroid_structure_entropy_decomposition_determinant_3.eval_sum_over_family, Finset.mul_sum, Finset.sum_add_distrib]
  rw [Finset.sum_comm]
theorem height_as_integral_of_step (h : A.finite_step_range_condition y) : d.corrected_integral_def ν y = -∫ a, d.degree_plus_weighted_log ν (y.step a) := by
  have hb (ℓ : Nat.Primes) : Integrable fun a => A.local_weight_at_prime ℓ (y.step a) (ν.n ℓ) :=
    step_function_structure_entropy_decomposition_determinant.step_function_character_composition_integrable h.1 (A.local_weight_at_prime ℓ · (ν.n ℓ)) (matroid_structure_entropy_decomposition_determinant_3.trivial_submodule_eval_zero ℓ _) (matroid_structure_entropy_decomposition_determinant_3.eval_zero_of_pl_zero ℓ (ν.lub_value ℓ))
  simp only [corrected_integral_def, D, degree_plus_weighted_log, matroid_structure_entropy_decomposition_determinant_3.eval_integral_formula _ h.1 (ν.lub_value _)]
  rw [integral_add (d.degree_step_integrable_height_and_prime_bounds_3 h) (integrable_finsetSum _ fun ℓ _ => (hb ℓ).const_mul _),
    integral_finsetSum _ fun ℓ _ => (hb ℓ).const_mul _]
  simp only [integral_const_mul]
  ring
theorem height_as_finite_sum_of_step (h : A.finite_step_range_condition y) {R : ℕ} (hy : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y R) :
    d.corrected_integral_def ν y = -∑ i ∈ Finset.Ioc (-(R : ℤ)) R, d.degree_plus_weighted_log ν (y.step i) := by
  rw [d.height_as_integral_of_step ν h, (bounded_at_one_iff.2 hy).integral_equals_finite_sum one_pos _ (d.degree_bot_is_zero ν) (d.degree_top_is_zero ν)
    (r := R) (by simp)]
  simp
theorem _root_.entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_3.local_bilinear_form_as_sum_of_steps (ℓ : Nat.Primes) {R : ℕ} (hy : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y R) (n : A.X ℓ)
    (hn : (A.pl ℓ).lub_value n = 0) : (A.pl ℓ).b y n = ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, A.local_weight_at_prime ℓ (y.step i) n := by
  have hm := bounded_at_one_iff.2 hy
  rw [matroid_structure_entropy_decomposition_determinant_3.eval_integral_formula ℓ (hm.step_property_implies_finite_step_range one_pos) hn,
    hm.integral_equals_finite_sum one_pos (fun S => A.local_weight_at_prime ℓ S n) (matroid_structure_entropy_decomposition_determinant_3.trivial_submodule_eval_zero ℓ n) (matroid_structure_entropy_decomposition_determinant_3.eval_zero_of_pl_zero ℓ hn) (r := R) (by simp)]
  simp
theorem height_subadditivity_with_log_correction {C : ℝ} (hC : d.joint_deficiency_lower_bound C) (hδ : 0 < δ) (hR : δ ≤ R) (successor_x : A.finite_step_range_condition y) (cubic_polynomial_log_height_main_inequality : A.finite_step_range_condition z)
    (hy : step_function_is_staircase y δ R) (hz : step_function_is_staircase z δ R) :
    d.corrected_integral_def ν (y ⊞₂ z) ≤ d.corrected_integral_def ν y + d.corrected_integral_def ν z + C * R * Real.log (2 * R / δ) := by
  have hb := hC y z δ R hδ hR successor_x cubic_polynomial_log_height_main_inequality hy hz
  have hc := (d.log_weighted_summable hδ successor_x cubic_polynomial_log_height_main_inequality hy hz).sum_le_tsum ν.supp fun ℓ _ =>
    mul_nonneg (log_prime_nonneg_height_and_prime_bounds ℓ) (matroid_structure_entropy_decomposition_determinant_3.nonneg_three_step_matrix_construction_2 ℓ y z)
  have hl := Finset.sum_le_sum fun ℓ (_ : ℓ ∈ ν.supp) => mul_le_mul_of_nonneg_left
    (d.bilinear_form_subadditivity_height_and_prime_bounds hδ successor_x cubic_polynomial_log_height_main_inequality hy hz ℓ _ (ν.lub_value ℓ)) (log_prime_nonneg_height_and_prime_bounds ℓ)
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib] at hl
  simp only [corrected_integral_def, joint_deficiency] at hb ⊢
  linarith
theorem _root_.entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_3.global_pairing_decomposes_over_primes {u : ℤ} (hu : u ≠ 0) (y z : A.M.F) (s : Finset Nat.Primes)
    (hs : ∀ ℓ : Nat.Primes, ((ℓ : ℕ) : ℤ) ∣ u → ℓ ∈ s) : A.defect_term u y z = ∑ ℓ ∈ s, A.local_log_bilinear_form ℓ u y z :=
  finsum_eq_sum_of_support_subset _ fun ℓ hℓ =>
    Classical.byContradiction fun hns => Function.mem_support.1 hℓ <| by
    rw [matroid_structure_entropy_decomposition_determinant_3.local_log_bilinear_form, padicValInt.eq_zero_of_not_dvd fun hdvd => hns (hs ℓ hdvd), Nat.cast_zero,
      ((A.pl ℓ).g_lipschitz_and_bilinear_bound z z).2.2.2.1, theory_with_continuous_lub.b_at_origin_is_zero, mul_zero]
theorem _root_.entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_3.global_pairing_log_bound {u : ℤ} (hu : u ≠ 0) (y z : A.M.F) :
    |A.defect_term u y z| ≤ Real.log |(u : ℝ)| * (norm_from_origin z.is_rat_of * norm_from_origin y.is_rat_of) := by
  classical
  set s : Finset Nat.Primes := u.natAbs.primeFactors.subtype Nat.Prime
  have hs : ∀ ℓ : Nat.Primes, ((ℓ : ℕ) : ℤ) ∣ u → ℓ ∈ s := fun ℓ hℓ =>
    Finset.mem_subtype.2 (Nat.mem_primeFactors.2 ⟨ℓ.2, Int.natCast_dvd.1 hℓ, Int.natAbs_ne_zero.2 hu⟩)
  set f : Nat.Primes → ℝ := fun ℓ => Real.log ℓ * (padicValInt ℓ u : ℝ)
  have hsum : ∑ ℓ ∈ s, f ℓ = Real.log |(u : ℝ)| := by
    refine (hasSum_sum_of_ne_finset_zero fun ℓ hℓ => ?_).unique (has_sum_log_padic_val_int u)
    simp [f, padicValInt.eq_zero_of_not_dvd fun h => hℓ (hs ℓ h)]
  have hloc : ∀ ℓ : Nat.Primes, |A.local_log_bilinear_form ℓ u y z| ≤ f ℓ * (norm_from_origin z.is_rat_of * norm_from_origin y.is_rat_of) := fun ℓ => by
    have ball_bounded_prop := ((A.pl ℓ).g_lipschitz_and_bilinear_bound z z).2.2.1 (padicValInt ℓ u) 0
    simp only [((A.pl ℓ).g_lipschitz_and_bilinear_bound z z).2.2.2.1] at ball_bounded_prop
    have hb := (A.pl ℓ).bilinear_form_bounded_by_norm_times_distance y ((A.pl ℓ).base_point ((padicValInt ℓ u : ℝ≥0) • z))
    rw [ball_bounded_prop, NNReal.coe_zero, sub_zero, NNReal.abs_eq, NNReal.coe_natCast] at hb
    rw [matroid_structure_entropy_decomposition_determinant_3.local_log_bilinear_form, abs_mul, abs_of_nonneg (log_prime_nonneg_height_and_prime_bounds ℓ)]
    exact (mul_le_mul_of_nonneg_left hb (log_prime_nonneg_height_and_prime_bounds ℓ)).trans_eq (by ring)
  rw [matroid_structure_entropy_decomposition_determinant_3.global_pairing_decomposes_over_primes hu y z s hs, ← hsum, Finset.sum_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ℓ _ => hloc ℓ)

end entropy_structure
end entropy_decomposition_determinant
