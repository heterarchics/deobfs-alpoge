module

public import Proofs.step_function_entropy
public import Proofs.entropy_determinant_submodule_degree
public import Proofs.ball_limit_convexity
import Proofs.matrix_det_submodule_weight
import Proofs.gaussian_entropy_bounds
import Proofs.log_absval_padic_sum

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
namespace entropy_structure
open adelic_structure
variable {A : adelic_structure} (d : entropy_structure A) {y z : A.M.F} {δ R : ℝ} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem degree_step_integrable_height_and_prime_bounds_2 (h : A.finite_step_range_condition y) : Integrable fun a => d.deg (y.step a) :=
  step_function_structure_entropy_decomposition_determinant.step_function_integrable_orthogonal_pair_lattice_steps_2 h.1 d.deg d.degree_bot_eq_zero_height_and_prime_bounds_2 d.degree_top_eq_zero_height_and_prime_bounds_2
theorem depth_nonnegative (h : A.finite_step_range_condition y) : 0 ≤ d.D y :=
  neg_nonneg.2 (integral_nonpos fun a => d.nonpos _ (h.2 a))
theorem diameter_zero : d.D 0 = 0 := by
  simp only [D, step_function_structure_entropy_decomposition_determinant.zero_step_eq_ite, apply_ite d.deg, d.degree_top_eq_zero_height_and_prime_bounds_2, d.degree_bot_eq_zero_height_and_prime_bounds_2, ite_self, integral_zero, neg_zero]
theorem degree_of_dual_sub {S : A.M.Sub Unit} : d.D (step_function_structure_entropy_decomposition_determinant.ite_one_zero S) = -d.deg S := by
  have e : (fun a => d.deg ((step_function_structure_entropy_decomposition_determinant.ite_one_zero S).step a)) = (Set.Ioc 0 1).indicator fun _ => d.deg S := by
    funext a
    rcases le_or_gt a 0 with h₀ | h₀
    · rw [step_function_structure_entropy_decomposition_determinant.scaling_step_eq_top_nonpos S h₀, d.degree_top_eq_zero_height_and_prime_bounds_2, Set.indicator_of_notMem fun h => h.1.not_ge h₀]
    rcases le_or_gt a 1 with h₁ | h₁
    · rw [step_function_structure_entropy_decomposition_determinant.scaling_step_eq_self_unit S h₀ h₁, Set.indicator_of_mem (Set.mem_Ioc.2 ⟨h₀, h₁⟩)]
    · rw [step_function_structure_entropy_decomposition_determinant.scaling_step_eq_bot_gt_one S h₁, d.degree_bot_eq_zero_height_and_prime_bounds_2, Set.indicator_of_notMem fun h => h.2.not_gt h₁]
  rw [D, e, integral_indicator_const _ measurableSet_Ioc]
  simp
theorem degree_invariant_under_torsor (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (h : A.finite_step_range_condition y) : d.D (A.toadmissible_structure_entropy_decomposition_determinant.map_scalar_mult g y) = d.D y := by
  simp only [D, admissible_structure_entropy_decomposition_determinant.admissible_smul_step_commutes, d.act g _ (h.2 _)]
theorem depth_scalar_mul_exact (ξ : ℝ≥0) (c : ℝ) (y : A.M.F) : d.D ((ξ • y).bounded_shift c) = ξ * d.D y := by
  have shift : d.D ((ξ • y).bounded_shift c) = d.D (ξ • y) :=
    congrArg Neg.neg (integral_sub_right_eq_self (fun a => d.deg ((ξ • y).step a)) c)
  rw [shift]
  rcases eq_or_ne ξ 0 with rfl | hξ
  · rw [normed_smul_metric_space.zero_smul', d.diameter_zero, NNReal.coe_zero, zero_mul]
  · simp only [D, step_function_structure_entropy_decomposition_determinant.smul_step_eq_step_div hξ]
    rw [Measure.integral_comp_div fun a => d.deg (y.step a), NNReal.abs_eq, smul_eq_mul, mul_neg]
theorem extend_metric_to_depth_n (h : A.finite_step_range_condition y) (hδ : 0 < δ) : ∃ θ ∈ Set.Ico 0 δ, d.D (y.quantize_step δ θ hδ) ≤ d.D y := by
  simpa only [D, integral_neg] using step_function_structure_entropy_decomposition_determinant.exists_shift_reduces_integral_orthogonal_pair_lattice_steps h.1 hδ (fun S => -d.deg S) (by rw [d.degree_bot_eq_zero_height_and_prime_bounds_2, neg_zero])
    (by rw [d.degree_top_eq_zero_height_and_prime_bounds_2, neg_zero]) fun a => neg_nonneg.2 (d.nonpos _ (h.2 a))
theorem degree_shift_bound_height_and_prime_bounds (h : A.finite_step_range_condition y) (a : ℝ≥0) : d.D (y.truncate_step a) ≤ d.D y := by
  refine neg_le_neg (integral_mono (d.degree_step_integrable_height_and_prime_bounds_2 h) (d.degree_step_integrable_height_and_prime_bounds_2 (h.truncate_step a)) fun b => ?_)
  simp only [step_function_structure_entropy_decomposition_determinant.restrict_step_eq_ite]
  split_ifs
  · exact (d.nonpos _ (h.2 b)).trans_eq d.degree_top_eq_zero_height_and_prime_bounds_2.symm
  · exact le_rfl
  · exact (d.nonpos _ (h.2 b)).trans_eq d.degree_bot_eq_zero_height_and_prime_bounds_2.symm
theorem eventually_height_and_prime_bounds_2 : ∀ᶠ C in atTop, d.bounded_approximation_property_height_and_prime_bounds C := by
  filter_upwards [eventually_ge_atTop ((3 + 4 * √fourth_moment_standard_gaussian) * Real.pi)] with C hC x δ θ hδ a hx
  have fin : A.finite_step_range_condition (((A.F x).quantize_step δ θ hδ).truncate_step a) := by
    refine ⟨step_function_structure_entropy_decomposition_determinant.perturbation_has_finite_range _ θ hδ a, fun b => ?_⟩
    rw [step_function_structure_entropy_decomposition_determinant.restrict_step_eq_ite]
    split_ifs
    exacts [top_vanishing, filter_implies_vanishing ⟨x, _, hx, rfl⟩, bot_vanishing]
  have hs : 0 < x.norm + δ := add_pos_of_nonneg_of_pos x.norm_nonneg_admissible_path_inner_product_2 hδ
  have bound : ∀ b, -d.deg ((((A.F x).quantize_step δ θ hδ).truncate_step a).step b) ≤
      (3 + 4 * √fourth_moment_standard_gaussian) * (1 + (b / (x.norm + δ)) ^ 2)⁻¹ := fun b => by
    rw [step_function_structure_entropy_decomposition_determinant.restrict_step_eq_ite]
    split_ifs
    · rw [d.degree_top_eq_zero_height_and_prime_bounds_2, neg_zero]; positivity
    · refine (neg_le.1 (d.step _ ⟨x, _, hx, rfl⟩)).trans ?_
      rw [A.toadmissible_structure_entropy_decomposition_determinant.step_norm_identity hx]
      refine bin_entropy_cauchy_tail_bound x.norm_nonneg_admissible_path_inner_product_2 hδ (abs_le.2 ⟨?_, ?_⟩)
      · have := Int.le_ceil ((b - θ) / δ)
        rw [div_le_iff₀ hδ] at this
        linarith
      · have := Int.ceil_lt_add_one ((b - θ) / δ)
        rw [← sub_lt_iff_lt_add, lt_div_iff₀ hδ] at this
        linarith
    · rw [d.degree_bot_eq_zero_height_and_prime_bounds_2, neg_zero]; positivity
  refine ⟨fin, ?_⟩
  have le := integral_mono (d.degree_step_integrable_height_and_prime_bounds_2 fin).neg ((cauchy_integrable hs).const_mul _) bound
  rw [integral_const_mul, cauchy_integral_value hs] at le
  rw [D, ← integral_neg, (A.toadmissible_structure_entropy_decomposition_determinant.f_d_valuation_zero hx).2]
  exact le.trans (by nlinarith)
theorem eventually_height_and_prime_bounds_3 : ∀ᶠ C in atTop, d.joint_deficiency_lower_bound C := by
  filter_upwards [eventually_ge_atTop 96] with C hC y z δ R hδ hR successor_x cubic_polynomial_log_height_main_inequality hy hz
  have h := d.subadditivity_integral_with_weights hδ hR successor_x cubic_polynomial_log_height_main_inequality hy hz d.deg d.degree_bot_eq_zero_height_and_prime_bounds_2 d.degree_top_eq_zero_height_and_prime_bounds_2 (fun ℓ => Real.log ℓ) 1
    (fun ℓ => by rw [one_mul, abs_of_nonneg (Real.log_natCast_nonneg _)]) 4 (by norm_num)
    fun S S' hS hS' => by simpa using d.deg_submodular_inequality hS hS'
  have pos : 0 ≤ R * Real.log (2 * R / δ) :=
    mul_nonneg (hδ.le.trans hR) (Real.log_nonneg ((one_le_div hδ).2 (by linarith)))
  have := mul_le_mul_of_nonneg_right hC pos
  simp only [joint_deficiency, D]
  linarith

include d in
theorem bilinear_bound_sum (hδ : 0 < δ) (successor_x : A.finite_step_range_condition y) (cubic_polynomial_log_height_main_inequality : A.finite_step_range_condition z) (hy : step_function_is_staircase y δ R) (hz : step_function_is_staircase z δ R)
    (ℓ : Nat.Primes) (n : A.X ℓ) (hn : (A.pl ℓ).atom_2 n = 0) :
    (A.pl ℓ).b y n + (A.pl ℓ).b z n - A.Sub_scaled ℓ y z ≤ (A.pl ℓ).b (y ⊞₂ z) n := by
  classical
  have log : 0 < Real.log ℓ := Real.log_pos (by exact_mod_cast ℓ.2.one_lt)
  have h := d.subadditivity_integral_with_weights hδ (le_max_right R δ) successor_x cubic_polynomial_log_height_main_inequality (hy.delta_bounded_monotone (le_max_left R δ))
    (hz.delta_bounded_monotone (le_max_left R δ)) (fun S => A.local_weight_at_prime ℓ S n) (eval_bottom_submodule_zero ℓ n) (eval_top_submodule_zero_when_pl_zero ℓ hn)
    (fun mirror_pair_fn => if mirror_pair_fn = ℓ then -1 else 0) (Real.log ℓ)⁻¹ (fun mirror_pair_fn => ?_) 0 le_rfl fun S S' hS hS' => ?_
  · simp only [ite_mul, zero_mul, tsum_ite_eq] at h
    rw [bilinear_form_as_integral_of_step ℓ successor_x.1 hn, bilinear_form_as_integral_of_step ℓ cubic_polynomial_log_height_main_inequality.1 hn, bilinear_form_as_integral_of_step ℓ (successor_x.box cubic_polynomial_log_height_main_inequality).1 hn]
    linarith
  · split_ifs with e
    · rw [e, inv_mul_cancel₀ log.ne', abs_neg, abs_one]
    · exact abs_zero.trans_le (mul_nonneg (inv_pos.2 log).le (Real.log_natCast_nonneg _))
  · simp only [ite_mul, zero_mul, tsum_ite_eq]
    linarith [weight_submodular_inequality_submodule_elimination_and_entropy ℓ d hS hS' n]
include d in
theorem approximation_error_bound_height_and_prime_bounds (hδ : 0 < δ) (successor_x : A.finite_step_range_condition y) (cubic_polynomial_log_height_main_inequality : A.finite_step_range_condition z) (hy : step_function_is_staircase y δ R) (hz : step_function_is_staircase z δ R) (P : Nat.Primes) :
    dist (A.res_functorial_map P (y ⊞₂ z)) (A.res_functorial_map P y ⊞₂ A.res_functorial_map P z) ^ 2 ≤ 8 * R * A.Sub_scaled P y z ∧
      inner_product_form (A.res_functorial_map P y) (A.res_functorial_map P z) ≤ inner_product_form y z + 4 * R * A.Sub_scaled P y z := by
  have hR : 0 ≤ R := not_lt.1 fun hR => by
    have e := congrArg finite_strict_complete_distance.log_cubed_bound (hy.2.1.symm.trans (hy.2.2 (-R) (by linarith)))
    rw [finite_strict_complete_distance.val_bot_eq_zero_matroid_filtration_valuation, ← finite_strict_complete_distance.top_val, A.mass] at e
    exact one_ne_zero e
  obtain ⟨h₁, h₂⟩ := step_function_structure_entropy_decomposition_determinant.dist_squared_bound_by_copair_integral (preserved_under_submodule_elimination_and_entropy_3 P (hy.box hδ hz)).exists_bounded
    ((preserved_under_submodule_elimination_and_entropy_3 P hy).box hδ (preserved_under_submodule_elimination_and_entropy_3 P hz)).exists_bounded
  have h₃ := mul_le_mul_of_nonneg_left (d.integral_difference_bound_height_and_prime_bounds hδ successor_x cubic_polynomial_log_height_main_inequality hy hz P) (by linarith : 0 ≤ 2 * (R + R))
  rw [map_preserves_lattice_configuration_box_element_4, norm_add_sq_x, norm_add_sq_x, map_preserves_lattice_configuration_box_element_4, map_preserves_lattice_configuration_box_element_4] at h₂
  constructor <;> linarith

variable (ν : geometric_data A) {S : A.M.Sub ι}
include d in
theorem nonneg_height_and_prime_bounds_2 (ℓ : Nat.Primes) (t : Matrix κ ι ℤ) (hS : A.sub_module_closure_inductive S) (n : A.X ℓ) :
    0 ≤ A.local_correction_term_submodule_elimination_and_entropy ℓ t S n := by
  have pure := (A.approx_dual_basis ℓ (psi_bot_comap t S)).1
  rw [lattice_map_smul_submodule_elimination_and_entropy] at pure
  have h := ring_like_structure_on_relation.map_bound_with_kernel t (A.approx_dual_basis ℓ S).1 pure (A.approx_dual_basis ℓ (adelic_structure.mapped_sub t S)).1 (A.base_change_map_commute ℓ t S)
    (smith_invariant_finite_of_valuation_finite ℓ (d.summable t S hS)) n.pt.2
  simp only [local_correction_term_submodule_elimination_and_entropy, local_relative_measure, local_weight_at_prime, lattice_map_smul_submodule_elimination_and_entropy]
  linarith
theorem _root_.entropy_decomposition_determinant.adelic_structure.vanishes_for_inverse_height_and_prime_bounds_2 [DecidableEq ι] (ℓ : Nat.Primes) {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ}
    (h : s * t = 1) (S : A.M.Sub ι) (n : A.X ℓ) : A.local_correction_term_submodule_elimination_and_entropy ℓ t S n = 0 := by
  rw [local_correction_term_submodule_elimination_and_entropy, smith_invariant_to_real, valuation_of_inverse_zero ℓ h, kernel_submodule_trivial h, eval_bottom_submodule_zero, weight_invariant_under_matrix_map ℓ h]
  simp
theorem height_decomposition_formula_height_and_prime_bounds (t : Matrix κ ι ℤ) (hS : A.sub_module_closure_inductive S) :
    d.atom_2 S t = d.degree_plus_weighted_log ν S - d.degree_plus_weighted_log ν (psi_bot_comap t S) - d.degree_plus_weighted_log ν (adelic_structure.mapped_sub t S) +
      (∑ ℓ ∈ ν.supp, Real.log ℓ * A.local_correction_term_submodule_elimination_and_entropy ℓ t S (ν.n ℓ) +
        ∑' ℓ : {ℓ : Nat.Primes // ℓ ∉ ν.supp}, Real.log ℓ.1 * A.local_relative_measure ℓ.1 t S) := by
  rw [atom_2, adelic_structure.galois_action_hom, ← (summable_log_adic_invariant (d.summable t S hS)).sum_add_tsum_subtype_compl ν.supp]
  simp only [degree_plus_weighted_log, local_correction_term_submodule_elimination_and_entropy, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring
theorem height_lower_bound_height_and_prime_bounds (t : Matrix κ ι ℤ) (hS : A.sub_module_closure_inductive S) (s : Finset Nat.Primes) (hs : Disjoint s ν.supp) :
    d.degree_plus_weighted_log ν S - d.degree_plus_weighted_log ν (psi_bot_comap t S) - d.degree_plus_weighted_log ν (adelic_structure.mapped_sub t S) + ∑ ℓ ∈ s, Real.log ℓ * A.local_relative_measure ℓ t S ≤
      d.atom_2 S t := by
  classical
  have tau : ∑ ℓ ∈ s, Real.log ℓ * A.local_relative_measure ℓ t S + ∑ ℓ ∈ ν.supp, Real.log ℓ * A.local_relative_measure ℓ t S ≤ A.galois_action_hom t S := by
    rw [← Finset.sum_union hs]
    exact (summable_log_adic_invariant (d.summable t S hS)).sum_le_tsum _ fun ℓ _ =>
      mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  have level_weight : 0 ≤ ∑ ℓ ∈ ν.supp, Real.log ℓ * A.local_correction_term_submodule_elimination_and_entropy ℓ t S (ν.n ℓ) :=
    Finset.sum_nonneg fun ℓ _ => mul_nonneg (Real.log_natCast_nonneg _) (d.nonneg_height_and_prime_bounds_2 ℓ t hS _)
  simp only [local_correction_term_submodule_elimination_and_entropy, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib] at level_weight
  simp only [atom_2, degree_plus_weighted_log]
  linarith
theorem trivial_degree_eq_deg (S : A.M.Sub ι) : d.degree_plus_weighted_log (geometric_data.triv A) S = d.deg S := by simp [degree_plus_weighted_log, geometric_data.triv]
theorem trivial_defect_eq_D (y : A.M.F) : d.deficiency_minus_weighted_log (geometric_data.triv A) y = d.D y := by simp [deficiency_minus_weighted_log, geometric_data.triv]
theorem degree_bot_eq_zero_height_and_prime_bounds_3 : d.degree_plus_weighted_log ν (⊥ : A.M.Sub ι) = 0 := by simp [degree_plus_weighted_log, d.degree_bot_eq_zero_height_and_prime_bounds_2, eval_bottom_submodule_zero]
theorem degree_top_eq_zero_height_and_prime_bounds_3 : d.degree_plus_weighted_log ν (⊤ : A.M.Sub ι) = 0 := by simp [degree_plus_weighted_log, d.degree_top_eq_zero_height_and_prime_bounds_2, eval_top_submodule_zero_when_pl_zero _ (ν.atom_2 _)]
theorem degree_of_right_inverse [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1) (hS : A.sub_module_closure_inductive S) :
    d.atom_2 S t = d.degree_plus_weighted_log ν S - d.degree_plus_weighted_log ν (adelic_structure.mapped_sub t S) := by
  rw [d.height_decomposition_formula_height_and_prime_bounds ν t hS, kernel_submodule_trivial h, d.degree_bot_eq_zero_height_and_prime_bounds_3]
  simp [vanishes_for_inverse_height_and_prime_bounds_2 _ h, smith_invariant_to_real, valuation_of_inverse_zero _ h]
theorem degree_additive_height_and_prime_bounds {S' : A.M.Sub κ} (hS : A.sub_module_closure_inductive S) (hS' : A.sub_module_closure_inductive S') :
    d.degree_plus_weighted_log ν (sub_equiv_congr S S') = d.degree_plus_weighted_log ν S + d.degree_plus_weighted_log ν S' := by
  simp only [degree_plus_weighted_log, d.Sub_sum S S' hS hS', weight_additivity_submodule_elimination_and_entropy, mul_add, Finset.sum_add_distrib]
  ring
theorem degree_sum_over_family {U : ι → A.M.Sub Unit} (h : ∀ j, A.sub_module_closure_inductive (U j)) :
    d.degree_plus_weighted_log ν (matrix_step_filtration_foundations.singletons_iInf U) = ∑ j, d.degree_plus_weighted_log ν (U j) := by
  simp only [degree_plus_weighted_log, d.degree_prod_eq_sum h, weight_of_sum_over_index, Finset.mul_sum, Finset.sum_add_distrib]
  rw [Finset.sum_comm]
theorem defect_as_integral (h : A.finite_step_range_condition y) : d.deficiency_minus_weighted_log ν y = -∫ a, d.degree_plus_weighted_log ν (y.step a) := by
  have int : ∀ ℓ : Nat.Primes, Integrable fun a => Real.log ℓ * A.local_weight_at_prime ℓ (y.step a) (ν.n ℓ) := fun ℓ =>
    (step_function_structure_entropy_decomposition_determinant.step_function_integrable_orthogonal_pair_lattice_steps_2 h.1 (fun S => A.local_weight_at_prime ℓ S (ν.n ℓ)) (eval_bottom_submodule_zero ℓ _) (eval_top_submodule_zero_when_pl_zero ℓ (ν.atom_2 ℓ))).const_mul _
  simp only [deficiency_minus_weighted_log, D, degree_plus_weighted_log, bilinear_form_as_integral_of_step _ h.1 (ν.atom_2 _)]
  rw [integral_add (d.degree_step_integrable_height_and_prime_bounds_2 h) (integrable_finsetSum _ fun ℓ _ => int ℓ),
    integral_finsetSum _ fun ℓ _ => int ℓ]
  simp only [integral_const_mul]
  ring
theorem defect_as_finite_sum (h : A.finite_step_range_condition y) {R : ℕ} (hy : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y R) :
    d.deficiency_minus_weighted_log ν y = -∑ i ∈ Finset.Ioc (-(R : ℤ)) R, d.degree_plus_weighted_log ν (y.step i) := by
  rw [d.defect_as_integral ν h, (bounded_iff.2 hy).integral_discretization one_pos (d.degree_plus_weighted_log ν) (d.degree_bot_eq_zero_height_and_prime_bounds_3 ν)
    (d.degree_top_eq_zero_height_and_prime_bounds_3 ν) (mul_one _).ge]
  simp
theorem _root_.entropy_decomposition_determinant.adelic_structure.local_bilinear_decomposition (ℓ : Nat.Primes) {R : ℕ} (hy : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y R) (n : A.X ℓ)
    (hn : (A.pl ℓ).atom_2 n = 0) : (A.pl ℓ).b y n = ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, A.local_weight_at_prime ℓ (y.step i) n := by
  have hy' := bounded_iff.2 hy
  rw [bilinear_form_as_integral_of_step ℓ (hy'.delta_bounded_finite_range one_pos) hn,
    hy'.integral_discretization one_pos (fun S => A.local_weight_at_prime ℓ S n) (eval_bottom_submodule_zero ℓ n) (eval_top_submodule_zero_when_pl_zero ℓ hn) (mul_one _).ge]
  simp
theorem defect_subadditivity_bound {C : ℝ} (hC : d.joint_deficiency_lower_bound C) (hδ : 0 < δ) (hR : δ ≤ R) (successor_x : A.finite_step_range_condition y) (cubic_polynomial_log_height_main_inequality : A.finite_step_range_condition z)
    (hy : step_function_is_staircase y δ R) (hz : step_function_is_staircase z δ R) :
    d.deficiency_minus_weighted_log ν (y ⊞₂ z) ≤ d.deficiency_minus_weighted_log ν y + d.deficiency_minus_weighted_log ν z + C * R * Real.log (2 * R / δ) := by
  have box := hC y z δ R hδ hR successor_x cubic_polynomial_log_height_main_inequality hy hz
  have part := (d.summable_log_times hδ successor_x cubic_polynomial_log_height_main_inequality hy hz).sum_le_tsum ν.supp fun ℓ _ =>
    mul_nonneg (Real.log_natCast_nonneg _) (nonneg_three_step_matrix_construction_2 ℓ y z)
  have col := Finset.sum_le_sum fun ℓ (_ : ℓ ∈ ν.supp) => mul_le_mul_of_nonneg_left
    (d.bilinear_bound_sum hδ successor_x cubic_polynomial_log_height_main_inequality hy hz ℓ (ν.n ℓ) (ν.atom_2 ℓ)) (Real.log_natCast_nonneg ℓ)
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib] at col
  simp only [joint_deficiency] at box
  simp only [deficiency_minus_weighted_log]
  linarith
theorem _root_.entropy_decomposition_determinant.adelic_structure.adelic_pairing_prime_decomposition {u : ℤ} (hu : u ≠ 0) (y z : A.M.F) (s : Finset Nat.Primes)
    (hs : ∀ ℓ : Nat.Primes, ((ℓ : ℕ) : ℤ) ∣ u → ℓ ∈ s) : A.power_param u y z = ∑ ℓ ∈ s, A.local_log_bilinear_form ℓ u y z := by
  refine finsum_eq_sum_of_support_subset _ fun ℓ hℓ => hs ℓ (by_contra fun h => hℓ ?_)
  change A.local_log_bilinear_form ℓ u y z = 0
  rw [local_log_bilinear_form, padicValInt.eq_zero_of_not_dvd h, Nat.cast_zero, ((A.pl ℓ).norm_map_lipschitz_and_bilinear_bounds z z).2.2.2.1, theory_with_continuous_lub.bilinear_form_at_zero, mul_zero]
theorem _root_.entropy_decomposition_determinant.adelic_structure.adelic_pairing_bound {u : ℤ} (hu : u ≠ 0) (y z : A.M.F) :
    |A.power_param u y z| ≤ Real.log |(u : ℝ)| * (norm_from_origin z.shift_by_neg_mean * norm_from_origin y.shift_by_neg_mean) := by
  have fin : {ℓ : Nat.Primes | ((ℓ : ℕ) : ℤ) ∣ u}.Finite :=
    ((Set.finite_Iic u.natAbs).preimage Subtype.val_injective.injOn).subset fun ℓ hℓ =>
      Nat.le_of_dvd (Int.natAbs_pos.2 hu) (Int.natCast_dvd.1 hℓ)
  have one : ∀ ℓ : Nat.Primes, |A.local_log_bilinear_form ℓ u y z| ≤
      Real.log ℓ * padicValInt ℓ u * (norm_from_origin z.shift_by_neg_mean * norm_from_origin y.shift_by_neg_mean) := fun ℓ => by
    obtain ⟨-, -, upper_set, base, -⟩ := (A.pl ℓ).norm_map_lipschitz_and_bilinear_bounds z z
    have h := (A.pl ℓ).busemann_b_abs_bound y ((A.pl ℓ).scale_selection ((padicValInt ℓ u : ℝ≥0) • z))
    rw [← base, upper_set (padicValInt ℓ u) 0, NNReal.coe_zero, sub_zero, NNReal.abs_eq, NNReal.coe_natCast] at h
    rw [local_log_bilinear_form, abs_mul, abs_of_nonneg (Real.log_natCast_nonneg _), mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.trans_eq (by ring)) (Real.log_natCast_nonneg _)
  rw [adelic_pairing_prime_decomposition hu y z fin.toFinset fun ℓ h => fin.mem_toFinset.2 h]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun ℓ _ => one ℓ).trans ?_)
  rw [← Finset.sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (norm_nonneg_normed_cone_structure_2 _) (norm_nonneg_normed_cone_structure_2 _))
  exact sum_le_hasSum _ (fun ℓ _ => mul_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _))
    (log_absval_as_sum_padic_valuations u)

end entropy_structure
end entropy_decomposition_determinant
