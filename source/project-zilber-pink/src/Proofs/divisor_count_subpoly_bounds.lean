import Mathlib
import Proofs.ideal_transcendence_geometry
import Proofs.hyperfilter_growth_bounds
import Proofs.analytic_cover_properties
import Proofs.weighted_norm_convergence
import Proofs.galois_matrix_data

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ideal_geometry_conjectures.GL.divisor_count_exponential_bounds

noncomputable section

open Filter Topology ideal_geometry_conjectures.F ideal_geometry_conjectures.GL

def transfer_data_structure_weight_decomposition_proximity (ε : ℝ) : ℝ := 1 / (ε * Real.log 2) + 1

theorem epsilon_exponent_bound_ge_one (ε : ℝ) (hε : 0 < ε) : 1 ≤ transfer_data_structure_weight_decomposition_proximity ε := by
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have : 0 < 1 / (ε * Real.log 2) := one_div_pos.mpr (mul_pos hε hL)
  unfold transfer_data_structure_weight_decomposition_proximity
  linarith

theorem linear_bound_by_power_divisor_count_exponential_bounds (ε : ℝ) (hε : 0 < ε) (p : ℕ) (hp : 2 ≤ p) (k : ℕ) :
    ((k : ℝ) + 1) ≤ transfer_data_structure_weight_decomposition_proximity ε * ((p : ℝ) ^ ε) ^ k := by
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have neg_eps_mem : 0 < ε * Real.log 2 := mul_pos hε hL
  have h2 : (2 : ℝ) ^ ε ≤ (p : ℝ) ^ ε :=
    Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hp) hε.le
  have h3 : 1 + ε * Real.log 2 ≤ (2 : ℝ) ^ ε := by
    have e : Real.log 2 * ε = ε * Real.log 2 := mul_comm _ _
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), e]
    linarith [Real.add_one_le_exp (ε * Real.log 2)]
  have h4 : (1 + ε * Real.log 2) ^ k ≤ ((p : ℝ) ^ ε) ^ k :=
    pow_le_pow_left₀ (by linarith) (h3.trans h2) k
  have h5 : 1 + (k : ℝ) * (ε * Real.log 2) ≤ (1 + ε * Real.log 2) ^ k :=
    one_add_mul_le_pow (by linarith) k
  have reduction_coordinate_height_dichotomy : (1 / (ε * Real.log 2)) * ((k : ℝ) * (ε * Real.log 2)) = k := by
    field_simp
  have hB : 0 ≤ transfer_data_structure_weight_decomposition_proximity ε := (zero_le_one.trans (epsilon_exponent_bound_ge_one ε hε))
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h7 : 0 ≤ (k : ℝ) * (ε * Real.log 2) := mul_nonneg hk neg_eps_mem.le
  have z_sub_x_ne_zero : 0 < 1 / (ε * Real.log 2) := one_div_pos.mpr neg_eps_mem
  calc ((k : ℝ) + 1) ≤ transfer_data_structure_weight_decomposition_proximity ε * (1 + (k : ℝ) * (ε * Real.log 2)) := by
        have e : transfer_data_structure_weight_decomposition_proximity ε * (1 + (k : ℝ) * (ε * Real.log 2)) =
            1 / (ε * Real.log 2) + (1 / (ε * Real.log 2)) * ((k : ℝ) * (ε * Real.log 2)) + 1 +
              (k : ℝ) * (ε * Real.log 2) := by
          unfold transfer_data_structure_weight_decomposition_proximity; ring
        rw [e, reduction_coordinate_height_dichotomy]
        linarith
    _ ≤ _ := mul_le_mul_of_nonneg_left (h5.trans h4) hB

theorem conditional_linear_bound_by_power (ε : ℝ) (hε : 0 < ε) (M : ℕ) (hM : ∀ p : ℕ, M ≤ p → 2 ≤ (p : ℝ) ^ ε)
    (p : ℕ) (hp : 2 ≤ p) (k : ℕ) :
    ((k : ℝ) + 1) ≤ (if p < M then transfer_data_structure_weight_decomposition_proximity ε else 1) * ((p : ℝ) ^ ε) ^ k := by
  split_ifs with h
  · exact linear_bound_by_power_divisor_count_exponential_bounds ε hε p hp k
  · rw [one_mul]
    have h1 : ((k : ℝ) + 1) ≤ (2 : ℝ) ^ k := by
      have : k + 1 ≤ 2 ^ k := Nat.lt_two_pow_self
      exact_mod_cast this
    exact h1.trans (pow_le_pow_left₀ (by norm_num) (hM p (not_lt.mp h)) k)

theorem ceiling_threshold_for_power_ge_two (ε : ℝ) (hε : 0 < ε) :
    ∀ p : ℕ, ⌈(2 : ℝ) ^ (1 / ε)⌉₊ ≤ p → 2 ≤ (p : ℝ) ^ ε := by
  intro p hp
  have h1 : (2 : ℝ) ^ (1 / ε) ≤ p := (Nat.le_ceil _).trans (by exact_mod_cast hp)
  have h2 : ((2 : ℝ) ^ (1 / ε)) ^ ε ≤ (p : ℝ) ^ ε :=
    Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num) _) h1 hε.le
  rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hε.ne', Real.rpow_one] at h2
  exact h2

theorem divisor_count_is_subpolynomial : ideal_geometry_conjectures.GL.galois_equivariance_g2_g3 := by
  intro ε hε
  refine ⟨transfer_data_structure_weight_decomposition_proximity ε ^ ⌈(2 : ℝ) ^ (1 / ε)⌉₊, fun N hN => ?_⟩
  have hM := ceiling_threshold_for_power_ge_two ε hε
  have valuation_bound_submodule_2 : N ≠ 0 := by omega
  have H_product_rule : ∏ p ∈ N.primeFactors, p ^ (N.factorization p) = N := by
    have h := Nat.prod_factorization_pow_eq_self valuation_bound_submodule_2
    rw [Nat.prod_factorization_eq_prod_primeFactors] at h
    exact h
  have term_hjesdr : (N : ℝ) ^ ε = ∏ p ∈ N.primeFactors, (((p : ℝ) ^ ε) ^ (N.factorization p)) := by
    have e : (N : ℝ) = ∏ p ∈ N.primeFactors, ((p : ℝ) ^ (N.factorization p)) := by
      exact_mod_cast H_product_rule.symm
    rw [e, ← Real.finsetProd_rpow _ _ (fun p _ => by positivity)]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [← Real.rpow_natCast_mul (Nat.cast_nonneg p), ← Real.rpow_mul_natCast (Nat.cast_nonneg p)]
    congr 1
    ring
  rw [Nat.card_divisors valuation_bound_submodule_2, term_hjesdr]
  push_cast
  calc ∏ p ∈ N.primeFactors, ((N.factorization p : ℝ) + 1)
      ≤ ∏ p ∈ N.primeFactors,
          ((if p < ⌈(2 : ℝ) ^ (1 / ε)⌉₊ then transfer_data_structure_weight_decomposition_proximity ε else 1) * ((p : ℝ) ^ ε) ^ (N.factorization p)) :=
        Finset.prod_le_prod₀ (fun p _ => by positivity)
          (fun p hp => conditional_linear_bound_by_power ε hε _ hM p (Nat.prime_of_mem_primeFactors hp).two_le _)
    _ = (∏ p ∈ N.primeFactors, (if p < ⌈(2 : ℝ) ^ (1 / ε)⌉₊ then transfer_data_structure_weight_decomposition_proximity ε else 1)) *
          ∏ p ∈ N.primeFactors, ((p : ℝ) ^ ε) ^ (N.factorization p) := Finset.prod_mul_distrib
    _ ≤ transfer_data_structure_weight_decomposition_proximity ε ^ ⌈(2 : ℝ) ^ (1 / ε)⌉₊ * ∏ p ∈ N.primeFactors, ((p : ℝ) ^ ε) ^ (N.factorization p) := by
        apply mul_le_mul_of_nonneg_right _ (Finset.prod_nonneg fun p _ => by positivity)
        rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
        apply pow_le_pow_right₀ (epsilon_exponent_bound_ge_one ε hε)
        calc (N.primeFactors.filter (fun p => p < ⌈(2 : ℝ) ^ (1 / ε)⌉₊)).card
            ≤ (Finset.range ⌈(2 : ℝ) ^ (1 / ε)⌉₊).card := by
              apply Finset.card_le_card
              intro p hp
              rw [Finset.mem_filter] at hp
              exact Finset.mem_range.mpr hp.2
          _ = ⌈(2 : ℝ) ^ (1 / ε)⌉₊ := Finset.card_range _

open Classical in
def filter_by_imaginary_condition (D : quaternion_structure) (T : ℕ → ℝ) (S : finite_set_sequence_pair D.n 0) (Ti : Finset (Fin D.n)) : finite_set_sequence_pair D.n 0 :=
  fun m => (S m).filter (fun x => ∀ i ∈ spec_condition_a D, (3 * T m ^ 2 < (x.1 i).im ↔ i ∈ Ti))

open Classical in
theorem bounded_separating_polynomial_bound : ideal_geometry_conjectures.GL.refinement_with_imaginary_split := by
  intro hP D T N S g h_indep_family_2 h_extra_hypothesis_6 h_growth_conditions_2
  obtain ⟨Ti, S', hsub, h_det_norm_lower_bound, hF⟩ := hP (X D.n 0) T h_indep_family_2.1 S (Finset (Fin D.n))
    (fun Ti => filter_by_imaginary_condition D T S Ti) h_growth_conditions_2
    (Filter.Eventually.of_forall fun m x hx =>
      ⟨(spec_condition_a D).filter (fun i => 3 * T m ^ 2 < (x.1 i).im),
        Finset.mem_filter.mpr ⟨hx, fun i hi =>
          ⟨fun h => Finset.mem_filter.mpr ⟨hi, h⟩, fun h => (Finset.mem_filter.mp h).2⟩⟩⟩)
  refine ⟨S', Ti ∩ spec_condition_a D, hsub, h_det_norm_lower_bound, Finset.inter_subset_right,
    Filter.Eventually.of_forall fun m x hx i hi => ?_⟩
  have h0 : x ∈ filter_by_imaginary_condition D T S Ti m := hF m hx
  have h := (Finset.mem_filter.mp h0).2 i hi
  rw [h, Finset.mem_inter]
  exact ⟨fun h' => ⟨h', hi⟩, fun h' => h'.1⟩

theorem toR_entry_cast {n : ℕ} (g : gl_int_matrix n) (i : Fin n) (r s : Fin 2) :
    toR g i r s = ((g i r s : ℤ) : ℝ) := rfl

theorem toR_det_cast {n : ℕ} (g : gl_int_matrix n) (i : Fin n) : (toR g i).det = (((g i).det : ℤ) : ℝ) := by
  rw [Matrix.det_fin_two, Matrix.det_fin_two, toR_entry_cast, toR_entry_cast, toR_entry_cast, toR_entry_cast]
  push_cast
  ring

theorem complex_linear_relation_imaginary_part {a b c d : ℝ} {z z' : ℂ}
    (h : (a : ℂ) * z' + (b : ℂ) = z * ((c : ℂ) * z' + (d : ℂ))) :
    z.im * ((c * z'.re + d) ^ 2 + (c * z'.im) ^ 2) = (a * d - b * c) * z'.im := by
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im,
    Complex.mul_im] at h1 h2
  linear_combination (c * z'.im) * h1 - (c * z'.re + d) * h2

theorem imaginary_part_lower_bound_divisor_count_exponential_bounds {z : ℂ} (h1 : |z.re| ≤ 1 / 2) (h2 : 1 ≤ ‖z‖) (h3 : 0 < z.im) : 4 / 5 ≤ z.im := by
  have e : ‖z‖ ^ 2 = z.re * z.re + z.im * z.im := by rw [Complex.sq_norm, Complex.normSq_apply]
  have hn : 1 ≤ ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hr : z.re * z.re ≤ 1 / 4 := by
    have h0 := abs_nonneg z.re
    have e2 : |z.re| * |z.re| = z.re * z.re := abs_mul_abs_self z.re
    nlinarith
  nlinarith

theorem determinant_bound_by_T {a b c d T : ℝ} (ha : |a| ≤ T) (hb : |b| ≤ T) (hc : |c| ≤ T) (hd : |d| ≤ T) :
    a * d - b * c ≤ 2 * T ^ 2 := by
  have hT : 0 ≤ T := (abs_nonneg a).trans ha
  have h1 : a * d ≤ T * T :=
    (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul ha hd (abs_nonneg _) hT)
  have h2 : -(b * c) ≤ T * T :=
    (neg_le_abs _).trans (by rw [abs_mul]; exact mul_le_mul hb hc (abs_nonneg _) hT)
  nlinarith

theorem integer_square_dichotomy (k : ℤ) : (k : ℝ) = 0 ∨ 1 ≤ (k : ℝ) ^ 2 := by
  rcases eq_or_ne k 0 with h | h
  · left
    simp [h]
  · right
    have h1 : (1 : ℤ) ≤ |k| := Int.one_le_abs h
    have h2 : (1 : ℤ) ≤ k ^ 2 := by nlinarith [sq_abs k, abs_nonneg k]
    exact_mod_cast h2

theorem c_must_be_zero_under_conditions {a b c d T : ℝ} {z z' : ℂ} (hT : 1 ≤ T) (ha : |a| ≤ T) (hb : |b| ≤ T)
    (hc : |c| ≤ T) (hd : |d| ≤ T) (hci : c = 0 ∨ 1 ≤ c ^ 2) (coordinate_satisfies_H : |z.re| ≤ 1 / 2)
    (hz2 : 1 ≤ ‖z‖) (hz3 : 0 < z.im) (hz' : 3 * T ^ 2 < z'.im)
    (h : (a : ℂ) * z' + (b : ℂ) = z * ((c : ℂ) * z' + (d : ℂ))) : c = 0 := by
  rcases hci with h0 | h1
  · exact h0
  exfalso
  have hk := complex_linear_relation_imaginary_part h
  have hy := imaginary_part_lower_bound_divisor_count_exponential_bounds coordinate_satisfies_H hz2 hz3
  have hΔ := determinant_bound_by_T ha hb hc hd
  have iterated_tower_bounds_3 : 1 ≤ T ^ 2 := by nlinarith
  have h_y_ne_zero : 0 < z'.im := by linarith
  have boolean_component_weight : z'.im ^ 2 ≤ (c * z'.im) ^ 2 := by rw [mul_pow]; nlinarith [sq_nonneg z'.im]
  have h3 : z.im * z'.im ^ 2 ≤ 2 * T ^ 2 * z'.im := by
    have h4 : z.im * z'.im ^ 2 ≤ z.im * ((c * z'.re + d) ^ 2 + (c * z'.im) ^ 2) :=
      mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (c * z'.re + d)]) hz3.le
    rw [hk] at h4
    exact h4.trans (mul_le_mul_of_nonneg_right hΔ h_y_ne_zero.le)
  have h4 : z.im * z'.im ≤ 2 * T ^ 2 := by
    by_contra hcon
    rw [not_le] at hcon
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_right hy h_y_ne_zero.le]

theorem imaginary_part_upper_bound {a b c d T : ℝ} {z : ℂ} (hT : 1 ≤ T) (ha : |a| ≤ T) (hb : |b| ≤ T)
    (hc : |c| ≤ T) (hd : |d| ≤ T) (hc1 : 1 ≤ c ^ 2) (hz3 : 0 < z.im)
    (h : (a : ℂ) * z + (b : ℂ) = z * ((c : ℂ) * z + (d : ℂ))) : z.im ≤ 3 * T ^ 2 := by
  have hk := complex_linear_relation_imaginary_part h
  have hΔ := determinant_bound_by_T ha hb hc hd
  rw [mul_comm (a * d - b * c)] at hk
  have h1 : (c * z.re + d) ^ 2 + (c * z.im) ^ 2 = a * d - b * c := mul_left_cancel₀ hz3.ne' hk
  have h2 : z.im ^ 2 ≤ (c * z.im) ^ 2 := by rw [mul_pow]; nlinarith [sq_nonneg z.im]
  have h3 : z.im ^ 2 ≤ 2 * T ^ 2 := by nlinarith [sq_nonneg (c * z.re + d)]
  have iterated_tower_bounds_3 : 1 ≤ T ^ 2 := by nlinarith
  nlinarith

theorem mobius_norm_bound_divisor_count_exponential_bounds {a b c d T : ℝ} {z z' : ℂ} (hT : 3 ≤ T) (ha : |a| ≤ T) (hb : |b| ≤ T)
    (hc : |c| ≤ T) (hd : |d| ≤ T) (hci : c = 0 ∨ 1 ≤ c ^ 2) (hdi : d = 0 ∨ 1 ≤ d ^ 2)
    (differentiability_of_matrix_determinant : 0 < a * d - b * c) (coordinate_satisfies_H : |z.re| ≤ 1 / 2) (hz3 : 0 < z.im) (h_zeta_mem_2 : 4 / 5 ≤ z'.im)
    (hz' : z'.im ≤ 3 * T ^ 2)
    (h : (a : ℂ) * z' + (b : ℂ) = z * ((c : ℂ) * z' + (d : ℂ))) : ‖z‖ ≤ T ^ 6 := by
  have hk := complex_linear_relation_imaginary_part h
  have hΔ := determinant_bound_by_T ha hb hc hd
  have iterated_tower_bounds_3 : 1 ≤ T ^ 2 := by nlinarith
  have hy : z.im ≤ 6 * T ^ 4 := by
    rcases hci with h0 | h1
    · subst h0
      have moller_column_decomposition : 1 ≤ d ^ 2 := by
        rcases hdi with h' | h'
        · subst h'
          simp at differentiability_of_matrix_determinant
        · exact h'
      have e : z.im * d ^ 2 = (a * d - b * 0) * z'.im := by rw [← hk]; ring
      have ha' : z.im ≤ z.im * d ^ 2 := by nlinarith
      have hb' : (a * d - b * 0) * z'.im ≤ 2 * T ^ 2 * z'.im :=
        mul_le_mul_of_nonneg_right hΔ (by linarith)
      have hc' : 2 * T ^ 2 * z'.im ≤ 2 * T ^ 2 * (3 * T ^ 2) :=
        mul_le_mul_of_nonneg_left hz' (by positivity)
      nlinarith
    · have h_y_ne_zero : 0 < z'.im := by linarith
      have boolean_component_weight : z'.im ^ 2 ≤ (c * z'.im) ^ 2 := by rw [mul_pow]; nlinarith [sq_nonneg z'.im]
      have h3 : z.im * z'.im ^ 2 ≤    2 * T ^ 2 * z'.im := by
        have h4 : z.im * z'.im ^ 2    ≤ z.im * ((c * z'.re + d) ^ 2 + (c * z'.im) ^ 2) :=
          mul_le_mul_of_nonneg_left   (by nlinarith [sq_nonneg (c * z'.re + d)]) hz3.le
        rw [hk] at h4
        exact h4.trans (mul_le_mul_of_nonneg_right hΔ h_y_ne_zero.le)
      have h4 : z.im * z'.im ≤ 2 *    T ^ 2 := by
        by_contra hcon
        rw [not_le] at hcon
        nlinarith
      have h5 : z.im * (4 / 5) ≤ z.im * z'.im := mul_le_mul_of_nonneg_left h_zeta_mem_2 hz3.le
      nlinarith
  have cumulative_implication_4 : 1 ≤ T ^ 4 := by nlinarith
  have reduction_coordinate_height_dichotomy : 9 * T ^ 4 ≤ T ^ 6 := by
    have e : T ^ 6 = T ^ 2 * T ^ 4 := by ring
    rw [e]
    have h_t_sq_ge_9 : 9 ≤ T ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right h_t_sq_ge_9 (by positivity : (0 : ℝ) ≤ T ^ 4)]
  calc ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
    _ ≤ 1 / 2 + 6 * T ^ 4 := by rw [abs_of_pos hz3]; linarith
    _ ≤ T ^ 6 := by linarith

theorem diagonalization_step_result : ideal_geometry_conjectures.GL.cm_invariants_algebraic := by
  intro D T N S g Ti h_indep_family_2 h_extra_50 hTi h_main_implication_6
  filter_upwards [h_extra_50, h_main_implication_6, h_indep_family_2.1.eventually_ge_atTop 3] with m hR hO h3 x hx i
  obtain ⟨⟨hb, differentiability_of_matrix_determinant, one_point_weighted_sum_probabilistic_independence_bounds⟩, -⟩ := hR x hx
  have analytic_approx_3 : (1 : ℝ) ≤ T m := by linarith
  obtain ⟨hasFDeriv_re_of_hasDerivAt, hnm, hasFDeriv_im_of_hasDerivAt, factorial_smul_divided_power, heq, -⟩ := one_point_weighted_sum_probabilistic_independence_bounds.2 i
  obtain ⟨continuous_dom_restrict, hnm', continuous_dom_restrict_2, -, heq', h_analytic_minor⟩ := one_point_weighted_sum_probabilistic_independence_bounds.2 (D.a i)
  have property_C_monotone : ∀ j r s, |toR (g m x) j r s| ≤ T m := by
    intro j r s
    rw [toR_entry_cast]
    exact hb j r s
  have ci : ∀ j r s, toR (g m x) j r s = 0 ∨ 1 ≤ (toR (g m x) j r s) ^ 2 :=
    fun j r s => integer_square_dichotomy _
  rw [Matrix.det_fin_two] at factorial_smul_divided_power
  constructor
  · intro hj
    have hj0 := hTi hj
    have h_det_norm_lower_bound : 3 * T m ^ 2 < (x.1 (D.a i)).im := (hO x hx (D.a i) hj0).mpr hj
    have hc0 : toR (g m x) i 1 0 = 0 :=
      c_must_be_zero_under_conditions analytic_approx_3 (property_C_monotone i 0 0) (property_C_monotone i 0 1) (property_C_monotone i 1 0) (property_C_monotone i 1 1) (ci i 1 0) hasFDeriv_re_of_hasDerivAt hnm hasFDeriv_im_of_hasDerivAt h_det_norm_lower_bound heq
    have h_c0_ne_zero : g m x i 1 0 = 0 := by
      rw [toR_entry_cast] at hc0
      exact_mod_cast hc0
    refine ⟨h_c0_ne_zero, ?_⟩
    have hd := differentiability_of_matrix_determinant i
    rw [Matrix.det_fin_two, h_c0_ne_zero, mul_zero, sub_zero] at hd
    exact hd
  · intro hj
    have hle : (x.1 (D.a i)).im ≤ 3 * T m ^ 2 := by
      by_cases hj0 : D.a i ∈ spec_condition_a D
      · exact not_lt.mp (fun h => hj ((hO x hx (D.a i) hj0).mp h))
      · have index_membership_2 : D.a i ∈ D.main_structure_valuation_subgroup_factorization := by
          by_contra hn
          exact hj0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, D.h_idempotent_11 i, hn⟩)
        obtain ⟨h_idempotent_11, hc⟩ := h_analytic_minor index_membership_2
        rw [h_idempotent_11] at heq'
        have hc1 : 1 ≤ (toR (g m x) (D.a i) 1 0) ^ 2 := (ci _ 1 0).resolve_left hc
        exact imaginary_part_upper_bound analytic_approx_3 (property_C_monotone _ 0 0) (property_C_monotone _ 0 1) (property_C_monotone _ 1 0) (property_C_monotone _ 1 1) hc1 continuous_dom_restrict_2 heq'
    exact mobius_norm_bound_divisor_count_exponential_bounds h3 (property_C_monotone i 0 0) (property_C_monotone i 0 1) (property_C_monotone i 1 0) (property_C_monotone i 1 1) (ci i 1 0) (ci i 1 1)
      factorial_smul_divided_power hasFDeriv_re_of_hasDerivAt hasFDeriv_im_of_hasDerivAt (imaginary_part_lower_bound_divisor_count_exponential_bounds continuous_dom_restrict hnm' continuous_dom_restrict_2) hle heq

def signed_divisors (N : ℕ) : Finset ℤ :=
  N.divisors.image (fun d : ℕ => (d : ℤ)) ∪ N.divisors.image (fun d : ℕ => -(d : ℤ))

theorem signed_divisors_card_bound (N : ℕ) : (signed_divisors N).card ≤ 2 * N.divisors.card := by
  unfold signed_divisors
  calc _ ≤ (N.divisors.image (fun d : ℕ => (d : ℤ))).card +
        (N.divisors.image (fun d : ℕ => -(d : ℤ))).card := Finset.card_union_le _ _
    _ ≤ N.divisors.card + N.divisors.card := add_le_add Finset.card_image_le Finset.card_image_le
    _ = 2 * N.divisors.card := by ring

theorem divisor_pair_membership {N : ℕ} (hN : N ≠ 0) {a b : ℤ} (h : a * b = (N : ℤ)) : a ∈ signed_divisors N := by
  have hd : a.natAbs ∈ N.divisors := by
    rw [Nat.mem_divisors]
    refine ⟨?_, hN⟩
    have h1 : a ∣ (N : ℤ) := ⟨b, h.symm⟩
    have h2 := Int.natAbs_dvd_natAbs.mpr h1
    simpa using h2
  unfold signed_divisors
  rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
  rcases Int.natAbs_eq a with e | e
  · exact Or.inl ⟨a.natAbs, hd, e.symm⟩
  · exact Or.inr ⟨a.natAbs, hd, e.symm⟩

def matrix_entries_are_polynomials_of_degree_le (N : ℕ) : Finset (ℤ × ℤ) := (signed_divisors N).image (fun a => (a, (N : ℤ) / a))

theorem divisor_pairs_card_bound (N : ℕ) : (matrix_entries_are_polynomials_of_degree_le N).card ≤ 2 * N.divisors.card :=
  Finset.card_image_le.trans (signed_divisors_card_bound N)

theorem factor_pair_membership {N : ℕ} (hN : N ≠ 0) {a b : ℤ} (h : a * b = (N : ℤ)) : (a, b) ∈ matrix_entries_are_polynomials_of_degree_le N := by
  have ha : a ≠ 0 := by
    rintro rfl
    rw [zero_mul] at h
    exact hN (by exact_mod_cast h.symm)
  refine Finset.mem_image.mpr ⟨a, divisor_pair_membership hN h, ?_⟩
  rw [Int.eq_ediv_of_mul_eq_right ha h]

theorem product_divisor_pairs_bound {n : ℕ} (bounded_degree_condition_witness_weighted_valuation η ε C' : ℝ) (hT : 2 ≤ bounded_degree_condition_witness_weighted_valuation) (h_house_sum_bound : ε * n ≤ η / 8) (hε : 0 ≤ ε)
    (hC' : 1 ≤ C') (z_sub_x_ne_zero : (2 * C') ^ n ≤ bounded_degree_condition_witness_weighted_valuation ^ (η / 8)) (close_to_one_condition : Fin n → ℕ)
    (h_factorial_bound : ∀ i, (close_to_one_condition i : ℝ) ≤ 2 * bounded_degree_condition_witness_weighted_valuation ^ 2)
    (hτ : ∀ i, ((close_to_one_condition i).divisors.card : ℝ) ≤ C' * (close_to_one_condition i : ℝ) ^ ε) (I : Finset (Fin n)) :
    ((Fintype.piFinset (fun i => if i ∈ I then matrix_entries_are_polynomials_of_degree_le (close_to_one_condition i) else {((0 : ℤ), (0 : ℤ))})).card : ℝ)
      ≤ bounded_degree_condition_witness_weighted_valuation ^ (η / 2) := by
  rw [Fintype.card_piFinset, Nat.cast_prod]
  have valuation_subring_integral : (0 : ℝ) ≤ bounded_degree_condition_witness_weighted_valuation := by linarith
  have h_one_le_t_pow_2 : 1 ≤ bounded_degree_condition_witness_weighted_valuation ^ (3 * ε) := Real.one_le_rpow (by linarith) (by linarith)
  have hfac : ∀ i, (((if i ∈ I then matrix_entries_are_polynomials_of_degree_le (close_to_one_condition i) else {((0 : ℤ), (0 : ℤ))}).card : ℕ) : ℝ)
      ≤ 2 * C' * bounded_degree_condition_witness_weighted_valuation ^ (3 * ε) := by
    intro i
    split_ifs with hi
    · have h1 : (close_to_one_condition i : ℝ) ≤ bounded_degree_condition_witness_weighted_valuation ^ 3 := by
        nlinarith [h_factorial_bound i, sq_nonneg bounded_degree_condition_witness_weighted_valuation, mul_nonneg (sq_nonneg bounded_degree_condition_witness_weighted_valuation) (sub_nonneg.2 hT)]
      have h2 : (close_to_one_condition i : ℝ) ^ ε ≤ (bounded_degree_condition_witness_weighted_valuation ^ 3) ^ ε := Real.rpow_le_rpow (Nat.cast_nonneg _) h1 hε
      have h3 : (bounded_degree_condition_witness_weighted_valuation ^ 3 : ℝ) ^ ε = bounded_degree_condition_witness_weighted_valuation ^ (3 * ε) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul valuation_subring_integral]
        norm_num
      have h4 : C' * (close_to_one_condition i : ℝ) ^ ε ≤ C' * bounded_degree_condition_witness_weighted_valuation ^ (3 * ε) :=
        mul_le_mul_of_nonneg_left (h2.trans_eq h3) (by linarith)
      have h5 : ((matrix_entries_are_polynomials_of_degree_le (close_to_one_condition i)).card : ℝ) ≤ 2 * ((close_to_one_condition i).divisors.card : ℝ) := by
        exact_mod_cast divisor_pairs_card_bound (close_to_one_condition i)
      linarith [hτ i]
    · rw [Finset.card_singleton, Nat.cast_one]
      nlinarith
  calc ∏ i, (((if i ∈ I then matrix_entries_are_polynomials_of_degree_le (close_to_one_condition i) else {((0 : ℤ), (0 : ℤ))}).card : ℕ) : ℝ)
      ≤ ∏ _i : Fin n, (2 * C' * bounded_degree_condition_witness_weighted_valuation ^ (3 * ε)) :=
        Finset.prod_le_prod₀ (fun i _ => Nat.cast_nonneg _) (fun i _ => hfac i)
    _ = (2 * C' * bounded_degree_condition_witness_weighted_valuation ^ (3 * ε)) ^ n := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ = (2 * C') ^ n * bounded_degree_condition_witness_weighted_valuation ^ (3 * ε * n) := by rw [mul_pow, ← Real.rpow_mul_natCast valuation_subring_integral]
    _ ≤ bounded_degree_condition_witness_weighted_valuation ^ (η / 8) * bounded_degree_condition_witness_weighted_valuation ^ (3 * η / 8) := by
        apply mul_le_mul z_sub_x_ne_zero (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
          (Real.rpow_nonneg valuation_subring_integral _) (Real.rpow_nonneg valuation_subring_integral _)
    _ = bounded_degree_condition_witness_weighted_valuation ^ (η / 2) := by
        rw [← Real.rpow_add (by linarith)]
        congr 1
        ring

open Classical in
theorem constant_diagonal_entries_result : ideal_geometry_conjectures.GL.constant_diagonal_entries := by
  intro h_intro_var_64 hPc h_intro_3 D T N S g I h_indep_family_2 h_extra_50 h_growth_conditions_2 hI
  obtain ⟨η, hη, hcard⟩ := h_growth_conditions_2
  have hε : 0 < η / (8 * ((D.n : ℝ) + 1)) := by positivity
  obtain ⟨C, hC⟩ := h_intro_3 _ hε
  have h_house_sum_bound : η / (8 * ((D.n : ℝ) + 1)) * D.n ≤ η / 8 := by
    have e : η / (8 * ((D.n : ℝ) + 1)) * ((D.n : ℝ) + 1) = η / 8 := by
      rw [← div_div, div_mul_cancel₀ _ (by positivity : ((D.n : ℝ) + 1) ≠ 0)]
    have h1 : η / (8 * ((D.n : ℝ) + 1)) * D.n ≤ η / (8 * ((D.n : ℝ) + 1)) * ((D.n : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) hε.le
    linarith
  have spectrum_map_comp_3 : (1 : ℝ) ≤ max C 1 := le_max_right _ _
  let φ : ℕ → X D.n 0 → Fin D.n → ℤ × ℤ :=
    fun m x i => if i ∈ I then (g m x i 0 0, g m x i 1 1) else (0, 0)
  let block_to_move_alt : ℕ → Finset (Finset (X D.n 0)) :=
    fun m => ((S m).image (φ m)).image (fun v => (S m).filter (fun x => φ m x = v))
  have hcov : ∀ᶠ m in good_element_structure_graded_factorization_step, ((block_to_move_alt m).card : ℝ) ≤ T m ^ (η / 2) ∧
      ∀ x ∈ S m, ∃ B ∈ block_to_move_alt m, x ∈ B := by
    have iterated_tower_bounds_3 := h_indep_family_2.1.eventually_ge_atTop 2
    have t_pow_eta_ge_one := ((tendsto_rpow_atTop (by positivity : (0 : ℝ) < η / 8)).comp h_indep_family_2.1).eventually_ge_atTop
      ((2 * max C 1) ^ D.n)
    filter_upwards [h_extra_50, hI, iterated_tower_bounds_3, t_pow_eta_ge_one] with m hR hIm h2 h_divisor_bound
    refine ⟨?_, fun x hx => ⟨(S m).filter (fun y => φ m y = φ m x),
      Finset.mem_image.mpr ⟨φ m x, Finset.mem_image_of_mem _ hx, rfl⟩,
      Finset.mem_filter.mpr ⟨hx, rfl⟩⟩⟩
    by_cases kernel_nonzero : (S m).Nonempty
    · obtain ⟨x0, hx0⟩ := kernel_nonzero
      obtain ⟨⟨corollary_Q, h_scalar_det_zero, h_z_nonneg⟩, -⟩ := hR x0 hx0
      have h_pos_n : ∀ i, N m i ≠ 0 := by
        intro i h0
        have hp := (h_z_nonneg.2 i).2.2.2.1
        rw [toR_det_cast, h_scalar_det_zero i, h0] at hp
        simp at hp
      have h_factorial_bound : ∀ i, (N m i : ℝ) ≤ 2 * T m ^ 2 := by
        intro i
        have e : (N m i : ℝ) = (g m x0 i 0 0 : ℝ) * (g m x0 i 1 1 : ℝ) -
            (g m x0 i 0 1 : ℝ) * (g m x0 i 1 0 : ℝ) := by
          have hd := h_scalar_det_zero i
          rw [Matrix.det_fin_two] at hd
          exact_mod_cast hd.symm
        rw [e]
        exact determinant_bound_by_T (corollary_Q i 0 0) (corollary_Q i 0 1) (corollary_Q i 1 0) (corollary_Q i 1 1)
      have hτ : ∀ i, ((N m i).divisors.card : ℝ) ≤ max C 1 * (N m i : ℝ) ^ (η / (8 * ((D.n : ℝ) + 1))) := by
        intro i
        have h1 := hC (N m i) (Nat.one_le_iff_ne_zero.mpr (h_pos_n i))
        have h3 : C * (N m i : ℝ) ^ (η / (8 * ((D.n : ℝ) + 1))) ≤
            max C 1 * (N m i : ℝ) ^ (η / (8 * ((D.n : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        linarith
      have hsub : (S m).image (φ m) ⊆
          Fintype.piFinset (fun i => if i ∈ I then matrix_entries_are_polynomials_of_degree_le (N m i) else {((0 : ℤ), (0 : ℤ))}) := by
        intro v boolean_component_weight
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp boolean_component_weight
        rw [Fintype.mem_piFinset]
        intro i
        by_cases hi : i ∈ I
        · simp only [φ, if_pos hi]
          exact factor_pair_membership (h_pos_n i) (hIm x hx i hi).2
        · simp only [φ, if_neg hi]
          exact Finset.mem_singleton_self _
      have fiber_count_indexed := product_divisor_pairs_bound (T m) η _ (max C 1) h2 h_house_sum_bound hε.le spectrum_map_comp_3 h_divisor_bound (N m) h_factorial_bound hτ I
      have hc1 : (block_to_move_alt m).card ≤ ((S m).image (φ m)).card := Finset.card_image_le
      have norm_inv_two_complex_le_one := Finset.card_le_card hsub
      have hc3 : ((block_to_move_alt m).card : ℝ) ≤
          ((Fintype.piFinset (fun i => if i ∈ I then matrix_entries_are_polynomials_of_degree_le (N m i) else {((0 : ℤ), (0 : ℤ))})).card : ℝ) := by
        exact_mod_cast hc1.trans norm_inv_two_complex_le_one
      exact hc3.trans fiber_count_indexed
    · have hS0 : S m = ∅ := Finset.not_nonempty_iff_eq_empty.mp kernel_nonzero
      have h_s_c_ne_zero : block_to_move_alt m = ∅ := by simp [block_to_move_alt, hS0]
      rw [h_s_c_ne_zero, Finset.card_empty, Nat.cast_zero]
      exact Real.rpow_nonneg (by linarith) _
  obtain ⟨S', hsub, h_det_norm_lower_bound, homogeneous_form_eval_diophantine_approximation_main_2⟩ := hPc (X D.n 0) T h_indep_family_2.1 S η hη hcard block_to_move_alt hcov
  let abs_ev : ℕ → Fin D.n → ℤ × ℤ := fun m =>
    if h : ∃ v, S' m ⊆ (S m).filter (fun x => φ m x = v) then h.choose else fun _ => (0, 0)
  refine ⟨S', fun m i => (abs_ev m i).1, fun m i => (abs_ev m i).2, hsub, h_det_norm_lower_bound, ?_⟩
  filter_upwards [homogeneous_form_eval_diophantine_approximation_main_2] with m hm x hx i hi
  obtain ⟨B, hB, hSB⟩ := hm
  obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hB
  have hex : ∃ v, S' m ⊆ (S m).filter (fun x => φ m x = v) := ⟨v, hSB⟩
  have h_mul_self_sqrt : abs_ev m = hex.choose := by
    simp only [abs_ev]
    rw [dif_pos hex]
  have hx' := (Finset.mem_filter.mp (hex.choose_spec hx)).2
  rw [← h_mul_self_sqrt] at hx'
  have hxi := congrFun hx' i
  simp only [φ, if_pos hi] at hxi
  show g m x i 0 0 = (abs_ev m i).1 ∧ g m x i 1 1 = (abs_ev m i).2
  rw [← hxi]
  exact ⟨rfl, rfl⟩

end

end ideal_geometry_conjectures.GL.divisor_count_exponential_bounds
