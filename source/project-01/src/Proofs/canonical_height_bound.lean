import Proofs.height_comparison_framework

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace diophantine_height_inequalities
open height_comparison_framework height_comparison_framework.valuation_compatible_data height_comparison_framework.M Polynomial NumberField Module Height Filter Topology
open scoped Classical

def lift_scale_factor (de : ℕ) : ℕ := (4 * de + 1) * (4 * de + 2)

theorem degree_error_coefficient_ge_one (de : ℕ) : (1 : ℝ) ≤ lift_scale_factor de := by
  exact_mod_cast Nat.mul_pos (by omega : 0 < 4 * de + 1) (by omega : 0 < 4 * de + 2)

theorem chain_antitone {de : ℕ} (hde : 1 ≤ de) (K : Type) [Field K] [NumberField K] (f : coprime_homogeneous_pair K de) (v : Fin 2 → K)
    (ratio_le_sum_cross : v ≠ 0) : |logHeight (f.H_det_one v) - de * logHeight v| ≤ lift_scale_factor de * weight_function_sieve_bilinear_intersection_axioms f := by
  have h4 := C.small_height_null_vector_main
  have h0 := some_property_instance_fraction_ring
  obtain ⟨n, rfl⟩ : ∃ n, de = n + 1 := ⟨de - 1, by omega⟩
  rw [show (lift_scale_factor (n + 1) : ℝ) = (4 * (n : ℝ) + 5) ^ 2 + 4 * n + 5 by rw [lift_scale_factor]; push_cast; ring]
  have hL := quadratic_integral_bound h4 h0 n f v ratio_le_sum_cross
  have hU := digit_value h0 n f v ratio_le_sum_cross
  have j_squared_eq_neg_one : 0 ≤ log_height_of_coefficients (n + 1) ![f.F, f.G] := logHeight_nonneg _
  have moller_character_formula : (0 : ℝ) ≤ finrank ℚ K := by positivity
  have log_height_upper_bound_height_bounds_and_monotonicity : valuation_compatible_data.weight_function_sieve_bilinear_intersection_axioms f = finrank ℚ K + log_height_of_coefficients (n + 1) ![f.F, f.G] := rfl
  have l_ne_one : Real.log (((n : ℝ) + 1) * 2) ≤ ((n : ℝ) + 1) * 2 - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have path_extension_with_constraints : Real.log ((n : ℝ) + 2) ≤ (n : ℝ) + 2 - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have quadratic_form_real_part_nonnegativity : (0 : ℝ) ≤ n := by positivity
  rw [log_height_upper_bound_height_bounds_and_monotonicity, abs_le]
  push_cast
  constructor
  · nlinarith [mul_nonneg moller_character_formula quadratic_form_real_part_nonnegativity, mul_nonneg j_squared_eq_neg_one quadratic_form_real_part_nonnegativity, mul_nonneg moller_character_formula (mul_nonneg quadratic_form_real_part_nonnegativity quadratic_form_real_part_nonnegativity),
      mul_nonneg j_squared_eq_neg_one (mul_nonneg quadratic_form_real_part_nonnegativity quadratic_form_real_part_nonnegativity), mul_le_mul_of_nonneg_left l_ne_one moller_character_formula]
  · nlinarith [mul_nonneg moller_character_formula quadratic_form_real_part_nonnegativity, mul_nonneg j_squared_eq_neg_one quadratic_form_real_part_nonnegativity, mul_nonneg moller_character_formula (mul_nonneg quadratic_form_real_part_nonnegativity quadratic_form_real_part_nonnegativity),
      mul_nonneg j_squared_eq_neg_one (mul_nonneg quadratic_form_real_part_nonnegativity quadratic_form_real_part_nonnegativity), mul_le_mul_of_nonneg_left path_extension_with_constraints moller_character_formula]

def entropy_admissibility (de : ℕ) (C : ℝ) : Prop := ∀ (K : Type) [Field K] [NumberField K] (f : coprime_homogeneous_pair K de)
  (v : Fin 2 → K), v ≠ 0 → Tendsto (fun n : ℕ => logHeight (f.H_det_one^[n] v) / (de : ℝ) ^ n) atTop (𝓝 (ratio_le_sum_cross f v)) ∧
    0 ≤ ratio_le_sum_cross f v ∧ |ratio_le_sum_cross f v - logHeight v| ≤ C * weight_function_sieve_bilinear_intersection_axioms f ∧ ratio_le_sum_cross f (f.H_det_one v) = de * ratio_le_sum_cross f v ∧
    (∀ c : K, c ≠ 0 → ratio_le_sum_cross f (c • v) = ratio_le_sum_cross f v) ∧ ratio_le_sum_cross f (option_to_vector (to_additive_character v)) = ratio_le_sum_cross f v

theorem f_is_additive {de : ℕ} (hde : 2 ≤ de) : entropy_admissibility de (lift_scale_factor de) := by
  have m0 := some_property_instance_fraction_ring
  have rho_inv_mul_eq_one := chain_antitone (de := de) (by omega)
  rw [← max_eq_left (degree_error_coefficient_ge_one de)]
  generalize (lift_scale_factor de : ℝ) = C at rho_inv_mul_eq_one
  have D2 : (2 : ℝ) ≤ de := by exact_mod_cast hde
  have norm_quotient_bound : (0 : ℝ) < de := by linarith
  intro K _ _ f
  obtain ⟨-, -, -, -, -, -, -, ne, sum_is_type_fn⟩ := m0 K de f
  have it : ∀ v, v ≠ 0 → ∀ n, f.H_det_one^[n] v ≠ 0 := fun v ratio_le_sum_cross n => by
    induction n with
    | zero => exact ratio_le_sum_cross
    | succ n ih => rw [Function.iterate_succ_apply']; exact ne _ ih
  have s0 : 0 ≤ weight_function_sieve_bilinear_intersection_axioms f := add_nonneg (Nat.cast_nonneg _) (logHeight_nonneg _)
  have e_base_sequence : 0 ≤ max C 1 * weight_function_sieve_bilinear_intersection_axioms f := by positivity
  have step : ∀ v, v ≠ 0 → ∀ n : ℕ, dist (logHeight (f.H_det_one^[n] v) / (de : ℝ) ^ n)
      (logHeight (f.H_det_one^[n + 1] v) / (de : ℝ) ^ (n + 1)) ≤ max C 1 * weight_function_sieve_bilinear_intersection_axioms f / 2 / 2 ^ n := fun v ratio_le_sum_cross n => by
    have h := (rho_inv_mul_eq_one K f _ (it v ratio_le_sum_cross n)).trans (mul_le_mul_of_nonneg_right (le_max_left C 1) s0)
    rw [dist_comm, Real.dist_eq, Function.iterate_succ_apply', show logHeight (f.H_det_one (f.H_det_one^[n] v)) / (de : ℝ) ^ (n + 1) -
      logHeight (f.H_det_one^[n] v) / (de : ℝ) ^ n = (logHeight (f.H_det_one (f.H_det_one^[n] v)) - de * logHeight (f.H_det_one^[n] v)) /
        (de : ℝ) ^ (n + 1) by field_simp; ring, abs_div, abs_of_pos (pow_pos norm_quotient_bound _), div_div, ← pow_succ']
    exact div_le_div₀ e_base_sequence h (by positivity) (pow_le_pow_left₀ zero_le_two D2 _)
  have lim : ∀ v, v ≠ 0 → Tendsto (fun n : ℕ => logHeight (f.H_det_one^[n] v) / (de : ℝ) ^ n) atTop (𝓝 (ratio_le_sum_cross f v)) :=
    fun v ratio_le_sum_cross => (cauchySeq_of_le_geometric_two (step v ratio_le_sum_cross)).tendsto_limUnder
  have scale : ∀ v (c : K), c ≠ 0 → ratio_le_sum_cross f (c • v) = ratio_le_sum_cross f v := fun v c hc => by
    have : ∀ n, ∃ c' : K, c' ≠ 0 ∧ f.H_det_one^[n] (c • v) = c' • f.H_det_one^[n] v := fun n => by
      induction n with
      | zero => exact ⟨c, hc, rfl⟩
      | succ n ih =>
        obtain ⟨c', h', e⟩ := ih
        exact ⟨c' ^ de, pow_ne_zero _ h', by rw [Function.iterate_succ_apply', Function.iterate_succ_apply', e, sum_is_type_fn]⟩
    unfold ratio_le_sum_cross
    congr 1
    funext n
    obtain ⟨c', h', e⟩ := this n
    rw [e, logHeight_smul_eq_logHeight _ h']
  intro v h0
  refine ⟨lim v h0, ge_of_tendsto' (lim v h0) fun n => div_nonneg (logHeight_nonneg _) (by positivity), ?_, ?_,
    scale v, ?_⟩
  · have := dist_le_of_le_geometric_two_of_tendsto₀ (step v h0) (lim v h0)
    rwa [dist_comm, Real.dist_eq, Function.iterate_zero_apply, pow_zero, div_one] at this
  · refine tendsto_nhds_unique (lim _ (ne v h0)) ?_
    refine ((((tendsto_add_atTop_iff_nat 1).2 (lim v h0))).const_mul (de : ℝ)).congr fun n => ?_
    rw [Function.iterate_succ_apply, pow_succ]
    field_simp
  · obtain ⟨c, hc, e⟩ := valuation_ring_structure.kernel_eq_image_pi_smul h0
    rw [e, scale v c hc]

theorem strengthened_height_property {de : ℕ} (hde : 2 ≤ de) : diophantine_approximation_property_main_implication_chains de (4 * lift_scale_factor de) := by
  have t := instance_m0
  have m0 := t.m0
  have transfer_integral_closure := t.transfer_integral_closure
  have galois_analytic_div := t.galois_analytic_div m0
  have pair_base_change_exists := t.pair_base_change_exists
  have base_change_height_relations := t.base_change_height_relations m0 t.m1 (t.implication_chain_14 m0 (t.rho_inv_mul_eq_one anonymous_instance_construction.four_element_fin_vector m0))
  have h3 := f_is_additive hde
  have valuation_bound_4 := degree_error_coefficient_ge_one de
  generalize (lift_scale_factor de : ℝ) = ring_hom_commutes at h3 valuation_bound_4
  have fac : ∀ (K : Type) [Field K] [NumberField K] (f : coprime_homogeneous_pair K de) (v : Fin 2 → K), v ≠ 0 →
      0 ≤ valuation_compatible_data.ratio_le_sum_cross f v ∧ |valuation_compatible_data.ratio_le_sum_cross f v - logHeight v| ≤ ring_hom_commutes * valuation_compatible_data.weight_function_sieve_bilinear_intersection_axioms f ∧ valuation_compatible_data.ratio_le_sum_cross f (f.H_det_one v) = de * valuation_compatible_data.ratio_le_sum_cross f v :=
    fun K _ _ f v ratio_le_sum_cross => ⟨(h3 K f v ratio_le_sum_cross).2.1, (h3 K f v ratio_le_sum_cross).2.2.1, (h3 K f v ratio_le_sum_cross).2.2.2.1⟩
  have kernel_nonzero : ∀ (K : Type) [Field K] (f : coprime_homogeneous_pair K de) (v : Fin 2 → K), v ≠ 0 → f.H_det_one v ≠ 0 :=
    fun K _ f => (m0 K de f).2.2.2.2.2.2.2.1
  have h_weight_nonneg_2 : ∀ (K : Type) [Field K] [NumberField K] (f : coprime_homogeneous_pair K de), 0 ≤ valuation_compatible_data.weight_function_sieve_bilinear_intersection_axioms f := by
    intro K _ _ f
    unfold valuation_compatible_data.weight_function_sieve_bilinear_intersection_axioms log_height_of_coefficients
    have := logHeight_nonneg (coeff_matrix_extract de ![f.F, f.G])
    positivity
  intro K _ _ f U hU
  have h_log_le_linear : (0 : ℝ) < finrank ℚ K := by exact_mod_cast Module.finrank_pos
  refine ⟨fun i hi => height_bound_set_membership transfer_integral_closure galois_analytic_div hde f ring_hom_commutes _ (kernel_nonzero K f) (fac K f) (by linarith) i hi, ?_⟩
  intro P i₀ i₁ J X hs₀ hs₁ hE hX L _ _ s
  obtain ⟨g, hlift⟩ := pair_base_change_exists K L s de f
  obtain ⟨log_height_upper_bound_height_bounds_and_monotonicity, -, hvs⟩ := base_change_height_relations de hde K L s f g hlift
  obtain ⟨g', hg'⟩ := transfer_integral_closure L de J g
  obtain ⟨h_divides_2, hq_exists, hcop, htop, -, -, m0_last_cond, -, -⟩ := m0 L (de ^ J) g'
  have tower_degree_lower_bound : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have hUg : 4 * ring_hom_commutes * valuation_compatible_data.weight_function_sieve_bilinear_intersection_axioms g ≤ U * finrank ℚ L := by
    have h : (finrank ℚ K : ℝ) * (4 * ring_hom_commutes * valuation_compatible_data.weight_function_sieve_bilinear_intersection_axioms g) ≤ finrank ℚ K * (U * finrank ℚ L) := by
      calc (finrank ℚ K : ℝ) * (4 * ring_hom_commutes * valuation_compatible_data.weight_function_sieve_bilinear_intersection_axioms g) = 4 * ring_hom_commutes * (finrank ℚ K * valuation_compatible_data.weight_function_sieve_bilinear_intersection_axioms g) := by ring
        _ = 4 * ring_hom_commutes * (finrank ℚ L * valuation_compatible_data.weight_function_sieve_bilinear_intersection_axioms f) := by rw [log_height_upper_bound_height_bounds_and_monotonicity]
        _ = finrank ℚ L * (4 * ring_hom_commutes * valuation_compatible_data.weight_function_sieve_bilinear_intersection_axioms f) := by ring
        _ ≤ finrank ℚ L * (U * finrank ℚ K) := mul_le_mul_of_nonneg_left hU tower_degree_lower_bound.le
        _ = _ := by ring
    exact le_of_mul_le_mul_left h h_log_le_linear
  have fourier_parity : 1 ≤ de ^ J := Nat.one_le_pow _ _ (by omega)
  obtain ⟨hB₁, hB₀⟩ := coprime_polynomials_nonzero (valuation_compatible_data.regular_add_scalar g'.F) (valuation_compatible_data.regular_add_scalar g'.G) (de ^ J) fourier_parity hcop htop
  have factorization_2 := fac L g
  have tower_growth_result := iterate_height_scaling g (kernel_nonzero L g) (fun v ratio_le_sum_cross => (factorization_2 v ratio_le_sum_cross).2.2)
  have hi₀ : 1 ≤ i₀ := by
    rcases Nat.eq_zero_or_pos i₀ with h | h
    · exfalso
      have h1 := P.hm
      have h2 := P.m_ge_three
      rw [hs₀, h, pow_zero, one_pow] at h1
      omega
    · exact h
  have hi₁ : 1 ≤ i₁ := by
    rcases Nat.eq_zero_or_pos i₁ with h | h
    · exfalso
      have h1 := P.hs₁
      have h2 := P.m_ge_three
      rw [hs₁, h, pow_zero] at h1
      omega
    · exact h
  have h_applied_14 := h_weight_nonneg_2 L g
  refine ⟨⟨fun x => valuation_compatible_data.ratio_le_sum_cross g ![x, 1], fun x => (factorization_2 _ (vector_x_one_ne_zero x)).1, fun x => ?_,
    valuation_compatible_data.regular_add_scalar g'.F, valuation_compatible_data.regular_add_scalar g'.G, by rw [hE]; exact h_divides_2, by rw [hE]; exact hq_exists, hB₁, hB₀,
    fun x hx => ?_, ?_, ?_⟩, ?_⟩
  ·
    show |valuation_compatible_data.ratio_le_sum_cross g ![x, 1] - logHeight₁ x| ≤ U * finrank ℚ L
    rw [logHeight₁_eq_logHeight]
    have h := (factorization_2 _ (vector_x_one_ne_zero x)).2.1
    nlinarith
  ·
    have hw : (![(valuation_compatible_data.regular_add_scalar g'.F).eval x, (valuation_compatible_data.regular_add_scalar g'.G).eval x] : Fin 2 → L) ≠ 0 := fun h =>
      hx (by simpa using congrFun h 1)
    have e1 : (![(valuation_compatible_data.regular_add_scalar g'.F).eval x / (valuation_compatible_data.regular_add_scalar g'.G).eval x, 1] : Fin 2 → L) =
        ((valuation_compatible_data.regular_add_scalar g'.G).eval x)⁻¹ • ![(valuation_compatible_data.regular_add_scalar g'.F).eval x, (valuation_compatible_data.regular_add_scalar g'.G).eval x] := by
      funext i
      fin_cases i
      · simp [div_eq_inv_mul]
      · simp [hx]
    show valuation_compatible_data.ratio_le_sum_cross g ![(valuation_compatible_data.regular_add_scalar g'.F).eval x / (valuation_compatible_data.regular_add_scalar g'.G).eval x, 1] = (P.E : ℝ) * valuation_compatible_data.ratio_le_sum_cross g ![x, 1]
    rw [e1, (h3 L g _ hw).2.2.2.2.1 _ (inv_ne_zero hx), ← m0_last_cond, hg', (tower_growth_result J _ (vector_x_one_ne_zero x)).2, hE]
    push_cast
    ring
  ·
    show parameterized_hypothesis_scheme (U * finrank ℚ L) P.s₀ {x | (P.s₀ : ℝ) * valuation_compatible_data.ratio_le_sum_cross g ![x, 1] ≤ U * finrank ℚ L}
    rw [hs₀]
    exact height_bound_set_membership transfer_integral_closure galois_analytic_div hde g ring_hom_commutes _ (kernel_nonzero L g) factorization_2 hUg i₀ hi₀
  ·
    show parameterized_hypothesis_scheme (U * finrank ℚ L) P.s₁ {x | (P.s₁ : ℝ) * valuation_compatible_data.ratio_le_sum_cross g ![x, 1] ≤ U * finrank ℚ L}
    rw [hs₁]
    exact height_bound_set_membership transfer_integral_closure galois_analytic_div hde g ring_hom_commutes _ (kernel_nonzero L g) factorization_2 hUg i₁ hi₁
  ·
    intro x hx
    obtain ⟨hx1, hxh⟩ := hX x hx
    obtain ⟨h_mul_self_sqrt, is_match_at⟩ := hvs ![x, 1] (vector_x_one_ne_zero x)
    have e_operator_linear_combination : (fun i => s ((![x, 1] : Fin 2 → K) i)) = ![s x, 1] := by
      funext i
      fin_cases i <;> simp
    rw [e_operator_linear_combination] at h_mul_self_sqrt is_match_at
    obtain ⟨c, hc, h_s_c_ne_zero⟩ := is_match_at J
    have hB : (![(valuation_compatible_data.regular_add_scalar g'.F).eval (s x), (valuation_compatible_data.regular_add_scalar g'.G).eval (s x)] : Fin 2 → L) =
        c • fun i => s (f.H_det_one^[J] ![x, 1] i) := by
      rw [← m0_last_cond, hg', h_s_c_ne_zero]
    have hb1 := congrFun hB 1
    have corollary_Q := congrFun hB 0
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Pi.smul_apply, smul_eq_mul] at corollary_Q hb1
    refine ⟨?_, ?_, ?_⟩
    · show (valuation_compatible_data.regular_add_scalar g'.G).eval (s x) ≠ 0
      rw [hb1]
      exact mul_ne_zero hc ((_root_.map_ne_zero s).mpr hx1)
    · show s (f.H_det_one^[J] ![x, 1] 0 / f.H_det_one^[J] ![x, 1] 1) =
        (valuation_compatible_data.regular_add_scalar g'.F).eval (s x) / (valuation_compatible_data.regular_add_scalar g'.G).eval (s x)
      rw [corollary_Q, hb1, map_div₀, mul_div_mul_left _ _ hc]
    · show (P.E : ℝ) * P.s₀ * valuation_compatible_data.ratio_le_sum_cross g ![s x, 1] ≤ U * finrank ℚ L
      have h : (finrank ℚ K : ℝ) * ((P.E : ℝ) * P.s₀ * valuation_compatible_data.ratio_le_sum_cross g ![s x, 1]) ≤
          finrank ℚ K * (U * finrank ℚ L) := by
        calc _ = (P.E : ℝ) * P.s₀ * (finrank ℚ K * valuation_compatible_data.ratio_le_sum_cross g ![s x, 1]) := by ring
          _ = (P.E : ℝ) * P.s₀ * (finrank ℚ L * valuation_compatible_data.ratio_le_sum_cross f ![x, 1]) := by rw [h_mul_self_sqrt]
          _ = finrank ℚ L * ((P.E : ℝ) * P.s₀ * valuation_compatible_data.ratio_le_sum_cross f ![x, 1]) := by ring
          _ ≤ finrank ℚ L * (U * finrank ℚ K) := mul_le_mul_of_nonneg_left hxh         tower_degree_lower_bound.le
          _ = _ := by ring
      exact le_of_mul_le_mul_left h h_log_le_linear

end diophantine_height_inequalities
