import Proofs.height_comparison_framework

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace diophantine_height_inequalities
open height_comparison_framework height_comparison_framework.compatible_valuation_family_structure height_comparison_framework.M Polynomial NumberField Module Height Filter Topology
open scoped Classical

def ev_join_meet_defect (de : ℕ) : ℕ := (4 * de + 1) * (4 * de + 2)

theorem degree_error_coefficient_ge_one (de : ℕ) : (1 : ℝ) ≤ ev_join_meet_defect de := by
  exact_mod_cast Nat.mul_pos (by omega : 0 < 4 * de + 1) (by omega : 0 < 4 * de + 2)

theorem chain_antitone {de : ℕ} (hde : 1 ≤ de) (K : Type) [Field K] [NumberField K] (f : coprime_homogeneous_pair K de) (v : Fin 2 → K)
    (fatou_component : v ≠ 0) : |logHeight (f.base_tag_true v) - de * logHeight v| ≤ ev_join_meet_defect de * S_bound f := by
  have h4 := C.small_height_null_vector_main
  have h0 := some_property_instance_fraction_ring
  obtain ⟨n, rfl⟩ : ∃ n, de = n + 1 := ⟨de - 1, by omega⟩
  rw [show (ev_join_meet_defect (n + 1) : ℝ) = (4 * (n : ℝ) + 5) ^ 2 + 4 * n + 5 by rw [ev_join_meet_defect]; push_cast; ring]
  have hL := quadratic_integral_bound h4 h0 n f v fatou_component
  have hU := digit_value h0 n f v fatou_component
  have j_squared_eq_neg_one : 0 ≤ log_height_of_coefficients (n + 1) ![f.F, f.G] := logHeight_nonneg _
  have moller_character_formula : (0 : ℝ) ≤ finrank ℚ K := by positivity
  have log_height_upper_bound_height_bounds_and_monotonicity : compatible_valuation_family_structure.S_bound f = finrank ℚ K + log_height_of_coefficients (n + 1) ![f.F, f.G] := rfl
  have l_ne_one : Real.log (((n : ℝ) + 1) * 2) ≤ ((n : ℝ) + 1) * 2 - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have linear_le_tower : Real.log ((n : ℝ) + 2) ≤ (n : ℝ) + 2 - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have quadratic_form_real_part_nonnegativity : (0 : ℝ) ≤ n := by positivity
  rw [log_height_upper_bound_height_bounds_and_monotonicity, abs_le]
  push_cast
  constructor
  · nlinarith [mul_nonneg moller_character_formula quadratic_form_real_part_nonnegativity, mul_nonneg j_squared_eq_neg_one quadratic_form_real_part_nonnegativity, mul_nonneg moller_character_formula (mul_nonneg quadratic_form_real_part_nonnegativity quadratic_form_real_part_nonnegativity),
      mul_nonneg j_squared_eq_neg_one (mul_nonneg quadratic_form_real_part_nonnegativity quadratic_form_real_part_nonnegativity), mul_le_mul_of_nonneg_left l_ne_one moller_character_formula]
  · nlinarith [mul_nonneg moller_character_formula quadratic_form_real_part_nonnegativity, mul_nonneg j_squared_eq_neg_one quadratic_form_real_part_nonnegativity, mul_nonneg moller_character_formula (mul_nonneg quadratic_form_real_part_nonnegativity quadratic_form_real_part_nonnegativity),
      mul_nonneg j_squared_eq_neg_one (mul_nonneg quadratic_form_real_part_nonnegativity quadratic_form_real_part_nonnegativity), mul_le_mul_of_nonneg_left linear_le_tower moller_character_formula]

def entropy_admissibility (de : ℕ) (C : ℝ) : Prop := ∀ (K : Type) [Field K] [NumberField K] (f : coprime_homogeneous_pair K de)
  (v : Fin 2 → K), v ≠ 0 → Tendsto (fun n : ℕ => logHeight (f.base_tag_true^[n] v) / (de : ℝ) ^ n) atTop (𝓝 (fatou_component f v)) ∧
    0 ≤ fatou_component f v ∧ |fatou_component f v - logHeight v| ≤ C * S_bound f ∧ fatou_component f (f.base_tag_true v) = de * fatou_component f v ∧
    (∀ c : K, c ≠ 0 → fatou_component f (c • v) = fatou_component f v) ∧ fatou_component f (option_to_vector (slope_from_pair v)) = fatou_component f v

theorem f_is_additive {de : ℕ} (hde : 2 ≤ de) : entropy_admissibility de (ev_join_meet_defect de) := by
  have m0 := some_property_instance_fraction_ring
  have double_poly_map := chain_antitone (de := de) (by omega)
  rw [← max_eq_left (degree_error_coefficient_ge_one de)]
  generalize (ev_join_meet_defect de : ℝ) = C at double_poly_map
  have D2 : (2 : ℝ) ≤ de := by exact_mod_cast hde
  have norm_quotient_bound : (0 : ℝ) < de := by linarith
  intro K _ _ f
  obtain ⟨-, -, -, -, -, -, -, ne, joint_filter⟩ := m0 K de f
  have it : ∀ v, v ≠ 0 → ∀ n, f.base_tag_true^[n] v ≠ 0 := fun v fatou_component n => by
    induction n with
    | zero => exact fatou_component
    | succ n ih => rw [Function.iterate_succ_apply']; exact ne _ ih
  have s0 : 0 ≤ S_bound f := add_nonneg (Nat.cast_nonneg _) (logHeight_nonneg _)
  have e_base_sequence : 0 ≤ max C 1 * S_bound f := by positivity
  have step : ∀ v, v ≠ 0 → ∀ n : ℕ, dist (logHeight (f.base_tag_true^[n] v) / (de : ℝ) ^ n)
      (logHeight (f.base_tag_true^[n + 1] v) / (de : ℝ) ^ (n + 1)) ≤ max C 1 * S_bound f / 2 / 2 ^ n := fun v fatou_component n => by
    have h := (double_poly_map K f _ (it v fatou_component n)).trans (mul_le_mul_of_nonneg_right (le_max_left C 1) s0)
    rw [dist_comm, Real.dist_eq, Function.iterate_succ_apply', show logHeight (f.base_tag_true (f.base_tag_true^[n] v)) / (de : ℝ) ^ (n + 1) -
      logHeight (f.base_tag_true^[n] v) / (de : ℝ) ^ n = (logHeight (f.base_tag_true (f.base_tag_true^[n] v)) - de * logHeight (f.base_tag_true^[n] v)) /
        (de : ℝ) ^ (n + 1) by field_simp; ring, abs_div, abs_of_pos (pow_pos norm_quotient_bound _), div_div, ← pow_succ']
    exact div_le_div₀ e_base_sequence h (by positivity) (pow_le_pow_left₀ zero_le_two D2 _)
  have lim : ∀ v, v ≠ 0 → Tendsto (fun n : ℕ => logHeight (f.base_tag_true^[n] v) / (de : ℝ) ^ n) atTop (𝓝 (fatou_component f v)) :=
    fun v fatou_component => (cauchySeq_of_le_geometric_two (step v fatou_component)).tendsto_limUnder
  have scale : ∀ v (c : K), c ≠ 0 → fatou_component f (c • v) = fatou_component f v := fun v c hc => by
    have : ∀ n, ∃ c' : K, c' ≠ 0 ∧ f.base_tag_true^[n] (c • v) = c' • f.base_tag_true^[n] v := fun n => by
      induction n with
      | zero => exact ⟨c, hc, rfl⟩
      | succ n ih =>
        obtain ⟨c', h', e⟩ := ih
        exact ⟨c' ^ de, pow_ne_zero _ h', by rw [Function.iterate_succ_apply', Function.iterate_succ_apply', e, joint_filter]⟩
    unfold fatou_component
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

theorem strengthened_height_property {de : ℕ} (hde : 2 ≤ de) : diophantine_approximation_property_main_implication_chains de (4 * ev_join_meet_defect de) := by
  have t := instance_m0
  have m0 := t.m0
  have transfer_integral_closure := t.transfer_integral_closure
  have galois_analytic_div := t.galois_analytic_div m0
  have pair_base_change_exists := t.pair_base_change_exists
  have base_change_height_relations := t.base_change_height_relations m0 t.m1 (t.implication_chain m0 (t.double_poly_map anonymous_instance_construction.four_element_fin_vector m0))
  have h3 := f_is_additive hde
  have valuation_bound_4 := degree_error_coefficient_ge_one de
  generalize (ev_join_meet_defect de : ℝ) = ring_hom_commutes at h3 valuation_bound_4
  have fac : ∀ (K : Type) [Field K] [NumberField K] (f : coprime_homogeneous_pair K de) (v : Fin 2 → K), v ≠ 0 →
      0 ≤ compatible_valuation_family_structure.fatou_component f v ∧ |compatible_valuation_family_structure.fatou_component f v - logHeight v| ≤ ring_hom_commutes * compatible_valuation_family_structure.S_bound f ∧ compatible_valuation_family_structure.fatou_component f (f.base_tag_true v) = de * compatible_valuation_family_structure.fatou_component f v :=
    fun K _ _ f v fatou_component => ⟨(h3 K f v fatou_component).2.1, (h3 K f v fatou_component).2.2.1, (h3 K f v fatou_component).2.2.2.1⟩
  have kernel_nonzero : ∀ (K : Type) [Field K] (f : coprime_homogeneous_pair K de) (v : Fin 2 → K), v ≠ 0 → f.base_tag_true v ≠ 0 :=
    fun K _ f => (m0 K de f).2.2.2.2.2.2.2.1
  have h_weight_nonneg : ∀ (K : Type) [Field K] [NumberField K] (f : coprime_homogeneous_pair K de), 0 ≤ compatible_valuation_family_structure.S_bound f := by
    intro K _ _ f
    unfold compatible_valuation_family_structure.S_bound log_height_of_coefficients
    have := logHeight_nonneg (coefficient_matrix_height_comparison_framework de ![f.F, f.G])
    positivity
  intro K _ _ f U hU
  have h_log_le_linear : (0 : ℝ) < finrank ℚ K := by exact_mod_cast Module.finrank_pos
  refine ⟨fun i hi => height_bound_set_membership transfer_integral_closure galois_analytic_div hde f ring_hom_commutes _ (kernel_nonzero K f) (fac K f) (by linarith) i hi, ?_⟩
  intro P i₀ i₁ J X hs₀ hs₁ hE hX L _ _ s
  obtain ⟨g, hlift⟩ := pair_base_change_exists K L s de f
  obtain ⟨log_height_upper_bound_height_bounds_and_monotonicity, -, hvs⟩ := base_change_height_relations de hde K L s f g hlift
  obtain ⟨g', hg'⟩ := transfer_integral_closure L de J g
  obtain ⟨h_divides, hq_exists, hcop, htop, -, -, m0_last_cond, -, -⟩ := m0 L (de ^ J) g'
  have tower_degree_lower_bound : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have hUg : 4 * ring_hom_commutes * compatible_valuation_family_structure.S_bound g ≤ U * finrank ℚ L := by
    have h : (finrank ℚ K : ℝ) * (4 * ring_hom_commutes * compatible_valuation_family_structure.S_bound g) ≤ finrank ℚ K * (U * finrank ℚ L) := by
      calc (finrank ℚ K : ℝ) * (4 * ring_hom_commutes * compatible_valuation_family_structure.S_bound g) = 4 * ring_hom_commutes * (finrank ℚ K * compatible_valuation_family_structure.S_bound g) := by ring
        _ = 4 * ring_hom_commutes * (finrank ℚ L * compatible_valuation_family_structure.S_bound f) := by rw [log_height_upper_bound_height_bounds_and_monotonicity]
        _ = finrank ℚ L * (4 * ring_hom_commutes * compatible_valuation_family_structure.S_bound f) := by ring
        _ ≤ finrank ℚ L * (U * finrank ℚ K) := mul_le_mul_of_nonneg_left hU tower_degree_lower_bound.le
        _ = _ := by ring
    exact le_of_mul_le_mul_left h h_log_le_linear
  have fourier_parity : 1 ≤ de ^ J := Nat.one_le_pow _ _ (by omega)
  obtain ⟨hB₁, hB₀⟩ := coprime_polynomials_nonzero (compatible_valuation_family_structure.regular_add_scalar g'.F) (compatible_valuation_family_structure.regular_add_scalar g'.G) (de ^ J) fourier_parity hcop htop
  have factorization_2 := fac L g
  have tower_growth_result := iterate_height_scaling g (kernel_nonzero L g) (fun v fatou_component => (factorization_2 v fatou_component).2.2)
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
  have h_applied_6 := h_weight_nonneg L g
  refine ⟨⟨fun x => compatible_valuation_family_structure.fatou_component g ![x, 1], fun x => (factorization_2 _ (vector_x_one_ne_zero x)).1, fun x => ?_,
    compatible_valuation_family_structure.regular_add_scalar g'.F, compatible_valuation_family_structure.regular_add_scalar g'.G, by rw [hE]; exact h_divides, by rw [hE]; exact hq_exists, hB₁, hB₀,
    fun x hx => ?_, ?_, ?_⟩, ?_⟩
  ·
    show |compatible_valuation_family_structure.fatou_component g ![x, 1] - logHeight₁ x| ≤ U * finrank ℚ L
    rw [logHeight₁_eq_logHeight]
    have h := (factorization_2 _ (vector_x_one_ne_zero x)).2.1
    nlinarith
  ·
    have hw : (![(compatible_valuation_family_structure.regular_add_scalar g'.F).eval x, (compatible_valuation_family_structure.regular_add_scalar g'.G).eval x] : Fin 2 → L) ≠ 0 := fun h =>
      hx (by simpa using congrFun h 1)
    have e1 : (![(compatible_valuation_family_structure.regular_add_scalar g'.F).eval x / (compatible_valuation_family_structure.regular_add_scalar g'.G).eval x, 1] : Fin 2 → L) =
        ((compatible_valuation_family_structure.regular_add_scalar g'.G).eval x)⁻¹ • ![(compatible_valuation_family_structure.regular_add_scalar g'.F).eval x, (compatible_valuation_family_structure.regular_add_scalar g'.G).eval x] := by
      funext i
      fin_cases i
      · simp [div_eq_inv_mul]
      · simp [hx]
    show compatible_valuation_family_structure.fatou_component g ![(compatible_valuation_family_structure.regular_add_scalar g'.F).eval x / (compatible_valuation_family_structure.regular_add_scalar g'.G).eval x, 1] = (P.E : ℝ) * compatible_valuation_family_structure.fatou_component g ![x, 1]
    rw [e1, (h3 L g _ hw).2.2.2.2.1 _ (inv_ne_zero hx), ← m0_last_cond, hg', (tower_growth_result J _ (vector_x_one_ne_zero x)).2, hE]
    push_cast
    ring
  ·
    show sigma_type_of_fin_pairs (U * finrank ℚ L) P.s₀ {x | (P.s₀ : ℝ) * compatible_valuation_family_structure.fatou_component g ![x, 1] ≤ U * finrank ℚ L}
    rw [hs₀]
    exact height_bound_set_membership transfer_integral_closure galois_analytic_div hde g ring_hom_commutes _ (kernel_nonzero L g) factorization_2 hUg i₀ hi₀
  ·
    show sigma_type_of_fin_pairs (U * finrank ℚ L) P.s₁ {x | (P.s₁ : ℝ) * compatible_valuation_family_structure.fatou_component g ![x, 1] ≤ U * finrank ℚ L}
    rw [hs₁]
    exact height_bound_set_membership transfer_integral_closure galois_analytic_div hde g ring_hom_commutes _ (kernel_nonzero L g) factorization_2 hUg i₁ hi₁
  ·
    intro x hx
    obtain ⟨hx1, hxh⟩ := hX x hx
    obtain ⟨h_mul_self_sqrt, is_match_at⟩ := hvs ![x, 1] (vector_x_one_ne_zero x)
    have e_image_finset : (fun i => s ((![x, 1] : Fin 2 → K) i)) = ![s x, 1] := by
      funext i
      fin_cases i <;> simp
    rw [e_image_finset] at h_mul_self_sqrt is_match_at
    obtain ⟨c, hc, h_s_c_ne_zero⟩ := is_match_at J
    have hB : (![(compatible_valuation_family_structure.regular_add_scalar g'.F).eval (s x), (compatible_valuation_family_structure.regular_add_scalar g'.G).eval (s x)] : Fin 2 → L) =
        c • fun i => s (f.base_tag_true^[J] ![x, 1] i) := by
      rw [← m0_last_cond, hg', h_s_c_ne_zero]
    have hb1 := congrFun hB 1
    have corollary_Q := congrFun hB 0
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Pi.smul_apply, smul_eq_mul] at corollary_Q hb1
    refine ⟨?_, ?_, ?_⟩
    · show (compatible_valuation_family_structure.regular_add_scalar g'.G).eval (s x) ≠ 0
      rw [hb1]
      exact mul_ne_zero hc ((_root_.map_ne_zero s).mpr hx1)
    · show s (f.base_tag_true^[J] ![x, 1] 0 / f.base_tag_true^[J] ![x, 1] 1) =
        (compatible_valuation_family_structure.regular_add_scalar g'.F).eval (s x) / (compatible_valuation_family_structure.regular_add_scalar g'.G).eval (s x)
      rw [corollary_Q, hb1, map_div₀, mul_div_mul_left _ _ hc]
    · show (P.E : ℝ) * P.s₀ * compatible_valuation_family_structure.fatou_component g ![s x, 1] ≤ U * finrank ℚ L
      have h : (finrank ℚ K : ℝ) * ((P.E : ℝ) * P.s₀ * compatible_valuation_family_structure.fatou_component g ![s x, 1]) ≤
          finrank ℚ K * (U * finrank ℚ L) := by
        calc _ = (P.E : ℝ) * P.s₀ * (finrank ℚ K * compatible_valuation_family_structure.fatou_component g ![s x, 1]) := by ring
          _ = (P.E : ℝ) * P.s₀ * (finrank ℚ L * compatible_valuation_family_structure.fatou_component f ![x, 1]) := by rw [h_mul_self_sqrt]
          _ = finrank ℚ L * ((P.E : ℝ) * P.s₀ * compatible_valuation_family_structure.fatou_component f ![x, 1]) := by ring
          _ ≤ finrank ℚ L * (U * finrank ℚ K) := mul_le_mul_of_nonneg_left hxh         tower_degree_lower_bound.le
          _ = _ := by ring
      exact le_of_mul_le_mul_left h h_log_le_linear

end diophantine_height_inequalities
