module
public import Proofs.sieve_parameter_context
public import Proofs.rational_approximation
public import Proofs.weighted_entropy_sections
public import Proofs.sieve_parameter_bounds
public import Proofs.error_amplification_sieve

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.normed_smul_metric_space

variable (w : main_construction_data_additive_combinatorics_sieve) {sc : sieve_parameter_context}

def weighted_integral_sum_additive_combinatorics_sieve (n : ℕ) (a b : ℕ → ℝ → ℝ≥0) : ℝ :=
  ∑ m ∈ Finset.range n, ∫ μ in Set.Ioi (0 : ℝ), (a m μ : ℝ) * b m μ / μ

def single_weight_integral_sum (n : ℕ) (a : ℕ → ℝ → ℝ≥0) : ℝ :=
  ∑ m ∈ Finset.range n, ∫ μ in Set.Ioi (0 : ℝ), (a m μ : ℝ) / μ

theorem cone_eq {p : ℕ} [Fact p.Prime] (hW : prime_interval_and_condition_prop) {lo : ℝ} (hlo : lo ≤ p) {n : ℕ}
    {a b : ℕ → ℝ → ℝ≥0} (ha : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < lo) (hb : ∀ m μ, b m μ ≠ 0 → 1 < μ ∧ μ < lo) :
    Cone.inner_product_of_Z_up p n a b = weighted_integral_sum_additive_combinatorics_sieve n a b := by
  unfold Cone.inner_product_of_Z_up weighted_integral_sum_additive_combinatorics_sieve
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [support_constraint_identity hW hlo (ha m), support_constraint_identity hW hlo (hb m)]
  unfold entropy_decomposition_determinant.module_map_teichmuller.inner_product_module_map_teichmuller
  refine measure_integral_transform fun μ hμ => ?_
  have h := (ha m μ (by rintro h; simp [h] at hμ))
  exact ⟨h.1, lt_of_lt_of_le h.2 hlo⟩

theorem self_bound_by_log {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (hm : ∀ m, Measurable (a m)) (h1 : ∀ m μ, a m μ ≤ 1)
    {Y : ℝ} (hY : 1 ≤ Y) (hs : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < Y) : weighted_integral_sum_additive_combinatorics_sieve n a a ≤ n * Real.log Y := by
  unfold weighted_integral_sum_additive_combinatorics_sieve
  have key : ∀ m, ∫ μ in Set.Ioi (0 : ℝ), (a m μ : ℝ) * a m μ / μ ≤ Real.log Y := by
    intro m
    have hg : Integrable ((Set.Ioo (1 : ℝ) Y).indicator fun μ => μ⁻¹) (volume.restrict (Set.Ioi 0)) := by
      refine (IntegrableOn.integrable_indicator ?_ measurableSet_Ioo).restrict
      exact ((continuousOn_inv₀.mono fun μ (hμ : μ ∈ Set.Icc (1 : ℝ) Y) =>
        (ne_of_gt (by linarith [hμ.1]))).integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
    calc ∫ μ in Set.Ioi (0 : ℝ), (a m μ : ℝ) * a m μ / μ
        ≤ ∫ μ in Set.Ioi (0 : ℝ), (Set.Ioo (1 : ℝ) Y).indicator (fun μ => μ⁻¹) μ := by
          refine integral_mono_of_nonneg ?_ hg ?_
          · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
            exact div_nonneg (mul_nonneg (a m μ).2 (a m μ).2) (le_of_lt hμ)
          · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
            by_cases h : a m μ = 0
            · simp only [h, NNReal.coe_zero, zero_mul, zero_div]
              exact Set.indicator_nonneg (fun x hx => inv_nonneg.2 (le_of_lt (zero_lt_one.trans hx.1))) μ
            · dsimp only
              rw [Set.indicator_of_mem (show μ ∈ Set.Ioo (1 : ℝ) Y from hs m μ h)]
              have hμ0 : (0 : ℝ) < μ := hμ
              have imaginary_part_inequality : (a m μ : ℝ) ≤ 1 := by exact_mod_cast h1 m μ
              rw [div_eq_mul_inv]
              calc (a m μ : ℝ) * a m μ * μ⁻¹ ≤ 1 * 1 * μ⁻¹ := by
                    gcongr
                _ = μ⁻¹ := by ring
      _ = Real.log Y := by
          rw [setIntegral_indicator measurableSet_Ioo, Set.Ioi_inter_Ioo]
          rw [show max (0 : ℝ) 1 = 1 by norm_num, ← integral_Ioc_eq_integral_Ioo,
            ← intervalIntegral.integral_of_le hY, integral_inv_of_pos one_pos (by linarith), div_one]
  calc ∑ m ∈ Finset.range n, ∫ μ in Set.Ioi (0 : ℝ), (a m μ : ℝ) * a m μ / μ
      ≤ ∑ _m ∈ Finset.range n, Real.log Y := Finset.sum_le_sum fun m _ => key m
    _ = n * Real.log Y := by simp

theorem main_construction_data_additive_combinatorics_sieve.field_sieve_data.squared_norm_approx_error_bound {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.field_sieve_data sc q a)
    {X : saturation_set → ZMod q} (hX : proper_analytic_action_data X) : |p_adic_norm_formula (J.Y X) ^ 2 - weighted_integral_sum_additive_combinatorics_sieve sc.n a a| ≤ 100 * sc.e * sc.T := by
  obtain ⟨P, h_weighted_homog_sum, hP⟩ := prime_weight_structure.weight_exception_sum_bound.exists sc.ω (J.names X hX) sc.epsilon_lt_one
  obtain ⟨E, hE⟩ := J.extension_existence_modulus w hX P h_weighted_homog_sum
  have hd := hP E (exceptional_set_density_prop.mono hE (by linarith [sc.tau_positive]))
  have h7 := sc.ω.prime_lower_bound_2 P h_weighted_homog_sum
  have hlo : sc.lo ≤ (P : ℝ) := (sc.scaled_component_has P h_weighted_homog_sum).1
  have h_diag : (P : ℝ) ≤ sc.Y := (sc.scaled_component_has P h_weighted_homog_sum).2
  have hc : p_adic_norm_formula (w.span_membership_set P sc.n a E) ^ 2 = weighted_integral_sum_additive_combinatorics_sieve sc.n a a := by
    rw [← norm_sq_eq_sq_norm, w.cone_value_equality P h7 J.iterative_join J.iterative_join (exceptional_set_density_prop.equiv_extension_preserves_injectivity hE), cone_eq w.implies_cohomological_bound_hypotheses_3 hlo J.supp J.supp]
  have h_r_bound_le_qy : 1 ≤ sc.Y := by
    have : (7 : ℝ) ≤ P := by exact_mod_cast h7
    linarith
  have hs : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < sc.Y := fun m μ h =>
    ⟨(J.supp m μ h).1, by linarith [(J.supp m μ h).2]⟩
  have h_cutoff_estimate : weighted_integral_sum_additive_combinatorics_sieve sc.n a a ≤ sc.T := (self_bound_by_log J.iterative_join.1 J.le_one h_r_bound_le_qy hs).trans sc.log_bound_13
  have hxc : |p_adic_norm_formula (J.Y X) - p_adic_norm_formula (w.span_membership_set P sc.n a E)| ≤ sc.e := by
    rw [← entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_3.map_preserves_lattice_configuration_box_element_4 P (J.Y X)]
    exact (abs_dist_sub_le _ _ 0).trans hd
  have h_case : p_adic_norm_formula (w.span_membership_set P sc.n a E) ≤ √sc.T := by
    rw [← Real.sqrt_sq (norm_nonneg_normed_cone_structure_3 _)]
    exact Real.sqrt_le_sqrt (hc ▸ h_cutoff_estimate)
  have he1 : sc.e ≤ 1 := sc.epsilon_lt_one.le
  rw [← hc]
  exact sq_diff_bound_by_product (norm_nonneg_normed_cone_structure_3 _) (norm_nonneg_normed_cone_structure_3 _) hxc h_case sc.chain_edge_lengths_positive he1 sc.sc_T_lower_bound

theorem main_construction_data_additive_combinatorics_sieve.field_sieve_data.ball_bounds {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.field_sieve_data sc q a) {X : saturation_set → ZMod q}
    (hX : proper_analytic_action_data X) : p_adic_norm_formula (J.Y X) ≤ 2 * √sc.T := by
  have h := J.squared_norm_approx_error_bound w hX
  obtain ⟨P, h_weighted_homog_sum, -⟩ := prime_weight_structure.weight_exception_sum_bound.exists sc.ω (J.names X hX) sc.epsilon_lt_one
  have h7 : (7 : ℝ) ≤ P := by exact_mod_cast sc.ω.prime_lower_bound_2 P h_weighted_homog_sum
  have h_r_bound_le_qy : 1 ≤ sc.Y := by linarith [(sc.scaled_component_has P h_weighted_homog_sum).2]
  have hs : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < sc.Y := fun m μ h' =>
    ⟨(J.supp m μ h').1, by linarith [(J.supp m μ h').2, (sc.scaled_component_has P h_weighted_homog_sum).1, (sc.scaled_component_has P h_weighted_homog_sum).2]⟩
  have h_cutoff_estimate : weighted_integral_sum_additive_combinatorics_sieve sc.n a a ≤ sc.T := (self_bound_by_log J.iterative_join.1 J.le_one h_r_bound_le_qy hs).trans sc.log_bound_13
  have valuation_subring_integral : 0 < sc.T := by linarith [sc.sc_T_lower_bound]
  have h_ramification_tower : sc.e * sc.T ≤ 1 := by
    have := mul_le_mul_of_nonneg_right sc.degree_bound_under_map_over_morphism valuation_subring_integral.le
    rwa [div_mul_cancel₀ 1 valuation_subring_integral.ne'] at this
  have hsq : p_adic_norm_formula (J.Y X) ^ 2 ≤ (2 * √sc.T) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt valuation_subring_integral.le]
    linarith [le_abs_self (p_adic_norm_formula (J.Y X) ^ 2 - weighted_integral_sum_additive_combinatorics_sieve sc.n a a), sc.sc_T_lower_bound]
  exact (pow_le_pow_iff_left₀ (norm_nonneg_normed_cone_structure_3 _) (by positivity) (by norm_num)).1 hsq

theorem main_construction_data_additive_combinatorics_sieve.field_sieve_data.cross_inner_product_approx {q : ℕ} [NeZero q] {a a' : ℕ → ℝ → ℝ≥0} (J : w.field_sieve_data sc q a)
    (J' : w.field_sieve_data sc q a') {X : saturation_set → ZMod q} (hX : proper_analytic_action_data X) :
    |fin_sum_inclusion (J.Y X) (J'.Y X) - weighted_integral_sum_additive_combinatorics_sieve sc.n a a'| ≤ 100 * sc.e * sc.T := by
  have he := sc.chain_edge_lengths_positive
  have he1 := sc.epsilon_le_one_over_hundred
  have hT := sc.sc_T_lower_bound
  have hτ := sc.tau_positive
  have good : ∀ P ∈ sc.ω.S, ∀ E : saturation_set → ZMod ((P : ℕ) ^ sc.n), exceptional_set_density_prop (sc.τ / 10) E (inv_apply_2 X) →
      p_adic_norm_formula (w.span_membership_set P sc.n a E) ^ 2 = weighted_integral_sum_additive_combinatorics_sieve sc.n a a ∧ p_adic_norm_formula (w.span_membership_set P sc.n a' E) ^ 2 = weighted_integral_sum_additive_combinatorics_sieve sc.n a' a' ∧
        dist (w.span_membership_set P sc.n a E) (w.span_membership_set P sc.n a' E) ^ 2 =
          weighted_integral_sum_additive_combinatorics_sieve sc.n a a + weighted_integral_sum_additive_combinatorics_sieve sc.n a' a' - 2 * weighted_integral_sum_additive_combinatorics_sieve sc.n a a' := by
    intro P hP E hE
    have h7 := sc.ω.prime_lower_bound_2 P hP
    have hlo : sc.lo ≤ (P : ℝ) := (sc.scaled_component_has P hP).1
    have hu := exceptional_set_density_prop.equiv_extension_preserves_injectivity hE
    have e1 : p_adic_norm_formula (w.span_membership_set P sc.n a E) ^ 2 = weighted_integral_sum_additive_combinatorics_sieve sc.n a a := by
      rw [← norm_sq_eq_sq_norm, w.cone_value_equality P h7 J.iterative_join J.iterative_join hu, cone_eq w.implies_cohomological_bound_hypotheses_3 hlo J.supp J.supp]
    have e2 : p_adic_norm_formula (w.span_membership_set P sc.n a' E) ^ 2 = weighted_integral_sum_additive_combinatorics_sieve sc.n a' a' := by
      rw [← norm_sq_eq_sq_norm, w.cone_value_equality P h7 J'.iterative_join J'.iterative_join hu, cone_eq w.implies_cohomological_bound_hypotheses_3 hlo J'.supp J'.supp]
    have g_inverse_lipschitz : fin_sum_inclusion (w.span_membership_set P sc.n a E) (w.span_membership_set P sc.n a' E) = weighted_integral_sum_additive_combinatorics_sieve sc.n a a' := by
      rw [w.cone_value_equality P h7 J.iterative_join J'.iterative_join hu, cone_eq w.implies_cohomological_bound_hypotheses_3 hlo J.supp J'.supp]
    refine ⟨e1, e2, ?_⟩
    rw [dist_sq_expansion_normed_cone_structure, e1, e2, g_inverse_lipschitz]
  have hM := prime_weight_structure.weight_exception_sum_bound.tower_le_prod sc.ω (J.names X hX) (J'.names X hX)
  obtain ⟨P0, hP0, valuation_bound_submodule_2⟩ := prime_weight_structure.weight_exception_sum_bound.exists sc.ω hM (by linarith)
  obtain ⟨mu_prime_at_base, h_e_eq_zero⟩ := J.extension_existence_modulus w hX P0 hP0
  obtain ⟨g1, g2, eta2_over_eta3_cubed⟩ := good P0 hP0 mu_prime_at_base h_e_eq_zero
  have hQ : sc.ω.weight_exception_sum_bound (sc.e + sc.e) fun P => dist (w.A.field_map P (J.Y X)) (w.A.field_map P (J'.Y X)) ≤
      dist (w.span_membership_set P0 sc.n a mu_prime_at_base) (w.span_membership_set P0 sc.n a' mu_prime_at_base) + 2 * sc.e := by
    refine prime_weight_structure.weight_exception_sum_bound.mono sc.ω hM le_rfl fun P hP hPQ => ?_
    obtain ⟨E, hE⟩ := J.extension_existence_modulus w hX P hP
    obtain ⟨-, -, l_fixes_vector_c⟩ := good P hP E hE
    have h_divisor : dist (w.span_membership_set P sc.n a E) (w.span_membership_set P sc.n a' E) = dist (w.span_membership_set P0 sc.n a mu_prime_at_base) (w.span_membership_set P0 sc.n a' mu_prime_at_base) := by
      rw [← Real.sqrt_sq dist_nonneg, l_fixes_vector_c, ← eta2_over_eta3_cubed, Real.sqrt_sq dist_nonneg]
    have d1 := hPQ.1 E (exceptional_set_density_prop.mono hE (by linarith))
    have d2 := hPQ.2 E (exceptional_set_density_prop.mono hE (by linarith))
    rw [dist_comm] at d2
    have := dist_triangle4 (w.A.field_map P (J.Y X)) (w.span_membership_set P sc.n a E) (w.span_membership_set P sc.n a' E) (w.A.field_map P (J'.Y X))
    linarith
  have bound_monotone_exponent := w.distance_transfer_bound sc (J.approx X hX) (J'.approx X hX) (by linarith) hQ
  have d1 := valuation_bound_submodule_2.1 mu_prime_at_base (exceptional_set_density_prop.mono h_e_eq_zero (by linarith))
  have d2 := valuation_bound_submodule_2.2 mu_prime_at_base (exceptional_set_density_prop.mono h_e_eq_zero (by linarith))
  have h_main_bound_2 := w.dist_nonexpanding_under P0 (J.Y X) (J'.Y X)
  have diag_conjugator_low_eigenvalue : dist (w.span_membership_set P0 sc.n a mu_prime_at_base) (w.span_membership_set P0 sc.n a' mu_prime_at_base) - 2 * sc.e ≤ dist (J.Y X) (J'.Y X) := by
    have := dist_triangle4 (w.span_membership_set P0 sc.n a mu_prime_at_base) (w.A.field_map P0 (J.Y X)) (w.A.field_map P0 (J'.Y X)) (w.span_membership_set P0 sc.n a' mu_prime_at_base)
    rw [dist_comm (w.span_membership_set P0 sc.n a mu_prime_at_base) (w.A.field_map P0 (J.Y X))] at this
    linarith
  have hx : |p_adic_norm_formula (J.Y X) - p_adic_norm_formula (w.span_membership_set P0 sc.n a mu_prime_at_base)| ≤ sc.e := by
    rw [← entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_3.map_preserves_lattice_configuration_box_element_4 P0 (J.Y X)]
    exact (abs_dist_sub_le _ _ 0).trans d1
  have hy : |p_adic_norm_formula (J'.Y X) - p_adic_norm_formula (w.span_membership_set P0 sc.n a' mu_prime_at_base)| ≤ sc.e := by
    rw [← entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_3.map_preserves_lattice_configuration_box_element_4 P0 (J'.Y X)]
    exact (abs_dist_sub_le _ _ 0).trans d2
  have h7 : (7 : ℝ) ≤ P0 := by exact_mod_cast sc.ω.prime_lower_bound_2 P0 hP0
  have h_r_bound_le_qy : 1 ≤ sc.Y := by linarith [(sc.scaled_component_has P0 hP0).2]
  have h_cutoff_estimate : ∀ {b : ℕ → ℝ → ℝ≥0}, w.field_sieve_data sc q b → weighted_integral_sum_additive_combinatorics_sieve sc.n b b ≤ sc.T := fun {b} K =>
    (self_bound_by_log K.iterative_join.1 K.le_one h_r_bound_le_qy fun m μ h' =>
      ⟨(K.supp m μ h').1, by linarith [(K.supp m μ h').2, (sc.scaled_component_has P0 hP0).1, (sc.scaled_component_has P0 hP0).2]⟩).trans sc.log_bound_13
  have h_nonzero_action : 10 ≤ √sc.T := by
    rw [show (10 : ℝ) = √(10 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have h_mul_le_16 : √sc.T ≤ sc.T / 10 := by nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ sc.T by linarith)]
  have hcs : ∀ {c : ℝ}, 0 ≤ c → c ^ 2 ≤ sc.T → c ≤ √sc.T := fun {c} hc h => by
    rw [← Real.sqrt_sq hc]; exact Real.sqrt_le_sqrt h
  have hcx := hcs (norm_nonneg_normed_cone_structure_3 _) (g1 ▸ h_cutoff_estimate J)
  have h_smul_eq := hcs (norm_nonneg_normed_cone_structure_3 _) (g2 ▸ h_cutoff_estimate J')
  have hD : dist (w.span_membership_set P0 sc.n a mu_prime_at_base) (w.span_membership_set P0 sc.n a' mu_prime_at_base) ≤ 2 * √sc.T := by
    have := dist_triangle (w.span_membership_set P0 sc.n a mu_prime_at_base) 0 (w.span_membership_set P0 sc.n a' mu_prime_at_base)
    rw [dist_comm 0] at this
    exact this.trans (by unfold p_adic_norm_formula at hcx h_smul_eq; linarith)
  have hd : |dist (J.Y X) (J'.Y X) - dist (w.span_membership_set P0 sc.n a mu_prime_at_base) (w.span_membership_set P0 sc.n a' mu_prime_at_base)| ≤ 15 * sc.e :=
    abs_le.2 ⟨by linarith, by linarith⟩
  have pair_set_bounded_dependence_structure := square_difference_simple_bound (norm_nonneg_normed_cone_structure_3 _) (norm_nonneg_normed_cone_structure_3 _) hx hcx (by linarith)
  have right_gap_positive_part_langlands_T_sequence_bounds := square_difference_simple_bound (norm_nonneg_normed_cone_structure_3 _) (norm_nonneg_normed_cone_structure_3 _) hy h_smul_eq (by linarith)
  have extract_witness_from_existential_bounded_field_degree_framework := square_difference_simple_bound dist_nonneg dist_nonneg hd hD (by linarith)
  have hip : fin_sum_inclusion (J.Y X) (J'.Y X) = (p_adic_norm_formula (J.Y X) ^ 2 + p_adic_norm_formula (J'.Y X) ^ 2 - dist (J.Y X) (J'.Y X) ^ 2) / 2 := rfl
  have ga_le_b : weighted_integral_sum_additive_combinatorics_sieve sc.n a a' = (p_adic_norm_formula (w.span_membership_set P0 sc.n a mu_prime_at_base) ^ 2 + p_adic_norm_formula (w.span_membership_set P0 sc.n a' mu_prime_at_base) ^ 2 -
      dist (w.span_membership_set P0 sc.n a mu_prime_at_base) (w.span_membership_set P0 sc.n a' mu_prime_at_base) ^ 2) / 2 := by rw [g1, g2, eta2_over_eta3_cubed]; ring
  rw [hip, ga_le_b]
  have transcendence_linear_dependence_from_unique_derivation : sc.e * √sc.T ≤ sc.e * (sc.T / 10) := mul_le_mul_of_nonneg_left h_mul_le_16 he.le
  have h_ramification_tower : 100 * sc.e ≤ sc.e * sc.T := by nlinarith
  rw [abs_le] at pair_set_bounded_dependence_structure right_gap_positive_part_langlands_T_sequence_bounds extract_witness_from_existential_bounded_field_degree_framework ⊢
  constructor <;> linarith [pair_set_bounded_dependence_structure.1, pair_set_bounded_dependence_structure.2, right_gap_positive_part_langlands_T_sequence_bounds.1, right_gap_positive_part_langlands_T_sequence_bounds.2, extract_witness_from_existential_bounded_field_degree_framework.1, extract_witness_from_existential_bounded_field_degree_framework.2]

theorem main_construction_data_additive_combinatorics_sieve.field_sieve_data.y_distance_bound_low_disagreement {q q' : ℕ} [NeZero q] [NeZero q'] {a : ℕ → ℝ → ℝ≥0} (J : w.field_sieve_data sc q a)
    (J' : w.field_sieve_data sc q' a) {X : saturation_set → ZMod q} {X' : saturation_set → ZMod q'} (hX : proper_analytic_action_data X) (hX' : proper_analytic_action_data X')
    (h : probability_x (fun ω => inv_apply_2 X ω ≠ inv_apply_2 X' ω) ≤ sc.τ / 2) : dist (J.Y X) (J'.Y X') ≤ 20 * sc.e := by
  have hτ := sc.tau_positive
  have hM := prime_weight_structure.weight_exception_sum_bound.tower_le_prod sc.ω (J.names X hX) (J'.names X' hX')
  have hQ : sc.ω.weight_exception_sum_bound (sc.e + sc.e) fun P => dist (w.A.field_map P (J.Y X)) (w.A.field_map P (J'.Y X')) ≤ 2 * sc.e := by
    refine prime_weight_structure.weight_exception_sum_bound.mono sc.ω hM le_rfl fun P hP hPQ => ?_
    obtain ⟨E, hE⟩ := J.extension_existence_modulus w hX P hP
    have d1 := hPQ.1 E (exceptional_set_density_prop.mono hE (by linarith))
    have d2 := hPQ.2 E (exceptional_set_density_prop.mono (exceptional_set_density_prop.parameter_addition hE h) (by linarith))
    calc dist (w.A.field_map P (J.Y X)) (w.A.field_map P (J'.Y X'))
        ≤ dist (w.A.field_map P (J.Y X)) (w.span_membership_set P sc.n a E) + dist (w.span_membership_set P sc.n a E) (w.A.field_map P (J'.Y X')) :=
          dist_triangle _ _ _
      _ ≤ sc.e + sc.e := add_le_add d1 (by rw [dist_comm]; exact d2)
      _ = 2 * sc.e := by ring
  have := w.distance_transfer_bound sc (J.approx X hX) (J'.approx X' hX') (by linarith [sc.epsilon_le_one_over_hundred]) hQ
  linarith [sc.chain_edge_lengths_positive]

theorem main_construction_data_additive_combinatorics_sieve.field_sieve_data.dist_bound_with_small_disagreement {q q' : ℕ} [NeZero q] [NeZero q'] {a : ℕ → ℝ → ℝ≥0} (J : w.field_sieve_data sc q a)
    (J' : w.field_sieve_data sc q' a) {X : saturation_set → ZMod q} {X' : saturation_set → ZMod q'} (hX : proper_analytic_action_data X) (hX' : proper_analytic_action_data X') {τ₀ : ℝ}
    (h_tau0_nonneg : τ₀ ≤ 1 / 4) (h : probability_x (fun ω => inv_apply_2 X ω ≠ inv_apply_2 X' ω) ≤ τ₀) :
    dist (J.Y X) (J'.Y X') ≤ 20 * sc.e + 20 * mutual_info_fano_fintype (2 * τ₀ + 2 * sc.τ) sc.T := by
  have hτ := sc.tau_positive
  have he := sc.chain_edge_lengths_positive
  have he1 := sc.epsilon_le_one_over_hundred
  have hT := sc.sc_T_lower_bound
  have tau0_nonneg : 0 ≤ τ₀ := le_trans (by unfold probability_x; exact measureReal_nonneg) h
  have hτ1 : sc.τ ≤ 1 / 100 := by
    have h0 : 0 ≤ sc.e / sc.T := by positivity
    have h1 : sc.e / sc.T ≤ 1 / 100 := (div_le_self he.le (by linarith)).trans he1
    calc sc.τ ≤ (sc.e / sc.T) ^ 4 := sc.tau_le_bound_2
      _ ≤ (sc.e / sc.T) ^ 1 := pow_le_pow_of_le_one h0 (by linarith) (by norm_num)
      _ ≤ 1 / 100 := by simpa using h1
  have rational_in_zmultiples_implies_zero : 0 ≤ mutual_info_fano_fintype (2 * τ₀ + 2 * sc.τ) sc.T := Real.sqrt_nonneg _
  have hcone : ∀ P ∈ sc.ω.S, ∀ E E' : saturation_set → ZMod ((P : ℕ) ^ sc.n), exceptional_set_density_prop (sc.τ / 10) E (inv_apply_2 X) →
      exceptional_set_density_prop (sc.τ / 10) E' (inv_apply_2 X') →
        dist (w.span_membership_set P sc.n a E) (w.span_membership_set P sc.n a E') ≤ 20 * mutual_info_fano_fintype (2 * τ₀ + 2 * sc.τ) sc.T := by
    intro P hP E E' hE h_k_exists_3
    have hP0 : (0 : ℝ) < P := by exact_mod_cast P.2.pos
    have h_remaining_assumption : sc.n * Real.log P ≤ sc.T :=
      (mul_le_mul_of_nonneg_left (Real.log_le_log hP0 (sc.scaled_component_has P hP).2) (Nat.cast_nonneg _)).trans sc.log_bound_13
    have hpr : probability_x (fun ω => E ω ≠ E' ω) ≤ sc.τ / 10 + τ₀ + sc.τ / 10 := exceptional_set_density_prop.relation_orthogonality (exceptional_set_density_prop.parameter_addition hE h) h_k_exists_3
    by_cases hx : 2 * τ₀ + 2 * sc.τ ≤ 1 / 2
    · have := w.dist_bound_nearby_mod_p P J.iterative_join J.le_one (exceptional_set_density_prop.equiv_extension_preserves_injectivity hE) (exceptional_set_density_prop.equiv_extension_preserves_injectivity h_k_exists_3)
        (hpr.trans (by linarith)) hx h_remaining_assumption
      linarith
    · have hd := w.dist_bound_nearby_mod_p P J.iterative_join J.le_one (exceptional_set_density_prop.equiv_extension_preserves_injectivity hE) (exceptional_set_density_prop.equiv_extension_preserves_injectivity h_k_exists_3) (τ₀ := 1 / 2)
        (hpr.trans (by linarith)) le_rfl h_remaining_assumption
      have half_r_s_eq : mutual_info_fano_fintype (1 / 2) sc.T ≤ √sc.T := by
        unfold mutual_info_fano_fintype
        refine Real.sqrt_le_sqrt ?_
        have := Real.binEntropy_le_log_two (p := 1 / 2)
        linarith [Real.log_two_lt_d9]
      have linear_bound_sq : √sc.T ≤ 5 * √(sc.T / 2) := by
        have h1 : √sc.T ≤ √(25 * (sc.T / 2)) := Real.sqrt_le_sqrt (by linarith)
        rwa [Real.sqrt_mul (by norm_num), show √(25 : ℝ) = 5 by
          rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at h1
      have diag_conjugator_low_eigenvalue : √(sc.T / 2) ≤ mutual_info_fano_fintype (2 * τ₀ + 2 * sc.τ) sc.T := by
        unfold mutual_info_fano_fintype
        refine Real.sqrt_le_sqrt ?_
        have hb := Real.binEntropy_nonneg (p := 2 * τ₀ + 2 * sc.τ) (by linarith) (by linarith)
        nlinarith
      linarith
  have hM := prime_weight_structure.weight_exception_sum_bound.tower_le_prod sc.ω (J.names X hX) (J'.names X' hX')
  have hQ : sc.ω.weight_exception_sum_bound (sc.e + sc.e) fun P => dist (w.A.field_map P (J.Y X)) (w.A.field_map P (J'.Y X')) ≤
      2 * sc.e + 20 * mutual_info_fano_fintype (2 * τ₀ + 2 * sc.τ) sc.T := by
    refine prime_weight_structure.weight_exception_sum_bound.mono sc.ω hM le_rfl fun P hP hPQ => ?_
    obtain ⟨E, hE⟩ := J.extension_existence_modulus w hX P hP
    obtain ⟨E', h_k_exists_3⟩ := J'.extension_existence_modulus w hX' P hP
    have d1 := hPQ.1 E (exceptional_set_density_prop.mono hE (by linarith))
    have d2 := hPQ.2 E' (exceptional_set_density_prop.mono h_k_exists_3 (by linarith))
    rw [dist_comm] at d2
    have := dist_triangle4 (w.A.field_map P (J.Y X)) (w.span_membership_set P sc.n a E) (w.span_membership_set P sc.n a E') (w.A.field_map P (J'.Y X'))
    linarith [hcone P hP E E' hE h_k_exists_3]
  have := w.distance_transfer_bound sc (J.approx X hX) (J'.approx X' hX') (by linarith) hQ
  linarith

end additive_combinatorics_sieve
