module
public import Proofs.zmod_independence_vanishing
public import Proofs.convex_sum_rearrangement

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure entropy_decomposition_determinant.probabilistic_independence_bounds.modular_update_probability

variable (w : main_construction_data_additive_combinatorics_sieve)

theorem cone_integral_equals_full_integral (hW : prime_interval_and_condition_prop) (P : Nat.Primes) [Fact (P : ℕ).Prime] {n : ℕ}
    {a : ℕ → ℝ → ℝ≥0} {lo : ℝ} (hmeas : ∀ m, Measurable (a m)) (hsupp : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < lo) (hlo : lo ≤ P) :
    additive_combinatorics_sieve.Cone.lift_sum_formula P n a = single_weight_integral_sum n a := by
  unfold additive_combinatorics_sieve.Cone.lift_sum_formula single_weight_integral_sum
  refine Finset.sum_congr rfl fun i _ => ?_
  have h_k_g_snd : additive_combinatorics_sieve.predicate_monotone_in_radius_v2 P (a i) = a i := by
    funext μ
    unfold additive_combinatorics_sieve.predicate_monotone_in_radius_v2
    rw [hW.1 P]
    by_cases h : a i μ = 0
    · simp [h]
    · have hμ := hsupp i μ h
      exact Set.indicator_of_mem (show μ ∈ Set.Ioo 1 (P : ℝ) from ⟨hμ.1, lt_of_lt_of_le hμ.2 hlo⟩) _
  rw [h_k_g_snd]
  show ∫ μ, (a i μ : ℝ) ∂((volume.restrict (Set.Ico (1 : ℝ) P)).withDensity
      fun μ => (((μ⁻¹).toNNReal : ℝ≥0) : ℝ≥0∞)) = _
  rw [integral_withDensity_eq_integral_smul (measurable_inv.real_toNNReal)]
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ μ, (a i μ : ℝ) ≠ 0 → 1 < μ ∧ μ < P := fun μ h => by
    have hμ := hsupp i μ (by exact_mod_cast h)
    exact ⟨hμ.1, lt_of_lt_of_le hμ.2 hlo⟩
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero, setIntegral_eq_integral_of_forall_compl_eq_zero]
  · refine integral_congr_ae (Filter.Eventually.of_forall fun μ => ?_)
    by_cases h : (a i μ : ℝ) = 0
    · simp [h]
    · have hμ := house_zero_eq_zero_house_function_and_theta_polynomials μ h
      simp only [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (inv_nonneg.mpr (by linarith))]
      rw [div_eq_inv_mul]
  · intro μ hμ
    by_contra h
    exact hμ (lt_trans zero_lt_one (house_zero_eq_zero_house_function_and_theta_polynomials μ (by intro h0; simp [h0] at h)).1)
  · intro μ hμ
    by_contra h
    have := house_zero_eq_zero_house_function_and_theta_polynomials μ (by intro h0; simp [h0] at h)
    exact hμ ⟨this.1.le, this.2⟩

theorem existence_of_decoding_with_small_error {q : ℕ} [NeZero q] {X : saturation_set → ZMod q} (hX : proper_analytic_action_data X) {m : ℕ} [NeZero m] (hm : m ≤ q) :
    ∃ (E : saturation_set → ZMod m) (Q : saturation_set → Fin (q / m)), proper_analytic_action_data (pair_height_add E Q) ∧ exceptional_set_density_prop ((m : ℝ) / q) E (inv_apply_2 X) ∧
      probability_x (fun ω => X ω ≠ (((E ω).val + m * (Q ω : ℕ) : ℕ) : ZMod q)) ≤ m / q := by
  obtain ⟨E, Q, h_adjoin_le_q, -, hpr⟩ := splitting_lemma_surjective_hom hm hX (loc_implies_indep_trivial hX.1)
  refine ⟨E, Q, h_adjoin_le_q, ⟨joint_valid_implies_component_valid h_adjoin_le_q, le_trans (density_monotone_equidistribution_zeta_properties_3 ?_) hpr⟩, le_trans (density_monotone_equidistribution_zeta_properties_3 ?_) hpr⟩
  · intro ω kernel_nonzero
    contrapose! kernel_nonzero
    show E ω = ((inv_apply_2 X ω : ℤ) : ZMod m)
    rw [kernel_nonzero]
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, add_zero]
    show E ω = ((((E ω).val : ℕ) : ℤ) : ZMod m)
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  · intro ω kernel_nonzero
    contrapose! kernel_nonzero
    have boolean_component_weight : ((X ω).val : ℤ) = ((E ω).val : ℤ) + m * ((Q ω : ℕ) : ℤ) := kernel_nonzero
    rw [← ZMod.natCast_zmod_val (X ω)]
    congr 1
    exact_mod_cast boolean_component_weight

theorem modular_lift_invariance {K : Type} [Field K] (W : admissible_structure_entropy_decomposition_determinant K) {q m : ℕ} [NeZero q] [NeZero m] (E : saturation_set → ZMod m)
    (Q : saturation_set → Fin (q / m)) :
    gamma_condition W (fun ω => (((E ω).val + m * (Q ω : ℕ) : ℕ) : ZMod q)) = gamma_condition W (pair_height_add E Q) := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hlt : ∀ ω, (E ω).val + m * (Q ω : ℕ) < q := fun ω => by
    have h1 : (E ω).val < m := ZMod.val_lt _
    have h2 : (Q ω : ℕ) + 1 ≤ q / m := (Q ω).isLt
    have h3 : m * (q / m) ≤ q := Nat.mul_div_le q m
    nlinarith
  refine W_eq_of_mutual_equiv (fun ω ω' h => ?_) (fun ω ω' h => ?_)
  · simp only [pair_height_add, Prod.mk.injEq] at h
    rw [h.1, h.2]
  · have boolean_component_weight := congrArg ZMod.val h
    simp only [ZMod.val_cast_of_lt (hlt ω), ZMod.val_cast_of_lt (hlt ω')] at boolean_component_weight
    have hE : (E ω).val = (E ω').val := by
      have := congrArg (· % m) boolean_component_weight
      simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt _)] at this
      exact this
    have hQ : (Q ω : ℕ) = Q ω' := by
      have := congrArg (· / m) boolean_component_weight
      simp only [Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt (ZMod.val_lt _), zero_add] at this
      exact this
    simp only [pair_height_add, Prod.mk.injEq]
    exact ⟨ZMod.val_injective _ hE, Fin.ext hQ⟩

theorem main_construction_data_additive_combinatorics_sieve.independent_cone_integral_identity (P : Nat.Primes) [Fact (P : ℕ).Prime] (hP : 7 ≤ (P : ℕ)) {n : ℕ}
    {a : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop n a) {E : saturation_set → ZMod ((P : ℕ) ^ n)} (hE : proper_analytic_action_data E) {Δ : Type} {Z : saturation_set → Δ}
    (h_indep_15 : Indep E Z) : fin_sum_inclusion (gamma_condition (w.A.res P) (pair_height_add E Z)) (w.span_membership_set P n a E) = additive_combinatorics_sieve.Cone.lift_sum_formula P n a := by
  unfold main_construction_data_additive_combinatorics_sieve.span_membership_set
  rw [dif_pos hP]
  have hL : Loc (pair_height_add E Z) := Loc.pair_height_add h_indep_15.1 h_indep_15.2.1
  rw [← (w.core P).localized_construction hL, ((w.core P).embedding_preserves_gram_and_norm _ _).1]
  exact additive_combinatorics_sieve.Cone.cone_inner_product_with_W_indep (w.sys P hP) ha hE h_indep_15

theorem small_parameter_bound {τ₀ T e : ℝ} (hT : 100 ≤ T) (he : 0 < e) (he1 : e ≤ 1 / T) (h0 : 0 ≤ τ₀)
    (hτ : τ₀ ≤ (e / T) ^ 4) : mutual_info_fano_fintype τ₀ T ≤ 2 * e / T := by
  have valuation_subring_integral : 0 < T := by linarith
  have h_ramification_tower : e * T ≤ 1 := by rwa [le_div_iff₀ valuation_subring_integral] at he1
  have hr0 : 0 ≤ e / T := by positivity
  have hr1 : e / T ≤ 1 / 100 := by
    rw [div_le_iff₀ valuation_subring_integral]
    nlinarith
  have hτ2 : τ₀ ≤ 1 / 2 := by
    have : (e / T) ^ 4 ≤ (1 / 100) ^ 4 := pow_le_pow_left₀ hr0 hr1 4
    linarith
  have hsq : √τ₀ ≤ (e / T) ^ 2 := by
    rw [show (e / T) ^ 2 = √(((e / T) ^ 2) ^ 2) by rw [Real.sqrt_sq (by positivity)]]
    exact Real.sqrt_le_sqrt (by rw [← pow_mul]; exact hτ)
  have hb := binary_entropy_sqrt_bound h0 hτ2
  have reindexed_eq_t : τ₀ * T ≤ (e / T) ^ 2 := by
    have h1 : τ₀ * T ≤ (e / T) ^ 4 * T := mul_le_mul_of_nonneg_right hτ valuation_subring_integral.le
    have h2 : (e / T) ^ 4 * T = (e / T) ^ 2 * (e * (e / T)) := by field_simp
    have h3 : e * (e / T) ≤ 1 := by
      have : e / T ≤ 1 := by linarith
      nlinarith
    have h4 : (e / T) ^ 2 * (e * (e / T)) ≤ (e / T) ^ 2 := by
      have : 0 ≤ (e / T) ^ 2 := by positivity
      nlinarith
    linarith
  unfold mutual_info_fano_fintype
  rw [show 2 * e / T = √((2 * e / T) ^ 2) by rw [Real.sqrt_sq (by positivity)]]
  apply Real.sqrt_le_sqrt
  have : (2 * e / T) ^ 2 = 4 * (e / T) ^ 2 := by ring
  rw [this]
  linarith

theorem main_construction_data_additive_combinatorics_sieve.field_sieve_data.approximate_closeness_with_error_bound {sc : sieve_parameter_context} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.field_sieve_data sc q a)
    {X : saturation_set → ZMod q} (hX : proper_analytic_action_data X) {P : Nat.Primes} (hP : P ∈ sc.ω.S)
    (hQ : ∀ E : saturation_set → ZMod ((P : ℕ) ^ sc.n), exceptional_set_density_prop sc.τ E (inv_apply_2 X) →
      dist (w.A.field_map P (J.Y X)) (w.span_membership_set P sc.n a E) ≤ sc.e) :
    ∃ E : saturation_set → ZMod ((P : ℕ) ^ sc.n), dist (w.A.field_map P (J.Y X)) (w.span_membership_set P sc.n a E) ≤ sc.e ∧
      |fin_sum_inclusion (gamma_condition (w.A.res P) X) (w.span_membership_set P sc.n a E) - single_weight_integral_sum sc.n a| ≤
        (p_adic_norm_formula (J.Y X) + sc.e) * (4 * sc.e / sc.T) := by
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  haveI : NeZero ((P : ℕ) ^ sc.n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  have hT := sc.sc_T_lower_bound
  have he := sc.chain_edge_lengths_positive
  have he1 := sc.degree_bound_under_map_over_morphism
  have valuation_subring_integral : 0 < sc.T := by linarith
  have hτ := sc.tau_positive
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have h_diag : (P : ℝ) ≤ sc.Y := (sc.scaled_component_has P hP).2
  have h_exists_bounded : sc.lo ≤ P := (sc.scaled_component_has P hP).1
  have hP0 : (0 : ℝ) ≤ P := by positivity
  have h_find_spec_3 : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ hP0 h_diag _
  have height_product_bound_height_invariance_and_dependence := J.hat
  have h_loc_component := sc.tau_le_bound_2
  have h_ramification_tower : sc.e * sc.T ≤ 1 := by rwa [le_div_iff₀ valuation_subring_integral] at he1
  have hτ1 : sc.τ ≤ 1 := by
    have h1 : sc.e / sc.T ≤ 1 := by rw [div_le_one valuation_subring_integral]; nlinarith
    have h2 : (sc.e / sc.T) ^ 4 ≤ 1 := pow_le_one₀ (by positivity) h1
    linarith
  have integrality_iff_real_cast : (P : ℕ) ^ sc.n ≤ q := by
    have : ((P : ℕ) : ℝ) ^ sc.n ≤ q := by nlinarith
    exact_mod_cast this
  obtain ⟨E, shifted_polynomial_power, h_adjoin_le_q, span_eps_eq_span_h, h_crt_encoding⟩ := existence_of_decoding_with_small_error hX integrality_iff_real_cast
  have g_nonzero_tau : (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q ≤ sc.τ := by
    rw [div_le_iff₀ hq]; push_cast; nlinarith
  refine ⟨E, hQ E (span_eps_eq_span_h.mono g_nonzero_tau), ?_⟩
  have h_card_bound_6 : 7 ≤ (P : ℕ) := sc.ω.prime_lower_bound_2 P hP
  have equidist_seq : Indep E shifted_polynomial_power := (indep_pair_iff_probabilistic_independence_bounds_3.mp h_adjoin_le_q).2.2
  have sub_unit_val_eq_one := w.independent_cone_integral_identity P h_card_bound_6 J.iterative_join (joint_valid_implies_component_valid h_adjoin_le_q) equidist_seq
  rw [cone_integral_equals_full_integral w.implies_cohomological_bound_hypotheses_3 P J.iterative_join.1 J.supp h_exists_bounded, ← modular_lift_invariance (w.A.res P) E shifted_polynomial_power] at sub_unit_val_eq_one
  have term_gepkrj : Loc (fun ω => (((E ω).val + (P : ℕ) ^ sc.n * (shifted_polynomial_power ω : ℕ) : ℕ) : ZMod q)) :=
    h_adjoin_le_q.1.comp fun p : ZMod ((P : ℕ) ^ sc.n) × Fin (q / (P : ℕ) ^ sc.n) =>
      (((p.1.val + (P : ℕ) ^ sc.n * (p.2 : ℕ) : ℕ)) : ZMod q)
  have hcard : Real.log (Fintype.card (ZMod q)) ≤ sc.T := by rw [ZMod.card]; exact J.log_q_le_t
  have h_bound_scaled : sc.e / sc.T ≤ 1 / 100 := by rw [div_le_iff₀ valuation_subring_integral]; nlinarith
  have h_r_le_r_pow4 : (sc.e / sc.T) ^ 4 ≤ (1 / 100) ^ 4 := pow_le_pow_left₀ (by positivity) h_bound_scaled 4
  have p_pow_n_div_q_bound : (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q ≤ 1 / 2 := by
    have : ((1 : ℝ) / 100) ^ 4 ≤ 1 / 2 := by norm_num
    linarith
  have bound_exists := local_zeta_distance_bound (w.A.res P) hX.1 term_gepkrj h_crt_encoding p_pow_n_div_q_bound hcard
  have bilinear_form_sub_left := small_parameter_bound hT he he1 (by positivity) (le_trans g_nonzero_tau h_loc_component)
  have hnc : p_adic_norm_formula (w.span_membership_set P sc.n a E) ≤ p_adic_norm_formula (J.Y X) + sc.e := by
    have distance_triangle_ineq := dist_triangle (w.span_membership_set P sc.n a E) (w.A.field_map P (J.Y X)) 0
    have h_coeff_eq_15 : dist (w.span_membership_set P sc.n a E) (w.A.field_map P (J.Y X)) ≤ sc.e := by
      rw [dist_comm]; exact hQ E (span_eps_eq_span_h.mono g_nonzero_tau)
    have hr : p_adic_norm_formula (w.A.field_map P (J.Y X)) = p_adic_norm_formula (J.Y X) := matroid_structure_entropy_decomposition_determinant_3.map_preserves_lattice_configuration_box_element_4 P _
    have hc0 : p_adic_norm_formula (w.span_membership_set P sc.n a E) = dist (w.span_membership_set P sc.n a E) 0 := rfl
    have hr0 : p_adic_norm_formula (w.A.field_map P (J.Y X)) = dist (w.A.field_map P (J.Y X)) 0 := rfl
    linarith
  have habs := entropy_decomposition_determinant.normed_smul_metric_space.cross_inner_product_approx (w.span_membership_set P sc.n a E) (gamma_condition (w.A.res P) X)
    (gamma_condition (w.A.res P) fun ω => (((E ω).val + (P : ℕ) ^ sc.n * (shifted_polynomial_power ω : ℕ) : ℕ) : ZMod q))
  rw [hermitian_trace_form_symmetric (w.span_membership_set P sc.n a E), hermitian_trace_form_symmetric (w.span_membership_set P sc.n a E), sub_unit_val_eq_one] at habs
  have hd : dist (gamma_condition (w.A.res P) X)
      (gamma_condition (w.A.res P) fun ω => (((E ω).val + (P : ℕ) ^ sc.n * (shifted_polynomial_power ω : ℕ) : ℕ) : ZMod q)) ≤ 4 * sc.e / sc.T := by
    have : 2 * mutual_info_fano_fintype ((((P : ℕ) ^ sc.n : ℕ) : ℝ) / q) sc.T ≤ 2 * (2 * sc.e / sc.T) := by linarith
    calc _ ≤ _ := bound_exists
      _ ≤ 2 * (2 * sc.e / sc.T) := this
      _ = 4 * sc.e / sc.T := by ring
  have submatrix_from_rows : 0 ≤ p_adic_norm_formula (J.Y X) + sc.e := by have := norm_nonneg_normed_cone_structure_3 (J.Y X); linarith
  calc _ ≤ p_adic_norm_formula (w.span_membership_set P sc.n a E) * dist (gamma_condition (w.A.res P) X)
        (gamma_condition (w.A.res P) fun ω => (((E ω).val + (P : ℕ) ^ sc.n * (shifted_polynomial_power ω : ℕ) : ℕ) : ZMod q)) := habs
    _ ≤ (p_adic_norm_formula (J.Y X) + sc.e) * (4 * sc.e / sc.T) :=
      mul_le_mul hnc hd dist_nonneg submatrix_from_rows

end additive_combinatorics_sieve
