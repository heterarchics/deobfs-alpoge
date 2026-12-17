module
public import Proofs.decomposition_strategy_data
public import Proofs.smoothness_distribution_transfer
public import Proofs.gauss_sum_negation_bound
public import Proofs.approximation_transfer_2
public import Proofs.tower_transform_y_functional
public import Proofs.crt_distance_bound
public import Proofs.independent_pairing_ops
public import Proofs.normed_cone_structure
public import Proofs.geodesic_convexity_inequality
public import Proofs.inner_product_boxplus_ops
public import Proofs.convolution_measurable_entropy
public import Proofs.convex_cone_partial_sums
public import Proofs.group_action_independence
public import Proofs.conditional_expectation
public import Proofs.admissible_density_projection
public import Proofs.weighted_integral_cone
public import Proofs.sieve_constant_bounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.pairing_pattern_structure.cross_modular_distance.distance_entropy_approximation

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data

namespace scaling_entropy_modular_bounds

theorem scalar_mul_preserves_bound {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : additive_combinatorics_sieve.decreasing_truncated_sequence_prop n a) (t : ℝ≥0) :
    additive_combinatorics_sieve.decreasing_truncated_sequence_prop n (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hanti, hz⟩ := ha
  refine ⟨fun j => (hm j).const_smul t, ⟨t * B, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hB j μ) (by positivity)
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hanti j μ) (by positivity)
  · funext μ; simp [hz j hj]

theorem scaling_preserves_property_b {to_onnf_abbrev : Parameters} {a : ℕ → ℝ → ℝ≥0} (ha : to_onnf_abbrev.consistent_weighting a) (t : ℝ≥0) :
    to_onnf_abbrev.consistent_weighting (t • a) := by
  refine ⟨fun m i hi μ hμ μ' hμ' => ?_, fun m μ hμ => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]; rw [ha.1 m i hi μ hμ μ' hμ']
  · simp only [Pi.smul_apply, smul_eq_mul]; rw [ha.2 m μ hμ, mul_zero]

theorem log_S_one_lower_bound {T : ℝ} (hT : 100 ≤ T) : 1 ≤ Real.log T := by
  have he : Real.exp 1 ≤ T := le_trans (by linarith [Real.exp_one_lt_d9]) hT
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log T := Real.log_le_log (Real.exp_pos 1) he

theorem exists_large_natural_with_log_bound_scaling_entropy_modular_bounds {T : ℝ} (hT : 100 ≤ T)
    (beta_T_bounds : T ^ (1 / 2000 : ℝ) + 21 * Real.log T ≤ T ^ (1 / 1000 : ℝ)) {q : ℕ} (hq : 0 < q)
    (h_q_exists_3 : Real.log q ≤ T ^ (1 / 2000 : ℝ)) :
    ∃ Q : ℕ, 0 < Q ∧ (q : ℝ) * T ^ 10 ≤ Q ∧ T ^ (1 / 2000 : ℝ) ≤ Real.log Q ∧
      Real.log Q ≤ T ^ (1 / 1000 : ℝ) := by
  have valuation_subring_integral : 0 < T := by linarith
  have hL := log_S_one_lower_bound hT
  set lo : ℝ := T ^ (1 / 2000 : ℝ) with hlo
  have h_lo_nonneg_2 : 0 ≤ lo := Real.rpow_nonneg valuation_subring_integral.le _
  have fourier_parity : 1 ≤ Real.exp lo := Real.one_le_exp h_lo_nonneg_2
  have t_plus_s1_ne : (1 : ℝ) ≤ T ^ 10 := one_le_pow₀ (by linarith)
  have hA1 : 1 ≤ Real.exp lo * T ^ 10 := one_le_mul_of_one_le_of_one_le fourier_parity t_plus_s1_ne
  have hc1 : Real.exp lo * T ^ 10 ≤ (⌈Real.exp lo * T ^ 10⌉₊ : ℝ) := Nat.le_ceil _
  have norm_inv_two_complex_le_one : (⌈Real.exp lo * T ^ 10⌉₊ : ℝ) < Real.exp lo * T ^ 10 + 1 := Nat.ceil_lt_add_one (by positivity)
  have h_log_height_nonneg_2 : (0 : ℝ) < (⌈Real.exp lo * T ^ 10⌉₊ : ℝ) := by linarith
  refine ⟨⌈Real.exp lo * T ^ 10⌉₊, by exact_mod_cast h_log_height_nonneg_2, ?_, ?_, ?_⟩
  · have zero_character_bounded_denominator : (0 : ℝ) < q := by exact_mod_cast hq
    have h_approx_3 : (q : ℝ) ≤ Real.exp lo := by
      calc (q : ℝ) = Real.exp (Real.log q) := (Real.exp_log zero_character_bounded_denominator).symm
        _ ≤ Real.exp lo := Real.exp_le_exp.mpr h_q_exists_3
    exact (mul_le_mul_of_nonneg_right h_approx_3 (by positivity)).trans hc1
  · calc lo = Real.log (Real.exp lo) := (Real.log_exp lo).symm
      _ ≤ Real.log (Real.exp lo * T ^ 10) :=
          Real.log_le_log (Real.exp_pos lo) (le_mul_of_one_le_right (Real.exp_pos lo).le t_plus_s1_ne)
      _ ≤ Real.log (⌈Real.exp lo * T ^ 10⌉₊ : ℝ) := Real.log_le_log (by linarith) hc1
  · have h2_applied : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h_pow_pos_6 : (⌈Real.exp lo * T ^ 10⌉₊ : ℝ) ≤ Real.exp lo * T ^ 10 * Real.exp 1 := by nlinarith
    have height_log_bound : Real.log (Real.exp lo * T   ^ 10 * Real.exp 1) = lo + 10 * Real.log T + 1 := by
      rw [Real.log_mul (by positivity) (Real.exp_pos 1).ne', Real.log_exp,
        Real.log_mul (Real.exp_pos lo).ne'     (by positivity), Real.log_exp, Real.log_pow]
      push_cast
      ring
    have := Real.log_le_log h_log_height_nonneg_2 h_pow_pos_6
    linarith

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context}

theorem entropy_bound_by_T_power (hT : zmod_equidistribution_main.sieve_condition sc) {Q : ℕ} [NeZero Q] {top a : ℕ → ℝ → ℝ≥0}
    (J : w.field_sieve_data sc Q top) (ha : ∀ m, Measurable (a m)) (hle : ∀ m μ, a m μ ≤ top m μ) :
    weighted_integral_sum_additive_combinatorics_sieve sc.n a a ≤ sc.T ^ (1 / 1000 : ℝ) := by
  have h_r_bound_le_qy : 1 ≤ sc.Y := by linarith [sc.Y_lower_bound_seven]
  have h1 : ∀ m μ, a m μ ≤ 1 := fun m μ => (hle m μ).trans (J.le_one m μ)
  have hs : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < sc.Y := fun m μ h => by
    have htop : top m μ ≠ 0 := fun h0 => h (le_antisymm ((hle m μ).trans h0.le) zero_le)
    exact ⟨(J.supp m μ htop).1, lt_of_lt_of_le (J.supp m μ htop).2 sc.lo_bounded_by_Y⟩
  exact (self_bound_by_log ha h1 h_r_bound_le_qy hs).trans hT.2.1

theorem neg_one_minus_zmod_invariant {r : ℕ} (Z : product_finite_type → ZMod r) :
    kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => -1 - Z o) = kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant Z := by
  have hk : Setoid.ker (fun o => -1 - Z o) = Setoid.ker Z :=
    Setoid.ext fun a b => by
      show -1 - Z a = -1 - Z b ↔ Z a = Z b
      constructor
      · intro h
        have h' := congrArg (fun t => -1 - t) h
        simpa using h'
      · intro h
        rw [h]
  unfold kernel_quotient_path_construction
  rw [hk]

theorem moment_six_bounds (hT : zmod_equidistribution_main.sieve_condition sc) :
    200 / sc.T ≤ zmod_equidistribution_main.sieve_decay_power sc 2 ∧ zmod_equidistribution_main.sieve_decay_power sc 2 ≤ 1 ∧
      20 * zmod_equidistribution_main.sieve_decay_power sc 2 * sc.T ^ (1 / 2000 : ℝ) ≤ zmod_equidistribution_main.sieve_decay_power sc 3 ^ 2 := by
  have valuation_subring_integral : 0 < sc.T := lt_of_lt_of_le (by positivity) hT.1
  have hL : 5000 ≤ Real.log sc.T := by
    have eval_sum_result : (1 : ℝ) ≤ Real.log 10 := by
      have := Real.log_le_log (Real.exp_pos 1) (show Real.exp 1 ≤ 10 by linarith [Real.exp_one_lt_d9])
      rwa [Real.log_exp] at this
    calc (5000 : ℝ) ≤ 5000 * Real.log 10 := by nlinarith
      _ = Real.log ((10 : ℝ) ^ 5000) := by rw [Real.log_pow]; norm_num
      _ ≤ Real.log sc.T := Real.log_le_log (by positivity) hT.1
  have e2 : zmod_equidistribution_main.sieve_decay_power sc 2 = Real.exp (Real.log sc.T * (-(1 / 9))) := by
    unfold zmod_equidistribution_main.sieve_decay_power
    rw [Real.rpow_def_of_pos valuation_subring_integral]
    norm_num
  have eval_rename_sum_inr_eq_aeval_map : zmod_equidistribution_main.sieve_decay_power sc 3 = Real.exp (Real.log sc.T * (-(1 / 27))) := by
    unfold zmod_equidistribution_main.sieve_decay_power
    rw [Real.rpow_def_of_pos valuation_subring_integral]
    norm_num
  have e_image_finset : sc.T ^ (1 / 2000 : ℝ) = Real.exp (Real.log sc.T * (1 / 2000)) := Real.rpow_def_of_pos valuation_subring_integral _
  have eT : 200 / sc.T = 200 * Real.exp (-Real.log sc.T) := by
    rw [Real.exp_neg, Real.exp_log valuation_subring_integral]
    ring
  rw [e2, eval_rename_sum_inr_eq_aeval_map, e_image_finset, eT]
  refine ⟨?_, ?_, ?_⟩
  · have h : (200 : ℝ) ≤ Real.exp (Real.log sc.T * (8 / 9)) := by
      have := Real.add_one_le_exp (Real.log sc.T * (8 / 9))
      nlinarith
    calc 200 * Real.exp (-Real.log sc.T) ≤ Real.exp (Real.log sc.T * (8 / 9)) * Real.exp (-Real.log sc.T) :=
          mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
      _ = Real.exp (Real.log sc.T * (-(1 / 9))) := by
          rw [← Real.exp_add]
          congr 1
          ring
  · exact Real.exp_le_one_iff.mpr (by nlinarith)
  · have h : (20 : ℝ) ≤ Real.exp (Real.log sc.T * (1 / 27 - 1 / 2000)) := by
      have := Real.add_one_le_exp (Real.log sc.T * (1 / 27 - 1 / 2000))
      nlinarith
    calc 20 * Real.exp (Real.log sc.T * (-(1 / 9))) * Real.exp (Real.log sc.T * (1 / 2000))
        ≤ Real.exp (Real.log sc.T * (1 / 27 - 1 / 2000)) * Real.exp (Real.log sc.T * (-(1 / 9))) *
            Real.exp (Real.log sc.T * (1 / 2000)) := by gcongr
      _ = Real.exp (Real.log sc.T * (-(1 / 27))) ^ 2 := by
          rw [← Real.exp_add, ← Real.exp_add, sq, ← Real.exp_add]
          congr 1
          ring

end scaling_entropy_modular_bounds

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {to_onnf_abbrev : Parameters} {q q' : ℕ} [NeZero q] [NeZero q']
  {p g g' top : ℕ → ℝ → ℝ≥0} {lam : ℝ≥0}

namespace scaling_entropy_modular_bounds

theorem scaled_g_prime_bounded_by_top (H : mirror_pair_structure w sc to_onnf_abbrev q q' p g g' top lam) :
    ∀ j μ, ((1 - lam) • g') j μ ≤ top j μ := fun j μ => by
  simp only [Pi.smul_apply, smul_eq_mul]
  exact le_trans (le_add_of_nonneg_left (by positivity)) (H.le_top j μ)

theorem scaled_g_bounded_by_top (H : mirror_pair_structure w sc to_onnf_abbrev q q' p g g' top lam) :
    ∀ j μ, ((1 - lam) • g) j μ ≤ top j μ := fun j μ => by
  refine le_trans ?_ (scaled_g_prime_bounded_by_top H j μ)
  simp only [Pi.smul_apply, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (H.g_le_b j μ) (by positivity)

theorem joint_independence_decomposition_scaling_entropy_modular_bounds {Z : product_finite_type → ZMod q} {X' : product_finite_type → ZMod q'} (h_subset_4 : uniform_random_variable fun o => (Z o, X' o)) :
    uniform_random_variable (fun o => Z o - ((X' o).val : ZMod q)) ∧ uniform_random_variable X' ∧
      Indep (fun o => Z o - ((X' o).val : ZMod q)) X' := by
  let e : ZMod q × ZMod q' ≃ ZMod q × ZMod q' :=
    { toFun := fun v => (v.1 - ((v.2.val : ℕ) : ZMod q), v.2)
      invFun := fun v => (v.1 + ((v.2.val : ℕ) : ZMod q), v.2)
      left_inv := fun v => by simp
      right_inv := fun v => by simp }
  have hU : uniform_random_variable fun o => (Z o - ((X' o).val : ZMod q), X' o) :=
    composition_preserves_property_predicate_height_bounds (matrix_word_data.equiv_is_valid e) (fun o => (Z o, X' o)) h_subset_4
  exact ⟨uniform_random_variable.fst_2 (E' := X') hU, uniform_random_variable.snd (E := fun o => Z o - ((X' o).val : ZMod q)) hU, uniform_random_variable.indep_2 hU⟩

theorem orthogonality_of_independent_y {r r' : ℕ} [NeZero r] [NeZero r'] {a b : ℕ → ℝ → ℝ≥0}
    (ζ : structure_with_cell_distance_bound w sc r a) (ζ' : structure_with_cell_distance_bound w sc r' b) {U : product_finite_type → ZMod r} {V : product_finite_type → ZMod r'}
    (hU : uniform_random_variable U) (hV : uniform_random_variable V) (hI : Indep U V) : inner_product_form (ζ.Y U) (ζ'.Y V) = 0 :=
  spectral_character_approximation.zmod_equidistribution_main.cross_modular_distance.independent_random_variables_orthogonal hI (zero_norm_implies_special_property (ζ.mean U hU)) (ζ.fix U hU) (ζ'.fix V hV)

theorem distance_bound_same_modulus {special_elem : structure_with_cell_distance_bound w sc q ((1 - lam) • g')} {h_cell_distance_bound : structure_with_cell_distance_bound w sc q' ((1 - lam) • g)}
    (special_elements : zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main special_elem) (hbound_2 : zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main h_cell_distance_bound)
    {Z : product_finite_type → ZMod q} {X' : product_finite_type → ZMod q'} (h_subset_4 : uniform_random_variable fun o => (Z o, X' o)) :
    dist (special_elem.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂ h_cell_distance_bound.Y X')
        ((2 : ℝ≥0) • special_elem.Y (fun o => Z o - ((X' o).val : ZMod q))) ^ 2 ≤
      weighted_integral_sum_additive_combinatorics_sieve sc.n ((1 - lam) • g') ((1 - lam) • g') + weighted_integral_sum_additive_combinatorics_sieve sc.n ((1 - lam) • g) ((1 - lam) • g) +
        2 / sc.T := by
  obtain ⟨hY, hX', hI⟩ := joint_independence_decomposition_scaling_entropy_modular_bounds h_subset_4
  have h0 := orthogonality_of_independent_y special_elem h_cell_distance_bound hY hX' hI
  have poincare_series_poincare_series_automorphic_2 := (abs_le.mp (special_elements.sq_norm_eq_integral_sq _ hY)).2
  have lie_subalgebra_construction := (abs_le.mp (hbound_2.sq_norm_eq_integral_sq _ hX')).2
  have key : dist (special_elem.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂ h_cell_distance_bound.Y X')
      ((2 : ℝ≥0) • special_elem.Y (fun o => Z o - ((X' o).val : ZMod q))) ^ 2 =
      norm_from_origin (special_elem.Y (fun o => Z o - ((X' o).val : ZMod q))) ^ 2 + norm_from_origin (h_cell_distance_bound.Y X') ^ 2 := by
    rw [dist_sq_expansion_normed_cone_structure, norm_sq_expansion, norm_smul_nnreal, inner_smul_right_normed_cone_structure, inner_symm_normed_cone_structure _ (special_elem.Y _), inner_product_identities.inner_op_left, h0]
    push_cast
    ring
  have pm_identity : 2 / sc.T = 2 * (1 / sc.T) := by ring
  rw [key]
  linarith

theorem distance_bound_cross_modulus (H : mirror_pair_structure w sc to_onnf_abbrev q q' p g g' top lam)
    {special_elem : structure_with_cell_distance_bound w sc q ((1 - lam) • g')} {h_cell_distance_bound : structure_with_cell_distance_bound w sc q' ((1 - lam) • g)}
    {h_special_elements : structure_with_cell_distance_bound w sc q ((1 - lam) • g)} (special_elements : zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main special_elem) (hbound_2 : zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main h_cell_distance_bound) (h_last_pair : zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main h_special_elements)
    {Z : product_finite_type → ZMod q} {X' : product_finite_type → ZMod q'} (h_subset_4 : uniform_random_variable fun o => (Z o, X' o)) :
    dist (special_elem.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂ h_cell_distance_bound.Y X') ((2 : ℝ≥0) • h_special_elements.Y Z) ^ 2 ≤
      weighted_integral_sum_additive_combinatorics_sieve sc.n ((1 - lam) • g') ((1 - lam) • g') + weighted_integral_sum_additive_combinatorics_sieve sc.n ((1 - lam) • g) ((1 - lam) • g) +
        6 / sc.T + 4 * zmod_equidistribution_main.sieve_decay_power sc 2 := by
  obtain ⟨hY, hX', hI⟩ := joint_independence_decomposition_scaling_entropy_modular_bounds h_subset_4
  have one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z := uniform_random_variable.fst_2 (E' := X') h_subset_4
  have h0 := orthogonality_of_independent_y special_elem h_cell_distance_bound hY hX' hI
  have poincare_series_poincare_series_automorphic_2 := (abs_le.mp (special_elements.sq_norm_eq_integral_sq _ hY)).2
  have lie_subalgebra_construction := (abs_le.mp (hbound_2.sq_norm_eq_integral_sq _ hX')).2
  have ny := (abs_le.mp (h_last_pair.sq_norm_eq_integral_sq _ one_point_weighted_sum_probabilistic_independence_bounds)).2
  have hK := entropy_lower_bound_distance_entropy_approximation H special_elements hbound_2 (scalar_mul_preserves_bound H.iterative_join.2.1 _) (scaling_preserves_property_b H.tiles.2.1 _)
    (scaled_g_bounded_by_top H) h_last_pair h_subset_4
  have key : dist (special_elem.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂ h_cell_distance_bound.Y X') ((2 : ℝ≥0) • h_special_elements.Y Z) ^ 2 =
      norm_from_origin (special_elem.Y (fun o => Z o - ((X' o).val : ZMod q))) ^ 2 + norm_from_origin (h_cell_distance_bound.Y X') ^ 2 + 4 * norm_from_origin (h_special_elements.Y Z) ^ 2 -
        4 * inner_product_form (special_elem.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂ h_cell_distance_bound.Y X') (h_special_elements.Y Z) := by
    rw [dist_sq_expansion_normed_cone_structure, norm_sq_expansion, norm_smul_nnreal, inner_smul_right_normed_cone_structure, h0]
    push_cast
    ring
  have pointwise_has_witness : 6 / sc.T = 6 * (1 / sc.T) := by ring
  rw [key]
  linarith

theorem distance_bound_with_torshift (H : mirror_pair_structure w sc to_onnf_abbrev q q' p g g' top lam) {Q : ℕ} [NeZero Q]
    (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q) (pair_second_component : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (J : w.field_sieve_data sc Q ((1 - lam) • g'))
    {special_elem : structure_with_cell_distance_bound w sc q ((1 - lam) • g')} {h_special_elem : structure_with_cell_distance_bound w sc q' ((1 - lam) • g')}
    (special_elements : zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main special_elem) (last_pair : zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main h_special_elem)
    {Z : product_finite_type → ZMod q} {X' : product_finite_type → ZMod q'} (h_subset_4 : uniform_random_variable fun o => (Z o, X' o)) :
    dist (step_indicator_diff_orthogonal_pair_lattice_steps w.A.toadmissible_structure_entropy_decomposition_determinant 1 (special_elem.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂
        (1 : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant Z ⊞₂ (1 : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X')) (h_special_elem.Y X') ≤
      zmod_equidistribution_main.sieve_decay_power sc 2 + (2 / sc.T + 100 * sc.e) := by
  classical
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith [sc.sc_T_lower_bound]
  have hq4 : (q' : ℝ) * sc.T ^ 4 ≤ q :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ analytic_approx (by norm_num)) (by positivity)).trans H.qq
  set P : product_finite_type → ZMod q × ZMod q' := fun o => (Z o, X' o) with hP
  have hloc : Loc P := h_subset_4.1
  obtain ⟨hY, hX', -⟩ := joint_independence_decomposition_scaling_entropy_modular_bounds h_subset_4
  have hI : Indep Z X' := uniform_random_variable.indep_2 h_subset_4
  have h_approx_cond_14 : ∀ V : product_finite_type → ZMod q × ZMod q', uniform_random_variable V →
      uniform_random_variable fun o => (fun v : ZMod q × ZMod q' => v.1 - ((v.2.val : ℕ) : ZMod q)) (V o) :=
    fun V hV => (joint_independence_decomposition_scaling_entropy_modular_bounds (Z := fun o => (V o).1) (X' := fun o => (V o).2) hV).1
  let y : approximation_data_field_sieve_construction w (ZMod q × ZMod q') := special_elem.toapproximation_data_field_sieve_construction.preimage_2 (fun v : ZMod q × ZMod q' => v.1 - ((v.2.val : ℕ) : ZMod q)) h_approx_cond_14
  let y' : approximation_data_field_sieve_construction w (ZMod q × ZMod q') := matrix_word_data.preimage_2 Prod.snd matrix_word_data.prod_snd_is_valid h_special_elem.toapproximation_data_field_sieve_construction
  have hu : exists_coloring_stabilizer_probabilistic_independence_bounds_3 ((perturbed_element_construction 1 Prod.snd (perturbed_element_construction 1 Prod.fst y)).Y P) :=
    stabilizer_of_coloring.coloring_stabilizer_with_local_implies_exists_coloring_stabilizer ((perturbed_element_construction 1 Prod.snd (perturbed_element_construction 1 Prod.fst y)).fix P h_subset_4) hloc
  have hu' : exists_coloring_stabilizer_probabilistic_independence_bounds_3 ((perturbed_element_construction 1 Prod.snd (perturbed_element_construction 1 Prod.fst y')).Y P) :=
    stabilizer_of_coloring.coloring_stabilizer_with_local_implies_exists_coloring_stabilizer ((perturbed_element_construction 1 Prod.snd (perturbed_element_construction 1 Prod.fst y')).fix P h_subset_4) hloc
  have hsplit := transform_Y_invariant_under_indep_decomp (w := w) (1 : ℝ≥0) (φ := Prod.fst) (ψ := Prod.snd)
    (fun a b h => by simpa using h) y' P h_subset_4 hI (x := 0) (x' := h_special_elem.Y X')
    (zero_fixes_every_X _) (h_special_elem.fix X' hX') zero_mean_is_zero (h_special_elem.mean X' hX') (by rw [entropy_decomposition_determinant.normed_smul_metric_space.midpoint_zero_left]; rfl)
  have hR : step_indicator_diff_orthogonal_pair_lattice_steps w.A.toadmissible_structure_entropy_decomposition_determinant 1 (h_special_elem.Y X' ⊞₂ (1 : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant Z ⊞₂
      (1 : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X') = h_special_elem.Y X' := hsplit
  rw [← hR]
  have hneg := dist_negated_y_bound H.main_hypothesis_implies_conclusion_main_hypothesis_bundle hQ pair_second_component J special_elements hY
  let e0 : ZMod q × ZMod q' ≃ ZMod q × ZMod q' :=
    { toFun := fun v => (-1 - v.1, v.2)
      invFun := fun v => (-1 - v.1, v.2)
      left_inv := fun v => by simp
      right_inv := fun v => by simp }
  have h_z_nonneg : uniform_random_variable fun o => (-1 - Z o, X' o) := composition_preserves_property_predicate_height_bounds (matrix_word_data.equiv_is_valid e0) P h_subset_4
  have hc := zmod_equidistribution_main.dist_bound_crt hq4 hQ pair_second_component H.main_hypothesis_implies_conclusion_main_hypothesis_bundle J special_elements last_pair h_z_nonneg
  rw [neg_one_minus_zmod_invariant] at hc
  have h_sum_elim_eq : (fun o => (-1 - Z o) + ((X' o).val : ZMod q)) =
      fun o => -1 - (Z o - ((X' o).val : ZMod q)) := by
    funext o
    ring
  rw [h_sum_elim_eq] at hc
  calc _ ≤ dist (special_elem.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂ (1 : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant Z ⊞₂
          (1 : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X')
        (h_special_elem.Y X' ⊞₂ (1 : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant Z ⊞₂ (1 : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X') :=
        flow_is_contraction hu hu' 1
    _ ≤ dist (special_elem.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂ (1 : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant Z)
        (h_special_elem.Y X' ⊞₂ (1 : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant Z) := weighted_triple_approximation.binary_op_lipschitz_left _ _ _
    _ ≤ dist (special_elem.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂ (1 : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant Z)
          (special_elem.Y (fun o => -1 - (Z o - ((X' o).val : ZMod q))) ⊞₂ (1 : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant Z) +
        dist (special_elem.Y (fun o => -1 - (Z o - ((X' o).val : ZMod q))) ⊞₂ (1 : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant Z)
          (h_special_elem.Y X' ⊞₂ (1 : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant Z) := dist_triangle _ _ _
    _ ≤ (2 / sc.T + 100 * sc.e) + zmod_equidistribution_main.sieve_decay_power sc 2 := by
        refine add_le_add ?_ ?_
        · rw [dist_comm]
          exact (weighted_triple_approximation.binary_op_lipschitz_left _ _ _).trans hneg
        · simpa only [one_smul] using hc
    _ = zmod_equidistribution_main.sieve_decay_power sc 2 + (2 / sc.T + 100 * sc.e) := by ring

end scaling_entropy_modular_bounds

end spectral_character_approximation.pairing_pattern_structure.cross_modular_distance.distance_entropy_approximation
