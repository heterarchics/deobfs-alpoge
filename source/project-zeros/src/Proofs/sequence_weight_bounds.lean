module
public import Proofs.decomposition_strategy_data
public import Proofs.midpoint_closeness
public import Proofs.sieve_domination_bounds
public import Proofs.independence_norm_bounds
public import Proofs.probabilistic_independence_bounds_4
public import Proofs.admissible_density_projection
public import Proofs.inner_product_boxplus_ops

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.pairing_pattern_structure.cross_modular_distance.distance_entropy_approximation.sequence_properties_and_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context}

theorem indep_product_dist_sq {Γ Δ : Type} {X : product_finite_type → Γ} {V : product_finite_type → Δ} (h_sieve_params : Indep X V) {x x' y y' : w.A.M.F}
    (hx : stabilizer_of_coloring X x) (hx0 : x.step_mean = 0) (hx' : stabilizer_of_coloring X x') (h_nonempty_3 : x'.step_mean = 0) (hy : stabilizer_of_coloring V y) (hy' : stabilizer_of_coloring V y') :
    dist (x ⊞₂ y) (x' ⊞₂ y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 := by
  have hF : mutually_independent (fun _ : Unit => X) := by
    refine ⟨fun _ => h_sieve_params.1, fun c => ?_⟩
    simp only [Finset.univ_unique, Finset.prod_singleton]
    congr 1
    funext ω
    exact propext ⟨fun h => h _, fun h u => by cases u; exact h⟩
  have hI : Indep (fun ω (_ : Unit) => X ω) V :=
    h_sieve_params.mono (fun ω ω' e => by simp [e]) (independent_family_measure.indep_self V)
  obtain ⟨-, hd, -, -⟩ := full_fold_box_metric_identities (W := w.A.toadmissible_structure_entropy_decomposition_determinant) hF hI (fun _ => admissible_set_property w.A X)
    (fun _ z hz => ⟨zero_norm_implies_special_property hz.2, hz.1⟩) (x := fun _ => x) (x' := fun _ => x')
    (fun _ => ⟨hx, hx0⟩) (fun _ => ⟨hx', h_nonempty_3⟩) hy hy'
  simpa [span_of_finset_pairwise, inner_product_identities.op_zero_right] using hd

theorem smul_sequence_properties_and_bounds_2 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop n a) (t : ℝ≥0) : decreasing_truncated_sequence_prop n (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hanti, hz⟩ := ha
  refine ⟨fun m => (hm m).const_smul t, ⟨t * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm' => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hB m μ) bot_le
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hanti m μ) bot_le
  · funext μ; simp [hz m hm']

theorem add_sequence_properties_and_bounds_2 {n : ℕ} {a b : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop n a) (hb : decreasing_truncated_sequence_prop n b) : decreasing_truncated_sequence_prop n (a + b) := by
  obtain ⟨am, ⟨A, hA⟩, twisted_section, az⟩ := ha
  obtain ⟨measurable_bounded_implies_integrable_measurable_bounded_integrability, ⟨B, hB⟩, mul_e2_eq_self, fin2_to_int_embedding⟩ := hb
  refine ⟨fun m => (am m).add (measurable_bounded_implies_integrable_measurable_bounded_integrability m), ⟨A + B, fun m μ => add_le_add (hA m μ) (hB m μ)⟩,
    fun m μ => add_le_add (twisted_section m μ) (mul_e2_eq_self m μ), fun m hm => ?_⟩
  simp [az m hm, fin2_to_int_embedding m hm]

theorem smul_sequence_properties_and_bounds_3 {to_onnf_abbrev : Parameters} {a : ℕ → ℝ → ℝ≥0} (h : to_onnf_abbrev.consistent_weighting a) (t : ℝ≥0) : to_onnf_abbrev.consistent_weighting (t • a) := by
  refine ⟨fun m i hi μ hμ μ' hμ' => ?_, fun m μ hμ => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]; rw [h.1 m i hi μ hμ μ' hμ']
  · simp only [Pi.smul_apply, smul_eq_mul]; rw [h.2 m μ hμ, mul_zero]

theorem add_sequence_properties_and_bounds_3 {to_onnf_abbrev : Parameters} {a b : ℕ → ℝ → ℝ≥0} (ha : to_onnf_abbrev.consistent_weighting a) (hb : to_onnf_abbrev.consistent_weighting b) :
    to_onnf_abbrev.consistent_weighting (a + b) := by
  refine ⟨fun m i hi μ hμ μ' hμ' => ?_, fun m μ hμ => ?_⟩
  · simp only [Pi.add_apply]; rw [ha.1 m i hi μ hμ μ' hμ', hb.1 m i hi μ hμ μ' hμ']
  · simp only [Pi.add_apply]; rw [ha.2 m μ hμ, hb.2 m μ hμ, add_zero]

theorem constant_ratio_integral {n : ℕ} {p b : ℕ → ℝ → ℝ≥0} {lam : ℝ≥0}
    (h : ∀ j μ, b j μ ≠ 0 → p j μ = lam) : weighted_integral_sum_additive_combinatorics_sieve n p b = lam * single_weight_integral_sum n b := by
  unfold weighted_integral_sum_additive_combinatorics_sieve single_weight_integral_sum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun μ => ?_)
  have existence_special_eigenvector : (p m μ : ℝ) * b m μ = lam * b m μ := by
    by_cases hb : b m μ = 0
    · simp [hb]
    · rw [h m μ hb]
  show (p m μ : ℝ) * (b m μ : ℝ) / μ = (lam : ℝ) * ((b m μ : ℝ) / μ)
  rw [existence_special_eigenvector, mul_div_assoc]

theorem exists_log_between_powers {q : ℕ} [NeZero q] (hT : zmod_equidistribution_main.sieve_condition sc)
    (sieve_card_bound : sc.T ^ (1 / 2000 : ℝ) + 21 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ))
    (h_q_exists_3 : Real.log q ≤ sc.T ^ (1 / 2000 : ℝ)) :
    ∃ Q : ℕ, 0 < Q ∧ (q : ℝ) * sc.T ^ 10 ≤ Q ∧ sc.T ^ (1 / 2000 : ℝ) ≤ Real.log Q ∧
      Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := by
  have iterated_tower_bounds_2 : (2 : ℝ) ≤ sc.T :=
    le_trans (le_trans (by norm_num : (2 : ℝ) ≤ 10) (le_self_pow₀ (by norm_num) (by norm_num))) hT.1
  have valuation_subring_integral : 0 < sc.T := by linarith
  have integral_valued_implies_bounded_denominator : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have h_e_eq_zero : 0 < Real.exp (sc.T ^ (1 / 2000 : ℝ)) := Real.exp_pos _
  have h_e_le_m : Real.exp (sc.T ^ (1 / 2000 : ℝ)) ≤ max ((q : ℝ) * sc.T ^ 10) (Real.exp (sc.T ^ (1 / 2000 : ℝ))) :=
    le_max_right _ _
  have q_in_span : (q : ℝ) * sc.T ^ 10 ≤ max ((q : ℝ) * sc.T ^ 10) (Real.exp (sc.T ^ (1 / 2000 : ℝ))) :=
    le_max_left _ _
  have h_log_nonneg_16 : Real.log (max ((q : ℝ) * sc.T ^ 10) (Real.exp (sc.T ^ (1 / 2000 : ℝ)))) ≤
      sc.T ^ (1 / 2000 : ℝ) + 10 * Real.log sc.T := by
    have h_log_abs_norm : 0 ≤ Real.log sc.T := Real.log_nonneg (by linarith)
    rcases le_total ((q : ℝ) * sc.T ^ 10) (Real.exp (sc.T ^ (1 / 2000 : ℝ))) with h | h
    · rw [max_eq_right h, Real.log_exp]; linarith
    · rw [max_eq_left h, Real.log_mul (ne_of_gt (by linarith)) (pow_pos valuation_subring_integral 10).ne', Real.log_pow]
      push_cast; linarith
  generalize max ((q : ℝ) * sc.T ^ 10) (Real.exp (sc.T ^ (1 / 2000 : ℝ))) = M at h_e_le_m q_in_span h_log_nonneg_16
  have omega1_relation : 0 < M := lt_of_lt_of_le h_e_eq_zero h_e_le_m
  have m_q_transpose_inv : M ≤ (⌈M⌉₊ : ℝ) := Nat.le_ceil M
  have le_maximal : (⌈M⌉₊ : ℝ) < M + 1 := Nat.ceil_lt_add_one omega1_relation.le
  have h_log_height_nonneg_2 : 0 < (⌈M⌉₊ : ℝ) := lt_of_lt_of_le omega1_relation m_q_transpose_inv
  refine ⟨⌈M⌉₊, by exact_mod_cast h_log_height_nonneg_2, q_in_span.trans m_q_transpose_inv, ?_, ?_⟩
  · calc sc.T ^ (1 / 2000 : ℝ) = Real.log (Real.exp (sc.T ^ (1 / 2000 : ℝ))) := (Real.log_exp _).symm
      _ ≤ Real.log (⌈M⌉₊ : ℝ) := Real.log_le_log h_e_eq_zero (h_e_le_m.trans m_q_transpose_inv)
  · have fourier_parity : 1 ≤ Real.exp (sc.T ^ (1 / 2000 : ℝ)) := Real.one_le_exp (Real.rpow_nonneg valuation_subring_integral.le _)
    have hM1 : 1 ≤ M := fourier_parity.trans h_e_le_m
    have h_log_two_nonneg : Real.log 2 ≤ Real.log sc.T := Real.log_le_log (by norm_num) iterated_tower_bounds_2
    have h_log_abs_norm : 0 ≤ Real.log sc.T := Real.log_nonneg (by linarith)
    have two_dvd_m : (⌈M⌉₊ : ℝ) ≤ 2 * M := by linarith
    calc Real.log (⌈M⌉₊ : ℝ) ≤ Real.log (2 * M) := Real.log_le_log h_log_height_nonneg_2 two_dvd_m
      _ = Real.log 2 + Real.log M := Real.log_mul (by norm_num) omega1_relation.ne'
      _ ≤ sc.T ^ (1 / 2000 : ℝ) + 21 * Real.log sc.T := by linarith
      _ ≤ sc.T ^ (1 / 1000 : ℝ) := sieve_card_bound

theorem ten_over_T_plus_quadratic_bound (hT : zmod_equidistribution_main.sieve_condition sc) :
    10 / sc.T + zmod_equidistribution_main.sieve_decay_power sc 2 ^ 2 / 25 ≤ sc.T ^ (1 / 100 : ℝ) * zmod_equidistribution_main.sieve_decay_power sc 2 := by
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have h32 := spectral_character_approximation.zmod_equidistribution_main.pointwise_domination_bounds.lower_bound_on_pointwise_domination_bounds hT
  have h12 : zmod_equidistribution_main.sieve_decay_power sc 1 ≤ zmod_equidistribution_main.sieve_decay_power sc 2 := by
    unfold zmod_equidistribution_main.sieve_decay_power
    exact Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
  have he0 : 0 ≤ zmod_equidistribution_main.sieve_decay_power sc 2 := by unfold zmod_equidistribution_main.sieve_decay_power; positivity
  have he1 : zmod_equidistribution_main.sieve_decay_power sc 2 ≤ 1 := by
    unfold zmod_equidistribution_main.sieve_decay_power
    exact Real.rpow_le_one_of_one_le_of_nonpos analytic_approx (by norm_num)
  have hr : 1 ≤ sc.T ^ (1 / 100 : ℝ) := Real.one_le_rpow analytic_approx (by norm_num)
  have eval_sum_result : 10 / sc.T ≤ zmod_equidistribution_main.sieve_decay_power sc 2 / 3 := by
    have : 10 / sc.T = (10 / 32) * (32 / sc.T) := by ring
    rw [this]
    nlinarith
  have hsq : zmod_equidistribution_main.sieve_decay_power sc 2 ^ 2 ≤ zmod_equidistribution_main.sieve_decay_power sc 2 := by nlinarith
  nlinarith

end spectral_character_approximation.pairing_pattern_structure.cross_modular_distance.distance_entropy_approximation.sequence_properties_and_bounds

namespace spectral_character_approximation.pairing_pattern_structure.cross_modular_distance.distance_entropy_approximation

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {to_onnf_abbrev : Parameters} {q q' : ℕ} [NeZero q] [NeZero q']
  {p g g' top : ℕ → ℝ → ℝ≥0} {lam : ℝ≥0}

theorem dist_squared_bound_with_error (H : mirror_pair_structure w sc to_onnf_abbrev q q' p g g' top lam)
    {h_height_fn : structure_with_cell_distance_bound w sc q p} {special_elem : structure_with_cell_distance_bound w sc q ((1 - lam) • g')} {h_cell_distance_bound : structure_with_cell_distance_bound w sc q' ((1 - lam) • g)}
    {h_special_elem : structure_with_cell_distance_bound w sc q' ((1 - lam) • g')} {h_special_elements : structure_with_cell_distance_bound w sc q ((1 - lam) • g)}
    (h_rank_bound_2 : zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main h_height_fn) (special_elements : zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main special_elem) (hbound_2 : zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main h_cell_distance_bound) (last_pair : zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main h_special_elem) (h_last_pair : zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main h_special_elements)
    {Z : product_finite_type → ZMod q} {X' : product_finite_type → ZMod q'} (h_subset_4 : uniform_random_variable fun o => (Z o, X' o)) :
    dist (h_height_fn.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂ lam • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X') (special_elem.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂ h_cell_distance_bound.Y X') ^ 2 ≤
      dist (h_height_fn.Y Z ⊞₂ lam • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X') (h_special_elem.Y X' ⊞₂ h_special_elements.Y Z) ^ 2 + sc.T ^ (1 / 100 : ℝ) * zmod_equidistribution_main.sieve_decay_power sc 2 := by
  obtain ⟨h_mem_z, h_det_unit, h_indep_12⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 h_subset_4
  obtain ⟨h_det_is_unit_2, hYX⟩ := Indep.rel_update h_mem_z h_indep_12 (fun x : ZMod q' => Equiv.subRight ((x.val : ℕ) : ZMod q))
  set Y : product_finite_type → ZMod q := fun o => Z o - ((X' o).val : ZMod q) with h_y_def_4
  have proper_analytic_action_27 : uniform_random_variable Y := h_det_is_unit_2
  have h_indep_6 : Indep Y X' := hYX
  have h_agreement := spectral_character_approximation.approximation_data_field_sieve_construction.fix_smul_tower (w := w) lam X' h_det_unit
  have h1 := sequence_properties_and_bounds.indep_product_dist_sq h_indep_6 (h_height_fn.fix _ proper_analytic_action_27) (h_height_fn.mean _ proper_analytic_action_27) (special_elem.fix _ proper_analytic_action_27) (special_elem.mean _ proper_analytic_action_27)
    h_agreement (h_cell_distance_bound.fix X' h_det_unit)
  rw [inner_product_identities.op_commutativity (h_special_elem.Y X') (h_special_elements.Y Z)]
  have h2 := sequence_properties_and_bounds.indep_product_dist_sq h_indep_12 (h_height_fn.fix Z h_mem_z) (h_height_fn.mean Z h_mem_z) (h_special_elements.fix Z h_mem_z) (h_special_elements.mean Z h_mem_z)
    h_agreement (h_special_elem.fix X' h_det_unit)
  rw [h1, h2]
  have e1 : dist (h_height_fn.Y Y) (special_elem.Y Y) ^ 2 = norm_from_origin (h_height_fn.Y Y) ^ 2 + norm_from_origin (special_elem.Y Y) ^ 2 - 2 * inner_product_form (h_height_fn.Y Y) (special_elem.Y Y) := by
    unfold inner_product_form; ring
  have e2 : dist (lam • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X') (h_cell_distance_bound.Y X') ^ 2 = norm_from_origin (lam • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X') ^ 2 +
      norm_from_origin (h_cell_distance_bound.Y X') ^ 2 - 2 * (lam * inner_product_form (h_cell_distance_bound.Y X') (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X')) := by
    rw [inner_product_identities.inner_symm_normed_cone_structure (h_cell_distance_bound.Y X'), ← inner_product_identities.inner_smul_left_nnreal]
    unfold inner_product_form; ring
  have eval_rename_sum_inr_eq_aeval_map : dist (h_height_fn.Y Z) (h_special_elements.Y Z) ^ 2 = norm_from_origin (h_height_fn.Y Z) ^ 2 + norm_from_origin (h_special_elements.Y Z) ^ 2 - 2 * inner_product_form (h_height_fn.Y Z) (h_special_elements.Y Z) := by
    unfold inner_product_form; ring
  have bounded_rational_projection_from_linear_map : dist (lam • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X') (h_special_elem.Y X') ^ 2 = norm_from_origin (lam • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X') ^ 2 +
      norm_from_origin (h_special_elem.Y X') ^ 2 - 2 * (lam * inner_product_form (h_special_elem.Y X') (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X')) := by
    rw [inner_product_identities.inner_symm_normed_cone_structure (h_special_elem.Y X'), ← inner_product_identities.inner_smul_left_nnreal]
    unfold inner_product_form; ring
  rw [e1, e2, eval_rename_sum_inr_eq_aeval_map, bounded_rational_projection_from_linear_map]
  obtain ⟨homogeneous_submodule_as_span, hsg, h_surjective_2, -⟩ := H.iterative_join
  obtain ⟨htp, divisibility_property_for_object, h_divisibility, -⟩ := H.tiles
  have hc' : ∀ j μ, ((1 - lam) • g') j μ ≤ top j μ := fun j μ => by
    simp only [Pi.smul_apply, smul_eq_mul]; exact le_trans le_add_self (H.le_top j μ)
  have hcc : ∀ j μ, ((1 - lam) • g) j μ ≤ ((1 - lam) • g') j μ := fun j μ => by
    simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (H.g_le_b j μ) zero_le
  have existence_special_eigenvector : ∀ j μ, p j μ ≤ top j μ := fun j μ => le_trans le_self_add (H.le_top j μ)
  have hm' : ∀ j μ, ((1 / 2 : ℝ≥0) • (p + (1 - lam) • g')) j μ ≤ top j μ := fun j μ => by
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    exact le_trans (mul_le_of_le_one_left zero_le (by norm_num)) (H.le_top j μ)
  have hm : ∀ j μ, ((1 / 2 : ℝ≥0) • (p + (1 - lam) • g)) j μ ≤ top j μ := fun j μ => by
    have h0 := hcc j μ
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul] at h0 ⊢
    exact le_trans (mul_le_of_le_one_left zero_le (by norm_num))
      (le_trans (add_le_add le_rfl h0) (H.le_top j μ))
  have h_smul_bounds := sequence_properties_and_bounds.smul_sequence_properties_and_bounds_2 h_surjective_2 (1 - lam)
  have group_property_g_holds := sequence_properties_and_bounds.smul_sequence_properties_and_bounds_2 hsg (1 - lam)
  have smul_seq_bound := sequence_properties_and_bounds.smul_sequence_properties_and_bounds_3 h_divisibility (1 - lam)
  have first_component_transcendental := sequence_properties_and_bounds.smul_sequence_properties_and_bounds_3 divisibility_property_for_object (1 - lam)
  obtain ⟨Q, h_log_height_nonneg_2, h_mem_3, hq_bound, h_log_bound_24⟩ := sequence_properties_and_bounds.exists_log_between_powers H.main_hypothesis_implies_conclusion_main_hypothesis_bundle H.beta_T_bounds H.nonzero_label
  haveI : NeZero Q := ⟨h_log_height_nonneg_2.ne'⟩
  obtain ⟨is_isomorphism_data⟩ := (H.theorem_sieve_with_prime_q0 p homogeneous_submodule_as_span htp existence_special_eigenvector).1 Q hq_bound h_log_bound_24
  obtain ⟨congruence_vanishing_with_moment_data⟩ := (H.theorem_sieve_with_prime_q0 _ h_smul_bounds smul_seq_bound hc').1 Q hq_bound h_log_bound_24
  obtain ⟨multiplicative_map_structure⟩ := (H.theorem_sieve_with_prime_q0 _ group_property_g_holds first_component_transcendental (fun j μ => (hcc j μ).trans (hc' j μ))).1 Q hq_bound h_log_bound_24
  have subspace_rank_closure := sequence_properties_and_bounds.smul_sequence_properties_and_bounds_2 (sequence_properties_and_bounds.add_sequence_properties_and_bounds_2 homogeneous_submodule_as_span h_smul_bounds) (1 / 2)
  have tm' := sequence_properties_and_bounds.smul_sequence_properties_and_bounds_3 (sequence_properties_and_bounds.add_sequence_properties_and_bounds_3 htp smul_seq_bound) (1 / 2)
  have char_coeff_map_range := sequence_properties_and_bounds.smul_sequence_properties_and_bounds_2 (sequence_properties_and_bounds.add_sequence_properties_and_bounds_2 homogeneous_submodule_as_span group_property_g_holds) (1 / 2)
  have tm := sequence_properties_and_bounds.smul_sequence_properties_and_bounds_3 (sequence_properties_and_bounds.add_sequence_properties_and_bounds_3 htp first_component_transcendental) (1 / 2)
  obtain ⟨h_strengthened⟩ := (H.theorem_sieve_with_prime_q0 _ subspace_rank_closure tm' hm').1 Q hq_bound h_log_bound_24
  obtain ⟨lie_exp_nilpotent_decomposition⟩ := (H.theorem_sieve_with_prime_q0 _ char_coeff_map_range tm hm).1 Q hq_bound h_log_bound_24
  obtain ⟨h_height_bound_19, h_height_prop⟩ := (H.theorem_sieve_with_prime_q0 _ subspace_rank_closure tm' hm').2.1
  obtain ⟨h_cell_distance_bound_2, h_zeta_pow⟩ := (H.theorem_sieve_with_prime_q0 _ char_coeff_map_range tm hm).2.1
  have h_log_q_bound_4 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := h_log_bound_24
  have c1 := zmod_equidistribution_main.closeness_estimate_midpoint h_mem_3 h_log_q_bound_4 H.main_hypothesis_implies_conclusion_main_hypothesis_bundle is_isomorphism_data congruence_vanishing_with_moment_data h_strengthened h_height_prop h_rank_bound_2 special_elements proper_analytic_action_27
  have c2 := zmod_equidistribution_main.closeness_estimate_midpoint h_mem_3 h_log_q_bound_4 H.main_hypothesis_implies_conclusion_main_hypothesis_bundle is_isomorphism_data multiplicative_map_structure lie_exp_nilpotent_decomposition h_zeta_pow h_rank_bound_2 h_last_pair h_mem_z
  have g1 : weighted_integral_sum_additive_combinatorics_sieve sc.n p ((1 - lam) • g') = lam * single_weight_integral_sum sc.n ((1 - lam) • g') :=
    sequence_properties_and_bounds.constant_ratio_integral fun j μ h => H.intersection_equals_adjoint_range j μ fun h0 => h (by simp [h0])
  have g2 : weighted_integral_sum_additive_combinatorics_sieve sc.n p ((1 - lam) • g) = lam * single_weight_integral_sum sc.n ((1 - lam) • g) :=
    sequence_properties_and_bounds.constant_ratio_integral fun j μ h => H.intersection_equals_adjoint_range j μ fun h0 => h (by
      have hg0 : g j μ = 0 := le_antisymm ((H.g_le_b j μ).trans h0.le) zero_le
      simp [hg0])
  rw [g1] at c1
  rw [g2] at c2
  have n1 := h_rank_bound_2.sq_norm_eq_integral_sq _ proper_analytic_action_27
  have composite_ceil := h_rank_bound_2.sq_norm_eq_integral_sq Z h_mem_z
  have degree_triple := special_elements.sq_norm_eq_integral_sq _ proper_analytic_action_27
  have square_cubic_bound := last_pair.sq_norm_eq_integral_sq X' h_det_unit
  have triple_product_cubic_bound := hbound_2.sq_norm_eq_integral_sq X' h_det_unit
  have product_bound_cubic_analytic_iteration_bounds := h_last_pair.sq_norm_eq_integral_sq Z h_mem_z
  have valuation_subring_integral : 0 < sc.T := lt_of_lt_of_le (by positivity) H.main_hypothesis_implies_conclusion_main_hypothesis_bundle.1
  have h_last_bound_3 : (0 : ℝ) ≤ lam := lam.2
  have l_ne_one : (lam : ℝ) ≤ 1 := by exact_mod_cast H.node_weight_log_bound
  have eval2_homogeneous_scaling_compatible_embedding_lifting : ∀ x y : ℝ, |x - y| ≤ 1 / sc.T → |(lam : ℝ) * x - lam * y| ≤ 1 / sc.T := by
    intro x y h
    rw [← mul_sub, abs_mul, abs_of_nonneg h_last_bound_3]
    calc (lam : ℝ) * |x - y| ≤ 1 * (1 / sc.T) := mul_le_mul l_ne_one h (abs_nonneg _) zero_le_one
      _ = 1 / sc.T := one_mul _
  have p1 := eval2_homogeneous_scaling_compatible_embedding_lifting _ _ (hbound_2.zmod_equidist_cond X' h_det_unit)
  have p2 := eval2_homogeneous_scaling_compatible_embedding_lifting _ _ (last_pair.zmod_equidist_cond X' h_det_unit)
  have hb := sequence_properties_and_bounds.ten_over_T_plus_quadratic_bound H.main_hypothesis_implies_conclusion_main_hypothesis_bundle
  have eval_sum_result : 10 / sc.T = 10 * (1 / sc.T) := by ring
  rw [eval_sum_result] at hb
  rw [abs_le] at n1 composite_ceil degree_triple square_cubic_bound triple_product_cubic_bound product_bound_cubic_analytic_iteration_bounds c1 c2 p1 p2
  linarith [n1.1, n1.2, composite_ceil.1, composite_ceil.2, degree_triple.1, degree_triple.2, square_cubic_bound.1, square_cubic_bound.2, triple_product_cubic_bound.1, triple_product_cubic_bound.2, product_bound_cubic_analytic_iteration_bounds.1, product_bound_cubic_analytic_iteration_bounds.2, c1.1, c1.2, c2.1, c2.2,
    p1.1, p1.2, p2.1, p2.2]

end spectral_character_approximation.pairing_pattern_structure.cross_modular_distance.distance_entropy_approximation
