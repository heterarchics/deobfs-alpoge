module
public import Proofs.sequence_parameter_wrapper
public import Proofs.sequence_bounds_monotone
public import Proofs.cone_sequence_energy
public import Proofs.cone_relation_decomposition
public import Proofs.distance_bounds_modular
public import Proofs.entropy_sparse_bound
public import Proofs.approximation_fixed_point
public import Proofs.sequence_construction_nnreal
public import Proofs.scaled_error_bound_truncation
public import Proofs.outer_measure_properties

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve.zmod_shear_convolutions
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space

variable {p : ℕ} {n : ℕ}

theorem cone_decomposition_zmod_shear_convolutions_2 (hW : prime_interval_and_condition_prop) {t lam e index_type_sum_product : ℝ} {k i₀ : ℕ} {om : ℕ → ℝ → ℝ≥0}
    (h : sequence_construction_and_weighted_identities.hypothesis_bundle_sequence_construction_and_weighted_identities t lam e index_type_sum_product k i₀ n om) (i : ℕ) (μ : ℝ) (hμ : μ ∈ open_interval_one_to_p p) :
    Cone.cone_lower_sequence (sequence_construction_and_weighted_identities.truncated_a_prime t lam e om n) (sequence_construction_and_weighted_identities.truncated_c_prime t lam e om n) i μ =
      (sequence_construction_and_weighted_identities.shifted_by_half_sequence_construction_and_weighted_identities_2 t lam e om n + (1 / 2 : ℝ≥0) • Cone.truncate_at_j (n + 1) 1) i μ := by
  have hμ0 : 0 < μ := by rw [hW.1 p] at hμ; exact lt_trans one_pos hμ.1
  have hy := sequence_construction_and_weighted_identities.holds_sequence_construction_and_weighted_identities h hμ0
  have hn : 1 ≤ n := by
    have h1 := h.h_threshold_8
    have h2 : 0 < 1 / (2 * e) := by have := h.chain_edge_lengths_positive; positivity
    have h3 : (0 : ℝ) ≤ i₀ := Nat.cast_nonneg _
    have : (1 : ℝ) ≤ n := by linarith
    exact_mod_cast this
  apply NNReal.eq
  rcases i with _ | m
  · obtain ⟨-, -, h3, h4⟩ := sequence_construction_and_weighted_identities.pS_and_helpers_equal_reference_quantities h hμ0 0
    simp only [Cone.cone_lower_sequence, Pi.add_apply, Pi.smul_apply, Cone.truncate_at_j, smul_eq_mul, NNReal.coe_add,
      NNReal.coe_mul, h4 (Nat.zero_le _), (h3 hn).2.2.1, (Nat.succ_pos n), ↓reduceIte]
    simp [langlands_T_sequence_bounds.left_endpoint]
  · obtain ⟨-, -, h3, h4⟩ := sequence_construction_and_weighted_identities.pS_and_helpers_equal_reference_quantities h hμ0 (m + 1)
    obtain ⟨-, -, h_g3_fixed, -⟩ := sequence_construction_and_weighted_identities.pS_and_helpers_equal_reference_quantities h hμ0 m
    rcases lt_trichotomy (m + 1) n with hlt | heq | hgt
    · have hm : m < n := by omega
      simp only [Cone.cone_lower_sequence, Pi.add_apply, Pi.smul_apply, Cone.truncate_at_j, smul_eq_mul, NNReal.coe_add,
        NNReal.coe_mul, NNReal.coe_min, NNReal.coe_div, h4 hlt.le, (h_g3_fixed hm).2.2.2.2, (h3 hlt).2.2.1,
        (show m + 1 < n + 1 by omega), ↓reduceIte]
      simp [langlands_T_sequence_bounds.left_endpoint, langlands_T_sequence_bounds.step_mean]
    · have hm : m < n := by omega
      have hx := langlands_T_sequence_bounds.sequence_terminal_value hy
      have hu : sequence_construction_and_weighted_identities.shifted_by_half_sequence_construction_and_weighted_identities_2 t lam e om n (m + 1) μ = 0 := by
        simp [sequence_construction_and_weighted_identities.shifted_by_half_sequence_construction_and_weighted_identities_2, sequence_construction_and_weighted_identities.step_at_integer, hμ0, heq]
      simp only [Cone.cone_lower_sequence, Pi.add_apply, Pi.smul_apply, Cone.truncate_at_j, smul_eq_mul, NNReal.coe_add,
        NNReal.coe_mul, NNReal.coe_min, NNReal.coe_div, h4 heq.le, (h_g3_fixed hm).2.2.2.2, hu,
        (show m + 1 < n + 1 by omega), ↓reduceIte]
      have hx' : langlands_T_sequence_bounds.left_endpoint e (sequence_construction_and_weighted_identities.complement_weight t μ) (sequence_construction_and_weighted_identities.build_lattice_element lam μ) (sequence_construction_and_weighted_identities.cast_om_to_real om μ) n (m + 1) = 1 / 2 := by
        rw [heq]; exact hx
      simp only [langlands_T_sequence_bounds.left_endpoint, langlands_T_sequence_bounds.step_mean] at hx'
      convert hx' using 1 <;> norm_num
    · have ha : sequence_construction_and_weighted_identities.truncated_a_prime t lam e om n (m + 1) μ = 0 := by
        simp [sequence_construction_and_weighted_identities.truncated_a_prime, sequence_construction_and_weighted_identities.step_at_integer, hμ0, show ¬ m + 1 ≤ n by omega]
      have hu : sequence_construction_and_weighted_identities.shifted_by_half_sequence_construction_and_weighted_identities_2 t lam e om n (m + 1) μ = 0 := by
        simp [sequence_construction_and_weighted_identities.shifted_by_half_sequence_construction_and_weighted_identities_2, sequence_construction_and_weighted_identities.step_at_integer, hμ0, show ¬ m + 1 < n by omega]
      simp [Cone.cone_lower_sequence, Cone.truncate_at_j, ha, hu, show ¬ m + 1 < n + 1 by omega]

theorem cone_decomposition_zmod_shear_convolutions_3 (hW : prime_interval_and_condition_prop) {t lam e index_type_sum_product : ℝ} {k i₀ : ℕ} {om : ℕ → ℝ → ℝ≥0}
    (h : sequence_construction_and_weighted_identities.hypothesis_bundle_sequence_construction_and_weighted_identities t lam e index_type_sum_product k i₀ n om) (i : ℕ) (μ : ℝ) (hμ : μ ∈ open_interval_one_to_p p) :
    Cone.cone_upper_sequence (sequence_construction_and_weighted_identities.truncated_a_prime t lam e om n) (sequence_construction_and_weighted_identities.truncated_c_prime t lam e om n) i μ =
      (sequence_construction_and_weighted_identities.shifted_by_half_sequence_construction_and_weighted_identities_3 t lam e om n + (1 / 2 : ℝ≥0) • Cone.truncate_at_j n 1) i μ := by
  have hμ0 : 0 < μ := by rw [hW.1 p] at hμ; exact lt_trans one_pos hμ.1
  apply NNReal.eq
  rcases lt_or_ge i n with hlt | independent_on_Z
  · obtain ⟨-, -, h3, -⟩ := sequence_construction_and_weighted_identities.pS_and_helpers_equal_reference_quantities h hμ0 i
    obtain ⟨-, -, -, h4⟩ := sequence_construction_and_weighted_identities.pS_and_helpers_equal_reference_quantities h hμ0 (i + 1)
    simp only [Cone.cone_upper_sequence, Pi.add_apply, Pi.smul_apply, Cone.truncate_at_j, smul_eq_mul, NNReal.coe_add,
      NNReal.coe_mul, NNReal.coe_max, NNReal.coe_div, h4 (by omega), (h3 hlt).2.2.2.2, (h3 hlt).2.2.2.1,
      hlt, ↓reduceIte]
    simp [langlands_T_sequence_bounds.max_of_equivariance_maps, langlands_T_sequence_bounds.step_mean]
  · have ha : sequence_construction_and_weighted_identities.truncated_a_prime t lam e om n (i + 1) μ = 0 := by
      simp [sequence_construction_and_weighted_identities.truncated_a_prime, sequence_construction_and_weighted_identities.step_at_integer, hμ0, show ¬ i + 1 ≤ n by omega]
    have hc : sequence_construction_and_weighted_identities.truncated_c_prime t lam e om n i μ = 0 := by
      simp [sequence_construction_and_weighted_identities.truncated_c_prime, sequence_construction_and_weighted_identities.step_at_integer, hμ0, show ¬ i < n by omega]
    have hu : sequence_construction_and_weighted_identities.shifted_by_half_sequence_construction_and_weighted_identities_3 t lam e om n i μ = 0 := by
      simp [sequence_construction_and_weighted_identities.shifted_by_half_sequence_construction_and_weighted_identities_3, sequence_construction_and_weighted_identities.step_at_integer, hμ0, show ¬ i < n by omega]
    simp [Cone.cone_upper_sequence, Cone.truncate_at_j, ha, hc, hu, show ¬ i < n by omega]

theorem succ_2 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop n a) : decreasing_truncated_sequence_prop (n + 1) a :=
  ⟨ha.1, ha.2.1, ha.2.2.1, fun m hm => ha.2.2.2 m (by omega)⟩

theorem smul_zmod_shear_convolutions {m : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop m a) (t : ℝ≥0) : decreasing_truncated_sequence_prop m (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hanti, hz⟩ := ha
  refine ⟨fun i => (hm i).const_smul t, ⟨t * B, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]; gcongr; exact hB i μ
  · simp only [Pi.smul_apply, smul_eq_mul]; gcongr; exact hanti i μ
  · simp [hz i hi]

theorem cone_ball {m j : ℕ} (hj : j ≤ m) : decreasing_truncated_sequence_prop m (Cone.truncate_at_j j 1) := by
  refine ⟨fun i => ?_, ⟨1, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
  · simp only [Cone.truncate_at_j]; split_ifs <;> exact measurable_const
  · simp only [Cone.truncate_at_j]; split_ifs <;> simp
  · simp only [Cone.truncate_at_j]; split_ifs with h1 h2 <;> simp; omega
  · simp [Cone.truncate_at_j, show ¬ i < j by omega]

theorem monotone_sandwich (hW : prime_interval_and_condition_prop) {t lam e index_type_sum_product : ℝ} {k i₀ : ℕ} {om : ℕ → ℝ → ℝ≥0}
    (h : sequence_construction_and_weighted_identities.hypothesis_bundle_sequence_construction_and_weighted_identities t lam e index_type_sum_product k i₀ n om) (m : ℕ) (μ : ℝ) (hμ : μ ∈ open_interval_one_to_p p) :
    sequence_construction_and_weighted_identities.shifted_by_half_sequence_construction_and_weighted_identities_3 t lam e om n m μ ≤ sequence_construction_and_weighted_identities.shifted_by_half_sequence_construction_and_weighted_identities_2 t lam e om n m μ ∧
      sequence_construction_and_weighted_identities.shifted_by_half_sequence_construction_and_weighted_identities_2 t lam e om n (m + 1) μ ≤ sequence_construction_and_weighted_identities.shifted_by_half_sequence_construction_and_weighted_identities_3 t lam e om n m μ := by
  have hμ0 : 0 < μ := by rw [hW.1 p] at hμ; exact lt_trans one_pos hμ.1
  have hy := sequence_construction_and_weighted_identities.holds_sequence_construction_and_weighted_identities h hμ0
  rcases lt_or_ge m n with hm | hm
  · obtain ⟨-, -, h3, -⟩ := sequence_construction_and_weighted_identities.pS_and_helpers_equal_reference_quantities h hμ0 m
    have hpi := langlands_T_sequence_bounds.sequence_bounds_and_monotonicity hy m hm
    refine ⟨?_, ?_⟩
    · rw [← NNReal.coe_le_coe, (h3 hm).2.2.1, (h3 hm).2.2.2.1]; linarith [hpi.2.2.1]
    · rcases lt_or_ge (m + 1) n with hm' | hm'
      · obtain ⟨-, -, h_g3_fixed, -⟩ := sequence_construction_and_weighted_identities.pS_and_helpers_equal_reference_quantities h hμ0 (m + 1)
        rw [← NNReal.coe_le_coe, (h_g3_fixed hm').2.2.1, (h3 hm).2.2.2.1]; linarith [hpi.2.2.2]
      · have hu : sequence_construction_and_weighted_identities.shifted_by_half_sequence_construction_and_weighted_identities_2 t lam e om n (m + 1) μ = 0 := by
          simp [sequence_construction_and_weighted_identities.shifted_by_half_sequence_construction_and_weighted_identities_2, sequence_construction_and_weighted_identities.step_at_integer, hμ0, show ¬ m + 1 < n by omega]
        rw [hu]; simp
  · have hu : ∀ j, n ≤ j → sequence_construction_and_weighted_identities.shifted_by_half_sequence_construction_and_weighted_identities_2 t lam e om n j μ = 0 := fun j hj => by
      simp [sequence_construction_and_weighted_identities.shifted_by_half_sequence_construction_and_weighted_identities_2, sequence_construction_and_weighted_identities.step_at_integer, hμ0, show ¬ j < n by omega]
    have boolean_component_weight : sequence_construction_and_weighted_identities.shifted_by_half_sequence_construction_and_weighted_identities_3 t lam e om n m μ = 0 := by
      simp [sequence_construction_and_weighted_identities.shifted_by_half_sequence_construction_and_weighted_identities_3, sequence_construction_and_weighted_identities.step_at_integer, hμ0, show ¬ m < n by omega]
    rw [hu m hm, hu (m + 1) (by omega), boolean_component_weight]; exact ⟨le_rfl, le_rfl⟩

theorem mid_eq_half_minkowski [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} (x y : W.M.F) : katet_metric_space.mid x y = (1 / 2 : ℝ≥0) • (x ⊞₂ y) := by
  simp only [box, smul_smul]
  norm_num

open sequence_construction_and_weighted_identities in
theorem mid_decomposition_with_cotorsor [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D) (hW : prime_interval_and_condition_prop) {t lam e index_type_sum_product : ℝ}
    {k i₀ : ℕ} {om : ℕ → ℝ → ℝ≥0} (h : hypothesis_bundle_sequence_construction_and_weighted_identities t lam e index_type_sum_product k i₀ n om) {v : ℤ} {convolution_arg_2 convolution_arg : product_finite_type → ZMod (p ^ n)}
    (h_box_reduction : uniform_random_variable (shifted_pair convolution_arg_2 convolution_arg)) {ρ : Type} [Fintype ρ] [DecidableEq ρ] {E₁ E₂ : product_finite_type → ZMod (p ^ (n + 1))}
    {R R' : product_finite_type → ρ} (hu : uniform_random_variable fun o => (E₁ o, E₂ o, R o, R' o))
    (lift_congruence : ∀ o, (((E₁ o).val : ℕ) : ZMod (p ^ n)) = convolution_arg_2 o + (v : ZMod (p ^ n)) * convolution_arg o)
    (val_eq_mod : ∀ o, (((E₂ o).val : ℕ) : ZMod (p ^ n)) = convolution_arg o) :
    katet_metric_space.mid ((mollifier_function_construction S (n + 1) (truncated_a_prime t lam e om n) E₁ ⊞₂ mollifier_function_construction S (n + 1) (truncated_c_prime t lam e om n) E₂) ⊞₂ kernel_quotient_path_construction W R)
        ((mollifier_function_construction S (n + 1) (truncated_a_prime t lam e om n) (fun o => E₁ o + (p : ZMod (p ^ (n + 1))) * E₂ o) ⊞₂
          mollifier_function_construction S (n + 1) (truncated_c_prime t lam e om n) E₂) ⊞₂ kernel_quotient_path_construction W R') =
      Cone.cone_construction_cone_evaluation_decomposition_2 S n (shifted_by_half_sequence_construction_and_weighted_identities_2 t lam e om n) (shifted_by_half_sequence_construction_and_weighted_identities_3 t lam e om n) convolution_arg_2 convolution_arg ((v : ZMod p) : OnePoint (ZMod p)) ⊞₂
        (1 / 2 : ℝ≥0) • kernel_quotient_path_construction W (fun o => (E₁ o, convolution_arg o, R o, R' o)) := by
  classical
  obtain ⟨hX, hY, hc, ha⟩ := for_shifted_and_truncated h
  have hn : n ≠ 0 := by
    have h1 := h.h_threshold_8
    have h2 : 0 < 1 / (2 * e) := by have := h.chain_edge_lengths_positive; positivity
    have h3 : (0 : ℝ) ≤ i₀ := Nat.cast_nonneg _
    have : (1 : ℝ) ≤ n := by linarith
    have : 1 ≤ n := by exact_mod_cast this
    omega
  have eta_in_interval : uniform_random_variable (shifted_pair E₁ (shifted_pair E₂ (shifted_pair R R'))) := hu
  obtain ⟨h_approx_condition, h_prod_bound, hi1⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 eta_in_interval
  obtain ⟨h_prob_indep_bound_5, h_matrix_eq, norm_inv_two_i_complex_le_one⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 h_prod_bound
  obtain ⟨hR, hR', map_inv_three⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 h_matrix_eq
  have shifted_action_data : uniform_random_variable (shifted_pair (shifted_pair E₁ E₂) (shifted_pair R R')) := by
    have := eta_in_interval.comp (equiv_is_valid (Equiv.prodAssoc _ _ _).symm)
    convert this using 1
    funext ω; rfl
  obtain ⟨h_decomposition_8, -, h_indep_pair_8⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 shifted_action_data
  have hi12 : Indep E₁ E₂ := (indep_pair_iff_probabilistic_independence_bounds_3.1 h_decomposition_8).2.2
  obtain ⟨h_shift_bound_5, h_sieve_shift_result⟩ := sieve_projection_bounds.shift (f := fun o => (p : ZMod (p ^ (n + 1))) * E₂ o) h_approx_condition hi12
    (fun ω ω' hω => by simp only [hω])
  have hF : uniform_random_variable fun ω (α : Fin 2) => (![E₁, E₂] α) ω := by
    have := h_decomposition_8.comp (equiv_is_valid (finTwoArrowEquiv (ZMod (p ^ (n + 1)))).symm)
    convert this using 1
    funext ω α
    fin_cases α <;> rfl
  obtain ⟨ℒ, convex_set_exists, hmem, hN, -⟩ := S.existence_orthogonal_cone_family (E := ![E₁, E₂]) hF
  have h_measurable_pair_4 : measurable_wrt (fun ω (α : Fin 2) => (![E₁, E₂] α) ω) (shifted_pair E₁ E₂) := by
    intro ω ω' hω
    simp only [shifted_pair, Prod.mk.injEq] at hω
    funext α
    fin_cases α <;> simp [hω.1, hω.2]
  have h_intro_8 : ∀ x ∈ ℒ, is_nonpositive_on_special_set x ∧ stabilizer_of_coloring (shifted_pair E₁ E₂) x := fun x hx => ⟨(hN x hx).1, (hN x hx).2.mono h_measurable_pair_4⟩
  have m1 : ∀ s, decreasing_truncated_sequence_prop (n + 1) s → mollifier_function_construction S (n + 1) s E₁ ∈ ℒ := fun s hs => hmem 0 _ (Cone.cone_construction_forms_cone S hs)
  have double_poly_map : ∀ s, decreasing_truncated_sequence_prop (n + 1) s → mollifier_function_construction S (n + 1) s E₂ ∈ ℒ := fun s hs => hmem 1 _ (Cone.cone_construction_forms_cone S hs)
  have hf1 : measurable_wrt E₁ (shifted_pair E₁ E₂) := fun ω ω' hω => (Prod.mk.injEq _ _ _ _ ▸ hω).1
  have hf2 : measurable_wrt E₂ (shifted_pair E₁ E₂) := fun ω ω' hω => (Prod.mk.injEq _ _ _ _ ▸ hω).2
  have hfp : measurable_wrt (fun o => E₁ o + (p : ZMod (p ^ (n + 1))) * E₂ o) (shifted_pair E₁ E₂) :=
    fun ω ω' hω => by
      simp only [shifted_pair, Prod.mk.injEq] at hω
      simp only [hω.1, hω.2]
  have hfR : measurable_wrt R (shifted_pair R R') := fun ω ω' hω => (Prod.mk.injEq _ _ _ _ ▸ hω).1
  have valuation_subring_closure_3 : measurable_wrt R' (shifted_pair R R') := fun ω ω' hω => (Prod.mk.injEq _ _ _ _ ▸ hω).2
  have hc1 := succ_2 hc
  have hX1 := succ_2 hX
  have h_r_bound_le_qy := succ_2 hY
  have hB1 : decreasing_truncated_sequence_prop (n + 1) (Cone.truncate_at_j (n + 1) 1) :=
    cone_ball le_rfl
  have etale_lifting_3 : decreasing_truncated_sequence_prop (n + 1) (Cone.truncate_at_j n 1) :=
    cone_ball n.le_succ
  set a := truncated_a_prime t lam e om n with a_norm_sq
  set c := truncated_c_prime t lam e om n with h_c_def
  set product_finite_def : product_finite_type → ZMod (p ^ (n + 1)) := fun o => E₁ o + (p : ZMod (p ^ (n + 1))) * E₂ o with h_def_product
  set A := mollifier_function_construction S (n + 1) a E₁ with set_a_def
  set C := mollifier_function_construction S (n + 1) c E₂ with h_c_def_2
  set A' := mollifier_function_construction S (n + 1) a product_finite_def with h_adjoin_def
  have bound_q_P := (S.cone_nonempty_and_members_in_E h_approx_condition).2 _ (Cone.cone_construction_forms_cone S (E := E₁) ha)
  have gap_expression := (S.cone_nonempty_and_members_in_E h_prob_indep_bound_5).2 _ (Cone.cone_construction_forms_cone S (E := E₂) hc1)
  have is_nodal_root := (S.cone_nonempty_and_members_in_E h_shift_bound_5).2 _ (Cone.cone_construction_forms_cone S (E := product_finite_def) ha)
  have cone_module_eq := Cone.cone_midpoint_identity_cone_evaluation_decomposition_2 S ha hc h_decomposition_8 1 1
  have h_approx_cond_14 : (fun ω => ((1 : (ZMod (p ^ (n + 1)))ˣ) : ZMod (p ^ (n + 1))) * E₁ ω +
      (p : ZMod (p ^ (n + 1))) * ((1 : (ZMod (p ^ (n + 1)))ˣ) : ZMod (p ^ (n + 1))) * E₂ ω) = product_finite_def := by
    funext ω; simp [h_def_product]
  rw [h_approx_cond_14] at cone_module_eq
  set X := A ⊞₂ C with hx_def
  set X' := A' ⊞₂ C with x'_def
  have shift_span_pair_third : mollifier_function_construction S (n + 1) (Cone.cone_lower_sequence a c) E₁ =
      mollifier_function_construction S (n + 1) (shifted_by_half_sequence_construction_and_weighted_identities_2 t lam e om n) E₁ ⊞₂ (1 / 2 : ℝ≥0) • mollifier_function_construction S (n + 1) (Cone.truncate_at_j (n + 1) 1) E₁ := by
    rw [Cone.cone_eq_of_coefficients_agree S (fun i μ hμ => cone_decomposition_zmod_shear_convolutions_2 hW h i μ hμ), Cone.cone_construction_additive S hX1 (smul_zmod_shear_convolutions hB1 _) h_approx_condition,
      Cone.cone_construction_smul S hB1 _ h_approx_condition]
  have h_transpose_commute : mollifier_function_construction S (n + 1) (Cone.cone_upper_sequence a c) E₂ =
      mollifier_function_construction S (n + 1) (shifted_by_half_sequence_construction_and_weighted_identities_3 t lam e om n) E₂ ⊞₂ (1 / 2 : ℝ≥0) • mollifier_function_construction S (n + 1) (Cone.truncate_at_j n 1) E₂ := by
    rw [Cone.cone_eq_of_coefficients_agree S (fun i μ hμ => cone_decomposition_zmod_shear_convolutions_3 hW h i μ hμ), Cone.cone_construction_additive S h_r_bound_le_qy (smul_zmod_shear_convolutions etale_lifting_3 _) h_prob_indep_bound_5,
      Cone.cone_construction_smul S etale_lifting_3 _ h_prob_indep_bound_5]
  set compose_polynomial_with_arg := mollifier_function_construction S (n + 1) (shifted_by_half_sequence_construction_and_weighted_identities_2 t lam e om n) E₁ with h_compose
  set forcing_index_type := mollifier_function_construction S (n + 1) (shifted_by_half_sequence_construction_and_weighted_identities_3 t lam e om n) E₂ with h_forcing_index
  set B₁ := mollifier_function_construction S (n + 1) (Cone.truncate_at_j (n + 1) 1) E₁ with h_b_one_def
  set B₂ := mollifier_function_construction S (n + 1) (Cone.truncate_at_j n 1) E₂ with h_b_def
  have m1_applied := m1 _ hX1
  have h_double_poly_map := double_poly_map _ h_r_bound_le_qy
  have h_smul_3 := convex_set_exists.smul (1 / 2) _ (m1 _ hB1)
  have h_smul_2 := convex_set_exists.smul (1 / 2) _ (double_poly_map _ etale_lifting_3)
  have compose_poly_in_set : (compose_polynomial_with_arg ⊞₂ (1 / 2 : ℝ≥0) • B₁) ⊞₂ (forcing_index_type ⊞₂ (1 / 2 : ℝ≥0) • B₂) ∈ ℒ :=
    convex_set_exists.box _ (convex_set_exists.box _ m1_applied _ h_smul_3) _ (convex_set_exists.box _ h_double_poly_map _ h_smul_2)
  have invariant_element_in_range : stabilizer_of_coloring (shifted_pair R R') (kernel_quotient_path_construction W R) := (W_Z_satisfies_predicate hR.1).mono hfR
  have stabilizer_mono : stabilizer_of_coloring (shifted_pair R R') (kernel_quotient_path_construction W R') := (W_Z_satisfies_predicate hR'.1).mono valuation_subring_closure_3
  have config_range_nonempty := fun {Γ : Type} (Z : product_finite_type → Γ) => (fixed_set_of_cocycle_nonempty_closed (X := W.M.F) Z).1
  have w_field_2 : is_nonpositive_on_special_set X := (indep_box_projection_eq hi12 bound_q_P.1 bound_q_P.2 gap_expression.2).2 gap_expression.1
  have norm_continuous_comp : is_nonpositive_on_special_set X' := (indep_box_projection_eq h_sieve_shift_result is_nodal_root.1 is_nodal_root.2 gap_expression.2).2 gap_expression.1
  have var_in_poly_filtration : stabilizer_of_coloring (shifted_pair E₁ E₂) X := (config_range_nonempty _).box _ (bound_q_P.2.mono hf1) _ (gap_expression.2.mono hf2)
  have h_stabilizer_33 : stabilizer_of_coloring (shifted_pair E₁ E₂) X' := (config_range_nonempty _).box _ (is_nodal_root.2.mono hfp) _ (gap_expression.2.mono hf2)
  have nonpositive_on_special_set_3 : is_nonpositive_on_special_set (X ⊞₂ X') := by
    have e2 : X ⊞₂ X' = (2 : ℝ≥0) • katet_metric_space.mid X X' := rfl
    rw [e2, cone_module_eq, shift_span_pair_third, h_transpose_commute]
    exact (hN _ compose_poly_in_set).1.smul 2
  have graded_eigenvector_fixed := (pythagorean_indep_families h_indep_pair_8 w_field_2 norm_continuous_comp nonpositive_on_special_set_3 var_in_poly_filtration h_stabilizer_33 invariant_element_in_range stabilizer_mono).2.2
  have hL : katet_metric_space.mid ((mollifier_function_construction S (n + 1) (truncated_a_prime t lam e om n) E₁ ⊞₂ mollifier_function_construction S (n + 1) (truncated_c_prime t lam e om n) E₂) ⊞₂ kernel_quotient_path_construction W R)
      ((mollifier_function_construction S (n + 1) (truncated_a_prime t lam e om n) (fun o => E₁ o + (p : ZMod (p ^ (n + 1))) * E₂ o) ⊞₂
        mollifier_function_construction S (n + 1) (truncated_c_prime t lam e om n) E₂) ⊞₂ kernel_quotient_path_construction W R') =
      ((compose_polynomial_with_arg ⊞₂ (1 / 2 : ℝ≥0) • B₁) ⊞₂ (forcing_index_type ⊞₂ (1 / 2 : ℝ≥0) • B₂)) ⊞₂
        ((1 / 2 : ℝ≥0) • kernel_quotient_path_construction W R ⊞₂ (1 / 2 : ℝ≥0) • kernel_quotient_path_construction W R') := by
    show katet_metric_space.mid (X ⊞₂ kernel_quotient_path_construction W R) (X' ⊞₂ kernel_quotient_path_construction W R') = _
    rw [mid_eq_half_minkowski, graded_eigenvector_fixed, smul_dist_add, ← mid_eq_half_minkowski, cone_module_eq, shift_span_pair_third, h_transpose_commute, smul_dist_add]
  have h_fderiv_dot : residual_map p n ∘ E₁ = fun o => convolution_arg_2 o + (v : ZMod (p ^ n)) * convolution_arg o := funext lift_congruence
  have submodule_transfer_eq : residual_map p n ∘ E₂ = convolution_arg := funext val_eq_mod
  have transfer_map_id : residual_map p (n + 1) ∘ E₁ = E₁ := by funext o; simp [residual_map]
  have h_mollifier_eq : mollifier_function_construction S n (shifted_by_half_sequence_construction_and_weighted_identities_2 t lam e om n) (fun o => convolution_arg_2 o + (v : ZMod (p ^ n)) * convolution_arg o) = compose_polynomial_with_arg := by
    rw [← h_fderiv_dot, h_compose, (Cone.cone_level_compatibility S hX n.le_succ h_approx_condition).2]
  have h_mollifier_eq_index : mollifier_function_construction S n (shifted_by_half_sequence_construction_and_weighted_identities_3 t lam e om n) convolution_arg = forcing_index_type := by
    rw [← submodule_transfer_eq, h_forcing_index, (Cone.cone_level_compatibility S hY n.le_succ h_prob_indep_bound_5).2]
  have fourier_parity_2 : kernel_quotient_path_construction W E₁ = B₁ := by rw [h_b_one_def, Cone.cone_constant_one_identity S hW le_rfl h_approx_condition, transfer_map_id]
  have h_kernel_quotient_eq_4 : kernel_quotient_path_construction W convolution_arg = B₂ := by rw [h_b_def, Cone.cone_constant_one_identity S hW n.le_succ h_prob_indep_bound_5, submodule_transfer_eq]
  have hframe : Cone.cone_relation convolution_arg_2 convolution_arg ((v : ZMod p) : OnePoint (ZMod p))
      (fun o => convolution_arg_2 o + (v : ZMod (p ^ n)) * convolution_arg o) convolution_arg := by
    refine ⟨!![1, (v : ZMod (p ^ n)); 0, 1], by simp, ?_, ?_, 1, fun ω => ?_⟩
    · funext ω; simp [integral_step_def, Fin.sum_univ_two]
    · funext ω; simp [integral_step_def, Fin.sum_univ_two]
    · have hd : p ∣ p ^ n := dvd_pow_self p hn
      simp only [tensor_decomposition_constrained, pow_zero, Nat.div_one]
      simp only [one_point_linear_combo, Units.val_one, one_mul]
      rw [← ZMod.cast_eq_val, ← ZMod.cast_eq_val, ZMod.cast_add hd, ZMod.cast_add hd, ZMod.cast_mul hd,
        ZMod.cast_mul hd, ZMod.cast_intCast hd, ZMod.cast_natCast hd, ZMod.natCast_zmod_val]
  have has_deriv_at_smul_single : Cone.cone_construction_cone_evaluation_decomposition_2 S n (shifted_by_half_sequence_construction_and_weighted_identities_2 t lam e om n) (shifted_by_half_sequence_construction_and_weighted_identities_3 t lam e om n) convolution_arg_2 convolution_arg ((v : ZMod p) : OnePoint (ZMod p)) =
      compose_polynomial_with_arg ⊞₂ forcing_index_type := by
    rw [Cone.cone_decomposition_additive S hX hY (fun m μ hμ => monotone_sandwich hW h m μ hμ) h_box_reduction hframe, h_mollifier_eq, h_mollifier_eq_index]
  have h_meas_wrt : measurable_wrt (shifted_pair convolution_arg (shifted_pair R R')) (shifted_pair E₂ (shifted_pair R R')) := fun ω ω' hω => by
    simp only [shifted_pair, Prod.mk.injEq] at hω ⊢
    refine ⟨?_, hω.2⟩
    rw [← val_eq_mod, ← val_eq_mod, hω.1]
  have h_compat : Indep E₁ (shifted_pair convolution_arg (shifted_pair R R')) := hi1.mono (fun ω ω' h => h) h_meas_wrt
  have teichmuller_le_b : Indep convolution_arg (shifted_pair R R') :=
    norm_inv_two_i_complex_le_one.mono (fun ω ω' hω => by rw [← val_eq_mod, ← val_eq_mod, hω]) (fun ω ω' h => h)
  have coord_projection_conv : kernel_quotient_path_construction W (fun o => (E₁ o, convolution_arg o, R o, R' o)) = B₁ ⊞₂ (B₂ ⊞₂ (kernel_quotient_path_construction W R ⊞₂ kernel_quotient_path_construction W R')) := by
    rw [show (fun o => (E₁ o, convolution_arg o, R o, R' o)) = shifted_pair E₁ (shifted_pair convolution_arg (shifted_pair R R')) from rfl,
      (indep_pair_map_add_and_orthogonal h_compat).1, (indep_pair_map_add_and_orthogonal teichmuller_le_b).1, (indep_pair_map_add_and_orthogonal map_inv_three).1, fourier_parity_2, h_kernel_quotient_eq_4]
  have h_stabilizer_fixed_point_4 : stabilizer_of_coloring E₁ ((1 / 2 : ℝ≥0) • B₁) :=
    (config_range_nonempty _).smul _ _ ((S.cone_nonempty_and_members_in_E h_approx_condition).2 _ (Cone.cone_construction_forms_cone S (E := E₁) hB1)).2
  have stabilizer_fixed_3 : stabilizer_of_coloring (shifted_pair E₂ (shifted_pair R R')) ((1 / 2 : ℝ≥0) • B₂) :=
    ((config_range_nonempty _).smul _ _ ((S.cone_nonempty_and_members_in_E h_prob_indep_bound_5).2 _ (Cone.cone_construction_forms_cone S (E := E₂) etale_lifting_3)).2 : stabilizer_of_coloring E₂ _).mono
      (fun ω ω' hω => (Prod.mk.injEq _ _ _ _ ▸ hω).1)
  set G := (1 / 2 : ℝ≥0) • kernel_quotient_path_construction W R ⊞₂ (1 / 2 : ℝ≥0) • kernel_quotient_path_construction W R' with h_indicator_def
  have h_stabilizer_15 : stabilizer_of_coloring (shifted_pair R R') G := (config_range_nonempty _).box _ ((config_range_nonempty _).smul _ _ invariant_element_in_range) _ ((config_range_nonempty _).smul _ _ stabilizer_mono)
  have h_stabilizer_fixed_pt_7 : stabilizer_of_coloring (shifted_pair E₂ (shifted_pair R R')) G := h_stabilizer_15.mono (fun ω ω' hω => (Prod.mk.injEq _ _ _ _ ▸ hω).2)
  have valuation_compat_expansion := (dist_add_indep_eq hi1 (hN _ h_smul_3).1 h_stabilizer_fixed_point_4 stabilizer_fixed_3 h_stabilizer_fixed_pt_7).2
  have h_computable : (1 / 2 : ℝ≥0) • kernel_quotient_path_construction W (fun o => (E₁ o, convolution_arg o, R o, R' o)) =
      ((1 / 2 : ℝ≥0) • B₁ ⊞₂ (1 / 2 : ℝ≥0) • B₂) ⊞₂ G := by
    rw [coord_projection_conv, smul_dist_add, smul_dist_add, smul_dist_add, valuation_compat_expansion]
  have hcomm := convex_set_exists.swap_additivity m1_applied h_smul_3 h_double_poly_map h_smul_2
  have mU : compose_polynomial_with_arg ⊞₂ forcing_index_type ∈ ℒ := convex_set_exists.box _ m1_applied _ h_double_poly_map
  have range_e_mulvec_iff_fixed : (1 / 2 : ℝ≥0) • B₁ ⊞₂ (1 / 2 : ℝ≥0) • B₂ ∈ ℒ := convex_set_exists.box _ h_smul_3 _ h_smul_2
  have hfin := (pythagorean_indep_families h_indep_pair_8 (h_intro_8 _ mU).1 (h_intro_8 _ range_e_mulvec_iff_fixed).1 (h_intro_8 _ (convex_set_exists.box _ mU _ range_e_mulvec_iff_fixed)).1 (h_intro_8 _ mU).2
    (h_intro_8 _ range_e_mulvec_iff_fixed).2 (config_range_nonempty _).zero h_stabilizer_15).2.2
  rw [op_zero_right, midpoint_zero_left] at hfin
  rw [hL, hcomm, has_deriv_at_smul_single, h_computable, hfin]


end additive_combinatorics_sieve.zmod_shear_convolutions
