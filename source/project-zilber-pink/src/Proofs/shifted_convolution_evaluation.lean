module
public import Proofs.zmod_digit_lifting
public import Proofs.smoothed_fourier_bounds
public import Proofs.zmod_convolution_uniformity

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve.Cone additive_combinatorics_sieve.sequence_construction_and_weighted_identities additive_combinatorics_sieve.measurable_bounded_integrals

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (automorphic_data_structure_automorphic_equivariance_bounds : zeta_measure_structure D)

namespace lifting_data_additive_combinatorics_sieve

variable {n : ℕ} {v : ℤ} {convolution_arg_2 convolution_arg : saturation_set → ZMod (p ^ n)} {I₀ : Finset pair_index_type_entropy_decomposition_determinant} {L L' : saturation_set → ℤ} {η : ℝ}

open zmod_convolution_uniformity

omit [W.IsDense] in
private theorem independence_of_evaluation_mod_pn (main_structure_graded_algebra_evaluation_complex : lifting_data_additive_combinatorics_sieve W n v convolution_arg_2 convolution_arg I₀ L L' η) :
    proper_analytic_action_data (fun o => (((main_structure_graded_algebra_evaluation_complex.E₁ o).val : ℕ) : ZMod (p ^ n))) ∧
      Indep (fun o => (((main_structure_graded_algebra_evaluation_complex.E₁ o).val : ℕ) : ZMod (p ^ n)))
        (fun o => (convolution_arg o, zmod_digit_extract p n (main_structure_graded_algebra_evaluation_complex.E₁ o), main_structure_graded_algebra_evaluation_complex.R o, main_structure_graded_algebra_evaluation_complex.R' o)) := by
  have hU : proper_analytic_action_data (pair_height_add main_structure_graded_algebra_evaluation_complex.E₁ fun o => (main_structure_graded_algebra_evaluation_complex.E₂ o, main_structure_graded_algebra_evaluation_complex.R o, main_structure_graded_algebra_evaluation_complex.R' o)) := main_structure_graded_algebra_evaluation_complex.equiv_extension_preserves_injectivity
  obtain ⟨fourier_parity, -, hind⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hU
  have h_lift_preserves_pair : proper_analytic_action_data (pair_height_add (fun o => (((main_structure_graded_algebra_evaluation_complex.E₁ o).val : ℕ) : ZMod (p ^ n))) fun o => zmod_digit_extract p n (main_structure_graded_algebra_evaluation_complex.E₁ o)) :=
    independent_family_measure.equiv_preserves_valid_config fourier_parity (zmod_succ_equiv_prod p n)
  obtain ⟨lead_neq_r, -, monic_root_height_bound⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 h_lift_preserves_pair
  have hY : Indep (fun o => (main_structure_graded_algebra_evaluation_complex.E₂ o, main_structure_graded_algebra_evaluation_complex.R o, main_structure_graded_algebra_evaluation_complex.R' o))
      (pair_height_add (fun o => (((main_structure_graded_algebra_evaluation_complex.E₁ o).val : ℕ) : ZMod (p ^ n))) fun o => zmod_digit_extract p n (main_structure_graded_algebra_evaluation_complex.E₁ o)) :=
    hind.symm.mono (independent_family_measure.Z_independent_of_itself _) fun ω ω' h => by simp [pair_height_add, h]
  have h3 := (Indep.shift_associativity hY monic_root_height_bound).2
  refine ⟨lead_neq_r, h3.mono (independent_family_measure.Z_independent_of_itself _) fun ω ω' h => ?_⟩
  simp only [pair_height_add, Prod.mk.injEq] at h
  obtain ⟨⟨h1, h2, h3⟩, h4⟩ := h
  simp only [Prod.mk.injEq, h2, h3, h4, and_true]
  rw [← main_structure_graded_algebra_evaluation_complex.val_eq_mod ω, ← main_structure_graded_algebra_evaluation_complex.val_eq_mod ω', h1]

private theorem shifted_sum_evaluation (main_structure_graded_algebra_evaluation_complex : lifting_data_additive_combinatorics_sieve W n v convolution_arg_2 convolution_arg I₀ L L' η) {a : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop n a)
    (c : ZMod (p ^ n)) :
    fin_sum_inclusion (gamma_condition W fun o => (main_structure_graded_algebra_evaluation_complex.E₁ o, convolution_arg o, main_structure_graded_algebra_evaluation_complex.R o, main_structure_graded_algebra_evaluation_complex.R' o)) (mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n a fun o => convolution_arg_2 o + c * convolution_arg o) =
      lift_sum_formula p n a := by
  obtain ⟨lead_neq_r, hI⟩ := independence_of_evaluation_mod_pn main_structure_graded_algebra_evaluation_complex
  set Z := fun o => (convolution_arg o, zmod_digit_extract p n (main_structure_graded_algebra_evaluation_complex.E₁ o), main_structure_graded_algebra_evaluation_complex.R o, main_structure_graded_algebra_evaluation_complex.R' o) with one_point_weighted_sum_probabilistic_independence_bounds
  have h_approx_cond_3 := Indep.apply_equiv_x lead_neq_r hI fun z => Equiv.addRight ((c - v) * z.1)
  have hL : (fun ω => (Equiv.addRight ((c - v) * (Z ω).1)) (((main_structure_graded_algebra_evaluation_complex.E₁ ω).val : ℕ) : ZMod (p ^ n))) =
      fun o => convolution_arg_2 o + c * convolution_arg o := by
    funext ω
    simp only [Equiv.coe_addRight, one_point_weighted_sum_probabilistic_independence_bounds, main_structure_graded_algebra_evaluation_complex.lift_congruence ω]
    ring
  rw [hL] at h_approx_cond_3
  have hF : gamma_condition W (fun o => (main_structure_graded_algebra_evaluation_complex.E₁ o, convolution_arg o, main_structure_graded_algebra_evaluation_complex.R o, main_structure_graded_algebra_evaluation_complex.R' o)) =
      gamma_condition W (pair_height_add (fun o => convolution_arg_2 o + c * convolution_arg o) Z) := by
    apply W_eq_of_mutual_equiv
    · intro ω ω' h
      simp only [pair_height_add, one_point_weighted_sum_probabilistic_independence_bounds, Prod.mk.injEq] at h
      obtain ⟨h1, h2, h3, h4, h5⟩ := h
      have e1 : convolution_arg_2 ω = convolution_arg_2 ω' := by rw [h2] at h1; exact add_right_cancel h1
      have e2 : (((main_structure_graded_algebra_evaluation_complex.E₁ ω).val : ℕ) : ZMod (p ^ n)) = (((main_structure_graded_algebra_evaluation_complex.E₁ ω').val : ℕ) : ZMod (p ^ n)) := by
        rw [main_structure_graded_algebra_evaluation_complex.lift_congruence, main_structure_graded_algebra_evaluation_complex.lift_congruence, e1, h2]
      simp only [zmod_lift_injective_zmod_shear_convolutions e2 h3, h2, h4, h5]
    · intro ω ω' h
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, h2, h3, h4⟩ := h
      have e1 : convolution_arg_2 ω = convolution_arg_2 ω' := by
        have a1 := main_structure_graded_algebra_evaluation_complex.lift_congruence ω
        have a2 := main_structure_graded_algebra_evaluation_complex.lift_congruence ω'
        rw [h1, a2, h2] at a1
        exact (add_right_cancel a1).symm
      simp only [pair_height_add, one_point_weighted_sum_probabilistic_independence_bounds, e1, h1, h2, h3, h4]
  rw [hF]
  exact cone_inner_product_with_W_indep automorphic_data_structure_automorphic_equivariance_bounds ha h_approx_cond_3.1 h_approx_cond_3.2

private theorem unshifted_sum_evaluation (main_structure_graded_algebra_evaluation_complex : lifting_data_additive_combinatorics_sieve W n v convolution_arg_2 convolution_arg I₀ L L' η) (h_box_reduction : proper_analytic_action_data (pair_height_add convolution_arg_2 convolution_arg))
    {a : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop n a) :
    fin_sum_inclusion (gamma_condition W fun o => (main_structure_graded_algebra_evaluation_complex.E₁ o, convolution_arg o, main_structure_graded_algebra_evaluation_complex.R o, main_structure_graded_algebra_evaluation_complex.R' o)) (mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n a convolution_arg) = lift_sum_formula p n a := by
  have hU : proper_analytic_action_data (pair_height_add main_structure_graded_algebra_evaluation_complex.E₁ (pair_height_add main_structure_graded_algebra_evaluation_complex.E₂ fun o => (main_structure_graded_algebra_evaluation_complex.R o, main_structure_graded_algebra_evaluation_complex.R' o))) := main_structure_graded_algebra_evaluation_complex.equiv_extension_preserves_injectivity
  obtain ⟨-, hY, hind⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hU
  obtain ⟨-, -, h2⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hY
  have hI : Indep convolution_arg (pair_height_add main_structure_graded_algebra_evaluation_complex.E₁ fun o => (main_structure_graded_algebra_evaluation_complex.R o, main_structure_graded_algebra_evaluation_complex.R' o)) :=
    (Indep.shift_associativity hind h2).2.mono (fun ω ω' h => by rw [← main_structure_graded_algebra_evaluation_complex.val_eq_mod ω, ← main_structure_graded_algebra_evaluation_complex.val_eq_mod ω', h])
      (independent_family_measure.Z_independent_of_itself _)
  have hF : gamma_condition W (fun o => (main_structure_graded_algebra_evaluation_complex.E₁ o, convolution_arg o, main_structure_graded_algebra_evaluation_complex.R o, main_structure_graded_algebra_evaluation_complex.R' o)) =
      gamma_condition W (pair_height_add convolution_arg (pair_height_add main_structure_graded_algebra_evaluation_complex.E₁ fun o => (main_structure_graded_algebra_evaluation_complex.R o, main_structure_graded_algebra_evaluation_complex.R' o))) := by
    apply W_eq_of_mutual_equiv
    · intro ω ω' h
      simp only [pair_height_add, Prod.mk.injEq] at h
      simp only [h]
    · intro ω ω' h
      simp only [Prod.mk.injEq] at h
      simp only [pair_height_add, h]
  rw [hF]
  exact cone_inner_product_with_W_indep automorphic_data_structure_automorphic_equivariance_bounds ha (indep_pair_iff_probabilistic_independence_bounds_3.1 h_box_reduction).2.1 hI

theorem exists_nonzero_scalar_proportionality (main_structure_graded_algebra_evaluation_complex : lifting_data_additive_combinatorics_sieve W n v convolution_arg_2 convolution_arg I₀ L L' η) (hW : prime_interval_and_condition_prop) {t lam e nat_le_mul_class : ℝ} {k i₀ : ℕ}
    {om : ℕ → ℝ → ℝ≥0} (h : hypothesis_bundle_sequence_construction_and_weighted_identities t lam e nat_le_mul_class k i₀ n om) (h_box_reduction : proper_analytic_action_data (pair_height_add convolution_arg_2 convolution_arg)) :
    (mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n (inverse_matrix_is_positive t lam e om n) (fun o => convolution_arg_2 o + (v : ZMod (p ^ n)) * convolution_arg o) ⊞₂
        mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n (recurrence_seq t lam e om n) convolution_arg) ⊞₂ gamma_condition W main_structure_graded_algebra_evaluation_complex.integer_vector = main_structure_graded_algebra_evaluation_complex.x_implies_M automorphic_data_structure_automorphic_equivariance_bounds t lam e om ∧
      (mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n (inverse_matrix_is_positive t lam e om n) (fun o => convolution_arg_2 o + ((v + p : ℤ) : ZMod (p ^ n)) * convolution_arg o) ⊞₂
        mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n (recurrence_seq t lam e om n) convolution_arg) ⊞₂ gamma_condition W main_structure_graded_algebra_evaluation_complex.lifted_pair_second = main_structure_graded_algebra_evaluation_complex.lifted_filter_second automorphic_data_structure_automorphic_equivariance_bounds t lam e om := by
  obtain ⟨-, -, imag_lower_bound, haS⟩ := for_shifted_and_truncated h
  have hpos : ∀ μ ∈ support_interval p, 0 < μ := fun μ hμ => by
    rw [hW.1 p] at hμ
    linarith [hμ.1]
  have hi₀ : i₀ ≤ n := by
    have h1 := h.h_threshold_2
    have h2 : 0 < 1 / (2 * e) := by
      have := h.chain_edge_lengths_positive
      positivity
    have : (i₀ : ℝ) ≤ n := by linarith
    exact_mod_cast this
  have imaginary_part_inequality : ∀ i ≤ n, ∀ μ ∈ support_interval p, 1 ≤ truncated_a_prime t lam e om n i μ := fun i hi μ hμ => by
    have hc := (pS_and_helpers_equal_reference_quantities h (hpos μ hμ) i).2.2.2 hi
    have hy := holds_sequence_construction_and_weighted_identities h (hpos μ hμ)
    have hq := (langlands_T_sequence_bounds.q_p_chain_of_inequalities hy i).1
    have hω := hy.omega_nonneg i
    rw [← NNReal.coe_le_coe, hc, NNReal.coe_one]
    simp only [langlands_T_sequence_bounds.a']
    linarith
  have han : ∀ μ ∈ support_interval p, truncated_a_prime t lam e om n n μ ≤ 1 := fun μ hμ => by
    have hc := (pS_and_helpers_equal_reference_quantities h (hpos μ hμ) n).2.2.2 le_rfl
    have hy := holds_sequence_construction_and_weighted_identities h (hpos μ hμ)
    have hT := (langlands_T_sequence_bounds.T_antitone_and_eventually_zero hy).2 n (Nat.sub_le n 1)
    have hk : langlands_T_sequence_bounds.entropy_bound_function e (property_z_monotone_in_R t μ) (real_to_complex lam μ) (cast_om_to_real om μ) n = 0 := by
      unfold langlands_T_sequence_bounds.entropy_bound_function
      rw [hT]
      split_ifs
      · rfl
      · exact min_eq_left hy.pos_lattice_elem.le
    rw [← NNReal.coe_le_coe, hc, NNReal.coe_one]
    simp only [langlands_T_sequence_bounds.a', langlands_T_sequence_bounds.q, hk, Finset.Ioo_self, Finset.sum_empty, hy.commuting_element_orthogonality n hi₀]
    norm_num
  have h_pow_le_pow_19 : proper_analytic_action_data (pair_height_add main_structure_graded_algebra_evaluation_complex.E₁ (pair_height_add main_structure_graded_algebra_evaluation_complex.E₂ fun o => (main_structure_graded_algebra_evaluation_complex.R o, main_structure_graded_algebra_evaluation_complex.R' o))) := main_structure_graded_algebra_evaluation_complex.equiv_extension_preserves_injectivity
  obtain ⟨fourier_parity, hY, -⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 h_pow_le_pow_19
  obtain ⟨implies_euclidean_plane, -, -⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hY
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  have : NeZero (p ^ (n + 1)) := ⟨pow_ne_zero _ hp0.ne'⟩
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ hp0.ne'⟩
  have hd : p ^ n ∣ p ^ (n + 1) := pow_dvd_pow p (Nat.le_succ n)
  have hcast : ∀ x : ZMod (p ^ (n + 1)), ((x.val : ℕ) : ZMod (p ^ n)) = ZMod.castHom hd (ZMod (p ^ n)) x :=
    fun x => by rw [ZMod.castHom_apply, ZMod.cast_eq_val]
  constructor
  · have hU := uniformity_shift_invariant main_structure_graded_algebra_evaluation_complex.lifted_pairs_measurable.1 (v : ZMod (p ^ n))
    exact convolution_decomposition_zmod automorphic_data_structure_automorphic_equivariance_bounds hW haS imag_lower_bound imaginary_part_inequality han fourier_parity implies_euclidean_plane main_structure_graded_algebra_evaluation_complex.lift_congruence main_structure_graded_algebra_evaluation_complex.val_eq_mod hU
  · have hU := uniformity_shift_invariant main_structure_graded_algebra_evaluation_complex.lifted_pairs_measurable.2 ((v + p : ℤ) : ZMod (p ^ n))
    have h_approx_cond_3 := proper_analytic_action_data.apply_equiv_x h_pow_le_pow_19 fun y => Equiv.addRight ((p : ZMod (p ^ (n + 1))) * y.1)
    have hF : proper_analytic_action_data fun o => main_structure_graded_algebra_evaluation_complex.E₁ o + (p : ZMod (p ^ (n + 1))) * main_structure_graded_algebra_evaluation_complex.E₂ o := by
      have := (indep_pair_iff_probabilistic_independence_bounds_3.1 h_approx_cond_3).1
      simpa only [pair_height_add, Equiv.coe_addRight] using this
    have hr : ∀ o, (((main_structure_graded_algebra_evaluation_complex.E₁ o + (p : ZMod (p ^ (n + 1))) * main_structure_graded_algebra_evaluation_complex.E₂ o).val : ℕ) : ZMod (p ^ n)) =
        convolution_arg_2 o + ((v + p : ℤ) : ZMod (p ^ n)) * convolution_arg o := fun o => by
      rw [hcast, map_add, map_mul, map_natCast, ← hcast, ← hcast, main_structure_graded_algebra_evaluation_complex.lift_congruence, main_structure_graded_algebra_evaluation_complex.val_eq_mod]
      push_cast
      ring
    exact convolution_decomposition_zmod automorphic_data_structure_automorphic_equivariance_bounds hW haS imag_lower_bound imaginary_part_inequality han hF implies_euclidean_plane hr main_structure_graded_algebra_evaluation_complex.val_eq_mod hU


theorem lower_bound_on_convoluted_energy (main_structure_graded_algebra_evaluation_complex : lifting_data_additive_combinatorics_sieve W n v convolution_arg_2 convolution_arg I₀ L L' η) (hW : prime_interval_and_condition_prop) {t lam e nat_le_mul_class : ℝ} {k i₀ : ℕ}
    {om : ℕ → ℝ → ℝ≥0} (h : hypothesis_bundle_sequence_construction_and_weighted_identities t lam e nat_le_mul_class k i₀ n om) (h_box_reduction : proper_analytic_action_data (pair_height_add convolution_arg_2 convolution_arg)) {M : ℝ} (hM : 1 ≤ M)
    (hn : (n : ℝ) ≤ M) (hnp : n * Real.log p ≤ M) (hSM : nat_le_mul_class ≤ M) (hη : 0 ≤ η) (s' : OnePoint (ZMod p)) :
    lift_sum_formula p n (pS t lam e om n) + lift_sum_formula p n (q_sequence t lam e om n) - 6 * η * M ^ 2 ≤
      fin_sum_inclusion (gamma_condition W (coordinate_projection_probabilistic_independence_bounds I₀)) (cone_construction_cone_evaluation_decomposition_2 automorphic_data_structure_automorphic_equivariance_bounds n (pS t lam e om n) (q_sequence t lam e om n) convolution_arg_2 convolution_arg s') := by
  obtain ⟨hpS, q_in_set, -, -⟩ := for_pS_and_helpers h
  set X := fun o => (main_structure_graded_algebra_evaluation_complex.E₁ o, convolution_arg o, main_structure_graded_algebra_evaluation_complex.R o, main_structure_graded_algebra_evaluation_complex.R' o) with hX
  set y := cone_construction_cone_evaluation_decomposition_2 automorphic_data_structure_automorphic_equivariance_bounds n (pS t lam e om n) (q_sequence t lam e om n) convolution_arg_2 convolution_arg s' with hy
  have height_product_bound_height_invariance_and_dependence := additive_pairing (gamma_condition W X) (mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n (pS t lam e om n) (one_point_linear_combo convolution_arg_2 convolution_arg s'))
    (mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n (q_sequence t lam e om n) (one_point_swap_combo convolution_arg_2 convolution_arg s'))
  have hA : fin_sum_inclusion (gamma_condition W X) (mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n (pS t lam e om n) (one_point_linear_combo convolution_arg_2 convolution_arg s')) = lift_sum_formula p n (pS t lam e om n) := by
    rcases s' with _ | s
    · exact unshifted_sum_evaluation automorphic_data_structure_automorphic_equivariance_bounds main_structure_graded_algebra_evaluation_complex h_box_reduction hpS
    · exact shifted_sum_evaluation automorphic_data_structure_automorphic_equivariance_bounds main_structure_graded_algebra_evaluation_complex hpS _
  have hB : fin_sum_inclusion (gamma_condition W X) (mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n (q_sequence t lam e om n) (one_point_swap_combo convolution_arg_2 convolution_arg s')) = lift_sum_formula p n (q_sequence t lam e om n) := by
    rcases s' with _ | s
    · have e0 : convolution_arg_2 = fun o => convolution_arg_2 o + (0 : ZMod (p ^ n)) * convolution_arg o := by
        funext o
        simp
      show fin_sum_inclusion (gamma_condition W X) (mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n (q_sequence t lam e om n) convolution_arg_2) = _
      have h0 := shifted_sum_evaluation automorphic_data_structure_automorphic_equivariance_bounds main_structure_graded_algebra_evaluation_complex q_in_set 0
      rw [← e0] at h0
      exact h0
    · exact unshifted_sum_evaluation automorphic_data_structure_automorphic_equivariance_bounds main_structure_graded_algebra_evaluation_complex h_box_reduction q_in_set
  have h_x_eq_four_y_sq : lift_sum_formula p n (pS t lam e om n) + lift_sum_formula p n (q_sequence t lam e om n) ≤ fin_sum_inclusion (gamma_condition W X) y := by
    rw [← hA, ← hB]
    exact height_product_bound_height_invariance_and_dependence
  have h_vanishing_lift : ∀ i μ, (pS t lam e om n i μ : ℝ) ≤ 4 * M ∧ (q_sequence t lam e om n i μ : ℝ) ≤ 4 * M := fun i μ => by
    have hb := bound_le_self h i μ
    constructor <;> linarith [hb.1, hb.2.1]
  have hny : p_adic_norm_formula y ≤ 6 * M ^ 2 :=
    convolution_smoothed_fourier_bound automorphic_data_structure_automorphic_equivariance_bounds hW hM hn hnp hpS q_in_set (fun i μ => (h_vanishing_lift i μ).1) (fun i μ => (h_vanishing_lift i μ).2)
      (single_update_comb_eq (p := p) h_box_reduction s').1
  have hd : dist (gamma_condition W X) (gamma_condition W (coordinate_projection_probabilistic_independence_bounds I₀)) ≤ η := by
    rw [dist_comm]
    exact main_structure_graded_algebra_evaluation_complex.dist_bound_3
  have hab := cross_inner_product_approx y (gamma_condition W X) (gamma_condition W (coordinate_projection_probabilistic_independence_bounds I₀))
  rw [hermitian_trace_form_symmetric y, hermitian_trace_form_symmetric y] at hab
  have H_product_rule : p_adic_norm_formula y * dist (gamma_condition W X) (gamma_condition W (coordinate_projection_probabilistic_independence_bounds I₀)) ≤ 6 * M ^ 2 * η :=
    mul_le_mul hny hd dist_nonneg (by positivity)
  have := (abs_le.1 hab).2
  linarith [H_product_rule, this, h_x_eq_four_y_sq]

theorem weight_mass_upper_bound (main_structure_graded_algebra_evaluation_complex : lifting_data_additive_combinatorics_sieve W n v convolution_arg_2 convolution_arg I₀ L L' η) :
    p_adic_norm_formula (gamma_condition W main_structure_graded_algebra_evaluation_complex.integer_vector) ≤ p_adic_norm_formula (gamma_condition W (coordinate_projection_probabilistic_independence_bounds I₀)) + η ∧ p_adic_norm_formula (gamma_condition W main_structure_graded_algebra_evaluation_complex.lifted_pair_second) ≤ p_adic_norm_formula (gamma_condition W (coordinate_projection_probabilistic_independence_bounds I₀)) + η := by
  set X : saturation_set → ZMod (p ^ (n + 1)) × ZMod (p ^ n) × main_structure_graded_algebra_evaluation_complex.ρ × main_structure_graded_algebra_evaluation_complex.ρ := fun o => (main_structure_graded_algebra_evaluation_complex.E₁ o, convolution_arg o, main_structure_graded_algebra_evaluation_complex.R o, main_structure_graded_algebra_evaluation_complex.R' o)
    with h_ratio_quantity_eq
  have hX : Loc X := by
    refine Loc.pair_relation_base main_structure_graded_algebra_evaluation_complex.equiv_extension_preserves_injectivity.1 fun ω ω' h => ?_
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    simp only [h_ratio_quantity_eq, Prod.mk.injEq, h1, h3, h4, and_true, true_and]
    rw [← main_structure_graded_algebra_evaluation_complex.val_eq_mod ω, ← main_structure_graded_algebra_evaluation_complex.val_eq_mod ω', h2]
  have hp2 : ∀ ω ω', convolution_arg ω = convolution_arg ω' →
      (p : ZMod (p ^ (n + 1))) * main_structure_graded_algebra_evaluation_complex.E₂ ω = (p : ZMod (p ^ (n + 1))) * main_structure_graded_algebra_evaluation_complex.E₂ ω' := by
    intro ω ω' h
    rw [← main_structure_graded_algebra_evaluation_complex.val_eq_mod ω, ← main_structure_graded_algebra_evaluation_complex.val_eq_mod ω', ZMod.natCast_eq_natCast_iff] at h
    rw [← ZMod.natCast_zmod_val (main_structure_graded_algebra_evaluation_complex.E₂ ω), ← ZMod.natCast_zmod_val (main_structure_graded_algebra_evaluation_complex.E₂ ω')]
    have h' := Nat.ModEq.mul_left' p h
    rw [← pow_succ'] at h'
    exact_mod_cast (ZMod.natCast_eq_natCast_iff _ _ _).2 h'
  have key : ∀ {Δ : Type} (Z : saturation_set → Δ), measurable_wrt Z X → p_adic_norm_formula (gamma_condition W Z) ≤ p_adic_norm_formula (gamma_condition W (coordinate_projection_probabilistic_independence_bounds I₀)) + η := by
    intro Δ Z one_point_weighted_sum_probabilistic_independence_bounds
    have z_l_product_formula : Loc Z := Loc.pair_relation_base hX one_point_weighted_sum_probabilistic_independence_bounds
    have h1 : p_adic_norm_formula (gamma_condition W Z) ≤ p_adic_norm_formula (gamma_condition W X) := by
      have hsq : p_adic_norm_formula (gamma_condition W Z) ^ 2 ≤ p_adic_norm_formula (gamma_condition W X) ^ 2 := by
        rw [norm_sq_W_eq_H z_l_product_formula, norm_sq_W_eq_H hX]
        exact entropy_deterministic_map hX one_point_weighted_sum_probabilistic_independence_bounds
      exact (pow_le_pow_iff_left₀ dist_nonneg dist_nonneg two_ne_zero).1 hsq
    have h2 : p_adic_norm_formula (gamma_condition W X) ≤ p_adic_norm_formula (gamma_condition W (coordinate_projection_probabilistic_independence_bounds I₀)) + η := by
      have ht := dist_triangle (gamma_condition W X) (gamma_condition W (coordinate_projection_probabilistic_independence_bounds I₀)) 0
      have hn : dist (gamma_condition W X) (gamma_condition W (coordinate_projection_probabilistic_independence_bounds I₀)) ≤ η := by
        rw [dist_comm]
        exact main_structure_graded_algebra_evaluation_complex.dist_bound_3
      unfold p_adic_norm_formula
      linarith
    linarith
  refine ⟨key _ fun ω ω' h => ?_, key _ fun ω ω' h => ?_⟩
  · simp only [h_ratio_quantity_eq, Prod.mk.injEq] at h
    simp only [lifting_data_additive_combinatorics_sieve.integer_vector, h.1, h.2.2.1]
  · simp only [h_ratio_quantity_eq, Prod.mk.injEq] at h
    simp only [lifting_data_additive_combinatorics_sieve.lifted_pair_second, h.1, h.2.2.2, hp2 ω ω' h.2.1]

end lifting_data_additive_combinatorics_sieve

theorem shift_preserves_nonvanishing {n : ℕ} (convolution_arg_2 convolution_arg : saturation_set → ZMod (p ^ n)) (v : ℤ) :
    cone_relation convolution_arg_2 convolution_arg ((v : ZMod p) : OnePoint (ZMod p)) (fun o => convolution_arg_2 o + (v : ZMod (p ^ n)) * convolution_arg o) convolution_arg := by
  refine ⟨!![1, (v : ZMod (p ^ n)); 0, 1], by simp [Matrix.det_fin_two_of], ?_, ?_, 1, fun ω => ?_⟩
  · funext ω
    simp [linear_combination_of_evaluations, Fin.sum_univ_two]
  · funext ω
    simp [linear_combination_of_evaluations, Fin.sum_univ_two]
  · simp only [Units.val_one, one_mul, one_point_linear_combo]
    simp only [distribution_concentration_property, pow_zero, Nat.div_one]
    rcases n with _ | n
    · have h0 : ∀ x : ZMod (p ^ 0), x.val = 0 := fun x => by
        have := ZMod.val_lt x
        simp only [pow_zero] at this
        omega
      rw [h0, h0]
    · have hd : p ∣ p ^ (n + 1) := dvd_pow_self p (Nat.succ_ne_zero n)
      rw [← ZMod.cast_eq_val, ← ZMod.cast_eq_val]
      have hc : ∀ x : ZMod (p ^ (n + 1)), (ZMod.cast x : ZMod p) = ZMod.castHom hd (ZMod p) x := fun x => rfl
      rw [hc, hc, map_add, map_add, map_mul, map_mul, map_intCast, map_natCast, ZMod.natCast_zmod_val]

theorem shift_invariant_convolution {n : ℕ} {convolution_arg_2 convolution_arg : saturation_set → ZMod (p ^ n)} (h_box_reduction : proper_analytic_action_data (pair_height_add convolution_arg_2 convolution_arg)) {om : ℕ → ℝ → ℝ≥0}
    (hom : decreasing_truncated_sequence_prop n om) (v : ℤ) :
    mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n om (fun o => convolution_arg_2 o + (v : ZMod (p ^ n)) * convolution_arg o) ⊞₂ mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n om convolution_arg =
      mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n om convolution_arg_2 ⊞₂ mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n om convolution_arg := by
  have hs := cone_shift_invariance_cone_evaluation_decomposition automorphic_data_structure_automorphic_equivariance_bounds hom hom 0 (fun m μ _ => by simp) 1 (v : ZMod (p ^ n)) h_box_reduction
  have he : (fun ω => ((1 : (ZMod (p ^ n))ˣ) : ZMod (p ^ n)) * convolution_arg_2 ω +
      (p : ZMod (p ^ n)) ^ ((0 : Fin 2) : ℕ) * (v : ZMod (p ^ n)) * convolution_arg ω) =
      fun o => convolution_arg_2 o + (v : ZMod (p ^ n)) * convolution_arg o := by
    funext ω
    simp
  rw [he] at hs
  exact hs

end additive_combinatorics_sieve
