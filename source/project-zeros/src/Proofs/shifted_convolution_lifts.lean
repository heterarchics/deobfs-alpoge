module
public import Proofs.gauss_sum_digit_lifting
public import Proofs.smoothed_fourier_convolution_bound
public import Proofs.zmod_convolution_uniformity

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve.Cone additive_combinatorics_sieve.sequence_construction_and_weighted_identities additive_combinatorics_sieve.measurable_bounded_integrals

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (good_points_density : zeta_measure_structure D)

namespace lifting_data_additive_combinatorics_sieve

variable {n : ℕ} {v : ℤ} {convolution_arg_2 convolution_arg : product_finite_type → ZMod (p ^ n)} {I₀ : Finset pair_index_type_entropy_decomposition_determinant} {L L' : product_finite_type → ℤ} {η : ℝ}

open zmod_convolution_uniformity

omit [W.IsDense] in
private theorem independence_of_evaluation_mod_pn (valuation_integral_closure_galois : lifting_data_additive_combinatorics_sieve W n v convolution_arg_2 convolution_arg I₀ L L' η) :
    uniform_random_variable (fun o => (((valuation_integral_closure_galois.E₁ o).val : ℕ) : ZMod (p ^ n))) ∧
      Indep (fun o => (((valuation_integral_closure_galois.E₁ o).val : ℕ) : ZMod (p ^ n)))
        (fun o => (convolution_arg o, zmod_digit_extract p n (valuation_integral_closure_galois.E₁ o), valuation_integral_closure_galois.R o, valuation_integral_closure_galois.R' o)) := by
  have hU : uniform_random_variable (shifted_pair valuation_integral_closure_galois.E₁ fun o => (valuation_integral_closure_galois.E₂ o, valuation_integral_closure_galois.R o, valuation_integral_closure_galois.R' o)) := valuation_integral_closure_galois.unit_interval_measure
  obtain ⟨fourier_parity, -, hind⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hU
  have h_lift_preserves_pair : uniform_random_variable (shifted_pair (fun o => (((valuation_integral_closure_galois.E₁ o).val : ℕ) : ZMod (p ^ n))) fun o => zmod_digit_extract p n (valuation_integral_closure_galois.E₁ o)) :=
    independent_family_measure.indep_equiv_map fourier_parity (zmod_succ_equiv_prod p n)
  obtain ⟨lead_neq_r, -, monic_root_height_bound⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 h_lift_preserves_pair
  have hY : Indep (fun o => (valuation_integral_closure_galois.E₂ o, valuation_integral_closure_galois.R o, valuation_integral_closure_galois.R' o))
      (shifted_pair (fun o => (((valuation_integral_closure_galois.E₁ o).val : ℕ) : ZMod (p ^ n))) fun o => zmod_digit_extract p n (valuation_integral_closure_galois.E₁ o)) :=
    hind.symm.mono (independent_family_measure.indep_self _) fun ω ω' h => by simp [shifted_pair, h]
  have h3 := (Indep.associativity_x hY monic_root_height_bound).2
  refine ⟨lead_neq_r, h3.mono (independent_family_measure.indep_self _) fun ω ω' h => ?_⟩
  simp only [shifted_pair, Prod.mk.injEq] at h
  obtain ⟨⟨h1, h2, h3⟩, h4⟩ := h
  simp only [Prod.mk.injEq, h2, h3, h4, and_true]
  rw [← valuation_integral_closure_galois.val_eq_mod ω, ← valuation_integral_closure_galois.val_eq_mod ω', h1]

private theorem shifted_sum_evaluation (valuation_integral_closure_galois : lifting_data_additive_combinatorics_sieve W n v convolution_arg_2 convolution_arg I₀ L L' η) {a : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop n a)
    (c : ZMod (p ^ n)) :
    inner_product_form (kernel_quotient_path_construction W fun o => (valuation_integral_closure_galois.E₁ o, convolution_arg o, valuation_integral_closure_galois.R o, valuation_integral_closure_galois.R' o)) (mollifier_function_construction good_points_density n a fun o => convolution_arg_2 o + c * convolution_arg o) =
      top_val p n a := by
  obtain ⟨lead_neq_r, hI⟩ := independence_of_evaluation_mod_pn valuation_integral_closure_galois
  set Z := fun o => (convolution_arg o, zmod_digit_extract p n (valuation_integral_closure_galois.E₁ o), valuation_integral_closure_galois.R o, valuation_integral_closure_galois.R' o) with one_point_weighted_sum_probabilistic_independence_bounds
  have h_approx_cond_14 := Indep.rel_update lead_neq_r hI fun z => Equiv.addRight ((c - v) * z.1)
  have hL : (fun ω => (Equiv.addRight ((c - v) * (Z ω).1)) (((valuation_integral_closure_galois.E₁ ω).val : ℕ) : ZMod (p ^ n))) =
      fun o => convolution_arg_2 o + c * convolution_arg o := by
    funext ω
    simp only [Equiv.coe_addRight, one_point_weighted_sum_probabilistic_independence_bounds, valuation_integral_closure_galois.lift_congruence ω]
    ring
  rw [hL] at h_approx_cond_14
  have hF : kernel_quotient_path_construction W (fun o => (valuation_integral_closure_galois.E₁ o, convolution_arg o, valuation_integral_closure_galois.R o, valuation_integral_closure_galois.R' o)) =
      kernel_quotient_path_construction W (shifted_pair (fun o => convolution_arg_2 o + c * convolution_arg o) Z) := by
    apply W_eq_of_mutual_equiv
    · intro ω ω' h
      simp only [shifted_pair, one_point_weighted_sum_probabilistic_independence_bounds, Prod.mk.injEq] at h
      obtain ⟨h1, h2, h3, h4, h5⟩ := h
      have e1 : convolution_arg_2 ω = convolution_arg_2 ω' := by rw [h2] at h1; exact add_right_cancel h1
      have e2 : (((valuation_integral_closure_galois.E₁ ω).val : ℕ) : ZMod (p ^ n)) = (((valuation_integral_closure_galois.E₁ ω').val : ℕ) : ZMod (p ^ n)) := by
        rw [valuation_integral_closure_galois.lift_congruence, valuation_integral_closure_galois.lift_congruence, e1, h2]
      simp only [zmod_lift_injective_zmod_shear_convolutions e2 h3, h2, h4, h5]
    · intro ω ω' h
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, h2, h3, h4⟩ := h
      have e1 : convolution_arg_2 ω = convolution_arg_2 ω' := by
        have a1 := valuation_integral_closure_galois.lift_congruence ω
        have a2 := valuation_integral_closure_galois.lift_congruence ω'
        rw [h1, a2, h2] at a1
        exact (add_right_cancel a1).symm
      simp only [shifted_pair, one_point_weighted_sum_probabilistic_independence_bounds, e1, h1, h2, h3, h4]
  rw [hF]
  exact cone_inner_product_with_W_indep good_points_density ha h_approx_cond_14.1 h_approx_cond_14.2

private theorem unshifted_sum_evaluation (valuation_integral_closure_galois : lifting_data_additive_combinatorics_sieve W n v convolution_arg_2 convolution_arg I₀ L L' η) (h_box_reduction : uniform_random_variable (shifted_pair convolution_arg_2 convolution_arg))
    {a : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop n a) :
    inner_product_form (kernel_quotient_path_construction W fun o => (valuation_integral_closure_galois.E₁ o, convolution_arg o, valuation_integral_closure_galois.R o, valuation_integral_closure_galois.R' o)) (mollifier_function_construction good_points_density n a convolution_arg) = top_val p n a := by
  have hU : uniform_random_variable (shifted_pair valuation_integral_closure_galois.E₁ (shifted_pair valuation_integral_closure_galois.E₂ fun o => (valuation_integral_closure_galois.R o, valuation_integral_closure_galois.R' o))) := valuation_integral_closure_galois.unit_interval_measure
  obtain ⟨-, hY, hind⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hU
  obtain ⟨-, -, h2⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hY
  have hI : Indep convolution_arg (shifted_pair valuation_integral_closure_galois.E₁ fun o => (valuation_integral_closure_galois.R o, valuation_integral_closure_galois.R' o)) :=
    (Indep.associativity_x hind h2).2.mono (fun ω ω' h => by rw [← valuation_integral_closure_galois.val_eq_mod ω, ← valuation_integral_closure_galois.val_eq_mod ω', h])
      (independent_family_measure.indep_self _)
  have hF : kernel_quotient_path_construction W (fun o => (valuation_integral_closure_galois.E₁ o, convolution_arg o, valuation_integral_closure_galois.R o, valuation_integral_closure_galois.R' o)) =
      kernel_quotient_path_construction W (shifted_pair convolution_arg (shifted_pair valuation_integral_closure_galois.E₁ fun o => (valuation_integral_closure_galois.R o, valuation_integral_closure_galois.R' o))) := by
    apply W_eq_of_mutual_equiv
    · intro ω ω' h
      simp only [shifted_pair, Prod.mk.injEq] at h
      simp only [h]
    · intro ω ω' h
      simp only [Prod.mk.injEq] at h
      simp only [shifted_pair, h]
  rw [hF]
  exact cone_inner_product_with_W_indep good_points_density ha (indep_pair_iff_probabilistic_independence_bounds_3.1 h_box_reduction).2.1 hI

theorem y_map_decomposition_via_embedding (valuation_integral_closure_galois : lifting_data_additive_combinatorics_sieve W n v convolution_arg_2 convolution_arg I₀ L L' η) (hW : prime_interval_and_condition_prop) {t lam e index_type_sum_product : ℝ} {k i₀ : ℕ}
    {om : ℕ → ℝ → ℝ≥0} (h : hypothesis_bundle_sequence_construction_and_weighted_identities t lam e index_type_sum_product k i₀ n om) (h_box_reduction : uniform_random_variable (shifted_pair convolution_arg_2 convolution_arg)) :
    (mollifier_function_construction good_points_density n (truncated_measurable_bounded_integrals t lam e om n) (fun o => convolution_arg_2 o + (v : ZMod (p ^ n)) * convolution_arg o) ⊞₂
        mollifier_function_construction good_points_density n (truncated_c_prime t lam e om n) convolution_arg) ⊞₂ kernel_quotient_path_construction W valuation_integral_closure_galois.graded_element = valuation_integral_closure_galois.x_implies_M good_points_density t lam e om ∧
      (mollifier_function_construction good_points_density n (truncated_measurable_bounded_integrals t lam e om n) (fun o => convolution_arg_2 o + ((v + p : ℤ) : ZMod (p ^ n)) * convolution_arg o) ⊞₂
        mollifier_function_construction good_points_density n (truncated_c_prime t lam e om n) convolution_arg) ⊞₂ kernel_quotient_path_construction W valuation_integral_closure_galois.lifted_pair_second = valuation_integral_closure_galois.lifted_filter_second good_points_density t lam e om := by
  obtain ⟨-, -, imag_lower_bound, haS⟩ := for_shifted_and_truncated h
  have hpos : ∀ μ ∈ open_interval_one_to_p p, 0 < μ := fun μ hμ => by
    rw [hW.1 p] at hμ
    linarith [hμ.1]
  have hi₀ : i₀ ≤ n := by
    have h1 := h.h_threshold_8
    have h2 : 0 < 1 / (2 * e) := by
      have := h.chain_edge_lengths_positive
      positivity
    have : (i₀ : ℝ) ≤ n := by linarith
    exact_mod_cast this
  have imaginary_part_inequality : ∀ i ≤ n, ∀ μ ∈ open_interval_one_to_p p, 1 ≤ truncated_a_prime t lam e om n i μ := fun i hi μ hμ => by
    have hc := (pS_and_helpers_equal_reference_quantities h (hpos μ hμ) i).2.2.2 hi
    have hy := holds_sequence_construction_and_weighted_identities h (hpos μ hμ)
    have hq := (langlands_T_sequence_bounds.q_p_chain_of_inequalities hy i).1
    have hω := hy.omega_nonneg i
    rw [← NNReal.coe_le_coe, hc, NNReal.coe_one]
    simp only [langlands_T_sequence_bounds.a']
    linarith
  have han : ∀ μ ∈ open_interval_one_to_p p, truncated_a_prime t lam e om n n μ ≤ 1 := fun μ hμ => by
    have hc := (pS_and_helpers_equal_reference_quantities h (hpos μ hμ) n).2.2.2 le_rfl
    have hy := holds_sequence_construction_and_weighted_identities h (hpos μ hμ)
    have hT := (langlands_T_sequence_bounds.T_antitone_and_eventually_zero hy).2 n (Nat.sub_le n 1)
    have hk : langlands_T_sequence_bounds.f_i e (complement_weight t μ) (build_lattice_element lam μ) (cast_om_to_real om μ) n = 0 := by
      unfold langlands_T_sequence_bounds.f_i
      rw [hT]
      split_ifs
      · rfl
      · exact min_eq_left hy.pos_lattice_elem.le
    rw [← NNReal.coe_le_coe, hc, NNReal.coe_one]
    simp only [langlands_T_sequence_bounds.a', langlands_T_sequence_bounds.q, hk, Finset.Ioo_self, Finset.sum_empty, hy.commuting_element_orthogonality n hi₀]
    norm_num
  have h_pow_le_pow_29 : uniform_random_variable (shifted_pair valuation_integral_closure_galois.E₁ (shifted_pair valuation_integral_closure_galois.E₂ fun o => (valuation_integral_closure_galois.R o, valuation_integral_closure_galois.R' o))) := valuation_integral_closure_galois.unit_interval_measure
  obtain ⟨fourier_parity, hY, -⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 h_pow_le_pow_29
  obtain ⟨implies_euclidean_plane, -, -⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hY
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  have : NeZero (p ^ (n + 1)) := ⟨pow_ne_zero _ hp0.ne'⟩
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ hp0.ne'⟩
  have hd : p ^ n ∣ p ^ (n + 1) := pow_dvd_pow p (Nat.le_succ n)
  have hcast : ∀ x : ZMod (p ^ (n + 1)), ((x.val : ℕ) : ZMod (p ^ n)) = ZMod.castHom hd (ZMod (p ^ n)) x :=
    fun x => by rw [ZMod.castHom_apply, ZMod.cast_eq_val]
  constructor
  · have hU := uniformity_shift_invariant valuation_integral_closure_galois.lifted_pairs_measurable.1 (v : ZMod (p ^ n))
    exact convolution_decomposition_zmod good_points_density hW haS imag_lower_bound imaginary_part_inequality han fourier_parity implies_euclidean_plane valuation_integral_closure_galois.lift_congruence valuation_integral_closure_galois.val_eq_mod hU
  · have hU := uniformity_shift_invariant valuation_integral_closure_galois.lifted_pairs_measurable.2 ((v + p : ℤ) : ZMod (p ^ n))
    have h_approx_cond_14 := uniform_random_variable.rel_update h_pow_le_pow_29 fun y => Equiv.addRight ((p : ZMod (p ^ (n + 1))) * y.1)
    have hF : uniform_random_variable fun o => valuation_integral_closure_galois.E₁ o + (p : ZMod (p ^ (n + 1))) * valuation_integral_closure_galois.E₂ o := by
      have := (indep_pair_iff_probabilistic_independence_bounds_3.1 h_approx_cond_14).1
      simpa only [shifted_pair, Equiv.coe_addRight] using this
    have hr : ∀ o, (((valuation_integral_closure_galois.E₁ o + (p : ZMod (p ^ (n + 1))) * valuation_integral_closure_galois.E₂ o).val : ℕ) : ZMod (p ^ n)) =
        convolution_arg_2 o + ((v + p : ℤ) : ZMod (p ^ n)) * convolution_arg o := fun o => by
      rw [hcast, map_add, map_mul, map_natCast, ← hcast, ← hcast, valuation_integral_closure_galois.lift_congruence, valuation_integral_closure_galois.val_eq_mod]
      push_cast
      ring
    exact convolution_decomposition_zmod good_points_density hW haS imag_lower_bound imaginary_part_inequality han hF implies_euclidean_plane hr valuation_integral_closure_galois.val_eq_mod hU


theorem lower_bound_on_convoluted_energy (valuation_integral_closure_galois : lifting_data_additive_combinatorics_sieve W n v convolution_arg_2 convolution_arg I₀ L L' η) (hW : prime_interval_and_condition_prop) {t lam e index_type_sum_product : ℝ} {k i₀ : ℕ}
    {om : ℕ → ℝ → ℝ≥0} (h : hypothesis_bundle_sequence_construction_and_weighted_identities t lam e index_type_sum_product k i₀ n om) (h_box_reduction : uniform_random_variable (shifted_pair convolution_arg_2 convolution_arg)) {M : ℝ} (hM : 1 ≤ M)
    (hn : (n : ℝ) ≤ M) (hnp : n * Real.log p ≤ M) (hSM : index_type_sum_product ≤ M) (hη : 0 ≤ η) (s' : OnePoint (ZMod p)) :
    top_val p n (pS t lam e om n) + top_val p n (q_sequence t lam e om n) - 6 * η * M ^ 2 ≤
      inner_product_form (kernel_quotient_path_construction W (coordinate_projection_probabilistic_independence_bounds I₀)) (cone_construction_cone_evaluation_decomposition_2 good_points_density n (pS t lam e om n) (q_sequence t lam e om n) convolution_arg_2 convolution_arg s') := by
  obtain ⟨hpS, q_in_set, -, -⟩ := for_pS_and_helpers h
  set X := fun o => (valuation_integral_closure_galois.E₁ o, convolution_arg o, valuation_integral_closure_galois.R o, valuation_integral_closure_galois.R' o) with hX
  set y := cone_construction_cone_evaluation_decomposition_2 good_points_density n (pS t lam e om n) (q_sequence t lam e om n) convolution_arg_2 convolution_arg s' with hy
  have height_product_bound_height_invariance_and_dependence := additive_pairing (kernel_quotient_path_construction W X) (mollifier_function_construction good_points_density n (pS t lam e om n) (one_point_linear_combo convolution_arg_2 convolution_arg s'))
    (mollifier_function_construction good_points_density n (q_sequence t lam e om n) (one_point_swap_combo convolution_arg_2 convolution_arg s'))
  have hA : inner_product_form (kernel_quotient_path_construction W X) (mollifier_function_construction good_points_density n (pS t lam e om n) (one_point_linear_combo convolution_arg_2 convolution_arg s')) = top_val p n (pS t lam e om n) := by
    rcases s' with _ | s
    · exact unshifted_sum_evaluation good_points_density valuation_integral_closure_galois h_box_reduction hpS
    · exact shifted_sum_evaluation good_points_density valuation_integral_closure_galois hpS _
  have hB : inner_product_form (kernel_quotient_path_construction W X) (mollifier_function_construction good_points_density n (q_sequence t lam e om n) (one_point_swap_combo convolution_arg_2 convolution_arg s')) = top_val p n (q_sequence t lam e om n) := by
    rcases s' with _ | s
    · have e0 : convolution_arg_2 = fun o => convolution_arg_2 o + (0 : ZMod (p ^ n)) * convolution_arg o := by
        funext o
        simp
      show inner_product_form (kernel_quotient_path_construction W X) (mollifier_function_construction good_points_density n (q_sequence t lam e om n) convolution_arg_2) = _
      have h0 := shifted_sum_evaluation good_points_density valuation_integral_closure_galois q_in_set 0
      rw [← e0] at h0
      exact h0
    · exact unshifted_sum_evaluation good_points_density valuation_integral_closure_galois h_box_reduction q_in_set
  have h_x_eq_four_y_sq : top_val p n (pS t lam e om n) + top_val p n (q_sequence t lam e om n) ≤ inner_product_form (kernel_quotient_path_construction W X) y := by
    rw [← hA, ← hB]
    exact height_product_bound_height_invariance_and_dependence
  have h_vanishing_lift : ∀ i μ, (pS t lam e om n i μ : ℝ) ≤ 4 * M ∧ (q_sequence t lam e om n i μ : ℝ) ≤ 4 * M := fun i μ => by
    have hb := uniform_bound_by_S_plus_n_plus_two h i μ
    constructor <;> linarith [hb.1, hb.2.1]
  have hny : norm_from_origin y ≤ 6 * M ^ 2 :=
    convolution_smoothed_fourier_bound good_points_density hW hM hn hnp hpS q_in_set (fun i μ => (h_vanishing_lift i μ).1) (fun i μ => (h_vanishing_lift i μ).2)
      (single_update_comb_eq (p := p) h_box_reduction s').1
  have hd : dist (kernel_quotient_path_construction W X) (kernel_quotient_path_construction W (coordinate_projection_probabilistic_independence_bounds I₀)) ≤ η := by
    rw [dist_comm]
    exact valuation_integral_closure_galois.dist_bound_4
  have hab := cross_inner_product_approx y (kernel_quotient_path_construction W X) (kernel_quotient_path_construction W (coordinate_projection_probabilistic_independence_bounds I₀))
  rw [inner_symm_normed_cone_structure y, inner_symm_normed_cone_structure y] at hab
  have H_product_rule : norm_from_origin y * dist (kernel_quotient_path_construction W X) (kernel_quotient_path_construction W (coordinate_projection_probabilistic_independence_bounds I₀)) ≤ 6 * M ^ 2 * η :=
    mul_le_mul hny hd dist_nonneg (by positivity)
  have := (abs_le.1 hab).2
  linarith [H_product_rule, this, h_x_eq_four_y_sq]

theorem weight_mass_upper_bound (valuation_integral_closure_galois : lifting_data_additive_combinatorics_sieve W n v convolution_arg_2 convolution_arg I₀ L L' η) :
    norm_from_origin (kernel_quotient_path_construction W valuation_integral_closure_galois.graded_element) ≤ norm_from_origin (kernel_quotient_path_construction W (coordinate_projection_probabilistic_independence_bounds I₀)) + η ∧ norm_from_origin (kernel_quotient_path_construction W valuation_integral_closure_galois.lifted_pair_second) ≤ norm_from_origin (kernel_quotient_path_construction W (coordinate_projection_probabilistic_independence_bounds I₀)) + η := by
  set X : product_finite_type → ZMod (p ^ (n + 1)) × ZMod (p ^ n) × valuation_integral_closure_galois.ρ × valuation_integral_closure_galois.ρ := fun o => (valuation_integral_closure_galois.E₁ o, convolution_arg o, valuation_integral_closure_galois.R o, valuation_integral_closure_galois.R' o)
    with h_ratio_quantity_eq
  have hX : Loc X := by
    refine Loc.pair_relation_base valuation_integral_closure_galois.unit_interval_measure.1 fun ω ω' h => ?_
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    simp only [h_ratio_quantity_eq, Prod.mk.injEq, h1, h3, h4, and_true, true_and]
    rw [← valuation_integral_closure_galois.val_eq_mod ω, ← valuation_integral_closure_galois.val_eq_mod ω', h2]
  have hp2 : ∀ ω ω', convolution_arg ω = convolution_arg ω' →
      (p : ZMod (p ^ (n + 1))) * valuation_integral_closure_galois.E₂ ω = (p : ZMod (p ^ (n + 1))) * valuation_integral_closure_galois.E₂ ω' := by
    intro ω ω' h
    rw [← valuation_integral_closure_galois.val_eq_mod ω, ← valuation_integral_closure_galois.val_eq_mod ω', ZMod.natCast_eq_natCast_iff] at h
    rw [← ZMod.natCast_zmod_val (valuation_integral_closure_galois.E₂ ω), ← ZMod.natCast_zmod_val (valuation_integral_closure_galois.E₂ ω')]
    have h' := Nat.ModEq.mul_left' p h
    rw [← pow_succ'] at h'
    exact_mod_cast (ZMod.natCast_eq_natCast_iff _ _ _).2 h'
  have key : ∀ {Δ : Type} (Z : product_finite_type → Δ), measurable_wrt Z X → norm_from_origin (kernel_quotient_path_construction W Z) ≤ norm_from_origin (kernel_quotient_path_construction W (coordinate_projection_probabilistic_independence_bounds I₀)) + η := by
    intro Δ Z one_point_weighted_sum_probabilistic_independence_bounds
    have z_l_product_formula : Loc Z := Loc.pair_relation_base hX one_point_weighted_sum_probabilistic_independence_bounds
    have h1 : norm_from_origin (kernel_quotient_path_construction W Z) ≤ norm_from_origin (kernel_quotient_path_construction W X) := by
      have hsq : norm_from_origin (kernel_quotient_path_construction W Z) ^ 2 ≤ norm_from_origin (kernel_quotient_path_construction W X) ^ 2 := by
        rw [norm_sq_W_eq_H z_l_product_formula, norm_sq_W_eq_H hX]
        exact entropy_deterministic_map hX one_point_weighted_sum_probabilistic_independence_bounds
      exact (pow_le_pow_iff_left₀ dist_nonneg dist_nonneg two_ne_zero).1 hsq
    have h2 : norm_from_origin (kernel_quotient_path_construction W X) ≤ norm_from_origin (kernel_quotient_path_construction W (coordinate_projection_probabilistic_independence_bounds I₀)) + η := by
      have ht := dist_triangle (kernel_quotient_path_construction W X) (kernel_quotient_path_construction W (coordinate_projection_probabilistic_independence_bounds I₀)) 0
      have hn : dist (kernel_quotient_path_construction W X) (kernel_quotient_path_construction W (coordinate_projection_probabilistic_independence_bounds I₀)) ≤ η := by
        rw [dist_comm]
        exact valuation_integral_closure_galois.dist_bound_4
      unfold norm_from_origin
      linarith
    linarith
  refine ⟨key _ fun ω ω' h => ?_, key _ fun ω ω' h => ?_⟩
  · simp only [h_ratio_quantity_eq, Prod.mk.injEq] at h
    simp only [lifting_data_additive_combinatorics_sieve.graded_element, h.1, h.2.2.1]
  · simp only [h_ratio_quantity_eq, Prod.mk.injEq] at h
    simp only [lifting_data_additive_combinatorics_sieve.lifted_pair_second, h.1, h.2.2.2, hp2 ω ω' h.2.1]

end lifting_data_additive_combinatorics_sieve

theorem shift_preserves_nonvanishing {n : ℕ} (convolution_arg_2 convolution_arg : product_finite_type → ZMod (p ^ n)) (v : ℤ) :
    cone_relation convolution_arg_2 convolution_arg ((v : ZMod p) : OnePoint (ZMod p)) (fun o => convolution_arg_2 o + (v : ZMod (p ^ n)) * convolution_arg o) convolution_arg := by
  refine ⟨!![1, (v : ZMod (p ^ n)); 0, 1], by simp [Matrix.det_fin_two_of], ?_, ?_, 1, fun ω => ?_⟩
  · funext ω
    simp [integral_step_def, Fin.sum_univ_two]
  · funext ω
    simp [integral_step_def, Fin.sum_univ_two]
  · simp only [Units.val_one, one_mul, one_point_linear_combo]
    simp only [tensor_decomposition_constrained, pow_zero, Nat.div_one]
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

theorem shift_invariant_convolution {n : ℕ} {convolution_arg_2 convolution_arg : product_finite_type → ZMod (p ^ n)} (h_box_reduction : uniform_random_variable (shifted_pair convolution_arg_2 convolution_arg)) {om : ℕ → ℝ → ℝ≥0}
    (hom : decreasing_truncated_sequence_prop n om) (v : ℤ) :
    mollifier_function_construction good_points_density n om (fun o => convolution_arg_2 o + (v : ZMod (p ^ n)) * convolution_arg o) ⊞₂ mollifier_function_construction good_points_density n om convolution_arg =
      mollifier_function_construction good_points_density n om convolution_arg_2 ⊞₂ mollifier_function_construction good_points_density n om convolution_arg := by
  have hs := cone_shift_invariance_cone_evaluation_decomposition good_points_density hom hom 0 (fun m μ _ => by simp) 1 (v : ZMod (p ^ n)) h_box_reduction
  have he : (fun ω => ((1 : (ZMod (p ^ n))ˣ) : ZMod (p ^ n)) * convolution_arg_2 ω +
      (p : ZMod (p ^ n)) ^ ((0 : Fin 2) : ℕ) * (v : ZMod (p ^ n)) * convolution_arg ω) =
      fun o => convolution_arg_2 o + (v : ZMod (p ^ n)) * convolution_arg o := by
    funext ω
    simp
  rw [he] at hs
  exact hs

end additive_combinatorics_sieve
