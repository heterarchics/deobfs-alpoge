module

public import Proofs.modular_form_independence

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.sieve_projection_bounds
open normed_smul_metric_space

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {n j : ℕ} (hj : j < n)
include hj

theorem high {lam η : ℝ} {T : flat_sequence W n lam η} {yh : (product_finite_type → ZMod (p ^ n)) → W.M.F} (hy : Eqv yh)
    {c : ℝ≥0} (hc : lam ≤ c)
    {δ₁ δ₂ D ν : ℝ} (up : approx_pair_shift_probabilistic_independence_bounds_2 δ₁ yh fun E => lam.toNNReal • kernel_quotient_path_construction W E)
    (almost_everywhere_combined_bound : ∀ E E', uniform_random_variable (shifted_pair E E') →
      dist (c • T.G j E' ⊞₂ yh (span_scaled_element E E' p)) (c • T.G j E' ⊞₂ yh E) ≤ δ₂)
    (hD : ∀ E E' : product_finite_type → ZMod (p ^ n), uniform_random_variable E → uniform_random_variable E' →
      norm_from_origin (lam.toNNReal • kernel_quotient_path_construction W E ⊞₂ c • T.G j E') ≤ D)
    (hν : ∀ E, uniform_random_variable E → norm_from_origin (proj_onto_set (yh E)) ≤ ν) :
    approx_pair_shift_probabilistic_independence_bounds_2 (δ₁ + 2 * δ₂ + 2 * √(2 * D * ν)) yh fun E => lam.toNNReal • T.f j E := by
  intro E E' hu
  beta_reduce
  obtain ⟨sub_zero_one, h_indep_surj, h_indep_31⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hu
  obtain ⟨E'', h_bound_85, i''⟩ := exists_independent_rename (ZMod (p ^ n)) hu.1
  have i₁ := indep_pair_swap_sieve_projection_bounds i'' h_indep_31
  have h_indep_trans := indep_of_measurable_left i'' (indep_left _ _)
  obtain ⟨h_basis_ext_2, iL⟩ : uniform_random_variable (span_scaled_element E' E'' p) ∧ Indep (span_scaled_element E' E'' p) (shifted_pair E'' E) :=
    shift (f := fun ω => ((p : ℤ) : ZMod (p ^ n)) * E'' ω) h_indep_surj i₁ (by main_implication_chain_3_holds_equivalence_block_matrix_properti)
  have indep_trans_right := indep_of_measurable_left iL (indep_left _ _)
  have i₂ := indep_pair_swap_sieve_projection_bounds i₁ h_indep_trans
  have i₃ := indep_pair_swap_sieve_projection_bounds iL h_indep_trans
  obtain ⟨pi_pow_mem_A, iA⟩ := shift sub_zero_one i₂ (indep_left E' E'')
  obtain ⟨h_prob_indep_20, identity_in_set⟩ := shift sub_zero_one i₃ (indep_left (span_scaled_element E' E'' p) E'')
  have measurable_shifted_pair : measurable_wrt (shifted_pair (span_scaled_element E' E'' p) E'') (shifted_pair E' E'') := fun ω ω' e => by
    simp only [shifted_pair, Prod.mk.injEq] at e ⊢
    simp [span_scaled_element, e.1, e.2]
  have indep_pair_bound_2 := indep_of_measurable_left iA measurable_shifted_pair
  have valuation_module := indep_pair_swap_sieve_projection_bounds (indep_pair_swap_sieve_projection_bounds indep_pair_bound_2 indep_trans_right) (indep_of_measurable_left indep_pair_bound_2 (indep_left _ _))
  have growth_factor_expr := indep_pair_swap_sieve_projection_bounds (indep_pair_swap_sieve_projection_bounds identity_in_set indep_trans_right) (indep_of_measurable_left identity_in_set (indep_left _ _))
  have filter_bilinear_form_step := indep_of_measurable_left (indep_pair_swap_sieve_projection_bounds identity_in_set indep_trans_right) (weak_dependence_of_pair (indep_right _ _) (indep_left _ _))
  have weight_function_algebraic_independence_transformed_family := indep_of_measurable_left (indep_pair_swap_sieve_projection_bounds i₃ indep_trans_right) (weak_dependence_of_pair (indep_right _ _) (indep_left _ _))
  have h_finite_place_log := (loc_implies_of_construction (W := W) h_basis_ext_2.1).smul lam.toNNReal
  have output_satisfies := T.G_satisfies_property j hj.le
  have norm_squared_bound := (output_satisfies.apply_satisfies _ h_bound_85).smul c
  have geometric_fiber_pullbacks : ∀ A, uniform_random_variable A → Indep (span_scaled_element E' E'' p) (shifted_pair E'' A) →
      lam.toNNReal • kernel_quotient_path_construction W (span_scaled_element E' E'' p) ⊞₂ (c • T.G j E'' ⊞₂ yh A) =
        (lam.toNNReal • kernel_quotient_path_construction W (span_scaled_element E' E'' p) ⊞₂ c • T.G j E'') ⊞₂ yh A := fun A pi_pow_mem_A hi =>
    (dist_add_indep_eq hi h_finite_place_log (scalar_mul_preserves_vanishing (W_Z_satisfies_predicate h_basis_ext_2.1) _) (equivariant_smul_measurable output_satisfies.eqv h_bound_85 (indep_left _ _) c)
      ((hy.span_implies pi_pow_mem_A).mono (indep_right _ _))).2
  have galois_root_adjoin : ∀ A, uniform_random_variable A → Indep E'' (shifted_pair (span_scaled_element E' E'' p) A) →
      c • T.G j E'' ⊞₂ (yh A ⊞₂ lam.toNNReal • kernel_quotient_path_construction W (span_scaled_element E' E'' p)) =
        (lam.toNNReal • kernel_quotient_path_construction W (span_scaled_element E' E'' p) ⊞₂ c • T.G j E'') ⊞₂ yh A := fun A pi_pow_mem_A hi => by
    rw [op_commutativity (yh A), (dist_add_indep_eq hi norm_squared_bound (equivariant_smul_measurable output_satisfies.eqv h_bound_85 (indep_self _) c)
      (scalar_mul_preserves_vanishing ((W_Z_satisfies_predicate h_basis_ext_2.1).mono (indep_left _ _)) _) ((hy.span_implies pi_pow_mem_A).mono (indep_right _ _))).2,
      op_commutativity (c • T.G j E'')]
  have line := T.prob_indep_bound_7 j hj c hc E' E'' (indep_pair_uniform h_indep_surj h_bound_85 (indep_of_measurable_left i₁ (indep_left _ _)))
  have fx := indep_add_mem (scalar_mul_preserves_vanishing ((W_Z_satisfies_predicate h_basis_ext_2.1).mono (relation_transitivity_componentwise_independence_bounds (indep_left _ _) measurable_shifted_pair)) lam.toNNReal)
      (equivariant_smul_measurable output_satisfies.eqv h_bound_85 (indep_right _ _) c)
  have iterate_99 := (indep_box_projection_eq indep_trans_right h_finite_place_log (scalar_mul_preserves_vanishing (W_Z_satisfies_predicate h_basis_ext_2.1) _)
    (equivariant_smul_measurable output_satisfies.eqv h_bound_85 (indep_self _) c)).2 norm_squared_bound
  have approx_construction : is_nonpositive_on_special_set (preserves_truncation E' (lam.toNNReal • kernel_quotient_path_construction W (span_scaled_element E' E'' p) ⊞₂ c • T.G j E'')) := by
    rw [line]; exact ((T.transform_G_has_property j hj).apply_satisfies _ h_indep_surj).smul _
  have proj : ∀ A, uniform_random_variable A → Indep (shifted_pair E' E'') A →
      dist (preserves_truncation (shifted_pair E' A) ((lam.toNNReal • kernel_quotient_path_construction W (span_scaled_element E' E'' p) ⊞₂ c • T.G j E'') ⊞₂ yh A))
        (lam.toNNReal • T.f j E' ⊞₂ yh A) ≤ √(2 * D * ν) := fun A pi_pow_mem_A hi => by
    have := convolution_projection_error_bound (D := D) (ν := ν) hi (indep_left E' E'') (indep_self A) fx
      (hy.span_implies pi_pow_mem_A) iterate_99 approx_construction
      (hD _ _ h_basis_ext_2 h_bound_85) (by rw [conditional_expectation_fixpoint (hy.span_implies pi_pow_mem_A)]; exact hν A pi_pow_mem_A)
    rwa [line, conditional_expectation_fixpoint (hy.span_implies pi_pow_mem_A)] at this
  have part : measurable_wrt (shifted_pair E' E) (shifted_pair E' fun ω => E ω + E' ω) := fun ω ω' e => by
    simp only [shifted_pair, Prod.mk.injEq] at e ⊢
    exact ⟨e.1, by simpa [e.1] using e.2⟩
  have d₁ := proj _ pi_pow_mem_A iA.symm
  rw [barycenter_eq_of_equivalent (by main_implication_chain_3_holds_equivalence_block_matrix_properti) part] at d₁
  have d₂ := proj E sub_zero_one i₂.symm
  have hδ₂ := dist_nonneg.trans (almost_everywhere_combined_bound E E'' (indep_pair_uniform sub_zero_one h_bound_85 h_indep_trans.symm))
  rw [op_commutativity (yh _), op_commutativity (yh E)]
  refine (dist_triangle4 _ _ _ _).trans ((add_le_add (add_le_add ((dist_comm _ _).trans_le d₁)
    ((conditional_expectation_is_contraction (shifted_pair E' E) _ _).trans (?_ : _ ≤ δ₁ + δ₂))) d₂).trans (by linarith))
  have h_span_additive : span_scaled_element (fun ω => E ω + E' ω) E'' p = fun ω => E ω + span_scaled_element E' E'' p ω :=
    funext fun ω => by simp only [span_scaled_element]; ring
  have analytic_apply_shift := almost_everywhere_combined_bound _ _ (indep_pair_uniform pi_pow_mem_A h_bound_85 (indep_of_measurable_left iA (indep_right _ _)))
  rw [h_span_additive] at analytic_apply_shift
  have pushforward_lie_algebra := up E (span_scaled_element E' E'' p) (indep_pair_uniform sub_zero_one h_basis_ext_2 (indep_of_measurable_left i₃ (indep_left _ _)))
  rw [← geometric_fiber_pullbacks _ pi_pow_mem_A valuation_module, ← galois_root_adjoin E sub_zero_one weight_function_algebraic_independence_transformed_family]
  exact (dist_triangle _ _ _).trans ((add_le_add
    ((binary_op_lipschitz_left _ _ _).trans ((dist_comm _ _).trans_le analytic_apply_shift))
    (show _ ≤ δ₁ by rw [geometric_fiber_pullbacks _ h_prob_indep_20 growth_factor_expr, ← galois_root_adjoin _ h_prob_indep_20 filter_bilinear_form_step]; exact (binary_op_lipschitz_left _ _ _).trans pushforward_lie_algebra)).trans
      (by linarith))

variable {s : Sc} {C₀ : ℕ} (h : large_params_struct s n C₀ p) {T : flat_sequence W n s.lam s.sc_v_eq_inv_log_j_sq} {q : ℕ} [NeZero q] {δ : ℝ}
  {yo : (product_finite_type → ZMod q) → W.M.F} (hS : approx_condition_A T j δ yo) {ρ : ℝ≥0}
include h hS

theorem low (h_pow_bound_8 : (p : ℝ) ^ n / q ≤ s.J⁻¹ ^ 5) (hρ : 1 ≤ ρ) {D ν : ℝ}
    (hD : ∀ E E' : product_finite_type → ZMod (p ^ n), uniform_random_variable E → uniform_random_variable E' → norm_from_origin (ρ • T.q j E ⊞₂ s.lam_eq • kernel_quotient_path_construction W E') ≤ D)
    (hν : ∀ E : product_finite_type → ZMod (p ^ n), uniform_random_variable E → norm_from_origin (proj_onto_set (construct_height_function s.lam_eq ρ yo E)) ≤ ν) :
    approx_pair_shift_probabilistic_independence_bounds_2 (ρ * (δ + 1) + 2 * (√(2 * D * ν) + √(s.lam ^ 2 / ρ)))
      (fun E => s.lam_eq • T.G (j + 1) E) (construct_height_function s.lam_eq ρ yo) := by
  intro A B hu
  simp only [Sc.lam_eq] at hD hν ⊢
  obtain ⟨pi_pow_mem_A, h_prob_indep_20, h_prob_indep_15⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hu
  obtain ⟨W', h_val_eq_one, ring_homomorphism_composition_special_vectors_and_weights⟩ := exists_independent_rename (ZMod q) hu.1
  obtain ⟨C₀, theta_function_evaluation_at_scaled_point, iC⟩ := exists_independent_rename (ZMod (p ^ n)) (h_val_eq_one.1.shifted_pair hu.1)
  have h_indep_17 : Indep W' B := indep_of_measurable_left ring_homomorphism_composition_special_vectors_and_weights (indep_right _ _)
  have prob_indep_bound_2 := zmod_scaled_shift_preserves_uniform_and_independence (V := lift_vec_to_O B) h_val_eq_one h_indep_17 (by main_implication_chain_3_holds_equivalence_block_matrix_properti)
  have indep_pair_finite := indep_pair_uniform prob_indep_bound_2.1 h_prob_indep_20 prob_indep_bound_2.2
  have indep_pair_bound_2 := indep_pair_swap_sieve_projection_bounds (indep_of_measurable_left ring_homomorphism_composition_special_vectors_and_weights (weak_dependence_of_pair (indep_right _ _) (indep_left _ _))) h_prob_indep_15.symm
  obtain ⟨uS, algebra_map_to_quotient⟩ := shift pi_pow_mem_A indep_pair_bound_2 (indep_right W' B)
  obtain ⟨h_shift_val, h_shift_result_3⟩ := shift (f := fun ω => ((shift_label W' (lift_vec_to_O B) ω).val - B ω : ZMod (p ^ n))) theta_function_evaluation_at_scaled_point iC
    fun ω ω' e => by simp only [shifted_pair, Prod.mk.injEq] at e; simp only [shift_label, lift_vec_to_O, e.1, e.2.2]
  obtain ⟨constant_times_variable, -⟩ := shift (f := fun ω => ((W' ω).val : ZMod (p ^ n))) theta_function_evaluation_at_scaled_point
    (indep_of_measurable_left iC (indep_left _ _)) fun ω ω' e => by simp only [e]
  have base : ∀ {A' C' : product_finite_type → ZMod (p ^ n)}, Indep C' (shifted_pair A' (shifted_pair W' B)) → Indep A' (shifted_pair W' B) →
      Indep (shifted_pair A' C') (shifted_pair W' B) := fun h h' =>
    indep_of_measurable_right (h.associativity_x h').1 (weak_dependence_of_pair (indep_right _ _) (indep_left _ _))
  have b₀ := base (indep_of_measurable_left iC (by main_implication_chain_3_holds_equivalence_block_matrix_properti)) indep_pair_bound_2
  have b₁ := base (indep_of_measurable_left h_shift_result_3 (by main_implication_chain_3_holds_equivalence_block_matrix_properti)) algebra_map_to_quotient
  have model_from_valuation_and_family := T.h_nonpositive_field j hj ρ hρ
  have root_of_unity_map := T.h_eqv_measurable j hj
  have side : ∀ A' C', uniform_random_variable A' → uniform_random_variable C' → Indep A' C' → Indep (shifted_pair A' C') (shifted_pair W' B) →
      dist (meet_ladder W s.lam.toNNReal (fun E' => ρ • T.q j E') A' ⊞₂ construct_height_function s.lam.toNNReal ρ yo B)
        (preserves_truncation (shifted_pair A' B) ((ρ • T.q j C' ⊞₂ s.lam.toNNReal • kernel_quotient_path_construction W fun ω => A' ω + C' ω) ⊞₂
          psi_alpha s.lam.toNNReal ρ yo (shift_label W' (lift_vec_to_O B)) B)) ≤
          √(2 * D * ν) := fun A' C' prob_indep h_sqrt_bound_16 h_kernel_nonzero_9 b => by
    obtain ⟨h_shift_result_4, shift_result⟩ := shift prob_indep h_kernel_nonzero_9 (indep_self C')
    have log_sq_ceiling := equiv_map_expansion (equivariant_smul_preserves_equivariance root_of_unity_map.eqv ρ) s.lam.toNNReal (indep_pair_uniform prob_indep h_sqrt_bound_16 h_kernel_nonzero_9)
    have := convolution_projection_error_bound (D := D) (ν := ν) (indep_of_measurable_left b (by main_implication_chain_3_holds_equivalence_block_matrix_properti))
      (indep_left A' C') (indep_right _ B)
      (indep_add_mem (equivariant_smul_measurable root_of_unity_map.eqv h_sqrt_bound_16 (indep_right _ _) ρ) (equivariant_smul_measurable W_is_equiv h_shift_result_4 (by main_implication_chain_3_holds_equivalence_block_matrix_properti) _))
      (orthogonality_of_full_construction _ ρ hS.eqv indep_pair_finite) ((indep_box_projection_eq shift_result.symm ((root_of_unity_map.apply_satisfies _ h_sqrt_bound_16).smul ρ)
        (equivariant_smul_measurable root_of_unity_map.eqv h_sqrt_bound_16 (indep_self _) ρ) (equivariant_smul_measurable W_is_equiv h_shift_result_4 (indep_self _) _)).2
          ((loc_implies_of_construction h_shift_result_4.1).smul _))
      (by have := (model_from_valuation_and_family A' prob_indep).1; rwa [log_sq_ceiling] at this) (hD _ _ h_sqrt_bound_16 h_shift_result_4)
      (by have := hν B h_prob_indep_20; rwa [shift_equiv_modulus _ ρ hS.eqv indep_pair_finite] at this)
    rw [dist_comm, log_sq_ceiling, shift_equiv_modulus _ ρ hS.eqv indep_pair_finite]
    exact this
  have d₀ := side A C₀ pi_pow_mem_A theta_function_evaluation_at_scaled_point (indep_of_measurable_left iC (by main_implication_chain_3_holds_equivalence_block_matrix_properti)).symm b₀
  have d₁ := side _ _ uS h_shift_val (indep_of_measurable_left h_shift_result_3 (by main_implication_chain_3_holds_equivalence_block_matrix_properti)).symm b₁
  rw [barycenter_eq_of_equivalent (Z := shifted_pair (fun ω => A ω + B ω) B) (Z' := shifted_pair A B) (by main_implication_chain_3_holds_equivalence_block_matrix_properti) (fun ω ω' e => by
    simp only [shifted_pair, Prod.mk.injEq] at e ⊢
    exact ⟨by simpa [e.2] using e.1, e.2⟩)] at d₁
  have block_2 : ∀ A' C', uniform_random_variable A' → uniform_random_variable C' → Indep A' C' →
      Indep (shifted_pair A' C') (shifted_pair W' B) →
      (ρ • T.q j C' ⊞₂ s.lam.toNNReal • kernel_quotient_path_construction W fun ω => A' ω + C' ω) ⊞₂
          psi_alpha s.lam.toNNReal ρ yo (shift_label W' (lift_vec_to_O B)) B =
        ρ • (T.q j C' ⊞₂ yo W') ⊞₂
          s.lam.toNNReal • kernel_quotient_path_construction W (shifted_pair (fun ω => A' ω + C' ω) (shift_label W' (lift_vec_to_O B))) :=
      fun A' C' prob_indep h_sqrt_bound_16 h_kernel_nonzero_9 b => by
    obtain ⟨h_shift_result_4, shift_result⟩ := shift prob_indep h_kernel_nonzero_9 (indep_self C')
    have i := indep_of_measurable_left (indep_of_measurable_right b
      (by main_implication_chain_3_holds_equivalence_block_matrix_properti : measurable_wrt (shifted_pair C' fun ω => A' ω + C' ω) (shifted_pair A' C')))
      (by main_implication_chain_3_holds_equivalence_block_matrix_properti : measurable_wrt (shifted_pair W' (shift_label W' (lift_vec_to_O B))) (shifted_pair W' B))
    have hW : shift_label (shift_label W' (lift_vec_to_O B)) (fun ω => -lift_vec_to_O B ω) = W' :=
      funext fun ω => by simp only [shift_label]; push_cast; ring
    rw [psi_alpha, hW, ← (pythagorean_indep_families i ((root_of_unity_map.apply_satisfies _ h_sqrt_bound_16).smul ρ) ((loc_implies_of_construction h_shift_result_4.1).smul _)
      ((indep_box_projection_eq shift_result.symm ((root_of_unity_map.apply_satisfies _ h_sqrt_bound_16).smul ρ) (equivariant_smul_measurable root_of_unity_map.eqv h_sqrt_bound_16 (indep_self _) ρ)
        (equivariant_smul_measurable W_is_equiv h_shift_result_4 (indep_self _) _)).2 ((loc_implies_of_construction h_shift_result_4.1).smul _))
      (equivariant_smul_measurable root_of_unity_map.eqv h_sqrt_bound_16 (indep_left _ _) ρ) (equivariant_smul_measurable W_is_equiv h_shift_result_4 (indep_right _ _) _)
      (equivariant_smul_measurable hS.eqv h_val_eq_one (indep_left _ _) ρ) (equivariant_smul_measurable W_is_equiv prob_indep_bound_2.1 (indep_right _ _) _)).2.2,
      ← smul_dist_add, ← smul_dist_add,
      ← (indep_pair_map_add_and_orthogonal (indep_of_measurable_left (indep_of_measurable_right i (indep_right _ _)) (indep_right _ _))).1]
  have hF : kernel_quotient_path_construction W (shifted_pair (fun ω => A ω + B ω + (C₀ ω + ((shift_label W' (lift_vec_to_O B) ω).val - B ω : ZMod (p ^ n))))
      (shift_label W' (lift_vec_to_O B))) =
      kernel_quotient_path_construction W (shifted_pair (fun ω => A ω + C₀ ω) (shift_label W' (lift_vec_to_O B))) := by
    refine W_eq_of_mutual_equiv (fun ω ω' e => ?_) (fun ω ω' e => ?_) <;>
      simp only [shifted_pair, Prod.mk.injEq] at e ⊢ <;> refine ⟨?_, e.2⟩
    · linear_combination e.1 + congrArg (fun x : ZMod q => (x.val : ZMod (p ^ n))) e.2
    · linear_combination e.1 - congrArg (fun x : ZMod q => (x.val : ZMod (p ^ n))) e.2
  have core := (conditional_expectation_is_contraction (shifted_pair A B) _ _).trans_eq (congrArg₂ dist
    (block_2 _ _ uS h_shift_val (indep_of_measurable_left h_shift_result_3 (by main_implication_chain_3_holds_equivalence_block_matrix_properti)).symm b₁)
    (block_2 A C₀ pi_pow_mem_A theta_function_evaluation_at_scaled_point (indep_of_measurable_left iC (by main_implication_chain_3_holds_equivalence_block_matrix_properti)).symm b₀))
  rw [hF] at core
  have galois_topology_filter := Z_satisfies_relation (by linarith [h.U36_one_plus_U_bound]) h.log_card_zmod_pow_le_J_sieve_parameter_estimates_3 root_of_unity_map.eqv (phi_app_le_iff.1 (T.q_satisfies_weight_condition j hj)) h_shift_val constant_times_variable
    ((entropy_monotone_in_event (B := fun ω => lift_vec_to_O (shift_label W' (lift_vec_to_O B)) ω ≠ lift_vec_to_O W' ω + lift_vec_to_O B ω) fun ω kernel_nonzero_2 heq => kernel_nonzero_2 (by
      have := congrArg (fun z : ℤ => (z : ZMod (p ^ n))) heq
      simp only [lift_vec_to_O, Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val] at this
      beta_reduce
      linear_combination this)).trans
      ((exceptional_set_degree_bound (V := lift_vec_to_O B) h_val_eq_one (indep_of_measurable_left h_indep_17 (by main_implication_chain_3_holds_equivalence_block_matrix_properti)) (m := (p : ℝ) ^ n)
        fun ω => by exact_mod_cast zmod_lift_abs_le_q B ω).trans (h_pow_bound_8.trans
        (pow_le_pow_of_le_one (inv_nonneg.2 (by linarith [h.U36_one_plus_U_bound]))
          (inv_le_one_of_one_le₀ (by linarith [h.U36_one_plus_U_bound])) (by norm_num)))))
  have kw := h.rho_times_le_one_sieve_parameter_estimates_3 h.lam_scaled_by_normalized_value_bounds.2
  have complexity_ratio : _ ≤ δ + 1 := ((dist_triangle _ _ _).trans (add_le_add
    ((add_left_lipschitz _ _ (yo W')).trans galois_topology_filter)
    (hS.eval_composed_with_w_nonzero W' h_val_eq_one C₀ theta_function_evaluation_at_scaled_point (indep_of_measurable_left iC (indep_left _ _))))).trans (by linarith)
  have g₁ := Real.le_sqrt_of_sq_le (model_from_valuation_and_family _ uS).2
  have g₀ := Real.le_sqrt_of_sq_le (model_from_valuation_and_family A pi_pow_mem_A).2
  rw [dist_comm] at g₁ d₀
  exact (dist_triangle4 _ _ _ _).trans ((add_le_add (add_le_add ((add_left_lipschitz _ _ _).trans g₁)
    ((dist_triangle4 _ _ _ _).trans (add_le_add (add_le_add d₁
      (core.trans ((add_left_lipschitz _ _ _).trans
      ((normed_smul_metric_space.dist_smul_nnreal _ _ _).trans_le (mul_le_mul_of_nonneg_left complexity_ratio ρ.coe_nonneg))))) d₀)))
        ((add_left_lipschitz _ _ _).trans g₀)).trans_eq (by ring))

theorem approximation_distance_bound_sieve_projection_bounds_4 (hq : Real.log (Fintype.card (ZMod q)) ≤ s.J) {m : ℝ}
    (hP : two_condition_approximation_structure T j δ m yo)
    {q' : ℕ} [NeZero q'] (hm : (p : ℝ) ^ n ≤ m) (hm' : (q' : ℝ) ≤ m)
    {X : product_finite_type → ZMod q} {X' : product_finite_type → ZMod q'} {E : product_finite_type → ZMod (p ^ n)}
    (prob_indep_bound_2 : uniform_random_variable X) (sub_zero_one : uniform_random_variable E) (hi : Indep X (shifted_pair E X'))
    (hat : probability_x (fun ω => E ω ≠ slice_by_fixed_q _ (lift_vec_to_O X') ω) ≤ s.J⁻¹ ^ 3) :
    dist (preserves_truncation X' (ρ • yo X ⊞₂ s.lam_eq • kernel_quotient_path_construction W (shift_label X (lift_vec_to_O X')))) (construct_height_function s.lam_eq ρ yo E) ≤
      ρ * (3 * δ + 1) := by
  obtain ⟨h_indep_19, iY⟩ := zmod_scaled_shift_preserves_uniform_and_independence (V := lift_vec_to_O X') prob_indep_bound_2 hi (by main_implication_chain_3_holds_equivalence_block_matrix_properti)
  have h_indep_join := indep_pair_uniform h_indep_19 sub_zero_one (indep_of_measurable_left iY (indep_left _ _))
  rw [shift_equiv_modulus s.lam_eq ρ hS.eqv h_indep_join, ← independent_conditional_expectation_coincides iY (indep_left E X') (orthogonality_of_full_construction s.lam_eq ρ hS.eqv h_indep_join), psi_alpha,
    ← independent_conditional_expectation_coincides hi (indep_right E X') (indep_add_mem (equivariant_smul_measurable hS.eqv prob_indep_bound_2 (indep_left _ _) ρ)
      (equivariant_smul_measurable W_is_equiv h_indep_19 (by main_implication_chain_3_holds_equivalence_block_matrix_properti) s.lam_eq))]
  refine (conditional_expectation_is_contraction _ _ _).trans ((add_left_lipschitz _ _ _).trans ?_)
  rw [normed_smul_metric_space.dist_smul_nnreal]
  refine mul_le_mul_of_nonneg_left ?_ ρ.coe_nonneg
  rw [show shift_label (shift_label X (lift_vec_to_O X')) (fun ω => -lift_vec_to_O E ω) =
    shift_label X (fun ω => lift_vec_to_O X' ω - lift_vec_to_O E ω) from funext fun ω => by simp only [shift_label]; push_cast; ring]
  have almost_everywhere_combined_bound := hP.one X (fun ω => lift_vec_to_O X' ω - lift_vec_to_O (slice_by_fixed_q (p ^ n) (lift_vec_to_O X')) ω) prob_indep_bound_2
    (indep_of_measurable_left hi (by main_implication_chain_3_holds_equivalence_block_matrix_properti)) fun ω => by
    have h₁ : (lift_vec_to_O (slice_by_fixed_q (p ^ n) (lift_vec_to_O X')) ω : ℝ) ≤ (p : ℝ) ^ n := by exact_mod_cast zmod_lift_le_q _ ω
    refine ⟨(pow_dvd_pow _ hj).trans ?_, ?_⟩
    · rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, zmod_lift_roundtrip_sieve_projection_bounds]
      simp [slice_by_fixed_q]
    · rw [Int.cast_sub, abs_le]
      constructor <;> linarith [zmod_lift_le_q X' ω, zmod_lift_nonneg (slice_by_fixed_q (p ^ n) (lift_vec_to_O X')) ω, zmod_lift_nonneg X' ω]
  have galois_topology_filter := Z_satisfies_relation (by linarith [h.U36_one_plus_U_bound]) hq hS.eqv hS.up
    (zmod_scaled_shift_preserves_uniform_and_independence (V := (fun ω => lift_vec_to_O X' ω - lift_vec_to_O (slice_by_fixed_q (p ^ n) (lift_vec_to_O X')) ω)) prob_indep_bound_2 hi (by main_implication_chain_3_holds_equivalence_block_matrix_properti)).1
    (zmod_scaled_shift_preserves_uniform_and_independence (V := (fun ω => lift_vec_to_O X' ω - lift_vec_to_O E ω)) prob_indep_bound_2 hi (by main_implication_chain_3_holds_equivalence_block_matrix_properti)).1
    ((entropy_monotone_in_event fun ω kernel_nonzero_2 heq => kernel_nonzero_2 (by simp only [shift_label, lift_vec_to_O, heq])).trans hat)
  have kw := h.rho_times_le_one_sieve_parameter_estimates_3 h.lam_scaled_by_normalized_value_bounds.2
  have := dist_triangle (yo X) (yo (shift_label X (fun ω => lift_vec_to_O X' ω - lift_vec_to_O (slice_by_fixed_q (p ^ n) (lift_vec_to_O X')) ω)))
    (yo (shift_label X (fun ω => lift_vec_to_O X' ω - lift_vec_to_O E ω)))
  rw [dist_comm] at almost_everywhere_combined_bound
  linarith

end entropy_decomposition_determinant.probabilistic_independence_bounds.sieve_projection_bounds
