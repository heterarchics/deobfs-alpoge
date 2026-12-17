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

theorem high {lam η : ℝ} {T : flat_sequence W n lam η} {yh : (saturation_set → ZMod (p ^ n)) → W.M.F} (hy : Eqv yh)
    {c : ℝ≥0} (hc : lam ≤ c)
    {δ₁ δ₂ D ν : ℝ} (up : approx_pair_shift_probabilistic_independence_bounds_2 δ₁ yh fun E => lam.toNNReal • gamma_condition W E)
    (affine_transform : ∀ E E', proper_analytic_action_data (pair_height_add E E') →
      dist (c • T.G j E' ⊞₂ yh (height_inv_real_le_two E E' p)) (c • T.G j E' ⊞₂ yh E) ≤ δ₂)
    (hD : ∀ E E' : saturation_set → ZMod (p ^ n), proper_analytic_action_data E → proper_analytic_action_data E' →
      p_adic_norm_formula (lam.toNNReal • gamma_condition W E ⊞₂ c • T.G j E') ≤ D)
    (hν : ∀ E, proper_analytic_action_data E → p_adic_norm_formula (proj_onto_set (yh E)) ≤ ν) :
    approx_pair_shift_probabilistic_independence_bounds_2 (δ₁ + 2 * δ₂ + 2 * √(2 * D * ν)) yh fun E => lam.toNNReal • T.f j E := by
  intro E E' hu
  beta_reduce
  obtain ⟨sub_zero_one, h_indep_surj, h_indep_18⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hu
  obtain ⟨E'', h_bound_77, i''⟩ := integer_module_rank_bound (ZMod (p ^ n)) hu.1
  have i₁ := indep_pair_swap_sieve_projection_bounds i'' h_indep_18
  have h_indep_trans_2 := indep_of_measurable_left i'' (array_satisfies_property_with_shift _ _)
  obtain ⟨h_basis_ext_2, iL⟩ : proper_analytic_action_data (height_inv_real_le_two E' E'' p) ∧ Indep (height_inv_real_le_two E' E'' p) (pair_height_add E'' E) :=
    shift (f := fun ω => ((p : ℤ) : ZMod (p ^ n)) * E'' ω) h_indep_surj i₁ (by main_implication_chain_3_holds_equivalence_block_matrix_properties)
  have indep_trans_right := indep_of_measurable_left iL (array_satisfies_property_with_shift _ _)
  have i₂ := indep_pair_swap_sieve_projection_bounds i₁ h_indep_trans_2
  have i₃ := indep_pair_swap_sieve_projection_bounds iL h_indep_trans_2
  obtain ⟨pi_pow_mem_A, iA⟩ := shift sub_zero_one i₂ (array_satisfies_property_with_shift E' E'')
  obtain ⟨h_prob_indep_16, identity_in_set⟩ := shift sub_zero_one i₃ (array_satisfies_property_with_shift (height_inv_real_le_two E' E'' p) E'')
  have measurable_shifted_pair : measurable_wrt (pair_height_add (height_inv_real_le_two E' E'' p) E'') (pair_height_add E' E'') := fun ω ω' e => by
    simp only [pair_height_add, Prod.mk.injEq] at e ⊢
    simp [height_inv_real_le_two, e.1, e.2]
  have indep_pair_bound_2 := indep_of_measurable_left iA measurable_shifted_pair
  have integral_closure_ring_hom := indep_pair_swap_sieve_projection_bounds (indep_pair_swap_sieve_projection_bounds indep_pair_bound_2 indep_trans_right) (indep_of_measurable_left indep_pair_bound_2 (array_satisfies_property_with_shift _ _))
  have growth_factor_expr := indep_pair_swap_sieve_projection_bounds (indep_pair_swap_sieve_projection_bounds identity_in_set indep_trans_right) (indep_of_measurable_left identity_in_set (array_satisfies_property_with_shift _ _))
  have filter_bilinear_form_step := indep_of_measurable_left (indep_pair_swap_sieve_projection_bounds identity_in_set indep_trans_right) (indep_pair_transitivity (Z_satisfies_property_with_shift _ _) (array_satisfies_property_with_shift _ _))
  have norm_estimate_quadratic_remainder := indep_of_measurable_left (indep_pair_swap_sieve_projection_bounds i₃ indep_trans_right) (indep_pair_transitivity (Z_satisfies_property_with_shift _ _) (array_satisfies_property_with_shift _ _))
  have h_finite_place_log := (loc_implies_of_construction (W := W) h_basis_ext_2.1).smul lam.toNNReal
  have Z_is_equivalence := T.G_satisfies_property j hj.le
  have norm_squared_bound := (Z_is_equivalence.valid_implies_well_formed _ h_bound_77).smul c
  have bad_reduction_condition : ∀ A, proper_analytic_action_data A → Indep (height_inv_real_le_two E' E'' p) (pair_height_add E'' A) →
      lam.toNNReal • gamma_condition W (height_inv_real_le_two E' E'' p) ⊞₂ (c • T.G j E'' ⊞₂ yh A) =
        (lam.toNNReal • gamma_condition W (height_inv_real_le_two E' E'' p) ⊞₂ c • T.G j E'') ⊞₂ yh A := fun A pi_pow_mem_A hi =>
    (dist_add_indep_eq hi h_finite_place_log (measurable_smul_closed (W_Z_satisfies_predicate h_basis_ext_2.1) _) (equivariant_smul_measurable Z_is_equivalence.eqv h_bound_77 (array_satisfies_property_with_shift _ _) c)
      ((hy.span_implies pi_pow_mem_A).mono (Z_satisfies_property_with_shift _ _))).2
  have galois_root_adjoin : ∀ A, proper_analytic_action_data A → Indep E'' (pair_height_add (height_inv_real_le_two E' E'' p) A) →
      c • T.G j E'' ⊞₂ (yh A ⊞₂ lam.toNNReal • gamma_condition W (height_inv_real_le_two E' E'' p)) =
        (lam.toNNReal • gamma_condition W (height_inv_real_le_two E' E'' p) ⊞₂ c • T.G j E'') ⊞₂ yh A := fun A pi_pow_mem_A hi => by
    rw [op_commutativity (yh A), (dist_add_indep_eq hi norm_squared_bound (equivariant_smul_measurable Z_is_equivalence.eqv h_bound_77 (Z_independent_of_itself _) c)
      (measurable_smul_closed ((W_Z_satisfies_predicate h_basis_ext_2.1).mono (array_satisfies_property_with_shift _ _)) _) ((hy.span_implies pi_pow_mem_A).mono (Z_satisfies_property_with_shift _ _))).2,
      op_commutativity (c • T.G j E'')]
  have line := T.prob_indep_bound_4 j hj c hc E' E'' (lin_indep_pair_nonzero h_indep_surj h_bound_77 (indep_of_measurable_left i₁ (array_satisfies_property_with_shift _ _)))
  have fx := predicate_closed_under_addition_sieve_projection_bounds (measurable_smul_closed ((W_Z_satisfies_predicate h_basis_ext_2.1).mono (measurable_transitivity (array_satisfies_property_with_shift _ _) measurable_shifted_pair)) lam.toNNReal)
      (equivariant_smul_measurable Z_is_equivalence.eqv h_bound_77 (Z_satisfies_property_with_shift _ _) c)
  have iterate_99 := (indep_box_projection_eq indep_trans_right h_finite_place_log (measurable_smul_closed (W_Z_satisfies_predicate h_basis_ext_2.1) _)
    (equivariant_smul_measurable Z_is_equivalence.eqv h_bound_77 (Z_independent_of_itself _) c)).2 norm_squared_bound
  have product_sum_eval : is_nonpositive_on_special_set (preserves_truncation E' (lam.toNNReal • gamma_condition W (height_inv_real_le_two E' E'' p) ⊞₂ c • T.G j E'')) := by
    rw [line]; exact ((T.transform_G_has_property j hj).valid_implies_well_formed _ h_indep_surj).smul _
  have proj : ∀ A, proper_analytic_action_data A → Indep (pair_height_add E' E'') A →
      dist (preserves_truncation (pair_height_add E' A) ((lam.toNNReal • gamma_condition W (height_inv_real_le_two E' E'' p) ⊞₂ c • T.G j E'') ⊞₂ yh A))
        (lam.toNNReal • T.f j E' ⊞₂ yh A) ≤ √(2 * D * ν) := fun A pi_pow_mem_A hi => by
    have := convolution_projection_error_bound (D := D) (ν := ν) hi (array_satisfies_property_with_shift E' E'') (Z_independent_of_itself A) fx
      (hy.span_implies pi_pow_mem_A) iterate_99 product_sum_eval
      (hD _ _ h_basis_ext_2 h_bound_77) (by rw [conditional_expectation_fixpoint (hy.span_implies pi_pow_mem_A)]; exact hν A pi_pow_mem_A)
    rwa [line, conditional_expectation_fixpoint (hy.span_implies pi_pow_mem_A)] at this
  have part : measurable_wrt (pair_height_add E' E) (pair_height_add E' fun ω => E ω + E' ω) := fun ω ω' e => by
    simp only [pair_height_add, Prod.mk.injEq] at e ⊢
    exact ⟨e.1, by simpa [e.1] using e.2⟩
  have d₁ := proj _ pi_pow_mem_A iA.symm
  rw [barycenter_eq_of_equivalent (by main_implication_chain_3_holds_equivalence_block_matrix_properties) part] at d₁
  have d₂ := proj E sub_zero_one i₂.symm
  have hδ₂ := dist_nonneg.trans (affine_transform E E'' (lin_indep_pair_nonzero sub_zero_one h_bound_77 h_indep_trans_2.symm))
  rw [op_commutativity (yh _), op_commutativity (yh E)]
  refine (dist_triangle4 _ _ _ _).trans ((add_le_add (add_le_add ((dist_comm _ _).trans_le d₁)
    ((conditional_expectation_is_contraction (pair_height_add E' E) _ _).trans (?_ : _ ≤ δ₁ + δ₂))) d₂).trans (by linarith))
  have h_span_additive : height_inv_real_le_two (fun ω => E ω + E' ω) E'' p = fun ω => E ω + height_inv_real_le_two E' E'' p ω :=
    funext fun ω => by simp only [height_inv_real_le_two]; ring
  have iterate_bound_by_next_a := affine_transform _ _ (lin_indep_pair_nonzero pi_pow_mem_A h_bound_77 (indep_of_measurable_left iA (Z_satisfies_property_with_shift _ _)))
  rw [h_span_additive] at iterate_bound_by_next_a
  have pushforward_lie_algebra := up E (height_inv_real_le_two E' E'' p) (lin_indep_pair_nonzero sub_zero_one h_basis_ext_2 (indep_of_measurable_left i₃ (array_satisfies_property_with_shift _ _)))
  rw [← bad_reduction_condition _ pi_pow_mem_A integral_closure_ring_hom, ← galois_root_adjoin E sub_zero_one norm_estimate_quadratic_remainder]
  exact (dist_triangle _ _ _).trans ((add_le_add
    ((add_right_lipschitz_sieve_projection_bounds _ _ _).trans ((dist_comm _ _).trans_le iterate_bound_by_next_a))
    (show _ ≤ δ₁ by rw [bad_reduction_condition _ h_prob_indep_16 growth_factor_expr, ← galois_root_adjoin _ h_prob_indep_16 filter_bilinear_form_step]; exact (add_right_lipschitz_sieve_projection_bounds _ _ _).trans pushforward_lie_algebra)).trans
      (by linarith))

variable {s : Sc} {C₀ : ℕ} (h : automorphic_data_axioms s n C₀ p) {T : flat_sequence W n s.lam s.inv_sq} {q : ℕ} [NeZero q] {δ : ℝ}
  {yo : (saturation_set → ZMod q) → W.M.F} (hS : approx_condition_A T j δ yo) {ρ : ℝ≥0}
include h hS

theorem low (h_pow_bound_3 : (p : ℝ) ^ n / q ≤ s.J⁻¹ ^ 5) (hρ : 1 ≤ ρ) {D ν : ℝ}
    (hD : ∀ E E' : saturation_set → ZMod (p ^ n), proper_analytic_action_data E → proper_analytic_action_data E' → p_adic_norm_formula (ρ • T.q j E ⊞₂ s.lam_eq • gamma_condition W E') ≤ D)
    (hν : ∀ E : saturation_set → ZMod (p ^ n), proper_analytic_action_data E → p_adic_norm_formula (proj_onto_set (conditional_modular_form_map s.lam_eq ρ yo E)) ≤ ν) :
    approx_pair_shift_probabilistic_independence_bounds_2 (ρ * (δ + 1) + 2 * (√(2 * D * ν) + √(s.lam ^ 2 / ρ)))
      (fun E => s.lam_eq • T.G (j + 1) E) (conditional_modular_form_map s.lam_eq ρ yo) := by
  intro A B hu
  simp only [Sc.lam_eq] at hD hν ⊢
  obtain ⟨pi_pow_mem_A, h_prob_indep_16, h_prob_indep_11⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hu
  obtain ⟨W', h_val_eq_one, ring_homomorphism_composition_special_vectors_and_weights⟩ := integer_module_rank_bound (ZMod q) hu.1
  obtain ⟨C₀, complex_span_of_rational_lattice, iC⟩ := integer_module_rank_bound (ZMod (p ^ n)) (h_val_eq_one.1.pair_height_add hu.1)
  have h_indep_6 : Indep W' B := indep_of_measurable_left ring_homomorphism_composition_special_vectors_and_weights (Z_satisfies_property_with_shift _ _)
  have prob_indep_bound := zmod_scaled_shift_preserves_uniform_and_independence (V := inv_apply_2 B) h_val_eq_one h_indep_6 (by main_implication_chain_3_holds_equivalence_block_matrix_properties)
  have indep_pair_finite := lin_indep_pair_nonzero prob_indep_bound.1 h_prob_indep_16 prob_indep_bound.2
  have indep_pair_bound_2 := indep_pair_swap_sieve_projection_bounds (indep_of_measurable_left ring_homomorphism_composition_special_vectors_and_weights (indep_pair_transitivity (Z_satisfies_property_with_shift _ _) (array_satisfies_property_with_shift _ _))) h_prob_indep_11.symm
  obtain ⟨uS, algebra_map_to_quotient⟩ := shift pi_pow_mem_A indep_pair_bound_2 (Z_satisfies_property_with_shift W' B)
  obtain ⟨h_shift_val, h_shift_result_3⟩ := shift (f := fun ω => ((coprimality_of_Z_up W' (inv_apply_2 B) ω).val - B ω : ZMod (p ^ n))) complex_span_of_rational_lattice iC
    fun ω ω' e => by simp only [pair_height_add, Prod.mk.injEq] at e; simp only [coprimality_of_Z_up, inv_apply_2, e.1, e.2.2]
  obtain ⟨constant_times_variable, -⟩ := shift (f := fun ω => ((W' ω).val : ZMod (p ^ n))) complex_span_of_rational_lattice
    (indep_of_measurable_left iC (array_satisfies_property_with_shift _ _)) fun ω ω' e => by simp only [e]
  have base : ∀ {A' C' : saturation_set → ZMod (p ^ n)}, Indep C' (pair_height_add A' (pair_height_add W' B)) → Indep A' (pair_height_add W' B) →
      Indep (pair_height_add A' C') (pair_height_add W' B) := fun h h' =>
    indep_of_measurable_right (h.shift_associativity h').1 (indep_pair_transitivity (Z_satisfies_property_with_shift _ _) (array_satisfies_property_with_shift _ _))
  have b₀ := base (indep_of_measurable_left iC (by main_implication_chain_3_holds_equivalence_block_matrix_properties)) indep_pair_bound_2
  have b₁ := base (indep_of_measurable_left h_shift_result_3 (by main_implication_chain_3_holds_equivalence_block_matrix_properties)) algebra_map_to_quotient
  have basis_product := T.h_nonpositive_field j hj ρ hρ
  have root_of_unity_map := T.h_eqv_measurable j hj
  have side : ∀ A' C', proper_analytic_action_data A' → proper_analytic_action_data C' → Indep A' C' → Indep (pair_height_add A' C') (pair_height_add W' B) →
      dist (meet_ladder W s.lam.toNNReal (fun E' => ρ • T.q j E') A' ⊞₂ conditional_modular_form_map s.lam.toNNReal ρ yo B)
        (preserves_truncation (pair_height_add A' B) ((ρ • T.q j C' ⊞₂ s.lam.toNNReal • gamma_condition W fun ω => A' ω + C' ω) ⊞₂
          psi_alpha s.lam.toNNReal ρ yo (coprimality_of_Z_up W' (inv_apply_2 B)) B)) ≤
          √(2 * D * ν) := fun A' C' prob_indep h_sqrt_bound_4 h_kernel_nonzero_10 b => by
    obtain ⟨h_shift_result_4, shift_result⟩ := shift prob_indep h_kernel_nonzero_10 (Z_independent_of_itself C')
    have map_int_poly_to_rat := equiv_map_expansion (equivariant_smul_preserves_equivariance root_of_unity_map.eqv ρ) s.lam.toNNReal (lin_indep_pair_nonzero prob_indep h_sqrt_bound_4 h_kernel_nonzero_10)
    have := convolution_projection_error_bound (D := D) (ν := ν) (indep_of_measurable_left b (by main_implication_chain_3_holds_equivalence_block_matrix_properties))
      (array_satisfies_property_with_shift A' C') (Z_satisfies_property_with_shift _ B)
      (predicate_closed_under_addition_sieve_projection_bounds (equivariant_smul_measurable root_of_unity_map.eqv h_sqrt_bound_4 (Z_satisfies_property_with_shift _ _) ρ) (equivariant_smul_measurable W_is_equiv h_shift_result_4 (by main_implication_chain_3_holds_equivalence_block_matrix_properties) _))
      (orthogonality_of_full_construction _ ρ hS.eqv indep_pair_finite) ((indep_box_projection_eq shift_result.symm ((root_of_unity_map.valid_implies_well_formed _ h_sqrt_bound_4).smul ρ)
        (equivariant_smul_measurable root_of_unity_map.eqv h_sqrt_bound_4 (Z_independent_of_itself _) ρ) (equivariant_smul_measurable W_is_equiv h_shift_result_4 (Z_independent_of_itself _) _)).2
          ((loc_implies_of_construction h_shift_result_4.1).smul _))
      (by have := (basis_product A' prob_indep).1; rwa [map_int_poly_to_rat] at this) (hD _ _ h_sqrt_bound_4 h_shift_result_4)
      (by have := hν B h_prob_indep_16; rwa [shift_equiv_modulus _ ρ hS.eqv indep_pair_finite] at this)
    rw [dist_comm, map_int_poly_to_rat, shift_equiv_modulus _ ρ hS.eqv indep_pair_finite]
    exact this
  have d₀ := side A C₀ pi_pow_mem_A complex_span_of_rational_lattice (indep_of_measurable_left iC (by main_implication_chain_3_holds_equivalence_block_matrix_properties)).symm b₀
  have d₁ := side _ _ uS h_shift_val (indep_of_measurable_left h_shift_result_3 (by main_implication_chain_3_holds_equivalence_block_matrix_properties)).symm b₁
  rw [barycenter_eq_of_equivalent (Z := pair_height_add (fun ω => A ω + B ω) B) (Z' := pair_height_add A B) (by main_implication_chain_3_holds_equivalence_block_matrix_properties) (fun ω ω' e => by
    simp only [pair_height_add, Prod.mk.injEq] at e ⊢
    exact ⟨by simpa [e.2] using e.1, e.2⟩)] at d₁
  have butterfly_exchange_law : ∀ A' C', proper_analytic_action_data A' → proper_analytic_action_data C' → Indep A' C' →
      Indep (pair_height_add A' C') (pair_height_add W' B) →
      (ρ • T.q j C' ⊞₂ s.lam.toNNReal • gamma_condition W fun ω => A' ω + C' ω) ⊞₂
          psi_alpha s.lam.toNNReal ρ yo (coprimality_of_Z_up W' (inv_apply_2 B)) B =
        ρ • (T.q j C' ⊞₂ yo W') ⊞₂
          s.lam.toNNReal • gamma_condition W (pair_height_add (fun ω => A' ω + C' ω) (coprimality_of_Z_up W' (inv_apply_2 B))) :=
      fun A' C' prob_indep h_sqrt_bound_4 h_kernel_nonzero_10 b => by
    obtain ⟨h_shift_result_4, shift_result⟩ := shift prob_indep h_kernel_nonzero_10 (Z_independent_of_itself C')
    have i := indep_of_measurable_left (indep_of_measurable_right b
      (by main_implication_chain_3_holds_equivalence_block_matrix_properties : measurable_wrt (pair_height_add C' fun ω => A' ω + C' ω) (pair_height_add A' C')))
      (by main_implication_chain_3_holds_equivalence_block_matrix_properties : measurable_wrt (pair_height_add W' (coprimality_of_Z_up W' (inv_apply_2 B))) (pair_height_add W' B))
    have hW : coprimality_of_Z_up (coprimality_of_Z_up W' (inv_apply_2 B)) (fun ω => -inv_apply_2 B ω) = W' :=
      funext fun ω => by simp only [coprimality_of_Z_up]; push_cast; ring
    rw [psi_alpha, hW, ← (pythagorean_indep_families i ((root_of_unity_map.valid_implies_well_formed _ h_sqrt_bound_4).smul ρ) ((loc_implies_of_construction h_shift_result_4.1).smul _)
      ((indep_box_projection_eq shift_result.symm ((root_of_unity_map.valid_implies_well_formed _ h_sqrt_bound_4).smul ρ) (equivariant_smul_measurable root_of_unity_map.eqv h_sqrt_bound_4 (Z_independent_of_itself _) ρ)
        (equivariant_smul_measurable W_is_equiv h_shift_result_4 (Z_independent_of_itself _) _)).2 ((loc_implies_of_construction h_shift_result_4.1).smul _))
      (equivariant_smul_measurable root_of_unity_map.eqv h_sqrt_bound_4 (array_satisfies_property_with_shift _ _) ρ) (equivariant_smul_measurable W_is_equiv h_shift_result_4 (Z_satisfies_property_with_shift _ _) _)
      (equivariant_smul_measurable hS.eqv h_val_eq_one (array_satisfies_property_with_shift _ _) ρ) (equivariant_smul_measurable W_is_equiv prob_indep_bound.1 (Z_satisfies_property_with_shift _ _) _)).2.2,
      ← box_equivariant, ← box_equivariant,
      ← (indep_pair_map_add_and_orthogonal (indep_of_measurable_left (indep_of_measurable_right i (Z_satisfies_property_with_shift _ _)) (Z_satisfies_property_with_shift _ _))).1]
  have hF : gamma_condition W (pair_height_add (fun ω => A ω + B ω + (C₀ ω + ((coprimality_of_Z_up W' (inv_apply_2 B) ω).val - B ω : ZMod (p ^ n))))
      (coprimality_of_Z_up W' (inv_apply_2 B))) =
      gamma_condition W (pair_height_add (fun ω => A ω + C₀ ω) (coprimality_of_Z_up W' (inv_apply_2 B))) := by
    refine W_eq_of_mutual_equiv (fun ω ω' e => ?_) (fun ω ω' e => ?_) <;>
      simp only [pair_height_add, Prod.mk.injEq] at e ⊢ <;> refine ⟨?_, e.2⟩
    · linear_combination e.1 + congrArg (fun x : ZMod q => (x.val : ZMod (p ^ n))) e.2
    · linear_combination e.1 - congrArg (fun x : ZMod q => (x.val : ZMod (p ^ n))) e.2
  have core := (conditional_expectation_is_contraction (pair_height_add A B) _ _).trans_eq (congrArg₂ dist
    (butterfly_exchange_law _ _ uS h_shift_val (indep_of_measurable_left h_shift_result_3 (by main_implication_chain_3_holds_equivalence_block_matrix_properties)).symm b₁)
    (butterfly_exchange_law A C₀ pi_pow_mem_A complex_span_of_rational_lattice (indep_of_measurable_left iC (by main_implication_chain_3_holds_equivalence_block_matrix_properties)).symm b₀))
  rw [hF] at core
  have fiber_norm_scaling := Z_satisfies_relation (by linarith [h.U36_one_plus_U_bound]) h.log_card_zmod_p_pow_n_le_J root_of_unity_map.eqv (iff_not_succ.1 (T.Q_leq_hom_subgroup j hj)) h_shift_val constant_times_variable
    ((density_monotone_equidistribution_zeta_properties_3 (B := fun ω => inv_apply_2 (coprimality_of_Z_up W' (inv_apply_2 B)) ω ≠ inv_apply_2 W' ω + inv_apply_2 B ω) fun ω kernel_nonzero heq => kernel_nonzero (by
      have := congrArg (fun z : ℤ => (z : ZMod (p ^ n))) heq
      simp only [inv_apply_2, Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val] at this
      beta_reduce
      linear_combination this)).trans
      ((exceptional_set_degree_bound (V := inv_apply_2 B) h_val_eq_one (indep_of_measurable_left h_indep_6 (by main_implication_chain_3_holds_equivalence_block_matrix_properties)) (m := (p : ℝ) ^ n)
        fun ω => by exact_mod_cast zmod_lift_abs_le_q B ω).trans (h_pow_bound_3.trans
        (pow_le_pow_of_le_one (inv_nonneg.2 (by linarith [h.U36_one_plus_U_bound]))
          (inv_le_one_of_one_le₀ (by linarith [h.U36_one_plus_U_bound])) (by norm_num)))))
  have kw := h.rho_times_defect_at_most_one h.ceiling_of_times_lam.2
  have complexity_ratio : _ ≤ δ + 1 := ((dist_triangle _ _ _).trans (add_le_add
    ((add_left_lipschitz _ _ (yo W')).trans fiber_norm_scaling)
    (hS.bounded_of_succ W' h_val_eq_one C₀ complex_span_of_rational_lattice (indep_of_measurable_left iC (array_satisfies_property_with_shift _ _))))).trans (by linarith)
  have g₁ := Real.le_sqrt_of_sq_le (basis_product _ uS).2
  have g₀ := Real.le_sqrt_of_sq_le (basis_product A pi_pow_mem_A).2
  rw [dist_comm] at g₁ d₀
  exact (dist_triangle4 _ _ _ _).trans ((add_le_add (add_le_add ((add_left_lipschitz _ _ _).trans g₁)
    ((dist_triangle4 _ _ _ _).trans (add_le_add (add_le_add d₁
      (core.trans ((add_left_lipschitz _ _ _).trans
      ((normed_smul_metric_space.dist_smul_nnreal _ _ _).trans_le (mul_le_mul_of_nonneg_left complexity_ratio ρ.coe_nonneg))))) d₀)))
        ((add_left_lipschitz _ _ _).trans g₀)).trans_eq (by ring))

theorem distance_bound_with_independence (hq : Real.log (Fintype.card (ZMod q)) ≤ s.J) {m : ℝ}
    (hP : two_condition_approximation_structure T j δ m yo)
    {q' : ℕ} [NeZero q'] (hm : (p : ℝ) ^ n ≤ m) (hm' : (q' : ℝ) ≤ m)
    {X : saturation_set → ZMod q} {X' : saturation_set → ZMod q'} {E : saturation_set → ZMod (p ^ n)}
    (prob_indep_bound : proper_analytic_action_data X) (sub_zero_one : proper_analytic_action_data E) (hi : Indep X (pair_height_add E X'))
    (hat : probability_x (fun ω => E ω ≠ real_span_lie _ (inv_apply_2 X') ω) ≤ s.J⁻¹ ^ 3) :
    dist (preserves_truncation X' (ρ • yo X ⊞₂ s.lam_eq • gamma_condition W (coprimality_of_Z_up X (inv_apply_2 X')))) (conditional_modular_form_map s.lam_eq ρ yo E) ≤
      ρ * (3 * δ + 1) := by
  obtain ⟨h_indep_8, iY⟩ := zmod_scaled_shift_preserves_uniform_and_independence (V := inv_apply_2 X') prob_indep_bound hi (by main_implication_chain_3_holds_equivalence_block_matrix_properties)
  have h_indep_join_2 := lin_indep_pair_nonzero h_indep_8 sub_zero_one (indep_of_measurable_left iY (array_satisfies_property_with_shift _ _))
  rw [shift_equiv_modulus s.lam_eq ρ hS.eqv h_indep_join_2, ← independent_conditional_expectation_coincides iY (array_satisfies_property_with_shift E X') (orthogonality_of_full_construction s.lam_eq ρ hS.eqv h_indep_join_2), psi_alpha,
    ← independent_conditional_expectation_coincides hi (Z_satisfies_property_with_shift E X') (predicate_closed_under_addition_sieve_projection_bounds (equivariant_smul_measurable hS.eqv prob_indep_bound (array_satisfies_property_with_shift _ _) ρ)
      (equivariant_smul_measurable W_is_equiv h_indep_8 (by main_implication_chain_3_holds_equivalence_block_matrix_properties) s.lam_eq))]
  refine (conditional_expectation_is_contraction _ _ _).trans ((add_left_lipschitz _ _ _).trans ?_)
  rw [normed_smul_metric_space.dist_smul_nnreal]
  refine mul_le_mul_of_nonneg_left ?_ ρ.coe_nonneg
  rw [show coprimality_of_Z_up (coprimality_of_Z_up X (inv_apply_2 X')) (fun ω => -inv_apply_2 E ω) =
    coprimality_of_Z_up X (fun ω => inv_apply_2 X' ω - inv_apply_2 E ω) from funext fun ω => by simp only [coprimality_of_Z_up]; push_cast; ring]
  have affine_transform := hP.one X (fun ω => inv_apply_2 X' ω - inv_apply_2 (real_span_lie (p ^ n) (inv_apply_2 X')) ω) prob_indep_bound
    (indep_of_measurable_left hi (by main_implication_chain_3_holds_equivalence_block_matrix_properties)) fun ω => by
    have h₁ : (inv_apply_2 (real_span_lie (p ^ n) (inv_apply_2 X')) ω : ℝ) ≤ (p : ℝ) ^ n := by exact_mod_cast zmod_lift_le_q _ ω
    refine ⟨(pow_dvd_pow _ hj).trans ?_, ?_⟩
    · rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, zmod_lift_roundtrip_sieve_projection_bounds]
      simp [real_span_lie]
    · rw [Int.cast_sub, abs_le]
      constructor <;> linarith [zmod_lift_le_q X' ω, zmod_lift_nonneg (real_span_lie (p ^ n) (inv_apply_2 X')) ω, zmod_lift_nonneg X' ω]
  have fiber_norm_scaling := Z_satisfies_relation (by linarith [h.U36_one_plus_U_bound]) hq hS.eqv hS.up
    (zmod_scaled_shift_preserves_uniform_and_independence (V := (fun ω => inv_apply_2 X' ω - inv_apply_2 (real_span_lie (p ^ n) (inv_apply_2 X')) ω)) prob_indep_bound hi (by main_implication_chain_3_holds_equivalence_block_matrix_properties)).1
    (zmod_scaled_shift_preserves_uniform_and_independence (V := (fun ω => inv_apply_2 X' ω - inv_apply_2 E ω)) prob_indep_bound hi (by main_implication_chain_3_holds_equivalence_block_matrix_properties)).1
    ((density_monotone_equidistribution_zeta_properties_3 fun ω kernel_nonzero heq => kernel_nonzero (by simp only [coprimality_of_Z_up, inv_apply_2, heq])).trans hat)
  have kw := h.rho_times_defect_at_most_one h.ceiling_of_times_lam.2
  have := dist_triangle (yo X) (yo (coprimality_of_Z_up X (fun ω => inv_apply_2 X' ω - inv_apply_2 (real_span_lie (p ^ n) (inv_apply_2 X')) ω)))
    (yo (coprimality_of_Z_up X (fun ω => inv_apply_2 X' ω - inv_apply_2 E ω)))
  rw [dist_comm] at affine_transform
  linarith

end entropy_decomposition_determinant.probabilistic_independence_bounds.sieve_projection_bounds
