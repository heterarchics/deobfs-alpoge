module

public import Proofs.spectral_approximation_main
public import Proofs.crt_independence_lift
public import Proofs.smoothed_dist_bounds
public import Proofs.lattice_pairing_reduction
public import Proofs.bilinear_distance_bounds
public import Proofs.outer_measure_properties
public import Proofs.independent_family_props
public import Proofs.independent_rename_partition
public import Proofs.vojta_zmod_two_decomposition
public import Proofs.probabilistic_independence_bounds_4
public import Proofs.reduction_map_monotonicity
public import Proofs.isometry_predicate_property
public import Proofs.joint_measure_shifts
public import Proofs.step_function_operations
public import Proofs.step_measure_moments

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.crt_lift_preservation_and_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def lift {D : Type} {Ω M : ℕ} (X : product_finite_type → vec_mod_q D Ω) (V : product_finite_type → vec_mod_q D M) : product_finite_type → vec_mod_q D (Ω * M) :=
  fun o j => (((X o j).val + Ω * (V o j).val : ℕ) : ZMod (Ω * M))

theorem snd_projection_preserves_property {D : Type} [Fintype D] [DecidableEq D] {Ω M : ℕ} [NeZero Ω] [NeZero M] (X : product_finite_type → vec_mod_q D Ω)
    (V : product_finite_type → vec_mod_q D M) (h : uniform_random_variable (shifted_pair X V)) : uniform_random_variable (lift X V) :=
  (sieve_data_structure_spectral_character_approximation.lift_top_mod_p_pow_r X V h).1

theorem lift_eval_decomposition (E : main_structure_spectral_character_approximation L) {Ω M : ℕ} [NeZero Ω] [NeZero M] (X : product_finite_type → vec_mod_q E.w.D Ω)
    (V : product_finite_type → vec_mod_q E.w.D M) (o : product_finite_type) :
    E.w.twisted_module_map 1 (lift X V) o = 1 * E.w.twisted_module_map 1 X o + (Ω : 𝓞 L) * lift_vec_to_O (E.w.basis_poly_term 1) (V o) := by
  simp only [field_galois_approximation.main_construction_data_additive_combinatorics_sieve.twisted_module_map, additive_combinatorics_sieve.Field.lift_vec_to_O, lift, one_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hx : (X o j).val < Ω := ZMod.val_lt _
  have boolean_component_weight : (V o j).val < M := ZMod.val_lt _
  have hlt : (X o j).val + Ω * (V o j).val < Ω * M := by
    calc (X o j).val + Ω * (V o j).val < Ω + Ω * (V o j).val := by omega
      _ = Ω * ((V o j).val + 1) := by ring
      _ ≤ Ω * M := Nat.mul_le_mul_left _ boolean_component_weight
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  simp only [zsmul_eq_mul]
  push_cast
  ring

theorem entropy_of_independent_vector {D : Type} [Fintype D] [DecidableEq D] {M : ℕ} [NeZero M] (V : product_finite_type → vec_mod_q D M) (hV : uniform_random_variable V) :
    H V = Fintype.card D * Real.log M := by
  rw [uniform_random_variable.H hV, Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]

theorem card_times_log_top_bound (E : main_structure_spectral_character_approximation L) : (Fintype.card E.w.D : ℝ) * Real.log (E.top : ℝ) ≤ E.Z ^ 7 := by
  have jac_det_field : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.lower_bound_z
  have lam_pow_bound : 5 ≤ E.P := E.lower_bound_on_M
  have hP1 : (1 : ℝ) ≤ (E.P : ℝ) := by exact_mod_cast (by omega : 1 ≤ E.P)
  have h_divides_2 : (E.P : ℝ) ^ Fintype.card E.w.D ≤ E.Z := E.pow_le
  have hd : (Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ) ≤ Real.log E.Z := by
    rw [← Real.log_pow]; exact Real.log_le_log (by positivity) h_divides_2
  have h_log_bound_166 : Real.log E.Z ≤ E.Z := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hceil : (⌈E.Z ^ 5⌉₊ : ℝ) ≤ E.Z ^ 5 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have htop : Real.log (E.top : ℝ) = ⌈E.Z ^ 5⌉₊ * Real.log (E.P : ℝ) := by
    rw [main_structure_spectral_character_approximation.top, Nat.cast_pow, Real.log_pow]
  have a1 : E.Z ≤ E.Z ^ 6 := le_self_pow₀ jac_det_field (by norm_num)
  have a2 : 2 * E.Z ^ 6 ≤ E.Z ^ 7 := by
    rw [pow_succ]; nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ E.Z) 6, E.lower_bound_z]
  rw [htop]
  calc (Fintype.card E.w.D : ℝ) * (⌈E.Z ^ 5⌉₊ * Real.log (E.P : ℝ))
      = ⌈E.Z ^ 5⌉₊ * ((Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ)) := by ring
    _ ≤ (E.Z ^ 5 + 1) * E.Z := mul_le_mul hceil (hd.trans h_log_bound_166) (by positivity) (by positivity)
    _ = E.Z ^ 6 + E.Z := by ring
    _ ≤ E.Z ^ 7 := by linarith

theorem of_stab : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ (m : ℕ) (a : bounded_measurable_function L), 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → bounded_measurable_function.is_pull_family E.g m a →
      ∀ (Ω M N : ℕ) [NeZero Ω] [NeZero M] [NeZero N], is_admissible_packing E.w E.sc m Ω → is_admissible_packing E.w E.sc m (Ω * M) →
        is_admissible_packing E.w E.sc m N → Ω * M ≤ E.top → ∀ (X : product_finite_type → vec_mod_q E.w.D Ω) (V : product_finite_type → vec_mod_q E.w.D M)
        {Θ : Type} [Fintype Θ] (W : product_finite_type → Θ) (Y : product_finite_type → vec_mod_q E.w.D N), uniform_random_variable (shifted_pair V (shifted_pair X W)) →
        measurable_wrt Y (shifted_pair X W) → uniform_random_variable Y →
        dist (E.eval_S a (Ω * M) (lift X V)) (E.eval_S a N Y) ≤ (E.Z ^ k')⁻¹ →
          dist (E.eval_S a Ω X) (E.eval_S a N Y) ≤ (E.Z ^ k)⁻¹ := by
  intro k
  refine ⟨2 * k + 10, 2 * k + 12, ?_⟩
  intro E hE m a hm witt_map_eq hmn ha Ω M N _ _ _ sym_implies omega_m_le_top hN hle X V Θ _ W Y h_condition_8 hY h_det_is_unit_2 hd
  haveI : E.w.tomasking_structure.W.IsDense := E.w.tomasking_structure.is_dense_field_ext
  have jac_det_field : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.lower_bound_z
  have h_z_nonneg : (0 : ℝ) < E.Z := by linarith
  have analytic_approx : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.sc_T_lower_bound
  have hV : uniform_random_variable V := h_condition_8.fst_2
  have h_ratio_le : uniform_random_variable (shifted_pair X W) := h_condition_8.snd
  have hX : uniform_random_variable X := h_ratio_le.fst_2
  have indep_mono_2 : probabilistic_independence_bounds.Indep V X := Indep.mono h_condition_8.indep_2 (sieve_projection_bounds.indep_self V) (sieve_projection_bounds.indep_left X W)
  have h_sieve_params : uniform_random_variable (shifted_pair X V) := sieve_projection_bounds.indep_pair_uniform hX hV indep_mono_2.symm
  have hL : uniform_random_variable (lift X V) := snd_projection_preserves_property X V h_sieve_params
  have hypotheses_imply_all_satisfying : chain_and_tails_property E.w E.sc E.nat_matrix_to_real E.B m a := ⟨hm, hmn, E.g, E.beta_T_bounds, E.beta_times_t_le_b_2, ha⟩
  have hc1 : 1 ≤ E.nat_matrix_to_real := le_trans (by omega) hE.1
  have special_repr_impl : H V = Fintype.card E.w.D * Real.log M := entropy_of_independent_vector V hV
  have moller_character_formula : (0 : ℝ) ≤ Fintype.card E.w.D := Nat.cast_nonneg _
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne M)
  have h_log_nonneg_16 : Real.log (M : ℝ) ≤ Real.log ((Ω * M : ℕ) : ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_mul_of_pos_left M (NeZero.pos Ω))
  have h_log_omega_bound : Real.log ((Ω * M : ℕ) : ℝ) ≤ Real.log (E.top : ℝ) :=
    Real.log_le_log (by exact_mod_cast Nat.mul_pos (NeZero.pos Ω) (NeZero.pos M)) (by exact_mod_cast hle)
  have hHT : H V ≤ E.sc.T ^ 2 := by
    rw [special_repr_impl]
    calc (Fintype.card E.w.D : ℝ) * Real.log (M : ℝ)
        ≤ (Fintype.card E.w.D : ℝ) * Real.log ((Ω * M : ℕ) : ℝ) := mul_le_mul_of_nonneg_left h_log_nonneg_16 moller_character_formula
      _ ≤ E.sc.T := omega_m_le_top.2
      _ ≤ E.sc.T ^ 2 := le_self_pow₀ analytic_approx (by norm_num)
  have h_intro_var_19 : H V ≤ E.Z ^ 7 := by
    rw [special_repr_impl]
    exact (mul_le_mul_of_nonneg_left (h_log_nonneg_16.trans h_log_omega_bound) moller_character_formula).trans (card_times_log_top_bound E)
  have hshift := E.ℛ.dist_bound_with_local_map hc1 hypotheses_imply_all_satisfying sym_implies omega_m_le_top h_sieve_params hL hHT 1 (Or.inl rfl)
    (fun v => (Ω : 𝓞 L) * additive_combinatorics_sieve.Field.lift_vec_to_O (E.w.basis_poly_term 1) v) (by
      rw [sieve_projection_bounds.prob_of_false (fun o h => h (lift_eval_decomposition E X V o))]
      exact div_nonneg E.sc.tau_positive_2.le (by norm_num))
  set ε : ℝ := (E.Z ^ (2 * k + 10))⁻¹ with hε
  have hε0 : 0 ≤ ε := by positivity
  have h_ramification_tower : E.sc.e * E.sc.T ^ 2 ≤ ε := by
    have he1 : E.sc.e ≤ (E.sc.T ^ E.nat_matrix_to_real)⁻¹ := E.beta_T_bounds.1.1.1
    have hcR : 2 * k + 12 ≤ E.nat_matrix_to_real := hE.1
    have hZT : E.Z ≤ E.sc.T := (le_self_pow₀ jac_det_field (by omega)).trans hE.2.1
    calc E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ E.nat_matrix_to_real)⁻¹ * E.sc.T ^ 2 := mul_le_mul_of_nonneg_right he1 (by positivity)
      _ ≤ (E.sc.T ^ (2 * k + 10 + 2))⁻¹ * E.sc.T ^ 2 :=
          mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) (pow_le_pow_right₀ analytic_approx (by omega))) (by positivity)
      _ = (E.sc.T ^ (2 * k + 10))⁻¹ := by
          rw [pow_add, mul_inv, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]
      _ ≤ ε := inv_anti₀ (pow_pos h_z_nonneg _) (pow_le_pow_left₀ h_z_nonneg.le hZT _)
  have hd₁ : dist (E.ℛ.sieve_map_definition a (Ω * M) (lift X V) ⊞₂ kernel_quotient_path_construction E.w.W V) (E.ℛ.sieve_map_definition a Ω X ⊞₂ kernel_quotient_path_construction E.w.W V) ≤ ε :=
    hshift.trans h_ramification_tower
  obtain ⟨matrix_block_diagonal_support, hIs, eval_linear_fiber_at_infinity⟩ := uniform_random_variable.indep_implies_exists_basis hV h_condition_8.indep_2
  have htop : matrix_block_diagonal_support.top E.w.W = kernel_quotient_path_construction E.w.W V := partition_block.Is.top (W := E.w.W) hIs
  have h_le_two_s_minus_t : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (kernel_quotient_path_construction E.w.W V) (matrix_block_diagonal_support.tag_negate E.w.W) := htop ▸ partition_block.top_relation (W := E.w.W) matrix_block_diagonal_support
  have h_twisted_steps : matrix_block_diagonal_support.twisted_all_steps_in_complement E.w.W (E.ℛ.sieve_map_definition a Ω X) :=
    stabilizer_of_coloring.sqrt_2 (stabilizer_of_coloring.mono (E.ℛ.fix X hypotheses_imply_all_satisfying sym_implies hX) (sieve_projection_bounds.indep_left X W)) eval_linear_fiber_at_infinity
  have h_valuation_bound_4 : matrix_block_diagonal_support.twisted_all_steps_in_complement E.w.W (E.ℛ.sieve_map_definition a N Y) := stabilizer_of_coloring.sqrt_2 (stabilizer_of_coloring.mono (E.ℛ.fix Y hypotheses_imply_all_satisfying hN h_det_is_unit_2) hY) eval_linear_fiber_at_infinity
  have hkx : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (kernel_quotient_path_construction E.w.W V) (matrix_block_diagonal_support.tag_negate E.w.W) (E.ℛ.sieve_map_definition a Ω X) := htop ▸ partition_block.separation_under_open_subset h_twisted_steps
  have aeval_eqns_zero : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (kernel_quotient_path_construction E.w.W V) (matrix_block_diagonal_support.tag_negate E.w.W) (E.ℛ.sieve_map_definition a N Y) := htop ▸ partition_block.separation_under_open_subset h_valuation_bound_4
  have hxf : inner_product_form (kernel_quotient_path_construction E.w.W V) (E.ℛ.sieve_map_definition a Ω X) = 0 := by
    rw [← htop]; exact inner_orthogonal_complement_zero (partition_block.apply_satisfies matrix_block_diagonal_support).1 (partition_block.top_tree_pullback_submodule matrix_block_diagonal_support).1 h_twisted_steps
  have hyf : inner_product_form (kernel_quotient_path_construction E.w.W V) (E.ℛ.sieve_map_definition a N Y) = 0 := by
    rw [← htop]; exact inner_orthogonal_complement_zero (partition_block.apply_satisfies matrix_block_diagonal_support).1 (partition_block.top_tree_pullback_submodule matrix_block_diagonal_support).1 h_valuation_bound_4
  have h_field_surj_3 : field_galois_approximation.field_surj_onto E.w.tomasking_structure (kernel_quotient_path_construction E.w.W V) := additive_combinatorics_sieve.Field.field_galois_approximation.to_is_integral (h := E.w.tomasking_structure) hV.1
  have h_field_surj : field_galois_approximation.field_surj_onto E.w.tomasking_structure (matrix_block_diagonal_support.tag_negate E.w.W) := additive_combinatorics_sieve.Field.field_galois_approximation.element_of_type_B_satisfies_property (h := E.w.tomasking_structure) matrix_block_diagonal_support
  obtain ⟨frobenius_preserved, -, frobenius_preserves_4⟩ := E.S.map_preserves_kernel_and_addition h_field_surj_3 h_field_surj h_le_two_s_minus_t hkx
  obtain ⟨h_frobenius_struct, h_frobenius_preserves, -⟩ := E.S.map_preserves_kernel_and_addition h_field_surj_3 h_field_surj h_le_two_s_minus_t aeval_eqns_zero
  have sum_eq_zero_2 := E.S.map_preserves_pairing_lattice_pairing_reduction h_field_surj_3 h_field_surj h_le_two_s_minus_t
  have hfm : (kernel_quotient_path_construction E.w.W V).step_mean = 0 := additive_combinatorics_sieve.Field.field_galois_approximation.field_surj_onto.F_map_mean_zero h_field_surj_3
  have hgm := E.S.res.restriction_preserves_invariants (kernel_quotient_path_construction E.w.W V)
  have bounded_integer_matrix_span : norm_from_origin (kernel_quotient_path_construction E.w.W V) ≤ E.Z ^ 4 := by
    have h2 : norm_from_origin (kernel_quotient_path_construction E.w.W V) ^ 2 ≤ (E.Z ^ 4) ^ 2 := by
      rw [norm_sq_W_eq_H hV.1]
      calc H V ≤ E.Z ^ 7 := h_intro_var_19
        _ ≤ E.Z ^ 8 := pow_le_pow_right₀ jac_det_field (by norm_num)
        _ = (E.Z ^ 4) ^ 2 := by ring
    exact (pow_le_pow_iff_left₀ (norm_nonneg_normed_cone_structure_3 _) (by positivity) two_ne_zero).mp h2
  set δ := dist (E.eval_S a (Ω * M) (lift X V)) (E.eval_S a N Y) with hδ
  have h_delta_nonneg_3 : 0 ≤ δ := dist_nonneg
  have h_inner_bound_5 : inner_product_form (E.eval_S a (Ω * M) (lift X V)) (E.S.residual_map (kernel_quotient_path_construction E.w.W V)) ≤ norm_from_origin (kernel_quotient_path_construction E.w.W V) * δ := by
    have h := cross_inner_product_approx (E.S.residual_map (kernel_quotient_path_construction E.w.W V)) (E.eval_S a (Ω * M) (lift X V)) (E.eval_S a N Y)
    rw [hgm.2] at h
    have hy0 : inner_product_form (E.S.residual_map (kernel_quotient_path_construction E.w.W V)) (E.eval_S a N Y) = 0 := by rw [inner_symm_normed_cone_structure, h_frobenius_preserves, inner_symm_normed_cone_structure, hyf]
    rw [inner_symm_normed_cone_structure, ← sub_zero (inner_product_form _ _), ← hy0]
    exact (le_abs_self _).trans h
  have h_inner_product_zero_4 : -(norm_from_origin (kernel_quotient_path_construction E.w.W V) * ε) ≤ inner_product_form (E.ℛ.sieve_map_definition a (Ω * M) (lift X V)) (kernel_quotient_path_construction E.w.W V) := by
    have hb := h_le_two_s_minus_t.weight_self_box_sum hkx h_le_two_s_minus_t.mirror_point_n
    rw [hxf, zero_add, norm_sq_eq_sq_norm] at hb
    have h1 := cross_inner_product_approx (kernel_quotient_path_construction E.w.W V) (E.ℛ.sieve_map_definition a (Ω * M) (lift X V) ⊞₂ kernel_quotient_path_construction E.w.W V)
      (E.ℛ.sieve_map_definition a Ω X ⊞₂ kernel_quotient_path_construction E.w.W V)
    have h2 := cross_inner_product_approx (kernel_quotient_path_construction E.w.W V) (E.ℛ.sieve_map_definition a (Ω * M) (lift X V))
      (E.ℛ.sieve_map_definition a (Ω * M) (lift X V) ⊞₂ kernel_quotient_path_construction E.w.W V)
    rw [dist_op_right] at h2
    have quadratic_form_real_part_nonnegativity : 0 ≤ norm_from_origin (kernel_quotient_path_construction E.w.W V) := norm_nonneg_normed_cone_structure_3 _
    have h_coeff_eq_5 := (abs_le.mp (h1.trans (mul_le_mul_of_nonneg_left hd₁ quadratic_form_real_part_nonnegativity))).1
    have h2' := (abs_le.mp h2).1
    rw [inner_symm_normed_cone_structure]
    nlinarith
  have h_addition_error_bound := dense_embedding_data.map_addition_error_bound E.S.res (E.ℛ.sieve_map_definition a (Ω * M) (lift X V)) (kernel_quotient_path_construction E.w.W V)
  simp only [step_function_structure_entropy_decomposition_determinant.is_rat_of, hgm.1, hfm, neg_zero, step_function_structure_entropy_decomposition_determinant.step_zero_eq_self, step_function_structure_entropy_decomposition_determinant.mean_shift_linearity, mul_zero, add_zero] at h_addition_error_bound
  set ρ : ℝ := (E.Z ^ (k + 3))⁻¹ with hρ
  have h_delta_bound_3 : 0 ≤ ρ := by positivity
  have h_eps_rho_pos : ε ≤ ρ := inv_anti₀ (pow_pos h_z_nonneg _) (pow_le_pow_right₀ jac_det_field (by omega))
  have house_pow_le_pow_house : E.Z ^ 4 * ε = ρ ^ 2 := by
    rw [hε, hρ]; field_simp; ring
  have hs : dist (E.S.residual_map (E.ℛ.sieve_map_definition a (Ω * M) (lift X V) ⊞₂ kernel_quotient_path_construction E.w.W V))
      (E.eval_S a (Ω * M) (lift X V) ⊞₂ E.S.residual_map (kernel_quotient_path_construction E.w.W V)) ≤ 2 * ρ := by
    have pfaffian_as_determinant_of_submatrix : dist (E.S.residual_map (E.ℛ.sieve_map_definition a (Ω * M) (lift X V) ⊞₂ kernel_quotient_path_construction E.w.W V))
        (E.eval_S a (Ω * M) (lift X V) ⊞₂ E.S.residual_map (kernel_quotient_path_construction E.w.W V)) ^ 2 ≤ (2 * ρ) ^ 2 := by
      have h_delta_bound_4 : δ ≤ ε := hd.trans (le_of_eq rfl)
      have quadratic_form_real_part_nonnegativity : 0 ≤ norm_from_origin (kernel_quotient_path_construction E.w.W V) := norm_nonneg_normed_cone_structure_3 _
      calc _ ≤ 2 * (norm_from_origin (kernel_quotient_path_construction E.w.W V) * δ + norm_from_origin (kernel_quotient_path_construction E.w.W V) * ε) := by
            have := h_addition_error_bound; unfold main_structure_spectral_character_approximation.eval_S at h_inner_bound_5; linarith
        _ ≤ 2 * (E.Z ^ 4 * ε + E.Z ^ 4 * ε) := by gcongr
        _ = (2 * ρ) ^ 2 := by rw [house_pow_le_pow_house]; ring
    exact (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).mp pfaffian_as_determinant_of_submatrix
  have hA : dist (E.eval_S a Ω X ⊞₂ E.S.residual_map (kernel_quotient_path_construction E.w.W V)) (E.S.residual_map (E.ℛ.sieve_map_definition a (Ω * M) (lift X V) ⊞₂ kernel_quotient_path_construction E.w.W V)) ≤ ε := by
    rw [← frobenius_preserves_4, dist_comm]
    exact (E.S.res.dist_nonexpanding_under _ _).trans hd₁
  have hC : dist (E.eval_S a (Ω * M) (lift X V) ⊞₂ E.S.residual_map (kernel_quotient_path_construction E.w.W V)) (E.eval_S a N Y ⊞₂ E.S.residual_map (kernel_quotient_path_construction E.w.W V)) ≤ δ := by
    have := op_lipschitz (E.eval_S a (Ω * M) (lift X V)) (E.S.residual_map (kernel_quotient_path_construction E.w.W V)) (E.eval_S a N Y) (E.S.residual_map (kernel_quotient_path_construction E.w.W V))
    rw [dist_self, add_zero] at this
    exact this
  have hcan : dist (E.eval_S a Ω X) (E.eval_S a N Y) =
      dist (E.eval_S a Ω X ⊞₂ E.S.residual_map (kernel_quotient_path_construction E.w.W V)) (E.eval_S a N Y ⊞₂ E.S.residual_map (kernel_quotient_path_construction E.w.W V)) :=
    (sum_eq_zero_2.op_lipschitz frobenius_preserved h_frobenius_struct).symm
  have tk_plus_one_le : 4 * ρ ≤ (E.Z ^ k)⁻¹ := by
    have h_last_result : (4 : ℝ) ≤ E.Z ^ 3 := le_trans (by norm_num) (le_trans E.lower_bound_z (le_self_pow₀ jac_det_field (by norm_num)))
    rw [hρ, pow_add, mul_inv]
    calc 4 * ((E.Z ^ k)⁻¹ * (E.Z ^ 3)⁻¹) = (E.Z ^ k)⁻¹ * (4 * (E.Z ^ 3)⁻¹) := by ring
      _ ≤ (E.Z ^ k)⁻¹ * 1 := by
          gcongr
          rw [mul_inv_le_iff₀ (by positivity)]
          linarith
      _ = (E.Z ^ k)⁻¹ := mul_one _
  have h_delta_bound_4 : δ ≤ ε := hd
  rw [hcan]
  calc _ ≤ dist (E.eval_S a Ω X ⊞₂ E.S.residual_map (kernel_quotient_path_construction E.w.W V)) (E.S.residual_map (E.ℛ.sieve_map_definition a (Ω * M) (lift X V) ⊞₂ kernel_quotient_path_construction E.w.W V)) +
        dist (E.S.residual_map (E.ℛ.sieve_map_definition a (Ω * M) (lift X V) ⊞₂ kernel_quotient_path_construction E.w.W V))
          (E.eval_S a (Ω * M) (lift X V) ⊞₂ E.S.residual_map (kernel_quotient_path_construction E.w.W V)) +
        dist (E.eval_S a (Ω * M) (lift X V) ⊞₂ E.S.residual_map (kernel_quotient_path_construction E.w.W V)) (E.eval_S a N Y ⊞₂ E.S.residual_map (kernel_quotient_path_construction E.w.W V)) :=
        dist_triangle4 _ _ _ _
    _ ≤ ρ + 2 * ρ + ρ := by linarith
    _ ≤ (E.Z ^ k)⁻¹ := by linarith

end spectral_character_approximation.main_structure_spectral_character_approximation.crt_lift_preservation_and_bounds

end
