module
public import Proofs.diophantine_approximation_stability
public import Proofs.sieve_transcendence_existence
public import Proofs.energy_residual_bounds
public import Proofs.zmod_surjection_bounds_2
public import Proofs.modular_reduction_crt
public import Proofs.lattice_pairing_reduction
public import Proofs.operator_norm_and_concentration
public import Proofs.smoothed_dist_bounds
public import Proofs.sum_preservation_bounds
public import Proofs.isometry_predicate_property
public import Proofs.independent_family_props
public import Proofs.kernel_equivariance_local
public import Proofs.lattice_eval_orthogonal
public import Proofs.normed_cone_structure

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.polynomial_approximation_error
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem dist_sq_lower_bound_via_b : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ {ν : Type} [Fintype ν] [DecidableEq ν] (m r e : ℕ) (a₁ a₀ s₁ s₀ : bounded_measurable_function L) (a b : ν → bounded_measurable_function L)
      (X : product_finite_type → vec_mod_q E.w.D (E.P ^ e * E.Υ ^ 2)) (V : product_finite_type → vec_mod_q E.w.D (E.P ^ e * E.Υ ^ 4))
      (T : ν → product_finite_type → vec_mod_q E.w.D (E.P ^ e)),
      (Fintype.card ν : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → r ≤ e →
      E.parameter_size_constraints_complexity_degree_bounds m a₁ (E.P ^ e * E.Υ ^ 2) → E.parameter_size_constraints_complexity_degree_bounds m a₀ (E.P ^ e * E.Υ ^ 4) → E.parameter_size_constraints_complexity_degree_bounds m s₁ (E.P ^ e * E.Υ ^ 4) →
      E.parameter_size_constraints_complexity_degree_bounds m s₀ (E.P ^ e * E.Υ ^ 2) → (∀ z, E.parameter_size_constraints_complexity_degree_bounds m (a z) (E.P ^ e)) → (∀ z, E.parameter_size_constraints_complexity_degree_bounds m (b z) (E.P ^ e)) →
      E.good_norm_condition m r (E.P ^ e) → E.good_norm_condition m r (E.P ^ e * E.Υ ^ 2) → E.good_norm_condition m r (E.P ^ e * E.Υ ^ 4) →
      uniform_random_variable (fun ω => (X ω, V ω, fun z => T z ω)) →
      inner_product_form (E.S.residual_map (E.ℛ.sieve_map_definition a₁ _ X ⊞₂ E.ℛ.sieve_map_definition a₀ _ V ⊞₂ E.product_construction_diophantine_approximation_main_10 a (fun _ => E.P ^ e) T))
                          (E.S.residual_map (E.ℛ.sieve_map_definition s₁ _ (E.add_mod_q V X) ⊞₂ E.ℛ.sieve_map_definition s₀ _ X ⊞₂ E.product_construction_diophantine_approximation_main_10 b (fun _ => E.P ^ e) T)) ≤
        inner_product_form (E.S.residual_map (E.ℛ.sieve_map_definition a₁ _ X ⊞₂ E.ℛ.sieve_map_definition a₀ _ V ⊞₂ E.product_construction_diophantine_approximation_main_10 a (fun _ => E.P ^ e) T))
          (E.S.residual_map (E.ℛ.sieve_map_definition s₁ _ V ⊞₂ E.ℛ.sieve_map_definition s₀ _ X ⊞₂ E.product_construction_diophantine_approximation_main_10 b (fun _ => E.P ^ e) T)) + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c₁, hN⟩ := spectral_character_approximation.main_structure_spectral_character_approximation.exists_multi_dimensional_residual_bound (L := L) κ
  obtain ⟨c₂, hR⟩ := spectral_character_approximation.main_structure_spectral_character_approximation.exists_uniform_residual_bound (L := L)
  obtain ⟨c₃, hW⟩ := spectral_character_approximation.main_structure_spectral_character_approximation.reduce_sum_of_boxes_modulus_with_error (L := L)
  refine ⟨c₁ + c₂ + c₃ + k + κ + 20, ?_⟩
  intro E hE ν _ _ m r e a₁ a₀ s₁ s₀ a b X V T hν hr hasFDeriv_re_of_hasDerivAt ha₁ ha₀ hs₁ hs₀ ha hb hS0 hS2 alg_dep_matroid_closure hU
  classical
  haveI := E.w.toExt.is_dense_field_ext
  have jac_det_field : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.lower_bound_z
  have h_z_nonneg : (0 : ℝ) < E.Z := by linarith
  have hZT : E.Z ≤ E.sc.T :=
    (le_self_pow₀ jac_det_field (by omega : c₁ + c₂ + c₃ + k + κ + 20 ≠ 0)).trans hE.2.1
  have hcR : c₁ + c₂ + c₃ + k + κ + 20 ≤ E.nat_matrix_to_real := hE.1
  have h_main_2 : ∀ {p : bounded_measurable_function L} {qq : ℕ}, E.parameter_size_constraints_complexity_degree_bounds m p qq → chain_and_tails_property E.w E.sc E.nat_matrix_to_real E.B m p :=
    fun hf => ⟨hf.1, hf.2.1, E.g, E.beta_T_bounds, E.beta_times_t_le_b_2, hf.2.2.2.1⟩
  set linear_combination_map_modular_lift_approximations : product_finite_type → ν → vec_mod_q E.w.D (E.P ^ e) := fun ω z => T z ω with h_tendsto_2
  have h_all_in_k0 : uniform_random_variable (shifted_pair X (shifted_pair V linear_combination_map_modular_lift_approximations)) := hU
  have b_in_k0 : uniform_random_variable (shifted_pair X (shifted_pair (E.add_mod_q V X) linear_combination_map_modular_lift_approximations)) := independent_family_measure.indep_equiv_map hU
    { toFun := fun p => (p.1, fun j => p.2.1 j + (((p.1 j).val : ℕ) : ZMod (E.P ^ e * E.Υ ^ 4)), p.2.2)
      invFun := fun p => (p.1, fun j => p.2.1 j - (((p.1 j).val : ℕ) : ZMod (E.P ^ e * E.Υ ^ 4)), p.2.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  have h_det_unit : uniform_random_variable X := independent_family_measure.indep_fst h_all_in_k0
  have h_proper_action_18 : uniform_random_variable (shifted_pair V linear_combination_map_modular_lift_approximations) := independent_family_measure.pair_independent_snd h_all_in_k0
  have deriv_u_eq_one : uniform_random_variable V := independent_family_measure.indep_fst h_proper_action_18
  have proper_analytic_action_6 : uniform_random_variable linear_combination_map_modular_lift_approximations := independent_family_measure.pair_independent_snd h_proper_action_18
  have hTi : ∀ z, uniform_random_variable (T z) := fun z => ((entropy_decomposition_determinant.probabilistic_independence_bounds.indep_pi_iff (E := T)).1 proper_analytic_action_6).1 z
  have shifted_pair_analytic_data : uniform_random_variable (shifted_pair (E.add_mod_q V X) linear_combination_map_modular_lift_approximations) := independent_family_measure.pair_independent_snd b_in_k0
  have h_proper_analytic_14 : uniform_random_variable (E.add_mod_q V X) := independent_family_measure.indep_fst shifted_pair_analytic_data
  have h_sieve_params : uniform_random_variable (shifted_pair X V) :=
    independent_family_measure.indep_fst (E := shifted_pair X V) (E' := linear_combination_map_modular_lift_approximations) (independent_family_measure.indep_equiv_map hU (Equiv.prodAssoc _ _ _).symm)
  have poly_inequality : uniform_random_variable (shifted_pair V X) := independent_family_measure.indep_equiv_map h_sieve_params (Equiv.prodComm _ _)
  have var_in_poly_filtration : ∀ {p : bounded_measurable_function L}, E.parameter_size_constraints_complexity_degree_bounds m p (E.P ^ e * E.Υ ^ 2) → entropy_decomposition_determinant.probabilistic_independence_bounds.stabilizer_of_coloring X (E.ℛ.sieve_map_definition p _ X) :=
    fun hf => E.ℛ.fix X (h_main_2 hf) hf.2.2.2.2 h_det_unit
  have perm_invariant_family_pointwise : ∀ {p : bounded_measurable_function L}, E.parameter_size_constraints_complexity_degree_bounds m p (E.P ^ e * E.Υ ^ 4) → entropy_decomposition_determinant.probabilistic_independence_bounds.stabilizer_of_coloring (shifted_pair V linear_combination_map_modular_lift_approximations) (E.ℛ.sieve_map_definition p _ V) :=
    fun hf => (E.ℛ.fix V (h_main_2 hf) hf.2.2.2.2 deriv_u_eq_one).mono (fun o o' h => congrArg Prod.fst h)
  have h_product_ne_bot : ∀ {p : bounded_measurable_function L}, E.parameter_size_constraints_complexity_degree_bounds m p (E.P ^ e * E.Υ ^ 4) → is_nonpositive_on_special_set (E.ℛ.sieve_map_definition p _ V) :=
    fun hf => E.ℛ.apply_satisfies V (h_main_2 hf) hf.2.2.2.2 deriv_u_eq_one
  have param_size_constraint : ∀ {p : bounded_measurable_function L}, E.parameter_size_constraints_complexity_degree_bounds m p (E.P ^ e * E.Υ ^ 4) →
      entropy_decomposition_determinant.probabilistic_independence_bounds.stabilizer_of_coloring (shifted_pair (E.add_mod_q V X) linear_combination_map_modular_lift_approximations) (E.ℛ.sieve_map_definition p _ (E.add_mod_q V X)) :=
    fun hf => (E.ℛ.fix (E.add_mod_q V X) (h_main_2 hf) hf.2.2.2.2 h_proper_analytic_14).mono (fun o o' h => congrArg Prod.fst h)
  have complement_vanishing : ∀ {p : bounded_measurable_function L}, E.parameter_size_constraints_complexity_degree_bounds m p (E.P ^ e * E.Υ ^ 4) → is_nonpositive_on_special_set (E.ℛ.sieve_map_definition p _ (E.add_mod_q V X)) :=
    fun hf => E.ℛ.apply_satisfies (E.add_mod_q V X) (h_main_2 hf) hf.2.2.2.2 h_proper_analytic_14
  have h_complexity_bound_5 : ∀ {c : ν → bounded_measurable_function L}, (∀ z, E.parameter_size_constraints_complexity_degree_bounds m (c z) (E.P ^ e)) →
      entropy_decomposition_determinant.probabilistic_independence_bounds.stabilizer_of_coloring (shifted_pair V linear_combination_map_modular_lift_approximations) (E.product_construction_diophantine_approximation_main_10 c (fun _ => E.P ^ e) T) :=
    fun hc => additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.sum_preservation_properties.preserved_under_sum_sum_preservation_properties_3 E.w _ fun z _ =>
      (E.ℛ.fix (T z) (h_main_2 (hc z)) (hc z).2.2.2.2 (hTi z)).mono (fun o o' h => congrFun (congrArg Prod.snd h) z)
  have h_param_bound_2 : ∀ {c : ν → bounded_measurable_function L}, (∀ z, E.parameter_size_constraints_complexity_degree_bounds m (c z) (E.P ^ e)) →
      entropy_decomposition_determinant.probabilistic_independence_bounds.stabilizer_of_coloring (shifted_pair (E.add_mod_q V X) linear_combination_map_modular_lift_approximations) (E.product_construction_diophantine_approximation_main_10 c (fun _ => E.P ^ e) T) :=
    fun hc => additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.sum_preservation_properties.preserved_under_sum_sum_preservation_properties_3 E.w _ fun z _ =>
      (E.ℛ.fix (T z) (h_main_2 (hc z)) (hc z).2.2.2.2 (hTi z)).mono (fun o o' h => congrFun (congrArg Prod.snd h) z)
  have h_complement_2 : ∀ {c : ν → bounded_measurable_function L}, (∀ z, E.parameter_size_constraints_complexity_degree_bounds m (c z) (E.P ^ e)) → is_nonpositive_on_special_set (E.product_construction_diophantine_approximation_main_10 c (fun _ => E.P ^ e) T) :=
    fun hc => additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.sum_preservation_properties.preserved_under_sum_sum_preservation_properties_2 E.w _ fun z _ =>
      E.ℛ.apply_satisfies (T z) (h_main_2 (hc z)) (hc z).2.2.2.2 (hTi z)
  have surj_onto_result : additive_combinatorics_sieve.Field.field_galois_approximation.field_surj_onto E.w.tomasking_structure (kernel_quotient_path_construction E.w.W X) := additive_combinatorics_sieve.Field.field_galois_approximation.to_is_integral h_det_unit.1
  obtain ⟨u', hu', ho', g_scaling_exists, exists_g_scaling_functional⟩ := spectral_character_approximation.dense_embedding_data.complement_pair_existence (h := E.w.tomasking_structure) h_all_in_k0 (1 : ℝ≥0)
  obtain ⟨u'', hu'', h_nonvanishing_3, term_yjmqnn, h_scaling_func⟩ := spectral_character_approximation.dense_embedding_data.complement_pair_existence (h := E.w.tomasking_structure) b_in_k0 (1 : ℝ≥0)
  simp only [one_smul] at ho' g_scaling_exists exists_g_scaling_functional h_nonvanishing_3 term_yjmqnn h_scaling_func
  have threshold_k := h_scaling_func _ (complement_vanishing hs₁) (param_size_constraint hs₁)
  have beta_r_times_V_b1_eq_M1_c_minus_a := term_yjmqnn _ (var_in_poly_filtration hs₀)
  have W_c1_eq_M1_c := h_scaling_func _ (h_complement_2 hb) (h_param_bound_2 hb)
  have h_relation_2 := exists_g_scaling_functional _ (h_product_ne_bot hs₁) (perm_invariant_family_pointwise hs₁)
  have sheaf_morphism := g_scaling_exists _ (var_in_poly_filtration hs₀)
  have applied := exists_g_scaling_functional _ (h_complement_2 hb) (h_complexity_bound_5 hb)
  have h_in_alpha_range := ho'.between_add_closed (ho'.between_add_closed (g_scaling_exists _ (var_in_poly_filtration ha₁)) (exists_g_scaling_functional _ (h_product_ne_bot ha₀) (perm_invariant_family_pointwise ha₀))) (exists_g_scaling_functional _ (h_complement_2 ha) (h_complexity_bound_5 ha))
  have h_orthogonal_levels := h_nonvanishing_3.between_add_closed (h_nonvanishing_3.between_add_closed threshold_k beta_r_times_V_b1_eq_M1_c_minus_a) W_c1_eq_M1_c
  have mirror_add_result := ho'.between_add_closed (ho'.between_add_closed h_relation_2 sheaf_morphism) applied
  have h_eq_q : E.P ^ e * E.Υ ^ 2 * E.Υ ≤ E.P ^ e * E.Υ ^ 4 := by
    have lo_sq_bound : 0 < E.Υ := Nat.pos_of_ne_zero (NeZero.ne E.Υ)
    calc E.P ^ e * E.Υ ^ 2 * E.Υ = E.P ^ e * E.Υ ^ 3 := by ring
      _ ≤ E.P ^ e * E.Υ ^ 4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right lo_sq_bound (by norm_num))
  have hw1 := (hW E (hE.mono (by omega)) r (E.P ^ e * E.Υ ^ 4) (E.P ^ e * E.Υ ^ 2) V X poly_inequality h_eq_q).1
  have h_discrepancy_bound : probability_x (fun o => E.w.twisted_module_map 1 (E.add_mod_q V X) o ≠ 1 * E.w.twisted_module_map 1 V o + lift_vec_to_O (E.w.basis_poly_term 1) (X o)) ≤
      E.sc.τ / 8 := by
    have e0 : (fun o => E.w.twisted_module_map 1 (E.add_mod_q V X) o ≠ 1 * E.w.twisted_module_map 1 V o + lift_vec_to_O (E.w.basis_poly_term 1) (X o)) =
        fun o => E.w.twisted_module_map 1 (E.add_mod_q V X) o ≠ E.w.twisted_module_map 1 V o + E.w.twisted_module_map 1 X o := by
      funext o
      rw [one_mul]
    rw [e0]
    refine hw1.trans ?_
    have hτ : 0 ≤ E.sc.τ := E.sc.tau_positive_2.le
    linarith
  have hH : H X ≤ E.sc.T ^ 2 := by
    rw [entropy_decomposition_determinant.probabilistic_independence_bounds.uniform_random_variable.H h_det_unit, Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]
    have h1 := hs₀.2.2.2.2.2
    have analytic_approx : 1 ≤ E.sc.T := le_trans jac_det_field hZT
    nlinarith
  have moller_character_formula := spectral_character_approximation.sieve_data_structure_spectral_character_approximation.dist_bound_with_local_map E.ℛ (by omega) (h_main_2 hs₁) hs₁.2.2.2.2 hs₁.2.2.2.2 poly_inequality h_proper_analytic_14 hH 1
    (Or.inl rfl) (fun x => lift_vec_to_O (E.w.basis_poly_term 1) x) h_discrepancy_bound
  have e₁ : (E.ℛ.sieve_map_definition s₁ _ (E.add_mod_q V X) ⊞₂ E.ℛ.sieve_map_definition s₀ _ X ⊞₂ E.product_construction_diophantine_approximation_main_10 b (fun _ => E.P ^ e) T) ⊞₂ kernel_quotient_path_construction E.w.W X =
      E.product_construction_diophantine_approximation_main_10 b (fun _ => E.P ^ e) T ⊞₂ (E.ℛ.sieve_map_definition s₀ _ X ⊞₂ (E.ℛ.sieve_map_definition s₁ _ (E.add_mod_q V X) ⊞₂ kernel_quotient_path_construction E.w.W X)) := by
    rw [op_commutativity (E.ℛ.sieve_map_definition s₁ _ (E.add_mod_q V X) ⊞₂ E.ℛ.sieve_map_definition s₀ _ X), h_nonvanishing_3.indep_add_assoc W_c1_eq_M1_c (h_nonvanishing_3.between_add_closed threshold_k beta_r_times_V_b1_eq_M1_c_minus_a),
      op_commutativity (E.ℛ.sieve_map_definition s₁ _ (E.add_mod_q V X)), h_nonvanishing_3.indep_add_assoc beta_r_times_V_b1_eq_M1_c_minus_a threshold_k]
  have e₂ : (E.ℛ.sieve_map_definition s₁ _ V ⊞₂ E.ℛ.sieve_map_definition s₀ _ X ⊞₂ E.product_construction_diophantine_approximation_main_10 b (fun _ => E.P ^ e) T) ⊞₂ kernel_quotient_path_construction E.w.W X =
      E.product_construction_diophantine_approximation_main_10 b (fun _ => E.P ^ e) T ⊞₂ (E.ℛ.sieve_map_definition s₀ _ X ⊞₂ (E.ℛ.sieve_map_definition s₁ _ V ⊞₂ kernel_quotient_path_construction E.w.W X)) := by
    rw [op_commutativity (E.ℛ.sieve_map_definition s₁ _ V ⊞₂ E.ℛ.sieve_map_definition s₀ _ X), ho'.indep_add_assoc applied (ho'.between_add_closed h_relation_2 sheaf_morphism),
      op_commutativity (E.ℛ.sieve_map_definition s₁ _ V), ho'.indep_add_assoc sheaf_morphism h_relation_2]
  have hd : dist ((E.ℛ.sieve_map_definition s₁ _ (E.add_mod_q V X) ⊞₂ E.ℛ.sieve_map_definition s₀ _ X ⊞₂ E.product_construction_diophantine_approximation_main_10 b (fun _ => E.P ^ e) T) ⊞₂ kernel_quotient_path_construction E.w.W X)
      ((E.ℛ.sieve_map_definition s₁ _ V ⊞₂ E.ℛ.sieve_map_definition s₀ _ X ⊞₂ E.product_construction_diophantine_approximation_main_10 b (fun _ => E.P ^ e) T) ⊞₂ kernel_quotient_path_construction E.w.W X) ≤
        E.sc.e * E.sc.T ^ 2 := by
    rw [e₁, e₂]
    have h1 := op_lipschitz (E.product_construction_diophantine_approximation_main_10 b (fun _ => E.P ^ e) T) (E.ℛ.sieve_map_definition s₀ _ X ⊞₂ (E.ℛ.sieve_map_definition s₁ _ (E.add_mod_q V X) ⊞₂ kernel_quotient_path_construction E.w.W X))
      (E.product_construction_diophantine_approximation_main_10 b (fun _ => E.P ^ e) T) (E.ℛ.sieve_map_definition s₀ _ X ⊞₂ (E.ℛ.sieve_map_definition s₁ _ V ⊞₂ kernel_quotient_path_construction E.w.W X))
    have h2 := op_lipschitz (E.ℛ.sieve_map_definition s₀ _ X) (E.ℛ.sieve_map_definition s₁ _ (E.add_mod_q V X) ⊞₂ kernel_quotient_path_construction E.w.W X) (E.ℛ.sieve_map_definition s₀ _ X)
      (E.ℛ.sieve_map_definition s₁ _ V ⊞₂ kernel_quotient_path_construction E.w.W X)
    simp only [dist_self, zero_add] at h1 h2
    linarith
  have analytic_bound := spectral_character_approximation.dense_embedding_data.val_approx_triangle_ineq E.S surj_onto_result hu' hu'' ho' h_nonvanishing_3 h_in_alpha_range mirror_add_result h_orthogonal_levels hd
  have hr1 : ∀ {p : bounded_measurable_function L} {qq : ℕ} [NeZero qq] (Y : product_finite_type → vec_mod_q E.w.D qq), E.parameter_size_constraints_complexity_degree_bounds m p qq → uniform_random_variable Y →
      norm_from_origin (E.ℛ.sieve_map_definition p qq Y) ≤ E.Z := by
    intro p qq _ Y hf hY
    have h := hR E (hE.mono (by omega)) m qq p Y hf hY
    exact (pow_le_pow_iff_left₀ (norm_nonneg_normed_cone_structure_3 _) h_z_nonneg.le two_ne_zero).1 h
  have h_norm_bound_24 : norm_from_origin (E.product_construction_diophantine_approximation_main_10 a (fun _ => E.P ^ e) T) ≤ E.Z ^ (κ + 1) :=
    hN E (hE.mono (by omega)) m a (fun _ => E.P ^ e) T hν ha hTi
  have h_le_self_pow_2 : E.Z ≤ E.Z ^ (κ + 1) := le_self_pow₀ jac_det_field (by omega)
  have hnα : norm_from_origin (E.ℛ.sieve_map_definition a₁ _ X ⊞₂ E.ℛ.sieve_map_definition a₀ _ V ⊞₂ E.product_construction_diophantine_approximation_main_10 a (fun _ => E.P ^ e) T) ≤ 3 * E.Z ^ (κ + 1) := by
    have h1 := spectral_character_approximation.dense_embedding_data.prime_element_operator_properties.subadditivity_of_seminorm (E.ℛ.sieve_map_definition a₁ _ X ⊞₂ E.ℛ.sieve_map_definition a₀ _ V) (E.product_construction_diophantine_approximation_main_10 a (fun _ => E.P ^ e) T)
    have h2 := spectral_character_approximation.dense_embedding_data.prime_element_operator_properties.subadditivity_of_seminorm (E.ℛ.sieve_map_definition a₁ _ X) (E.ℛ.sieve_map_definition a₀ _ V)
    have h3 := hr1 X ha₁ h_det_unit
    have h4 := hr1 V ha₀ deriv_u_eq_one
    linarith
  have he := modular_reduction_crt_lift.energy_bound_inverse_power E (j := k + κ + 3) (by omega) hZT
  have he0 : 0 ≤ E.sc.e * E.sc.T ^ 2 := mul_nonneg E.sc.chain_edge_lengths_positive.le (by positivity)
  have hm : norm_from_origin (E.ℛ.sieve_map_definition a₁ _ X ⊞₂ E.ℛ.sieve_map_definition a₀ _ V ⊞₂ E.product_construction_diophantine_approximation_main_10 a (fun _ => E.P ^ e) T) * (E.sc.e * E.sc.T ^ 2) ≤
      3 * E.Z ^ (κ + 1) * (E.Z ^ (k + κ + 3))⁻¹ := mul_le_mul hnα he he0 (by positivity)
  have hfin : 3 * E.Z ^ (κ + 1) * (E.Z ^ (k + κ + 3))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    have hB : 0 < E.Z ^ k := pow_pos h_z_nonneg k
    have heq : 3 * E.Z ^ (κ + 1) * (E.Z ^ (k + κ + 3))⁻¹ = 3 / E.Z ^ 2 * (E.Z ^ k)⁻¹ := by
      rw [show k + κ + 3 = (κ + 1) + k + 2 by ring, pow_add, pow_add]
      have hA : E.Z ^ (κ + 1) ≠ 0 := pow_ne_zero _ h_z_nonneg.ne'
      have hB' : E.Z ^ k ≠ 0 := hB.ne'
      have hC : E.Z ^ 2 ≠ 0 := pow_ne_zero _ h_z_nonneg.ne'
      field_simp
      ring
    rw [heq]
    have h2 : 3 / E.Z ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith [E.lower_bound_z]
    calc 3 / E.Z ^ 2 * (E.Z ^ k)⁻¹ ≤ 1 * (E.Z ^ k)⁻¹ := mul_le_mul_of_nonneg_right h2 (inv_nonneg.2 hB.le)
      _ = (E.Z ^ k)⁻¹ := one_mul _
  linarith [analytic_bound, hm.trans hfin]

end spectral_character_approximation.main_structure_spectral_character_approximation.polynomial_approximation_error

end
