import Proofs.valuation_radius_monotone
import Proofs.valuation_property_template

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open fast_growing_bounds_algebraic.X
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
noncomputable section
namespace almost_complex_lattice_automorphic.weight_decomposition_proximity
open Matrix
section section_cyclotomic
variable {K : Type} [Field K] {v : Val K} {ι κ : Type}
end section_cyclotomic
section section_name_23
variable {n : ℕ} {K : Type} [Field K] {v : Val K}
end section_name_23
section section_start_21
variable {n : ℕ} {L : structure_alt_jac n} {K : Type} [Field K] [CharZero K] {x : vec_2 n K} {π : ℤ → sq_matrix n K}
end section_start_21
section h_section_69
variable {l : ℕ} [Fact l.Prime]
end h_section_69
section section_name_3
variable {n l : ℕ} [Fact l.Prime] {L : structure_alt_jac n} {x : vec_2 n ℚ_[l]} {π : ℤ → sq_matrix n ℚ_[l]}
end section_name_3
section section_name_75
variable {n : ℕ} {L : structure_alt_jac n} {K : Type} [Field K] [CharZero K]
end section_name_75
section section_x_4
variable {n l : ℕ} [Fact l.Prime] {L : structure_alt_jac n} {x : vec_2 n ℚ_[l]} {π : ℤ → sq_matrix n ℚ_[l]}
end section_x_4
section section_start_26
variable {n : ℕ} {L : structure_alt_jac n} {K : Type} [Field K] [CharZero K]
end section_start_26
section h_section_9
variable {n l : ℕ} [Fact l.Prime] {L : structure_alt_jac n} {x : vec_2 n ℚ_[l]} {π : ℤ → sq_matrix n ℚ_[l]}
end h_section_9
section h_section_27
variable {n : ℕ} {L : structure_alt_jac n} {K : Type} [Field K]
variable [CharZero K]
end h_section_27
instance [fast_growing_bounds_algebraic.T.Sc] {S : fast_growing_bounds_algebraic.T.bound_predicate} {i : ℕ} (complex_valued_function closure_weighted_set : ℕ) [fast_growing_bounds_algebraic.T.shift_le_out S (fast_growing_bounds_algebraic.T.theta_function_properties_trace_identities_and_valuation_bounds ((complex_valued_function + 1) * closure_weighted_set + ((complex_valued_function + 1) * closure_weighted_set + (complex_valued_function + 1)))) i] :
    fast_growing_bounds_algebraic.T.shift_le_out S (fast_growing_bounds_algebraic.T.theta_function_properties_trace_identities_and_valuation_bounds (bound_formula_weight_decomposition_proximity complex_valued_function closure_weighted_set)) i := divisibility_mono_coefficient_bounds (b := (complex_valued_function + 1) * closure_weighted_set + ((complex_valued_function + 1) * closure_weighted_set + (complex_valued_function + 1))) le_rfl
instance [fast_growing_bounds_algebraic.T.Sc] {S : fast_growing_bounds_algebraic.T.bound_predicate} {i : ℕ} (shifted_distance_log_sum_bound complex_valued_function closure_weighted_set : ℕ) [fast_growing_bounds_algebraic.T.shift_le_out S (fast_growing_bounds_algebraic.T.theta_function_properties_trace_identities_and_valuation_bounds ((shifted_distance_log_sum_bound + (complex_valued_function + 1)) * closure_weighted_set + (shifted_distance_log_sum_bound + (complex_valued_function + 1)))) i] :
    fast_growing_bounds_algebraic.T.shift_le_out S (fast_growing_bounds_algebraic.T.theta_function_properties_trace_identities_and_valuation_bounds (pairing_sum_product shifted_distance_log_sum_bound complex_valued_function closure_weighted_set)) i := divisibility_mono_coefficient_bounds (b := (shifted_distance_log_sum_bound + (complex_valued_function + 1)) * closure_weighted_set + (shifted_distance_log_sum_bound + (complex_valued_function + 1))) le_rfl
instance [fast_growing_bounds_algebraic.T.Sc] {S : fast_growing_bounds_algebraic.T.bound_predicate} {i : ℕ} (shifted_distance_log_sum_bound complex_valued_function closure_weighted_set : ℕ) [fast_growing_bounds_algebraic.T.shift_le_out S (fast_growing_bounds_algebraic.T.theta_function_properties_trace_identities_and_valuation_bounds (bound_formula_weight_decomposition_proximity complex_valued_function closure_weighted_set + (pairing_sum_product shifted_distance_log_sum_bound complex_valued_function closure_weighted_set + 1))) i] :
    fast_growing_bounds_algebraic.T.shift_le_out S (fast_growing_bounds_algebraic.T.theta_function_properties_trace_identities_and_valuation_bounds (shifted_pairing_sum shifted_distance_log_sum_bound complex_valued_function closure_weighted_set)) i := divisibility_mono_coefficient_bounds (b := bound_formula_weight_decomposition_proximity complex_valued_function closure_weighted_set + (pairing_sum_product shifted_distance_log_sum_bound complex_valued_function closure_weighted_set + 1)) le_rfl
instance [fast_growing_bounds_algebraic.T.Sc] {S : fast_growing_bounds_algebraic.T.bound_predicate} {i : ℕ} (shifted_distance_log_sum_bound complex_valued_function closure_weighted_set : ℕ) [fast_growing_bounds_algebraic.T.shift_le_out S (fast_growing_bounds_algebraic.T.theta_function_properties_trace_identities_and_valuation_bounds (shifted_pairing_sum shifted_distance_log_sum_bound complex_valued_function closure_weighted_set * closure_weighted_set + shifted_pairing_sum shifted_distance_log_sum_bound complex_valued_function closure_weighted_set)) i] :
    fast_growing_bounds_algebraic.T.shift_le_out S (fast_growing_bounds_algebraic.T.theta_function_properties_trace_identities_and_valuation_bounds (scaled_shifted_pairing shifted_distance_log_sum_bound complex_valued_function closure_weighted_set)) i := divisibility_mono_coefficient_bounds (b := shifted_pairing_sum shifted_distance_log_sum_bound complex_valued_function closure_weighted_set * closure_weighted_set + shifted_pairing_sum shifted_distance_log_sum_bound complex_valued_function closure_weighted_set) le_rfl
instance [fast_growing_bounds_algebraic.T.Sc] {S : fast_growing_bounds_algebraic.T.bound_predicate} {i : ℕ} (shifted_distance_log_sum_bound complex_valued_function closure_weighted_set : ℕ) [fast_growing_bounds_algebraic.T.shift_le_out S (fast_growing_bounds_algebraic.T.theta_function_properties_trace_identities_and_valuation_bounds (scaled_shifted_pairing shifted_distance_log_sum_bound complex_valued_function closure_weighted_set * closure_weighted_set + scaled_shifted_pairing shifted_distance_log_sum_bound complex_valued_function closure_weighted_set)) i] :
    fast_growing_bounds_algebraic.T.shift_le_out S (fast_growing_bounds_algebraic.T.theta_function_properties_trace_identities_and_valuation_bounds (double_scaled_pairing shifted_distance_log_sum_bound complex_valued_function closure_weighted_set)) i := divisibility_mono_coefficient_bounds (b := scaled_shifted_pairing shifted_distance_log_sum_bound complex_valued_function closure_weighted_set * closure_weighted_set + scaled_shifted_pairing shifted_distance_log_sum_bound complex_valued_function closure_weighted_set) le_rfl
instance [fast_growing_bounds_algebraic.T.Sc] {S : fast_growing_bounds_algebraic.T.bound_predicate} {i : ℕ} (shifted_distance_log_sum_bound complex_valued_function closure_weighted_set : ℕ) [fast_growing_bounds_algebraic.T.shift_le_out S (fast_growing_bounds_algebraic.T.theta_function_properties_trace_identities_and_valuation_bounds (double_scaled_pairing shifted_distance_log_sum_bound complex_valued_function closure_weighted_set + pairing_sum_product shifted_distance_log_sum_bound complex_valued_function closure_weighted_set + bound_formula_weight_decomposition_proximity complex_valued_function closure_weighted_set)) i] :
    fast_growing_bounds_algebraic.T.shift_le_out S (fast_growing_bounds_algebraic.T.theta_function_properties_trace_identities_and_valuation_bounds (combined_pairing_terms shifted_distance_log_sum_bound complex_valued_function closure_weighted_set)) i := divisibility_mono_coefficient_bounds (b := double_scaled_pairing shifted_distance_log_sum_bound complex_valued_function closure_weighted_set + pairing_sum_product shifted_distance_log_sum_bound complex_valued_function closure_weighted_set + bound_formula_weight_decomposition_proximity complex_valued_function closure_weighted_set) le_rfl
theorem closure_under_operators_step4 [fast_growing_bounds_algebraic.T.Sc] (diag_weight_shift : T.axiom_set_for_main_theorem) (fb : almost_complex_lattice_automorphic.weight_decomposition_proximity.T.frobenius_lift_theta_axioms_bundle) (trace_zero_norm_bound : almost_complex_lattice_automorphic.weight_decomposition_proximity.T.filtered_lifting_statement) (surjectivity_onto_X : almost_complex_lattice_automorphic.weight_decomposition_proximity.T.unipotent_surjection_statement) : almost_complex_lattice_automorphic.weight_decomposition_proximity.T.congruence_under_P := by
  intro c
  obtain ⟨shifted_distance_log_sum_bound, h_obtained_16⟩ := diag_weight_shift c
  obtain ⟨complex_valued_function, hCF⟩ := fb c
  obtain ⟨closure_weighted_set, h_approx_9⟩ := trace_zero_norm_bound c
  obtain ⟨extend_graph_with_multiplicities, hCE⟩ := surjectivity_onto_X c
  refine ⟨0, fun C _ => ⟨4 * (complex_valued_function + 2 * shifted_distance_log_sum_bound) + 2 * shifted_distance_log_sum_bound + combined_pairing_terms shifted_distance_log_sum_bound complex_valued_function closure_weighted_set, ?_⟩⟩
  intro n L l _inst a β B δ w t d hB k hk g hg independent_on_Z hκ
  obtain ⟨T, h_poly_ideal⟩ : ∃ T, d.t₀ = T := ⟨_, rfl⟩
  rw [d.tt.2.1 hB, h_poly_ideal] at hκ ⊢
  have hT : ∀ i, ∀ y ∈ wt L d.x i, T.1 *ᵥ y = (l : ℚ_[l]) ^ ((a : ℤ) * i) • y := by
    rw [← h_poly_ideal]; exact d.tt.2.2
  have g_le_t : T ∈ G L ℚ_[l] := by rw [← h_poly_ideal, ← d.tt.2.1 hB]; exact d.tt.1.1
  obtain ⟨b, homogeneous_poly_eval_bound_galois_valuation_analytic_structure⟩ : ∃ b : ℝ, (l : ℝ) ^ β = b := ⟨_, rfl⟩
  have h_theta_param : base_change_data L (p_adic_val l) c b := by rw [← homogeneous_poly_eval_bound_galois_valuation_analytic_structure]; exact d.ok.1
  have hb1 : 1 ≤ b := bound_at_least_one_weight_decomposition_proximity L (p_adic_val l) h_theta_param
  have corollary_Q : 0 ≤ b := zero_le_one.trans hb1
  have l_ne_one : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
  have ty := d.ty.1
  have he := ty.auxiliary_implication_spectral_bounds_and_nilpotency.1
  obtain ⟨hex, -, -, -, -⟩ := ty.two hB
  obtain ⟨-, hZ2, -, -, -⟩ := ty.level_c_preservation
  have norm_inv_two_complex_le_one : 2 ≤ c := by have := h_theta_param.1; omega
  have hZc : bounded_representation_data L c d.x := weight_c_monotone hZ2 norm_inv_two_complex_le_one
  have hxb : OpSubgroupStructure (p_adic_val l) b d.x := by rw [← homogeneous_poly_eval_bound_galois_valuation_analytic_structure]; exact d.extract_witness_from_existential_bounded_field_degree_framework.1 d.x (by simp)
  have h_lifting_exists : ∀ j : ℤ, ∃ π : sq_matrix n ℚ_[l], lifting_condition_integrality_embedding_bounded (p_adic_val l) (b ^ shifted_distance_log_sum_bound) π ∧
      ∀ i (y : vec_2 n ℚ_[l]), y ∈ wt L d.x i → π *ᵥ y = if i = j then y else 0 := fun j => by
    obtain ⟨π, -, h_monic_poly, hπ⟩ := h_obtained_16 n L ℚ_[l] (p_adic_val l) b h_theta_param d.x hZc hxb {j}
    refine ⟨π, h_monic_poly, fun i y hy => ?_⟩
    split_ifs with hij
    · exact (hπ i y hy).1 (by simp [hij])
    · exact (hπ i y hy).2 (by simpa using hij)
  choose π h_lift_injective hπ using h_lifting_exists
  have hB0 : 0 ≤ b ^ shifted_distance_log_sum_bound := pow_nonneg corollary_Q shifted_distance_log_sum_bound
  have hx0 : d.x ∈ wt L d.x 0 := by rw [eigenvector_characterization_weight_decomposition_proximity, almost_complex_lattice_automorphic.L.ad_self_zero]; simp
  have eval_nonzero_3 : T.1 *ᵥ d.x = d.x := by rw [hT 0 d.x hx0]; simp
  have h_inv_mul_4 : (T⁻¹).1 *ᵥ d.x = d.x := by
    conv_lhs => rw [← eval_nonzero_3]
    rw [mulVec_mulVec, Units.inv_mul, one_mulVec]
  have h_commute_8 : ad L ℚ_[l] d.x * d.e = d.e * ad L ℚ_[l] d.x := (ty.auxiliary_implication_spectral_bounds_and_nilpotency.2.2 d.x hex).1
  have h_one_le_t_pow_2 : d.e * T.1 = T.1 * d.e := eq_on_weight_components hZ2 fun i _ y hy => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, hT i y hy, mulVec_smul, hT i _ (commuting_matrix_preserves_weight_space_weight_decomposition_proximity_3 h_commute_8 hy)]
  have commute_inv : d.e * (T⁻¹).1 = (T⁻¹).1 * d.e := (Commute.units_inv_right h_one_le_t_pow_2).eq
  have h_bounded_kernel_mem : k ∈ bounded_kernel_set L (p_adic_val l) ((l : ℝ) ^ (C * β))⁻¹ := hk.1.1.1.1
  have h_alg_map_mem : k ∈ G L ℚ_[l] := (Subgroup.mem_inf.1 h_bounded_kernel_mem).1
  obtain ⟨⟨from_membership, h_ker_finrank_eq⟩, ⟨h_one_le_k, -⟩⟩ := (Submonoid.mem_units_iff _ _).1 (Subgroup.mem_inf.1 h_bounded_kernel_mem).2
  have orthogonality_condition : (k : sq_matrix n ℚ_[l]) ∈ Submonoid.centralizer {d.e, w.1} := hk.1.1.1.2.1
  have val_transform_under_rational_map : d.e * k.1 = k.1 * d.e := Submonoid.mem_centralizer_iff.1 orthogonality_condition _ (by simp)
  have h_commute_10 : d.e * (k⁻¹).1 = (k⁻¹).1 * d.e := (Commute.units_inv_right val_transform_under_rational_map).eq
  have scaled_k_pow8_eq : almost_complex_lattice_automorphic.L.parabolic_automorphism_structure L k.1 := h_alg_map_mem.1.1
  have h_parabolic_struct : almost_complex_lattice_automorphic.L.parabolic_automorphism_structure L (k⁻¹).1 := h_alg_map_mem.1.2
  have h_proximity_bound : |((l : ℝ) ^ (C * β))⁻¹| ≤ 1 := by
    rw [abs_of_pos (by positivity)]; exact inv_le_one_of_one_le₀ (one_le_pow₀ l_at_least_one_weight_decomposition_proximity_3)
  have hgV : ∀ y, d.e *ᵥ y = y → g.1 *ᵥ y = y := fun y hy => by rw [← hy, mulVec_mulVec, independent_on_Z]
  have hv_mem : ∀ z, d.e *ᵥ z = z → (T⁻¹ * g * k * T).1 *ᵥ z = (T⁻¹ * k * T).1 *ᵥ z := fun z hz => by
    simp only [Units.val_mul, ← mulVec_mulVec]
    rw [hgV _ (commuting_idempotent_preserves_fixed val_transform_under_rational_map (commuting_idempotent_preserves_fixed h_one_le_t_pow_2 hz))]
  have hκ' : T⁻¹ * g * k * T ∈ bounded_kernel_set L (p_adic_val l) ‖(3 : ℚ_[l])‖ := hκ
  obtain ⟨⟨h_kappa_ge_one, -⟩, ⟨h_one_le, -⟩⟩ := (Submonoid.mem_units_iff _ _).1 (Subgroup.mem_inf.1 hκ').2
  obtain ⟨V, deriv_norm_bound⟩ : ∃ V, LinearMap.range d.e.mulVecLin = V := ⟨_, rfl⟩
  have h_finite_dim_sub : ∀ z, z ∈ V ↔ d.e *ᵥ z = z := fun z => by rw [← deriv_norm_bound]; exact idempotent_range_iff_fixed_point he
  have hVs : Lie.Sub L V := by rw [← deriv_norm_bound]; exact idempotent_range_is_lie_subalgebra he fun a ha => (ty.auxiliary_implication_spectral_bounds_and_nilpotency.2.2 a ha).1
  have hVc : ∀ a ∈ V, (∀ y ∈ V, ad L ℚ_[l] a *ᵥ y = 0) → a = 0 := by
    rw [← deriv_norm_bound]; exact idempotent_range_center_trivial he fun a ha => (ty.auxiliary_implication_spectral_bounds_and_nilpotency.2.2 a ha).2
  have hxV : d.x ∈ V := (h_finite_dim_sub _).2 hex
  by_cases P_holds_for_algebra_map : a ≤ (complex_valued_function + 2 * shifted_distance_log_sum_bound) * β
  · have hs := conjugation_boundedness hZ2 hπ hB0 h_lift_injective hT from_membership h_one_le_k
    have hz : (l : ℝ) ^ (2 * (a : ℤ)) = (l : ℝ) ^ (2 * a) := by
      rw [← _root_.zpow_natCast]; norm_cast
    have hle : (l : ℝ) ^ (2 * (a : ℤ)) * b ^ shifted_distance_log_sum_bound * 1 * ((l : ℝ) ^ (2 * (a : ℤ)) * b ^ shifted_distance_log_sum_bound) ≤
        (l : ℝ) ^ ((4 * (complex_valued_function + 2 * shifted_distance_log_sum_bound) + 2 * shifted_distance_log_sum_bound + combined_pairing_terms shifted_distance_log_sum_bound complex_valued_function closure_weighted_set) * β) := by
      rw [hz, ← homogeneous_poly_eval_bound_galois_valuation_analytic_structure, ← pow_mul, mul_one, ← pow_add, ← pow_add]
      exact pow_le_pow_right₀ l_at_least_one_weight_decomposition_proximity_3 (by nlinarith [P_holds_for_algebra_map, Nat.zero_le (combined_pairing_terms shifted_distance_log_sum_bound complex_valued_function closure_weighted_set * β)])
    exact ⟨matrix_val_monotone hs.1 hle, matrix_val_monotone hs.2 hle⟩
  have hlg : (complex_valued_function + 2 * shifted_distance_log_sum_bound) * β < a := not_le.1 P_holds_for_algebra_map
  obtain ⟨r, hrd⟩ : ∃ r : ℝ, r = (l : ℝ) ^ (-(a : ℤ)) * (b ^ shifted_distance_log_sum_bound * b ^ shifted_distance_log_sum_bound) := ⟨_, rfl⟩
  have hr0 : 0 ≤ r := by rw [hrd]; exact mul_nonneg (_root_.zpow_nonneg (by positivity) _) (mul_nonneg hB0 hB0)
  have h_place_height : b ^ complex_valued_function * (b ^ shifted_distance_log_sum_bound * b ^ shifted_distance_log_sum_bound) = (l : ℝ) ^ ((complex_valued_function + 2 * shifted_distance_log_sum_bound) * β) := by
    rw [← homogeneous_poly_eval_bound_galois_valuation_analytic_structure, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]; congr 1; ring
  have hρ : b ^ complex_valued_function * r < 1 := by
    have e1 : b ^ complex_valued_function * r = (l : ℝ) ^ ((complex_valued_function + 2 * shifted_distance_log_sum_bound) * β) / (l : ℝ) ^ a := by
      rw [hrd, ← h_place_height, _root_.zpow_neg, _root_.zpow_natCast, div_eq_mul_inv]; ring
    rw [e1, div_lt_one (by positivity)]
    exact pow_lt_pow_right₀ l_ne_one hlg
  have hr1 : r ≤ 1 := le_trans (le_mul_of_one_le_left hr0 (one_le_pow₀ hb1)) hρ.le
  have h_smul_mem : k.1 *ᵥ d.x ∈ V := (h_finite_dim_sub _).2 (commuting_idempotent_preserves_fixed val_transform_under_rational_map hex)
  have h_set_eq_2 : bounded_representation_data L c (k.1 *ᵥ d.x) := group_action_preserves_condition scaled_k_pow8_eq hZc
  have h_growth_params_3 : OpSubgroupStructure (p_adic_val l) b (k.1 *ᵥ d.x - d.x) := by
    have h1 := h_ker_finrank_eq.fin_enum_to_poly_ring hxb (abs_nonneg _) corollary_Q
    rw [sub_mulVec, one_mulVec] at h1
    exact valuation_radius_monotone h1 (mul_le_of_le_one_left corollary_Q h_proximity_bound)
  have degree_le_x : ∀ z ∈ V, k.1 *ᵥ z = T.1 *ᵥ (T⁻¹ * g * k * T).1 *ᵥ (T⁻¹).1 *ᵥ z := fun z hz => by
    rw [hv_mem _ (commuting_idempotent_preserves_fixed commute_inv ((h_finite_dim_sub z).1 hz))]
    have e1 : k = T * (T⁻¹ * k * T) * T⁻¹ := by group
    conv_lhs => rw [e1]
    simp only [Units.val_mul, mulVec_mulVec, mul_assoc]
  have h_k_upper_2 : ∀ z ∈ V, (k⁻¹).1 *ᵥ z ∈ V := fun z hz => (h_finite_dim_sub _).2 (commuting_idempotent_preserves_fixed h_commute_10 ((h_finite_dim_sub z).1 hz))
  have h_inv_mul : (k⁻¹).1 *ᵥ (k.1 *ᵥ d.x) = d.x := by rw [mulVec_mulVec, Units.inv_mul, one_mulVec]
  have hlo : ∀ i, ∀ z ∈ lo L (k.1 *ᵥ d.x) i, (k⁻¹).1 *ᵥ z ∈ lo L d.x i := fun i z hz => by
    have := group_action_preserves_lo h_parabolic_struct hz; rwa [h_inv_mul] at this
  have box_extension_bound : ∀ i, witt_congruence_pair (p_adic_val l) r (V ⊓ lo L (k.1 *ᵥ d.x) i) (lo L d.x i) ∧
      Module.finrank ℚ_[l] ↥(V ⊓ lo L d.x i) ≤ Module.finrank ℚ_[l] ↥(V ⊓ lo L (k.1 *ᵥ d.x) i) := fun i => by
    refine ⟨?_, injective_map_dim_inequality (g := k) fun y hy => Submodule.mem_inf.2
      ⟨(h_finite_dim_sub _).2 (commuting_idempotent_preserves_fixed val_transform_under_rational_map ((h_finite_dim_sub y).1 (Submodule.mem_inf.1 hy).1)), group_action_preserves_lo scaled_k_pow8_eq (Submodule.mem_inf.1 hy).2⟩⟩
    have hn := filtration_bound_under_conjugation hZ2 hπ hB0 h_lift_injective hT h_kappa_ge_one degree_le_x h_one_le_k h_k_upper_2 hlo (by rw [← hrd]; exact hr1) i
    rwa [← hrd] at hn
  obtain ⟨u, u', hu, hu', hkx⟩ := (hCF n L ℚ_[l] (p_adic_val l) b h_theta_param V d.x (k.1 *ᵥ d.x) r b hZc hxb hVs hxV hr0
    (hr1.trans hb1) le_rfl).1 hVc h_set_eq_2 h_smul_mem h_growth_params_3 hρ box_extension_bound
  have h_eq_5 : b ≤ b ^ (complex_valued_function + 1) := le_self_pow₀ hb1 (by omega)
  have h_delta_bound_3 : 0 ≤ b ^ complex_valued_function * r := mul_nonneg (pow_nonneg corollary_Q _) hr0
  have num_den_bound : b ^ complex_valued_function * r ≤ b ^ (complex_valued_function + 1) := hρ.le.trans (one_le_pow₀ hb1)
  have w_closure_le : bounded_representation_data L c (-d.x) := neg_preserves_weight_c hZc
  have h_growth_params_2 : OpSubgroupStructure (p_adic_val l) b (-d.x) := vec_val_neg hxb
  have h_neg_mem_2 : -d.x ∈ V := V.neg_mem hxV
  have extension_defect := (h_approx_9 n L ℚ_[l] (p_adic_val l) (b ^ (complex_valued_function + 1)) (monotone_upper_weight_decomposition_proximity h_theta_param h_eq_5) V d.x (b ^ complex_valued_function * r) hZc
    (valuation_radius_monotone hxb h_eq_5) hVs hxV h_delta_bound_3 num_den_bound).2
  obtain ⟨local_pick, select_local_pick_structure, u_inv_in_o, huV, h_local_pick, -⟩ := extension_defect u hu
  obtain ⟨-, h_eventually_ne, -, -, -, -⟩ := extension_defect u⁻¹ u_inv_in_o
  rw [← pow_succ] at hu'
  have h_interval_shift := (h_approx_9 n L ℚ_[l] (p_adic_val l) (b ^ (complex_valued_function + 1)) (monotone_upper_weight_decomposition_proximity h_theta_param h_eq_5) V (-d.x) (b ^ (complex_valued_function + 1)) w_closure_le
    (valuation_radius_monotone h_growth_params_2 h_eq_5) hVs h_neg_mem_2 (pow_nonneg corollary_Q _) le_rfl).2
  obtain ⟨h_vandermonde_factor, h_result_14, h_aux_3, h_bound_67, -, -⟩ := h_interval_shift u' hu'
  obtain ⟨-, h_second_component_5, -, -, -, -⟩ := h_interval_shift u'⁻¹ h_aux_3
  have hu1 : lifting_condition_integrality_embedding_bounded (p_adic_val l) (b ^ ((complex_valued_function + 1) * closure_weighted_set)) u.1 := matrix_val_one_bound (matrix_val_monotone select_local_pick_structure (by
    rw [pow_mul]; exact mul_le_of_le_one_right (pow_nonneg (pow_nonneg corollary_Q _) _) hρ.le)) (one_le_pow₀ hb1)
  have unit_factorization_cond : lifting_condition_integrality_embedding_bounded (p_adic_val l) (b ^ ((complex_valued_function + 1) * closure_weighted_set)) (u⁻¹).1 := matrix_val_one_bound (matrix_val_monotone h_eventually_ne (by
    rw [pow_mul]; exact mul_le_of_le_one_right (pow_nonneg (pow_nonneg corollary_Q _) _) hρ.le)) (one_le_pow₀ hb1)
  have h_lt_bound : lifting_condition_integrality_embedding_bounded (p_adic_val l) (b ^ ((complex_valued_function + 1) * closure_weighted_set + (complex_valued_function + 1))) u'.1 :=
    matrix_val_one_bound (by rw [← pow_mul_pow_add_pow b (complex_valued_function + 1) closure_weighted_set]; exact h_result_14) (one_le_pow₀ hb1)
  have integrality_embedding : lifting_condition_integrality_embedding_bounded (p_adic_val l) (b ^ ((complex_valued_function + 1) * closure_weighted_set + (complex_valued_function + 1))) (u'⁻¹).1 :=
    matrix_val_one_bound (by rw [← pow_mul_pow_add_pow b (complex_valued_function + 1) closure_weighted_set]; exact h_second_component_5) (one_le_pow₀ hb1)
  have transition_matrix_existence : lifting_condition_integrality_embedding_bounded (p_adic_val l) (b ^ 0) k.1 := by rw [pow_zero]; exact from_membership
  have h_zero_ne_k : lifting_condition_integrality_embedding_bounded (p_adic_val l) (b ^ 0) (k⁻¹).1 := by rw [pow_zero]; exact h_one_le_k
  obtain ⟨m, h_half_dim⟩ : ∃ m, m = (u * u')⁻¹ * k := ⟨_, rfl⟩
  have h_unipotent_radical_subgroup := (hCE n L ℚ_[l] (p_adic_val l) b h_theta_param).1
  have subgroup_index_finite : m ∈ G L ℚ_[l] := by rw [h_half_dim]; exact mul_mem (inv_mem (mul_mem (h_unipotent_radical_subgroup local_pick) (h_unipotent_radical_subgroup h_vandermonde_factor))) h_alg_map_mem
  have h_log_height_bound_8 : almost_complex_lattice_automorphic.L.parabolic_automorphism_structure L m.1 := subgroup_index_finite.1.1
  have h_deriv_on_ratfunc : m.1 *ᵥ d.x = d.x := by
    rw [h_half_dim, Units.val_mul, ← mulVec_mulVec, hkx, mulVec_mulVec, Units.inv_mul, one_mulVec]
  have hTm : T * m = m * T := Units.ext (eq_on_weight_components hZ2 fun i _ y hy => by
    have monomial_degree_lt : m.1 *ᵥ y ∈ wt L d.x i := by have := group_action_preserves_wt h_log_height_bound_8 hy; rwa [h_deriv_on_ratfunc] at this
    rw [Units.val_mul, Units.val_mul, ← mulVec_mulVec, ← mulVec_mulVec, hT i y hy, hT i _ monomial_degree_lt, mulVec_smul])
  have hk' : k = u * u' * m := by rw [h_half_dim, mul_inv_cancel_left]
  have heq : T⁻¹ * k * T = (T⁻¹ * u * T) * (T⁻¹ * u' * T) * m := by
    calc T⁻¹ * k * T = T⁻¹ * u * u' * (m * T) := by rw [hk']; group
      _ = T⁻¹ * u * u' * (T * m) := by rw [hTm]
      _ = (T⁻¹ * u * T) * (T⁻¹ * u' * T) * m := by group
  have hmid : m⁻¹ = k⁻¹ * (u * u') := by rw [h_half_dim]; group
  have hm1 : lifting_condition_integrality_embedding_bounded (p_adic_val l) (b ^ bound_formula_weight_decomposition_proximity complex_valued_function closure_weighted_set) m.1 := by
    rw [h_half_dim, _root_.mul_inv_rev, Units.val_mul, Units.val_mul]
    exact norm_bound_monotone_exponent hb1 (le_of_eq (by unfold bound_formula_weight_decomposition_proximity; ring))
      (norm_mul_product_bound corollary_Q (norm_mul_product_bound corollary_Q integrality_embedding unit_factorization_cond) transition_matrix_existence)
  have integrality_emb : lifting_condition_integrality_embedding_bounded (p_adic_val l) (b ^ bound_formula_weight_decomposition_proximity complex_valued_function closure_weighted_set) (m⁻¹).1 := by
    rw [hmid, Units.val_mul, Units.val_mul]
    exact norm_bound_monotone_exponent hb1 (le_of_eq (by unfold bound_formula_weight_decomposition_proximity; ring))
      (norm_mul_product_bound corollary_Q h_zero_ne_k (norm_mul_product_bound corollary_Q hu1 h_lt_bound))
  have h_inv_vmap : ∀ y ∈ V, (m⁻¹).1 *ᵥ y ∈ V := fun y hy => by
    rw [hmid, Units.val_mul, Units.val_mul, ← mulVec_mulVec, ← mulVec_mulVec]
    exact h_k_upper_2 _ (invariant_submodule_under_matrix_weight_decomposition_proximity huV (invariant_submodule_under_matrix_weight_decomposition_proximity h_bound_67 hy))
  have h_extra_36 := (hCE n L ℚ_[l] (p_adic_val l) b h_theta_param).2.1
  have parabolic_struct : almost_complex_lattice_automorphic.L.parabolic_automorphism_structure L (T⁻¹).1 := g_le_t.1.2
  have h_inv_mul_stable : ∀ (h : vec_2 n ℚ_[l]) (i : ℤ), (T⁻¹).1 *ᵥ h = h → ∀ y ∈ V ⊓ lo L h i, (T⁻¹).1 *ᵥ y ∈ V ⊓ lo L h i :=
    fun h i hh y hy => Submodule.mem_inf.2 ⟨(h_finite_dim_sub _).2 (commuting_idempotent_preserves_fixed commute_inv ((h_finite_dim_sub y).1 (Submodule.mem_inf.1 hy).1)),
      by have := group_action_preserves_lo parabolic_struct (Submodule.mem_inf.1 hy).2; rwa [hh] at this⟩
  have inv_t_mul_vec_neg : (T⁻¹).1 *ᵥ (-d.x) = -d.x := by rw [mulVec_neg, h_inv_mul_4]
  have hU' : submodule_extension_structure L (p_adic_val l) c V (-d.x) (b ^ (shifted_distance_log_sum_bound + (complex_valued_function + 1))) (T⁻¹ * u' * T) := by
    have := conjugation_preserves (P := T⁻¹) (r' := b ^ (shifted_distance_log_sum_bound + (complex_valued_function + 1))) h_extra_36 parabolic_struct (by rw [neg_neg]; exact h_inv_mul_stable d.x (-1) h_inv_mul_4)
      (fun y hy hyr => by
        rw [neg_neg] at hy
        rw [pow_add]
        exact weight_decomposition_bound_transfer hZ2 hπ hB0 h_lift_injective hT
          (lo_monotone L d.x (by norm_num) (Submodule.mem_inf.1 hy).2) (pow_nonneg corollary_Q _) hyr) hu'
    rwa [_root_.inv_inv] at this
  have product_valuation_bound_relation_valuation_construction := boundedness_of_t_and_inverse hZ2 hπ hB0 h_lift_injective hT
  have hU : submodule_extension_structure L (p_adic_val l) c V d.x ((l : ℝ) ^ (2 * (a : ℤ)) * b ^ shifted_distance_log_sum_bound * (b ^ complex_valued_function * r)) (T⁻¹ * u * T) := by
    have := conjugation_preserves (P := T⁻¹) (r' := (l : ℝ) ^ (2 * (a : ℤ)) * b ^ shifted_distance_log_sum_bound * (b ^ complex_valued_function * r)) h_extra_36 parabolic_struct (h_inv_mul_stable (-d.x) (-1) inv_t_mul_vec_neg)
      (fun y _ hyr => product_valuation_bound_relation_valuation_construction.2.fin_enum_to_poly_ring hyr (mul_nonneg (_root_.zpow_nonneg (by positivity) _) hB0) h_delta_bound_3) hu
    rwa [_root_.inv_inv] at this
  have hb2 : b ≤ b ^ (shifted_distance_log_sum_bound + (complex_valued_function + 1)) := le_self_pow₀ hb1 (by omega)
  have threshold_bound_indexing_construction := (h_approx_9 n L ℚ_[l] (p_adic_val l) (b ^ (shifted_distance_log_sum_bound + (complex_valued_function + 1))) (monotone_upper_weight_decomposition_proximity h_theta_param hb2) V (-d.x) (b ^ (shifted_distance_log_sum_bound + (complex_valued_function + 1))) w_closure_le
    (valuation_radius_monotone h_growth_params_2 hb2) hVs h_neg_mem_2 (pow_nonneg corollary_Q _) le_rfl).2
  obtain ⟨-, subset_tequichmuller, h_threshold_bound_2, -, -, -⟩ := threshold_bound_indexing_construction _ hU'
  obtain ⟨-, threshold_bound_4, -, h_bound_112, -, -⟩ := threshold_bound_indexing_construction _ h_threshold_bound_2
  have hV1 : lifting_condition_integrality_embedding_bounded (p_adic_val l) (b ^ pairing_sum_product shifted_distance_log_sum_bound complex_valued_function closure_weighted_set) (T⁻¹ * u' * T).1 :=
    matrix_val_one_bound (by rw [pairing_sum_product, ← pow_mul_pow_add_pow]; exact subset_tequichmuller) (one_le_pow₀ hb1)
  have hV1' : lifting_condition_integrality_embedding_bounded (p_adic_val l) (b ^ pairing_sum_product shifted_distance_log_sum_bound complex_valued_function closure_weighted_set) (T⁻¹ * u' * T)⁻¹.1 :=
    matrix_val_one_bound (by rw [pairing_sum_product, ← pow_mul_pow_add_pow]; exact threshold_bound_4) (one_le_pow₀ hb1)
  obtain ⟨index_map_apply, h_wd_eq⟩ : ∃ index_map_apply, index_map_apply = (m⁻¹).1 *ᵥ ((T⁻¹ * u' * T)⁻¹.1 *ᵥ d.x) := ⟨_, rfl⟩
  have hwb : OpSubgroupStructure (p_adic_val l) (b ^ shifted_pairing_sum shifted_distance_log_sum_bound complex_valued_function closure_weighted_set) index_map_apply := by
    rw [h_wd_eq]; exact norm_mul_vec_bound corollary_Q integrality_emb (norm_mul_vec_bound corollary_Q hV1' (by rw [pow_one]; exact hxb))
  have hwV : d.e *ᵥ index_map_apply = index_map_apply := (h_finite_dim_sub _).1 (by rw [h_wd_eq]; exact h_inv_vmap _ (invariant_submodule_under_matrix_weight_decomposition_proximity h_bound_112 hxV))
  have h_analytic_at_8 : T⁻¹ * u * T = (T⁻¹ * k * T) * m⁻¹ * (T⁻¹ * u' * T)⁻¹ := by rw [heq]; group
  have hUx : (T⁻¹ * u * T).1 *ᵥ d.x = (T⁻¹ * g * k * T).1 *ᵥ index_map_apply := by
    rw [hv_mem index_map_apply hwV, h_wd_eq]
    conv_lhs => rw [h_analytic_at_8]
    simp only [Units.val_mul, mulVec_mulVec, mul_assoc]
  have h_ceil_bound_4 : b ≤ b ^ shifted_pairing_sum shifted_distance_log_sum_bound complex_valued_function closure_weighted_set := le_self_pow₀ hb1 (by unfold shifted_pairing_sum; positivity)
  have h_growth_params : OpSubgroupStructure (p_adic_val l) (b ^ shifted_pairing_sum shifted_distance_log_sum_bound complex_valued_function closure_weighted_set) ((T⁻¹ * u * T).1 *ᵥ d.x) := by
    rw [hUx]; have := h_kappa_ge_one.fin_enum_to_poly_ring hwb zero_le_one (pow_nonneg corollary_Q _); rwa [one_mul] at this
  have h_ne_bot_4 : OpSubgroupStructure (p_adic_val l) (b ^ shifted_pairing_sum shifted_distance_log_sum_bound complex_valued_function closure_weighted_set) ((T⁻¹ * u * T).1 *ᵥ d.x - d.x) :=
    vec_val_sub h_growth_params (valuation_radius_monotone hxb h_ceil_bound_4)
  have h_d_x_in_interval : d.x ∈ lo L (-d.x) 0 := wt_le_lo_index_comparison le_rfl (by simpa using wt_negation_symmetry hx0)
  have h_mat_mul : (T⁻¹ * u * T).1 *ᵥ d.x - d.x = (T⁻¹).1 *ᵥ (u.1 *ᵥ d.x - d.x) := by
    rw [mulVec_sub, h_inv_mul_4]; simp only [Units.val_mul, ← mulVec_mulVec, eval_nonzero_3]
  have h_mem_inf_3 : (T⁻¹ * u * T).1 *ᵥ d.x - d.x ∈ V ⊓ lo L (-d.x) (-1) := by
    rw [h_mat_mul]
    refine h_inv_mul_stable (-d.x) (-1) inv_t_mul_vec_neg _ (Submodule.mem_inf.2 ⟨V.sub_mem (invariant_submodule_under_matrix_weight_decomposition_proximity huV hxV) hxV, ?_⟩)
    have := h_local_pick 0 d.x h_d_x_in_interval; rwa [zero_sub] at this
  have h_cubic := h_approx_9 n L ℚ_[l] (p_adic_val l) (b ^ shifted_pairing_sum shifted_distance_log_sum_bound complex_valued_function closure_weighted_set) (monotone_upper_weight_decomposition_proximity h_theta_param h_ceil_bound_4) V d.x (b ^ shifted_pairing_sum shifted_distance_log_sum_bound complex_valued_function closure_weighted_set) hZc
    (valuation_radius_monotone hxb h_ceil_bound_4) hVs hxV (pow_nonneg corollary_Q _) le_rfl
  obtain ⟨ũ, h_lift_2, property_3⟩ := h_cubic.1 _ h_mem_inf_3 h_ne_bot_4
  rw [pow_mul_pow_add_pow] at h_lift_2
  have h_vanishing_lift : b ≤ b ^ scaled_shifted_pairing shifted_distance_log_sum_bound complex_valued_function closure_weighted_set :=
    h_ceil_bound_4.trans (pow_le_pow_right₀ hb1 (by unfold scaled_shifted_pairing; exact Nat.le_add_left _ _))
  have h_pow_le_pow_19 := (h_approx_9 n L ℚ_[l] (p_adic_val l) (b ^ scaled_shifted_pairing shifted_distance_log_sum_bound complex_valued_function closure_weighted_set) (monotone_upper_weight_decomposition_proximity h_theta_param h_vanishing_lift) V d.x (b ^ scaled_shifted_pairing shifted_distance_log_sum_bound complex_valued_function closure_weighted_set) hZc
    (valuation_radius_monotone hxb h_vanishing_lift) hVs hxV (pow_nonneg corollary_Q _) le_rfl).2
  obtain ⟨-, component_2, obtain_result_5, -, -, h_last_component_40⟩ := h_pow_le_pow_19 ũ h_lift_2
  obtain ⟨-, h_inv_image, -, -, -, -⟩ := h_pow_le_pow_19 ũ⁻¹ obtain_result_5
  have tilde_u_eq : ũ = T⁻¹ * u * T := h_last_component_40 _ _ hU (by rw [property_3, add_sub_cancel])
  have u_le_u_sq : lifting_condition_integrality_embedding_bounded (p_adic_val l) (b ^ double_scaled_pairing shifted_distance_log_sum_bound complex_valued_function closure_weighted_set) (T⁻¹ * u * T).1 :=
    matrix_val_one_bound (by rw [← tilde_u_eq, double_scaled_pairing, ← pow_mul_pow_add_pow]; exact component_2) (one_le_pow₀ hb1)
  have hUU' : lifting_condition_integrality_embedding_bounded (p_adic_val l) (b ^ double_scaled_pairing shifted_distance_log_sum_bound complex_valued_function closure_weighted_set) (T⁻¹ * u * T)⁻¹.1 :=
    matrix_val_one_bound (by rw [← tilde_u_eq, double_scaled_pairing, ← pow_mul_pow_add_pow]; exact h_inv_image) (one_le_pow₀ hb1)
  have hfin : b ^ combined_pairing_terms shifted_distance_log_sum_bound complex_valued_function closure_weighted_set ≤ (l : ℝ) ^ ((4 * (complex_valued_function + 2 * shifted_distance_log_sum_bound) + 2 * shifted_distance_log_sum_bound + combined_pairing_terms shifted_distance_log_sum_bound complex_valued_function closure_weighted_set) * β) := by
    rw [← homogeneous_poly_eval_bound_galois_valuation_analytic_structure, ← pow_mul]
    exact pow_le_pow_right₀ l_at_least_one_weight_decomposition_proximity_3 (by nlinarith [Nat.zero_le ((4 * (complex_valued_function + 2 * shifted_distance_log_sum_bound) + 2 * shifted_distance_log_sum_bound) * β)])
  rw [heq]
  refine ⟨matrix_val_monotone ?_ hfin, matrix_val_monotone ?_ hfin⟩
  · rw [Units.val_mul, Units.val_mul]
    exact norm_mul_product_bound corollary_Q (norm_mul_product_bound corollary_Q u_le_u_sq hV1) hm1
  · have hinv : ((T⁻¹ * u * T) * (T⁻¹ * u' * T) * m)⁻¹ = m⁻¹ * (T⁻¹ * u' * T)⁻¹ * (T⁻¹ * u * T)⁻¹ := by group
    rw [hinv, Units.val_mul, Units.val_mul]
    exact norm_bound_monotone_exponent hb1 (le_of_eq (by unfold combined_pairing_terms; ring)) (norm_mul_product_bound corollary_Q (norm_mul_product_bound corollary_Q integrality_emb hV1') hUU')
end almost_complex_lattice_automorphic.weight_decomposition_proximity
