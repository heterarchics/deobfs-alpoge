import Proofs.approximation_exponent_transfer
import Proofs.growth_bound_predicates_2
import Proofs.triple_lift_ambient
import Proofs.diophantine_approx_transfer_2
import Proofs.inductive_approximation
import Proofs.centralizer_involution
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.Sc]
local instance (priority := 500) fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.shift_le_out_instance {Sₜ shift_le_out_inst} {h_index_type : Type} {h_weight_fn : h_index_type → ℝ} {n : h_index_type → ℕ} [shift_le_inst : fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.shift_le_out Sₜ (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.bounded_commuting_family h_weight_fn fun flat_instance_shift => delta% almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.U.e2 (n flat_instance_shift)) shift_le_out_inst] : fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.shift_le_out Sₜ (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.bounded_commuting_family h_weight_fn fun flat_instance_shift => almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.U.e2 (n flat_instance_shift)) shift_le_out_inst := shift_le_inst
local instance (priority := 500) fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.h_flat_instance_2 {Sₜ shift_le_out_inst} {h_index_type : Type} {h_weight_fn : h_index_type → ℝ} {n : h_index_type → ℕ} [shift_le_inst : fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.shift_le_out Sₜ (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.bounded_commuting_family h_weight_fn fun flat_instance_shift => delta% almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.U.exp_decay_factor (n flat_instance_shift)) shift_le_out_inst] : fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.shift_le_out Sₜ (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.bounded_commuting_family h_weight_fn fun flat_instance_shift => almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.U.exp_decay_factor (n flat_instance_shift)) shift_le_out_inst := shift_le_inst
local instance fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.flat_instance {Sₜ shift_le_out_inst} {n : ℕ} [shift_le_inst : fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.shift_le_out Sₜ (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds (delta% almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.U.e2 n)) shift_le_out_inst] : fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.shift_le_out Sₜ (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds (almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.U.e2 n)) shift_le_out_inst := shift_le_inst
local instance fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.term_hqhrfq {Sₜ shift_le_out_inst} {n : ℕ} [shift_le_inst : fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.shift_le_out Sₜ (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds (delta% almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.U.exp_decay_factor n)) shift_le_out_inst] : fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.shift_le_out Sₜ (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds (almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.U.exp_decay_factor n)) shift_le_out_inst := shift_le_inst
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.descent_approximation_framework.bounded_valuation_data
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.A almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.U almost_complex_lattice_automorphic.descent_approximation_framework.transfer_data_structure_weight_decomposition_proximity Submodule
open galois_descent_framework.adjoint_action_invariant_subspace (is_idempotent_adjoint_compatible y0_in_X_adjoint_action_invariant_subspace valuation_comap_le standard_derivative_on_ratfunc)
open W (commutant_of_lie_element over_morphism_component_properties integrality_conditions_main irreducibility_and_nonzero theta_functoriality denominators_bounded_by root_system_parameters section_data multiplicative_submultiplicative symplectic_structure height_growth_structure compatible_subring_structure)
open N.A (quasi_parallelogram_law cartan_involution_structure quadratic_form_scalar_homogeneity_filtration_weight_decomposition)
open N.special_point_condition (iterate_f_bound witt_vector_twist twisted_bilinear_form_eval)
open NormedSpace (exp)
open scoped N.special_point_condition
theorem iterative_composition_existence (le_H_plus_one_times_pi : F.gram_matrix_determinant) (sp : transfer_structure_congruence.step_2_commutator_property) (w : polynomial_bound_property_matrix_determinant_diophantine_approximation_2) (h : hypothesis_c_matrix_determinant_diophantine_approximation) {D₀ H₀ : data_bundle_almost_complex_lattice_automorphic} {t₀ φ₀ h_iso_2 c₀ q} (Y : equiv_data_structure_approximation_exponent_transfer D₀ H₀ t₀ φ₀ h_iso_2 c₀ q) (tt : t₀ * t₀ = 1)
    (s₀ : irreducibility_and_nonzero D₀) (n : ℕ) : fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.root_system_parameters ((fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds D₀).tower_le_prod ((fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds t₀).tower_le_prod ((fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds H₀).tower_le_prod ((fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds φ₀).tower_le_prod (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds n))))) (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.tower_10_pow_100 34) fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds fun k => ∀ W D ι l, base_change_data n W D → theta_functoriality D₀ D ι W W → transfer_data_e7_padic_matrix_and_dense_action ι l t₀ → ∃ H φ ψ ι',
      alternating_bilinear_trace_nondegenerate n (W ^ k) D H l φ ψ (map_to_real_x ι *ᵥ c₀) q ∧ φ * ι' = ι * φ₀ ∧ theta_functoriality H₀ H ι' (W ^ k) (W ^ k) := by
  by_cases h₀ : ∀ ω ∈ commutant_of_lie_element D₀, ω * t₀ = t₀ * ω
  swap
  · exact ⟨0, fun W D ι l _ b x => (h₀ (x.mapped_G_satisfies_condition b s₀)).elim⟩
  obtain ⟨⟨h_33, h_triple_2⟩, ⟨M, d₀⟩, ⟨R, z⟩, flat_instance_shift⟩ := fast_growing_bounds_algebraic.W.triple_lift.conditional_mid Y tt s₀
  obtain ⟨⟨c1, e1⟩, ⟨c2, e2⟩, ⟨abs_le_one_cases, h⟩, main_result_step_three, w⟩ := flat_instance_shift _ (.inl rfl) h₀, flat_instance_shift _ (.inr rfl) Y.approx_const, inductive_step_with_membership h n, inductive_step_base_case_approximation_exponent_transfer w n
  obtain ⟨i, shift_le_out_inst, i_two_ge_one, inv_gamma_mul_eq_one⟩ : ∃ i : ℕ, fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.shift_le_x (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds (max (max ⌈q⌉₊ ⌈q⁻¹⌉₊) (3 * c1 + 3 * c2 + 1 + M + (1 + 1 + (n + R))))) (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds i) 0 ∧
    (q ≤ i ∧ q⁻¹ ≤ i) ∧ 3 * c1 + 3 * c2 + 1 + M + (1 + 1 + (n + R)) ≤ i :=
    ⟨max (max ⌈q⌉₊ ⌈q⁻¹⌉₊) _, .relation_monotone_zero_level le_rfl, ⟨Nat.ceil_le.1 (by omega), Nat.ceil_le.1 (by omega)⟩, le_max_right _ _⟩
  refine ⟨i * ((3 + (abs_le_one_cases + 1) * (main_result_step_three + 1)) * (n * n + n + 1)), fun W D ι l o b xl => ?_⟩
  have t := o.2.2.2
  obtain ⟨⟨l', a1, a2, a3⟩, π, p1, p2, two_pow_le_ack_three⟩ := e1 D ι W W b, e2 D ι W W b
  obtain rfl := transfer_data_e7_padic_matrix_and_dense_action.eq b xl ⟨a1, a2⟩ rfl
  obtain ⟨H, φ, ψ, rfl, f1, d1, sat, hm, y0_in_domain_X, g_S_bound⟩ := mk_eq_zero_iff_dvd Y tt b xl ⟨p1, p2⟩ le_H_plus_one_times_pi sp
  obtain ⟨Λ, e, quarter_min⟩ := refl_conjugation_membership Y tt s₀ o.2.1 b xl ⟨p1, p2⟩ f1 hm y0_in_domain_X g_S_bound
  have u : ∀ c, (W + 2) ^ c ≤ W ^ (3 * c) := pow_le_pow_bound (b := 0) t le_rfl W.zero_le
  have semiconj_submodule : (i : ℚ) ≤ (W ^ i : ℕ) := Nat.cast_le.2 (nat_pow_lower_bound_approximation_exponent_transfer t le_rfl)
  have dl := denominator_bound_monotone a3 ((u _).trans (nat_pow_monotone_approximation_exponent_transfer (j := i) t (by omega)))
  have dp := denominator_bound_monotone (sat _ _ _ two_pow_le_ack_three) ((u _).trans (nat_pow_monotone_approximation_exponent_transfer (j := i) t (by omega)))
  have inverse_determinant_scalar := denominator_bound_monotone (sat _ _ _ (e ▸ den_cocycle_identity b.1 d₀)) (((Nat.mul_le_mul_left W (nat_pow_lower_bound_approximation_exponent_transfer t le_rfl)).trans_eq (pow_succ' W M).symm).trans
    (nat_pow_monotone_approximation_exponent_transfer (j := i) t (by omega)))
  have w_of_WEx_identity := (inv_le_iff_one_le_mul₀ Y.q0).1 (i_two_ge_one.2.trans semiconj_submodule)
  have twist_unit : map_to_real_x ι *ᵥ c₀ ∈ span ℝ (definable_by_bounded_degree_polynomials D l (W ^ i)) := (span_le (p := comap (map_to_real_x ι).mulVecLin (span ℝ (definable_by_bounded_degree_polynomials D l (W ^ i))))).2 (by
    rintro _ ⟨⟨a, rfl⟩, a1, a2⟩
    obtain ⟨k, kappa_injective, matrix_right_inverse, d⟩ := exists_rational_scalar_multiple_centralizer_extension b.1
    have a3 := iota_preserves_membership tt b xl a1
    have m := Y.lift_zero_mem y0_in_X_adjoint_action_invariant_subspace
    have v := bilinear_form_scaling_relation s₀ o.2.1 b (map_to_real_x φ₀ *ᵥ H₀.y₀ + c₀) (int_to_real_matrix_map a)
    have m' := (matrix_entry_bound_conjTranspose (b.2.2.2.1 _ m.1)).twisted_form_nonneg (map_to_real_x ι *ᵥ int_to_real_matrix_map a)
    rw [quadratic_form_equals_bilinear, quadratic_form_equals_bilinear, quadratic_form_on_kernel_of_adjoint (v := int_to_real_matrix_map a) (a1.2 _ m.2)] at v
    change map_to_real_x ι *ᵥ int_to_rat_coe (cast_vec_int_to_rat a) ∈ span ℝ _
    refine (smul_mem_iff _ (Nat.cast_ne_zero.2 kappa_injective.ne' : (k : ℝ) ≠ 0)).1 (subset_span ⟨(d a).imp fun z e => (congrArg int_to_rat_coe e).trans
      ((scalar_smul_map_commutes _ _).trans (congrArg₂ _ (Rat.cast_natCast k) (coe_matrix_vecMul_commute ι _).symm)), smul_mem _ _ a3, ?_⟩)
    refine ((quadratic_form_on_kernel_of_adjoint ((smul_mem _ (k : ℝ) a3).2 _ ((matrix_vector_intertwining xl.1 _).trans (congrArg _ m.2)))).symm.trans (quadratic_form_scalar_homogeneity_filtration_weight_decomposition _ _)).trans_le ?_
    rw [Nat.cast_pow]
    exact (product_le_pow_sum o.iterate_R_ge_two (square_power_bound o.iterate_R_ge_two k.cast_nonneg ((Nat.cast_le.2 matrix_right_inverse).trans_eq (pow_one _).symm)) ((le_mul_of_one_le_left m'
      (Nat.one_le_cast.2 (p_is_nonunit s₀))).trans (v.trans_le ((mul_le_mul_of_nonneg_left a2 (Nat.cast_nonneg _)).trans
      (product_le_pow_sum o.iterate_R_ge_two (nat_le_pow_main_reduction_assembly o.1 o.iterate_R_ge_two) (nat_le_pow_main_reduction_assembly le_rfl o.iterate_R_ge_two) R.cast_nonneg)))) m').trans (computable_pred_nat_le_computable_function_closure_5 o.iterate_R_ge_two (by omega))) z
  replace o := o.mono (Nat.le_self_pow (by omega : i ≠ 0) W)
  replace semiconj_submodule := i_two_ge_one.1.trans semiconj_submodule
  rw [pow_mul]
  generalize W ^ i = W at o semiconj_submodule dl dp inverse_determinant_scalar w_of_WEx_identity twist_unit
  obtain ⟨x, m, coefficient_true_branch⟩ := h W D l _ o Λ.i dl (equiv_data_structure_approximation_exponent_transfer.lift_zero_mem Λ y0_in_X_adjoint_action_invariant_subspace)
  obtain ⟨P, B⟩ := w D _ x (o.mono (Nat.le_self_pow abs_le_one_cases.succ_ne_zero W)) coefficient_true_branch
  obtain ⟨y, m', rfl⟩ := equiv_data_structure_approximation_exponent_transfer.surjectivity_alpha Λ m.1 m.2
  obtain ⟨k, kappa_injective, bounded_of_succ⟩ := equiv_data_structure_approximation_exponent_transfer.bounded_of_succ Λ dp w_of_WEx_identity m'
  have w_of_EE_identity := Nat.le_self_pow (by omega : 3 + (abs_le_one_cases + 1) * (main_result_step_three + 1) ≠ 0) W
  have hn : H.n ≤ n := (Λ.S.hom.2.1.ge.trans (rank_le_height _)).trans o.1
  have col_dot_symm := (p_adic_norm_bound hn (o.2.2.2.trans w_of_EE_identity) m' fun u _ => by
    rw [Nat.cast_pow, pow_add, pow_mul, ← Nat.cast_pow W (abs_le_one_cases + 1), ← smul_mem_iff _ kappa_injective, ← equiv_data_structure_approximation_exponent_transfer.height_one_real Λ u]
    exact span_mono (Set.image_subset_iff.2 fun v a => by exact bounded_of_succ _ v a) (apply_mem_span_image_of_mem_span (k • (map_to_real_x ψ).mulVecLin)
      (poly_property_implies_full_span B (mem_top (x := map_to_real_x φ *ᵥ u))))).trans
    (Nat.cast_le.2 (nat_pow_monotone_approximation_exponent_transfer (o.2.2.2.trans w_of_EE_identity) (Nat.le_succ _)))
  replace w_of_EE_identity := w_of_EE_identity.trans (Nat.le_self_pow (n * n + n).succ_ne_zero _)
  rw [pow_mul]
  exact ⟨H, φ, ψ, _, ⟨Λ, o.mono w_of_EE_identity, ⟨hn, Λ.S.hom.1, col_dot_symm, o.2.2.2.trans w_of_EE_identity⟩, d1, sat _ _, denominator_bound_monotone dp w_of_EE_identity, denominator_bound_monotone dl w_of_EE_identity,
    semiconj_submodule.trans (Nat.cast_le.2 w_of_EE_identity), w_of_WEx_identity.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 w_of_EE_identity) Y.q0.le), span_monotone_in_bound w_of_EE_identity twist_unit⟩, e,
    quarter_min _ _ (denominator_bound_monotone inverse_determinant_scalar w_of_EE_identity) col_dot_symm⟩
theorem lie_algebra_invariant_implies_opaque_conclusion (le_H_plus_one_times_pi : F.gram_matrix_determinant) (sp : transfer_structure_congruence.step_2_commutator_property) (w : polynomial_bound_property_matrix_determinant_diophantine_approximation_2) (z : bounded_integer_orthogonality_property) (cn : hypothesis_finite_set_eigenvalue_approximation) (h : hypothesis_c_matrix_determinant_diophantine_approximation) : def_descent_approximation_framework_5 := fun D₀ t₀ H₀ φ₀ c₀ s₀ i₀ tt S n => by
  obtain ⟨q, q0, k⟩ := S.transpose_relation
  have Y : equiv_data_structure_approximation_exponent_transfer D₀ H₀ t₀ φ₀ ((q • transpose_relation H₀.L ℚ)⁻¹ * (φ₀ᵀ * transpose_relation D₀.L ℚ)) c₀ q := ⟨S, i₀, q0, k, mul_nonsing_inv_cancel_left _ _ (by
    rw [det_smul]; exact (mul_ne_zero (pow_ne_zero _ q0.ne') (M_nonsingular H₀.mem)).isUnit)⟩
  have h_33 := (fast_growing_bounds_algebraic.W.triple_lift.conditional_mid Y tt s₀).1.1
  obtain ⟨⟨c1, a⟩, ⟨c2, b⟩, abs_le_one_cases, c⟩ := iterative_composition_existence le_H_plus_one_times_pi sp w h Y tt s₀ n, inductive_step_group_action w h cn n, diagonalization_iteration_step w z n
  refine ⟨(2 * c1 + 1) * (c2 + abs_le_one_cases + 1), q, fun D ι X t B α l s o e x i f => ?_⟩
  have g := fixed_vectors_under_group i.2.1
  have t2 := Nat.le_self_pow two_ne_zero (X + B + 2)
  have e' := matrix_product_denominator_bound (W := (X + B + 2) ^ 2) e i.1 g i.2.2 (by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)) (by omega)
  have xl : transfer_data_e7_padic_matrix_and_dense_action (α * ι) l t₀ := ⟨by rw [← Matrix.mul_assoc, f, Matrix.mul_assoc, (x 0).1, Matrix.mul_assoc], fun ω v =>
    (lift_mul_invariance.1 i.1.1).mul_right_cancel (by
      rw [mul_assoc, f, ← mul_assoc, g ω v, mul_assoc, (x 0).2 ω v, ← mul_assoc, ← f, mul_assoc, mul_assoc, g ω v])⟩
  obtain ⟨H, φ, ψ, ι', I, p, r⟩ := a _ D _ l ⟨o, s, e'.2.2.2.2.1, by omega⟩ e' xl
  rw [← pow_mul] at I r
  have u : ∀ V T, X + B + 2 ≤ V → T ≤ V → (X + B + 2) ^ (2 * c1) ≤ V ^ (2 * c1 + 1) ∧ T ≤ V ^ (2 * c1 + 1) ∧
      ∀ j ≤ c2 + abs_le_one_cases + 1, (V ^ (2 * c1 + 1)) ^ j ≤ V ^ ((2 * c1 + 1) * (c2 + abs_le_one_cases + 1)) := fun V T v v' =>
    ⟨(Nat.pow_le_pow_left v _).trans (nat_pow_monotone_approximation_exponent_transfer (by omega) (by omega)), v'.trans (Nat.le_self_pow (by omega) V), fun j l =>
      (pow_mul _ _ _).ge.trans (nat_pow_monotone_approximation_exponent_transfer (by omega) (Nat.mul_le_mul_left _ l))⟩
  have u0 := (u _ _ le_rfl le_rfl).1.trans ((pow_one _).ge.trans ((u _ _ le_rfl le_rfl).2.2 1 (by omega)))
  refine ⟨H, φ, ι', I.L.S, I.d1, p, ⟨denominator_bound_monotone r.1 u0, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2.1.trans (Nat.cast_le.2 u0), r.2.2.2.2.2⟩,
    I.L.k, I.L.i, (l_is_involution_and_valid Y tt e' xl).1, denominator_bound_monotone I.dl u0, fun Γ V v => ?_, fun y m T => ?_⟩
  · obtain ⟨u1, double_submodule_via_product, triple_product_of_t_minus_one_is_zero⟩ := u (X + V + B + 2) V (by omega) (by omega)
    obtain ⟨Γ', v', k⟩ := b _ D H l φ ψ _ q Γ (I.mono u1) ⟨v.1, v.2.1, v.2.2.trans double_submodule_via_product⟩
    exact ⟨Γ', ⟨v'.1, v'.2.1, v'.2.2.trans (triple_product_of_t_minus_one_is_zero _ (by omega))⟩, fun γ m e => (I.lift_zmod_equidistribution_approximation (v.1 m) e).imp fun _ a =>
      ⟨a.2, (action_via_norm _ _).trans (I.level3_fixes_c (v.1 m) e)⟩, k⟩
  obtain ⟨u1, double_submodule_via_product, triple_product_of_t_minus_one_is_zero⟩ := u (X + B + T + 2) T (by omega) (by omega)
  exact (c _ D H l φ ψ _ q (I.mono u1) y m).imp (fun a s => approximation_level_monotone (a (approximation_level_monotone s double_submodule_via_product)) (triple_product_of_t_minus_one_is_zero _ (by omega)))
    fun a s => approximation_level_monotone (a (approximation_level_monotone s double_submodule_via_product)) (triple_product_of_t_minus_one_is_zero _ (by omega))
end almost_complex_lattice_automorphic.descent_approximation_framework.bounded_valuation_data
