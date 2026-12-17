import Proofs.int_matrix_congruence_lift
import Proofs.growth_bound_predicates_2
import Proofs.inductive_step_transfer
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.Sc]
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
section
variable {n W : ℕ} {D H : data_bundle_almost_complex_lattice_automorphic} {l : sq_matrix D.n ℚ} {φ : Matrix (Fin D.n) (Fin H.n) ℚ} {ψ : Matrix (Fin H.n) (Fin D.n) ℚ} {c : vec_2 D.n ℝ} {q : ℚ}
  {y : vec_2 H.n ℝ} {γ : gl_int D.n} {γ' : gl_int H.n}
namespace alternating_bilinear_trace_nondegenerate
variable (I : alternating_bilinear_trace_nondegenerate n W D H l φ ψ c q)
include I
end alternating_bilinear_trace_nondegenerate
theorem diagonalization_iteration_step (w : polynomial_bound_property_matrix_determinant_diophantine_approximation_2) (z : bounded_integer_orthogonality_property) (n : ℕ) : fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.root_system_parameters (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds n) (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.tower_10_pow_100 12) fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds fun k => ∀ W D H l φ ψ c q, alternating_bilinear_trace_nondegenerate n W D H l φ ψ c q → ∀ y ∈ H.X,
    (multiplicative_submultiplicative H W y → multiplicative_submultiplicative D (W ^ k) (map_to_real_x φ *ᵥ y + c)) ∧ (multiplicative_submultiplicative D W (map_to_real_x φ *ᵥ y + c) → multiplicative_submultiplicative H (W ^ k) y) := by
  obtain ⟨c1, a⟩ := inductive_step_fixed_point_commuting w z n
  obtain ⟨c2, b⟩ := inductive_step_commuting_span w z n
  refine ⟨(c1 + 3) * c2, fun W D H l φ ψ c q I y m => ⟨fun s => ?_, fun s => ?_⟩⟩ <;> rw [pow_mul]
  · obtain ⟨S, s1, s2, cancellation_mod_three⟩ := a H W y (map_int_to_rat 1) I.o' s (group_element_gives_hom (M := 3) (one_mem _)).1 (denominator_bound_monotone (scaled_aeval_is_integer _) (one_le_two.trans I.o.2.2.2))
      ((action_via_norm 1 y).symm.trans ((congrArg (· *ᵥ y) gl_int_to_matrix_R_one).trans (one_mulVec y)))
    obtain ⟨S', t1, t2, sum_bounded_by_next_growth⟩ := I.commutativity_preservation_under_translation (k := c1 + 2) m (s1.trans (sublevel_set_monotone_in_bound (computable_pred_nat_le_computable_function_closure_5 I.o.iterate_R_ge_two (by omega)))) cancellation_mod_three
    exact b D _ _ S' (I.o.mono (Nat.le_self_pow (by omega) W)) (I.L.lift_zero_mem m).1 t1 (sum_bounded_by_next_growth fun a p => (s2 a p).2) t2
  obtain ⟨S, s1, s2, cancellation_mod_three⟩ := a D W _ l I.o s I.L.i I.dl (I.L.lift_zero_mem m).2
  obtain ⟨k, kappa_injective, e⟩ := I.L.bounded_of_succ I.dp I.w_of_WEx_identity m
  refine b H _ y ((k • (map_to_real_x ψ).mulVecLin) '' S) (I.o'.mono (Nat.le_self_pow (by omega) W)) m (Set.image_subset_iff.2 fun v p => by
    rw [Nat.cast_pow, pow_add, mul_comm]; exact e _ v (s1 p)) ?_ ((smul_mem_iff _ kappa_injective).1 ?_)
  · rintro _ ⟨u, p, rfl⟩ _ ⟨v, r, rfl⟩
    change ⁅k • map_to_real_x ψ *ᵥ u, k • map_to_real_x ψ *ᵥ v⁆ = 0
    rw [smul_lie, lie_smul, ← I.L.G_property_6 (s2 u p).1, (s2 u p).2 v r, mulVec_zero, smul_zero, smul_zero]
  simpa only [LinearMap.smul_apply, mulVecLin_apply, mulVec_add, I.L.height_one_real, I.L.G_property_7, add_zero] using
    apply_mem_span_image_of_mem_span (k • (map_to_real_x ψ).mulVecLin) cancellation_mod_three
end
variable {D H : data_bundle_almost_complex_lattice_automorphic} {n W : ℕ} {T r : ℝ}
theorem inductive_step_with_membership (h : hypothesis_c_matrix_determinant_diophantine_approximation) (n : ℕ) : fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.root_system_parameters (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds n) (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.tower_10_pow_100 33) fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds fun k => ∀ W D l y, base_change_data n W D → D.matroid_isomorphism D l → denominators_bounded_by W l → y ∈ symplectic_structure D (over_morphism_component_properties l) →
    ∃ x ∈ symplectic_structure D (over_morphism_component_properties l), section_data D (W ^ (k + 1)) x := let (.intro (b := _) c h) := h n
  ⟨3 * c, fun W D l y o i d m => (h D W o.1 o.2.1 o.2.2.1 W l y i d m).imp fun _ a => ⟨a.1, monotone_T_centralizer_extension_2 a.2.1
    ((pow_le_pow_bound o.2.2.2 le_rfl le_rfl c).trans (Nat.pow_le_pow_right (by have := o.2.2.2; omega) (Nat.le_succ _)))⟩⟩
theorem inductive_step_existence_approximation_exponent_transfer (h : hypothesis_c_matrix_determinant_diophantine_approximation) (n : ℕ) : fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.root_system_parameters (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds n) (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.tower_10_pow_100 34) fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds fun k => ∀ W D, base_change_data n W D → ∃ x, section_data D (W ^ (k + 1)) x := (inductive_step_with_membership h n).compose_bounded_search_witness fun _ h W D o =>
  (h W D (map_int_to_rat 1) _ o (group_element_gives_hom (M := 3) (one_mem _)).1 (denominator_bound_monotone (scaled_aeval_is_integer _) (one_le_two.trans o.2.2.2))
    ⟨y0_in_X_adjoint_action_invariant_subspace, by rw [mapping_identity, gl_int_to_matrix_R_one, one_mulVec]⟩).imp fun _ a => a.2
theorem inductive_step_group_action (w : polynomial_bound_property_matrix_determinant_diophantine_approximation_2) (h : hypothesis_c_matrix_determinant_diophantine_approximation) (z : hypothesis_finite_set_eigenvalue_approximation) (n : ℕ) : fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.root_system_parameters (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds n) (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.tower_10_pow_100 35) fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds fun k => ∀ W D H l φ ψ c q Γ, alternating_bilinear_trace_nondegenerate n W D H l φ ψ c q → filtration_pair D Γ W →
    ∃ Γ', filtration_pair H Γ' (W ^ k) ∧ ∀ γ', γ' ∈ Γ' ↔ ∃ γ ∈ Γ, map_int_to_rat γ * φ = φ * map_int_to_rat γ' ∧ map_int_to_rat γ * l = l * map_int_to_rat γ := by
  obtain ⟨c0, s⟩ := inductive_step_base_case_approximation_exponent_transfer w n
  obtain ⟨c1, h⟩ := inductive_step_existence_approximation_exponent_transfer h n
  obtain ⟨c2, z⟩ := z n
  obtain ⟨abs_le_one_cases, w⟩ := w n
  obtain ⟨b, h_eq_10, bound_iterated, k_leq_R_bound⟩ : ∃ b, fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.shift_le_x (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds (max ((c0 + 1 + 1) * n) (3 * abs_le_one_cases + (1 + (n * 3 + 7))))) (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds b) 0 ∧
    (c0 + 1 + 1) * n ≤ b + 1 ∧ 3 * abs_le_one_cases + (1 + (n * 3 + 7)) ≤ b := ⟨_, .relation_monotone_zero_level le_rfl, (le_max_left _ _).trans (Nat.le_succ _), le_max_right _ _⟩
  refine ⟨(c1 + 1) * ((b + 3) * c2), fun W D H l φ ψ c q Γ I v => ?_⟩
  obtain ⟨y, coefficient_true_branch⟩ := h W H I.o'
  have w_of_EE_identity := Nat.le_self_pow c1.succ_ne_zero W
  replace I := I.mono w_of_EE_identity
  replace v : filtration_pair D Γ _ := ⟨v.1, v.2.1, v.2.2.trans w_of_EE_identity⟩
  rw [pow_mul]
  generalize W ^ (c1 + 1) = W at I v coefficient_true_branch
  have t := I.o.iterate_R_ge_two
  replace w_of_EE_identity := Nat.le_self_pow b.succ_ne_zero W
  let Γ' : Subgroup (gl_int H.n) :=
    { carrier := {γ' | ∃ γ ∈ Γ, map_int_to_rat γ * φ = φ * map_int_to_rat γ' ∧ map_int_to_rat γ * l = l * map_int_to_rat γ}
      mul_mem' := fun ⟨_, a, e, f⟩ ⟨_, a', e', f'⟩ => ⟨_, mul_mem a a', intertwiner_multiplicative e e', intertwiner_multiplicative f f'⟩
      one_mem' := ⟨1, one_mem _, by simp [map_int_to_rat], by simp [map_int_to_rat]⟩
      inv_mem' := fun ⟨_, a, e, f⟩ => ⟨_, inv_mem a, intertwiner_inverse_swap e, intertwiner_inverse_swap f⟩ }
  have t1 : ∀ δ : H.tag_of 3, section_data H W (map_to_real_x (map_int_to_rat δ.1⁻¹) *ᵥ y) := fun δ => by
    simpa using! scaled_by_alpha_centralizer_extension_2 (N := 1) (group_element_gives_hom (inv_mem δ.2)).1 (inv_eq_right_inv (inverse_property δ.1).2 ▸ scaled_aeval_is_integer _) coefficient_true_branch
  obtain ⟨S, s1, s2⟩ := z D W I.o.1 I.o.2.1 I.o.2.2.1 Γ W (W ^ (b + 1)) v
  choose γ g1 p g2 eta2_over_eta3_cubed _ analytic_zeta_polynomial_dependence_result using fun δ : H.tag_of 3 => s2 l _ I.L.i (denominator_bound_monotone I.dl w_of_EE_identity) (I.L.lift_zero_mem (t1 δ).1).2 (by
    obtain ⟨P, B⟩ := s H W _ I.o' (t1 δ)
    obtain ⟨S', u1, double_submodule_via_product, -⟩ := I.commutativity_preservation_under_translation (t1 δ).1 subset_rfl (poly_property_implies_full_span B trivial)
    exact perturbed_point I.o.1 (I.o.mono (Nat.le_self_pow (Nat.succ_ne_zero _) W)).iterate_R_ge_two (I.L.lift_zero_mem (t1 δ).1).1 (span_mono u1 double_submodule_via_product) (by
      exact_mod_cast (pow_mul _ _ _).ge.trans (computable_pred_nat_le_computable_function_closure_5 t bound_iterated)))
  have j : Function.Injective fun a : H.tag_of 3 ⧸ Γ'.subgroupOf (H.tag_of 3) => (⟨_, g2 a.out⟩ : S) := fun a a' e => by
    rw [← a.out_eq, ← a'.out_eq]
    replace e : p a.out = p a'.out := congrArg Subtype.val e
    generalize a.out = δ, a'.out = δ' at e
    have m := mul_mem (inv_mem (g1 δ')) (g1 δ)
    have e0 : map_int_to_rat ((γ δ')⁻¹ * γ δ) = map_int_to_rat (γ δ')⁻¹ * map_int_to_rat (γ δ) := gl_int_to_matrix_R_mul _ _
    have e1 : map_int_to_rat ((γ δ')⁻¹ * γ δ) * l = l * map_int_to_rat ((γ δ')⁻¹ * γ δ) := by
      rw [e0, mul_assoc, ← eta2_over_eta3_cubed, e, ← mul_one (p δ').1, ← (inverse_property (γ δ')).1, ← mul_assoc (p δ').1, eta2_over_eta3_cubed, ← mul_assoc, ← mul_assoc, ← mul_assoc,
        (inverse_property _).2, one_mul, mul_assoc]
    obtain ⟨γ', m', e2⟩ := I.lift_zmod_equidistribution_approximation (v.1 m) e1
    refine QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 (Set.mem_of_eq_of_mem (eq_inv_of_mul_eq_one_right (a := γ') (by_contra fun d => ?_))
      (Γ'.inv_mem ⟨_, m, e2, e1⟩)))
    have k := ((w H W I.o'.1 I.o'.2.1 I.o'.2.2.1 3 W _ (t1 δ')).2 _ (mul_mem m' (δ⁻¹ * δ').2) d dvd_rfl).1
    have e_base_sequence : (1 : ℝ) < W ^ (b + 1) := one_lt_pow₀ (by linarith) b.succ_ne_zero
    have matrix_left_inverse := quadratic_form_bound_approximation_exponent_transfer I.o.1 t ((membership_implies_lattice_condition (v.1 (g1 δ))).2 _ (I.L.lift_zero_mem (t1 δ).1).1) ((membership_implies_lattice_condition (v.1 (g1 δ'))).2 _ (I.L.lift_zero_mem (t1 δ').1).1)
      (e ▸ analytic_zeta_polynomial_dependence_result δ) (analytic_zeta_polynomial_dependence_result δ') (by rw [Nat.cast_pow]; exact pow_le_one₀ (by positivity) ((div_le_one (by linarith)).2 e_base_sequence.le))
    rw [← mul_inv_cancel_left (γ δ') (γ δ), gl_int_to_matrix_R_mul, ← mulVec_mulVec, ← mulVec_sub, quadratic_form_invariance_under_group (membership_implies_lattice_condition (v.1 (g1 δ'))).1, ← mapping_identity,
      show over_morphism_component_properties _ *ᵥ (_ + c) = _ from (mulVec_add _ _ _).trans (congrArg₂ _ (matrix_vector_intertwining e2 _) (I.level3_fixes_c (v.1 m) e1)), add_sub_add_right_eq_sub,
      ← mulVec_sub, I.L.imag_det_def, I.L.height_one_real, Nat.cast_pow, one_div, inv_pow, le_mul_inv_iff₀ (by positivity)] at matrix_left_inverse
    rw [coercion_difference, quadratic_form_equals_bilinear, action_via_norm, mulVec_mulVec, ← rat_det_mul, show map_int_to_rat _ * map_int_to_rat δ'.1⁻¹ = map_int_to_rat γ' * map_int_to_rat δ.1⁻¹ from (gl_int_to_matrix_R_mul _ _).symm.trans
      ((congrArg _ (by simp [mul_assoc])).trans (gl_int_to_matrix_R_mul _ _)), rat_det_mul, ← mulVec_mulVec] at k
    have z0 := (matrix_entry_bound_conjTranspose (t1 δ').1).twisted_form_nonneg (map_to_real_x (map_int_to_rat γ') *ᵥ map_to_real_x (map_int_to_rat δ.1⁻¹) *ᵥ y - map_to_real_x (map_int_to_rat δ'.1⁻¹) *ᵥ y)
    generalize 𝐐[H, _] _ _ = A at k matrix_left_inverse z0
    have unit_shift_lemma : A * (W ^ (b + 1)) ^ 2 ≤ W ^ (1 + (n * 3 + 7)) := (le_mul_of_one_le_left (by positivity) (by exact_mod_cast I.w_of_WEx_identity : (1 : ℝ) ≤ W * q)).trans
      ((by ring : _ = W ^ 1 * (q * A * _)).trans_le (pow_add (W : ℝ) 1 _ ▸ mul_le_mul_of_nonneg_left matrix_left_inverse (by positivity)))
    have := (product_le_pow_sum t (by exact_mod_cast pow_le_pow_bound I.o.2.2.2 le_rfl le_rfl abs_le_one_cases : (W + W + 2 : ℝ) ^ abs_le_one_cases ≤ _) unit_shift_lemma (by positivity)).trans
      (computable_pred_nat_le_computable_function_closure_5 (j := b + 1) t (k_leq_R_bound.trans b.le_succ))
    have pair_four_eq_neg_2 := mul_le_mul_of_nonneg_right k (sq_nonneg ((W : ℝ) ^ (b + 1)))
    rw [mul_assoc] at pair_four_eq_neg_2
    exact (pair_four_eq_neg_2.trans this).not_gt (by nlinarith)
  have := Finite.of_injective _ j
  exact ⟨Γ', ⟨fun _ ⟨_, a, e, f⟩ => let ⟨_, m, e'⟩ := I.lift_zmod_equidistribution_approximation (v.1 a) f
    Units.ext (rank_injective_integer_matrix_properties (lift_factorization_existence (rank_in_subset.1 I.L.S.hom.2.1) (e'.symm.trans e))) ▸ m, Nat.card_pos, (Nat.card_le_card_of_injective _ j).trans
    ((Nat.card_eq_finsetCard S).trans_le (s1.trans (power_bound_from_linear I.o.2.2.2 w_of_EE_identity w_of_EE_identity le_rfl c2)))⟩, fun _ => .rfl⟩
end almost_complex_lattice_automorphic.descent_approximation_framework.bounded_valuation_data
