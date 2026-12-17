import Proofs.adjugate_det_spectral
import Proofs.bounded_dependence_transcendence

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.spectral_decomposition_core
open Matrix Set almost_complex_lattice_automorphic.good_tuple_structure_polynomial_representation_and_determinant_solvers almost_complex_lattice_automorphic.transfer_structure_congruence almost_complex_lattice_automorphic.transfer_structure_congruence.subspace_data_structure almost_complex_lattice_automorphic.derivation_basis_structure
open matrix_quadratic_form_bounds (valid_params_probabilistic_independence_bounds)
open almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices (integer_cast_bound_at_level)

variable {D D' : data_bundle_almost_complex_lattice_automorphic} {ι ι' : Type} {Γ : Subgroup (gl_int D.n)} {Γ' : Subgroup (gl_int D'.n)} {u : vec_2 D.n ℝ → ι → ℂ} {u' : vec_2 D'.n ℝ → ι' → ℂ} {k : ℕ}
theorem deriv_coefficient_vanishing (c : separated_family_structure D Γ k u) (r : ℕ) : separated_family_structure D Γ (k + r * k) fun y (p : ι × ι) => u y p.1 * u y p.2 ^ r := by
  refine ⟨fun p => ⟨mul_mem (show _ ∈ product_height D from (c.product_height p.1).1) (pow_mem (c.product_height p.2).1 r), weighted_degree_multiplication (c.product_height p.1).2 (power_preserves_weight_condition (c.product_height p.2).2 r)⟩,
    fun y m z => (Function.ne_iff.1 (c.ne y m)).elim fun i a => mul_ne_zero a (pow_ne_zero r a) (congrFun z (i, i)),
    fun x m y m' ⟨s, _, e⟩ => c.sep x m y m' (relation_from_cross_product (c.ne x m) (c.ne y m') fun i j => ?_)⟩
  obtain ⟨l, a⟩ := Function.ne_iff.1 (c.ne y m')
  have o : ∀ i, u y i * u y l ^ r = s * (u x i * u x l ^ r) := fun i => congrFun e (i, l)
  exact mul_right_cancel₀ (pow_ne_zero r a) (by linear_combination u x i * o j - u x j * o i)
theorem existence_of_k_plus_one_solution {κ : Type} [Fintype κ] {θ : vec_2 D.n ℝ → κ → ℂ} {𝒯} (B : D.Base 3 θ 𝒯) : ∃ k, separated_family_structure D (D.tag_of 3) (k + 1) θ := by
  obtain ⟨k, kappa_injective, f⟩ := B.full
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one.2 kappa_injective
  exact ⟨k, fun i => ⟨B.jet_implies i, mul_one (k + 1) ▸ ((f 1 fun y => θ y i).2 ⟨.X i, MvPolynomial.isHomogeneous_X ℂ i, by simp⟩).2⟩, B.model.ne,
    fun x m y m' p => ((B.sep x m y m').1 p).imp fun _ t => ⟨t.1, x, rfl, t.2⟩⟩
variable (v : p_adic_data_structure)
include v
theorem structure_preserved_under_direct_sum {E : data_bundle_almost_complex_lattice_automorphic} {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n} (h : is_product_embedding e) {Δ} (g : subgroup_pairing_condition e Γ Γ' Δ) (c : separated_family_structure D Γ k u) (c' : separated_family_structure D' Γ' k u') :
    separated_family_structure E Δ k (slice_by_index e u u') := by
  refine ⟨fun p => ⟨mul_mem (show _ ∈ product_height E from left_inclusion_preserves_class h v.ch (c.product_height p.1).1) (right_inclusion_preserves_class h v.ch (c'.product_height p.2).1),
    fun γ m z a => ?_⟩, fun z a o => ?_, fun z a z' a' ⟨s, s0, o⟩ => ?_⟩ <;> obtain ⟨x, y, rfl⟩ := sumElimReindex_surjective e z <;>
    obtain ⟨a, b⟩ := (product_domain_iff h x y).1 a
  · obtain ⟨α, i, β, j, rfl⟩ := (g γ).1 m
    simp only [action_pair_decompose, tensor_product_evaluation_formula, integer_cast_bound_at_level, unit_pair_map_cast, product_map_multiplicative h v.ch a b]
    exact (congrArg₂ _ ((c.product_height p.1).2 α i x a) ((c'.product_height p.2).2 β j y b)).trans (by rw [mul_pow, mul_mul_mul_comm]; rfl)
  · obtain ⟨i, p⟩ := Function.ne_iff.1 (c.ne x a)
    obtain ⟨j, q⟩ := Function.ne_iff.1 (c'.ne y b)
    exact mul_ne_zero p q ((tensor_product_evaluation_formula u u' (i, j)).symm.trans (congrFun o _))
  · obtain ⟨x', y', rfl⟩ := sumElimReindex_surjective e z'
    obtain ⟨a', b'⟩ := (product_domain_iff h x' y').1 a'
    have o : ∀ i j, u x' i * u' y' j = s * (u x i * u' y j) := fun i j => by
      simpa only [tensor_product_evaluation_formula, Pi.smul_apply, smul_eq_mul] using congrFun o (i, j)
    obtain ⟨i₀, p⟩ := Function.ne_iff.1 (c.ne x' a')
    obtain ⟨j₀, q⟩ := Function.ne_iff.1 (c'.ne y' b')
    obtain ⟨α, i, _, rfl, rfl⟩ := c.sep x a x' a' (relation_from_cross_product (c.ne x a) (c.ne x' a') fun i j => mul_right_cancel₀ q (by
      linear_combination u x i * o j j₀ - u x j * o i j₀))
    obtain ⟨β, j, _, rfl, rfl⟩ := c'.sep y b y' b' (relation_from_cross_product (c'.ne y b) (c'.ne y' b') fun i j => mul_right_cancel₀ p (by
      linear_combination u' y i * o i₀ j - u' y j * o i₀ i))
    exact ⟨_, (g _).2 ⟨α, i, β, j, rfl⟩, _, rfl, (action_pair_decompose _ _ _ _).symm⟩
theorem den (product_at_index_definition : evaluation_range_property) {E : data_bundle_almost_complex_lattice_automorphic} {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n} (h : is_product_embedding e) (Y : ℕ) : ∃ N : ℕ, 0 < N ∧ ∀ x ∈ D.X, ∀ φ, D.Hom D' φ →
    ∀ γ ∈ E.tag_of 3, bounded_rational_submodule (E.minimal_sub_object (multiplicative_action_instance γ (vec_concat e x (map_to_real_x φ *ᵥ x)))) Y → ∀ a, cast_vec_int_to_rat a ∈ D.minimal_sub_object x → ∃ b, (N : ℚ) • φ *ᵥ cast_vec_int_to_rat a = cast_vec_int_to_rat b := by
  obtain ⟨l, product_at_index_definition⟩ := product_at_index_definition D D' E e h
  refine ⟨((Y + 2) ^ l).factorial, Nat.factorial_pos _, fun x i φ p γ o t a w => ?_⟩
  have z := (product_domain_iff h _ _).2 ⟨i, p.2 x i⟩
  rw [equivariance_of_module_map v (congruent_implies_filtration_one v.lv (gamma_in_level3_implies_L_property v.lv o)) (y := vec_concat e x (map_to_real_x φ *ᵥ x)) z] at t
  obtain ⟨α, -, β, -, rfl⟩ := (product_relation_base h v γ).1 o
  have matrix_right_inverse : E.minimal_sub_object (vec_concat e x (map_to_real_x φ *ᵥ x)) ≤ LinearMap.range ((matrix_sum_linear_map ℚ e).comp (LinearMap.id.prod φ.mulVecLin)) := point_stabilizer_le_submodule ⟨z, by
    rintro _ ⟨a, rfl⟩ _ ⟨a', rfl⟩
    exact ⟨_, (congrArg (vec_concat e _) ((mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ a') (p.1 a)).trans (mulVec_mulVec _ _ _).symm))).trans
      (product_adjoint_mul_compat h _ _ _ _).symm⟩, L.toR_mem_span_toR.2 fun ψ => ⟨_, (congrArg (vec_concat e _) (L.qlinear_map_matrix_vecMul_commute ψ φ x).symm).trans (linear_map_commutes_with_pairing ψ).symm⟩⟩
  have matrix_left_inverse : ∀ a b, int_vec_to_rat (pair_height_add e α β) *ᵥ vec_concat e a b = vec_concat e (int_vec_to_rat α *ᵥ a) (int_vec_to_rat β *ᵥ b) := fun a b => by rw [int_vec_to_rat, unit_pair_map_cast, block_diag_mul_vec]; rfl
  have unit_shift_lemma : ∀ {n} (γ : gl_int n) a, int_vec_to_rat γ⁻¹ *ᵥ int_vec_to_rat γ *ᵥ a = a := fun γ a =>
    (mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ a) (L.gl_int_to_matrix_R_inv γ).2).trans (one_mulVec a))
  have pair_four_eq_neg_2 : ∀ b, probability_x e 0 b ∈ (E.minimal_sub_object (vec_concat e x (map_to_real_x φ *ᵥ x))).map (int_vec_to_rat (pair_height_add e α β)).mulVecLin → b = 0 := fun b ⟨w, w_of_EE_identity, w_of_WEx_identity⟩ => by
    obtain ⟨a, rfl⟩ := matrix_right_inverse w_of_EE_identity
    obtain ⟨one_le_y_x, y2⟩ := (sum_embedding_injective _ _ _ _).1 ((matrix_left_inverse a (φ *ᵥ a)).symm.trans w_of_WEx_identity)
    rw [← y2, ← unit_shift_lemma α a, one_le_y_x, mulVec_zero, mulVec_zero, mulVec_zero]
  obtain ⟨N, n0, n1, shift_two⟩ := product_at_index_definition _ _ t fun b w _ => pair_four_eq_neg_2 b w
  obtain ⟨y, one_le_y_x⟩ := mem_proj_first_iff_exists.1 (point_stabilizer_le_submodule (first_component_preserves_property h (L.projection_satisfies_relation z)) w)
  obtain ⟨a', y2⟩ := matrix_right_inverse one_le_y_x
  obtain ⟨rfl, rfl⟩ : a' = cast_vec_int_to_rat a ∧ φ *ᵥ a' = y := (sum_embedding_injective _ _ _ _).1 y2
  obtain ⟨f, h_zero_set_cover⟩ := shift_two (α.1 *ᵥ a) (int_vec_to_rat β *ᵥ φ *ᵥ cast_vec_int_to_rat a) ⟨_, one_le_y_x, (matrix_left_inverse _ _).trans (congrArg (vec_concat e · _) (bounded_lattice_approximation.embedding_mul_vec _ a).symm)⟩
    fun b w => by simp [pair_four_eq_neg_2 b w, fixed_subfield_def]
  obtain ⟨c, r⟩ := Nat.dvd_factorial n0 n1
  refine ⟨(c : ℤ) • β⁻¹.1 *ᵥ f, ?_⟩
  rw [r, Nat.cast_mul, mul_comm, mul_smul, ← unit_shift_lemma β (φ *ᵥ _), ← mulVec_smul, h_zero_set_cover]
  exact (congrArg _ (bounded_lattice_approximation.embedding_mul_vec _ f).symm).trans (funext fun _ => by simp [cast_vec_int_to_rat])
theorem energy_vector (hk : tensor_extension_with_matrix_compatibility) (pc : expressible_by_small_circuit) (fiber_norm_scaling : m_def_14) (ms : prop_diophantine_approximation_bound) (product_at_index_definition : evaluation_range_property) {S : zeta_measure_structure} (cast_to_complex : trivial_spectrum S) : diagonal_matrix_factorization S := fun D y m s L' J j => by
  classical
  obtain ⟨E, e, h⟩ := prime_span_is_prime D ⟨_, L', J, j⟩
  have B' := ((S.C ⟨_, L', J, j⟩).base 3 three_pos dvd_rfl).1
  obtain ⟨k, c⟩ := existence_of_k_plus_one_solution ((S.C D).base 3 three_pos dvd_rfl).1
  obtain ⟨k', c'⟩ := existence_of_k_plus_one_solution B'
  obtain ⟨T, t1, t2⟩ := finite_transversal ((v.fintype_index ⟨_, L', J, j⟩).1 3 three_pos).2
  obtain ⟨r, ga⟩ := p_adic_main_theorem v fiber_norm_scaling (arithmetic_condition_from_level_orbit_closure_and_subspace_codimension v.lv ((v.fintype_index E).1 3 three_pos)) (structure_preserved_under_direct_sum v h (product_relation_base h v) (deriv_coefficient_vanishing c k')
    ((show k' + 1 + k * (k' + 1) = k + 1 + k' * (k + 1) by ring) ▸ deriv_coefficient_vanishing c' k)) ms cast_to_complex
      (insert ((S.C D).ζ 3) (insert ((S.C ⟨_, L', J, j⟩).ζ 3) s))
  refine (den v product_at_index_definition h ((T.card + 2) ^ r)).imp fun N o => ⟨o.1, fun d A A' α d0 i a a' f => ?_⟩
  have z : map_to_real_x α *ᵥ y ∈ data_bundle_almost_complex_lattice_automorphic.X ⟨_, L', J, j⟩ := i.2.2.2 y m
  obtain ⟨γ, g, t⟩ := ga _ _ ((product_domain_iff h _ _).2 ⟨m, z⟩) ⟨T.image fun t p => (S.C D).θ 3 y p.1.1 * (S.C D).θ 3 y p.1.2 ^ k' *
    ((S.C ⟨_, L', J, j⟩).θ 3 (multiplicative_action_instance t (map_to_real_x α *ᵥ y)) p.2.1 * (S.C ⟨_, L', J, j⟩).θ 3 (multiplicative_action_instance t (map_to_real_x α *ᵥ y)) p.2.2 ^ k), Finset.card_image_le,
    fun σ fx => by
    obtain ⟨u, u1, double_submodule_via_product⟩ := f σ fun z w => fx z (by simp [w])
    obtain ⟨x1, c0_prime_bound⟩ := (S.C ⟨_, L', J, j⟩).ex 3 σ three_pos dvd_rfl (fx _ (by simp))
    obtain ⟨_, w, w_of_EE_identity, w_of_WEx_identity⟩ := x1 _ z
    obtain ⟨β, bound_iterated, k_leq_R_bound, rfl, -⟩ := hk D ⟨_, L', J, j⟩ (transfer_from_class (S.C D)) (transfer_from_class (S.C ⟨_, L', J, j⟩)) σ α y y _ u w (pc _ _ _ _) i u1 w_of_EE_identity
    obtain ⟨w', W_cubed_zero, W_Ex_zero_if_EE_eigen⟩ := (S.C ⟨_, L', J, j⟩).inv _ _ _ _ w_of_EE_identity
    obtain ⟨-, -, triple_product_of_t_minus_one_is_zero, wronskian_growth_bound, -⟩ := (S.C D).wf _ _ _ _ u1
    have matrix_to_complex : approx_sequence w := ((S.C ⟨_, L', J, j⟩).wf _ _ _ _ w_of_EE_identity).2.2.2.1
    have h_solution_bundle : approx_sequence w' := ((S.C ⟨_, L', J, j⟩).wf _ _ _ _ W_cubed_zero).2.2.2.1
    have valuation_prime_not_dvd : ∀ {α : sq_matrix D.n ℚ}, D.matroid_isomorphism ⟨_, L', J, j⟩ α → IsUnit α.det := fun i => is_unit_mod_p_adic i.1
    rw [equiv_iff_rational_matrix_eq wronskian_growth_bound matrix_to_complex] at k_leq_R_bound
    have cc := (((approx_sequence.const A).mul wronskian_growth_bound).mul (.const A')).mul h_solution_bundle
    have q : ad_mul_vec_swap_right (fun N => A * u N * A' * w' N) = mod_p_map (((d ^ 2 : ℕ) : ℚ) • (α * β⁻¹)) := by
      have : ad_mul_vec_swap_right u = mod_p_map β⁻¹ * (ad_mul_vec_swap_right w * mod_p_map α) := by rw [k_leq_R_bound, ← mul_assoc, ← rat_matrix_det_mul, nonsing_inv_mul _ (valuation_prime_not_dvd bound_iterated), rat_matrix_det_one, one_mul]
      rw [approx_to_adic_matrix_mul, approx_to_adic_matrix_mul, approx_to_adic_matrix_mul, of_real_implies_complex, of_real_implies_complex, map_int_to_rat, map_int_to_rat, a, a', this]
      simp only [map_smul, smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc]
      rw [← mul_assoc (mod_p_map α) (mod_p_map α⁻¹), ← rat_matrix_det_mul, mul_nonsing_inv _ (valuation_prime_not_dvd i), rat_matrix_det_one, one_mul, ← approx_to_adic_matrix_mul,
        adjoint_map_commutes fun N p => commutativity_of_invertible_product (W_Ex_zero_if_EE_eigen N p), one_in_subgroup, mul_one, rat_matrix_det_mul, Nat.cast_pow, sq]
    obtain ⟨Z, integer_matrix_one⟩ := integral_lift_via_coprime_denominator cc q
    choose G total_scale using relation_M_transitive (relation_M_symmetric ((zmod_matrix_equiv_iff cc (.const Z)).2 (q.trans (integer_matrix_one ▸ (of_real_implies_complex Z).symm)) _ (pow_pos d0 2))) (approx_cong_mul double_submodule_via_product congruent_mod_N_refl)
    have power_p_minus_one_in_closure : map_int_to_rat (of G) = α * β⁻¹ := (lift_factorization_existence (pow_pos d0 2)).1 (integer_matrix_one ▸ Matrix.ext fun i l => by
      simpa using congrArg (Int.cast : ℤ → ℚ) (total_scale i l).symm)
    have four_vector_interleave : map_to_real_x (map_int_to_rat (of G)) *ᵥ map_to_real_x β *ᵥ y = map_to_real_x α *ᵥ y := by
      rw [mulVec_mulVec, ← rat_det_mul, power_p_minus_one_in_closure, nonsing_inv_mul_cancel_right _ _ (valuation_prime_not_dvd bound_iterated)]
    obtain ⟨γ, g1, g2⟩ := (field_property_spectral_decomposition_core v.lv ⟨_, L', J, j⟩).1 (of G) (show fixed_weight_structure L' (map_int_to_rat (of G)) from power_p_minus_one_in_closure ▸ ⟨((isUnit_iff_isUnit_det _).2 (valuation_prime_not_dvd i)).mul
      (isUnit_nonsing_inv_iff.2 ((isUnit_iff_isUnit_det _).2 (valuation_prime_not_dvd bound_iterated))), fun x => by
        have := bound_iterated.2.2.1 (β⁻¹ *ᵥ x)
        rw [mulVec_mulVec, mul_nonsing_inv _ (valuation_prime_not_dvd bound_iterated), one_mulVec] at this
        rw [← mulVec_mulVec, ← mul_assoc, ← i.2.2.1, mul_assoc, mul_assoc, ← mul_nonsing_inv_cancel_right β (ad L' ℚ x) (valuation_prime_not_dvd bound_iterated), ← this,
          mul_assoc β, nonsing_inv_mul_cancel_left _ _ (valuation_prime_not_dvd bound_iterated)]⟩) _ (bound_iterated.2.2.2 y m) (four_vector_interleave.symm ▸ z)
    obtain ⟨t, one_le_y_x, δ, y2, h_zero_set_cover⟩ := t2 _ (inv_mem g1)
    obtain ⟨s, s0, s1⟩ := ((((S.C D).ex 3 σ three_pos dvd_rfl (fx _ (by simp))).2 _ _ _ u1 triple_product_of_t_minus_one_is_zero)).2.2
    obtain ⟨s', s2, cancellation_mod_three⟩ := relation_trans_bounded_dependence_structure (c0_prime_bound _ _ _ w_of_EE_identity w_of_WEx_identity).2.2 (frac_ring_poly_relation_is_symmetric ((B'.sep _ (group_action_preserves_subset v.lv (t1 t one_le_y_x) z) _ (bound_iterated.2.2.2 y m)).2 ⟨δ, y2, by
      rw [← action_composition_group_action_height_bounds_2, ← h_zero_set_cover]
      exact (good_tuple_structure_polynomial_representation_and_determinant_solvers.action_inv_right γ _).symm.trans (congrArg _ ((congrFun (bounded_lattice_approximation.linear_action_on_integer_vector_matches_real_embedding γ) _).symm.trans (by rw [int_vec_to_rat, g2]; exact four_vector_interleave)))⟩))
    refine ⟨_, Finset.mem_image_of_mem _ one_le_y_x, s * s ^ k' * (s' * s' ^ k), by simp [s0, s2], funext fun p => ?_⟩
    have existence_bound_nat_param : ∀ i, (S.C D).θ 3 y i = s * σ ((S.C D).θ 3 y i) := congrFun s1
    have iterated_ack_right_bound : ∀ i, (S.C ⟨_, L', J, j⟩).θ 3 (multiplicative_action_instance t (map_to_real_x α *ᵥ y)) i = s' * σ ((S.C ⟨_, L', J, j⟩).θ 3 (map_to_real_x α *ᵥ y) i) := congrFun cancellation_mod_three
    simp only [tensor_product_evaluation_formula, Pi.smul_apply, smul_eq_mul, map_mul, map_pow, iterated_ack_right_bound]
    conv_lhs => rw [existence_bound_nat_param p.1.1, existence_bound_nat_param p.1.2]
    ring⟩
  exact o.2 y m α i.2.2 γ g t

end almost_complex_lattice_automorphic.spectral_decomposition_core
