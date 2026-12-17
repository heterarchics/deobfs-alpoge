import Proofs.modular_forms_vanishing
import Proofs.frobenius_pairing_orthogonality
import Proofs.matrix_entry_bounds_3
import Proofs.annihilator_pairing_span

set_option autoImplicit false
set_option pp.maxSteps 400
noncomputable section
namespace almost_complex_lattice_automorphic.lie_adjugation_intertwining.matrix_eigenspace_communication
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.transfer_structure_congruence almost_complex_lattice_automorphic.transfer_structure_congruence.integral_lift_result almost_complex_lattice_automorphic.transfer_structure_congruence.bounded_approximation_properties almost_complex_lattice_automorphic.transfer_structure_congruence.p_adic_density_averaging
open matrix_quadratic_form_bounds (int_matrix_to_real_matrix_quadratic_form_bounds)
open matrix_quadratic_form_bounds.gaussian_sum_period_domain.T (determinant_mul_lie_lattice_entry_bounds floor_log_theta_inverse_over_f)
open Polynomial (C eval_add eval_mul eval_pow eval_C eval_X eval_ofNat eval_one)
variable {D : data_bundle_almost_complex_lattice_automorphic} {U V : nat_le_mul_class D.n} {x x' y : vec_2 D.n ℝ} {t : vec_2 D.n ℤ} {γ : gl_int D.n} {differential_matrix_data : D.galois_descent_data_approximation_admissibility} {σ : ℂ ≃+* ℂ} {u v : ℕ → sq_matrix D.n ℤ}

theorem equivalence_of_members (h : x ∈ D.shifted_set V y) : D.shifted_set V x = D.shifted_set V y := by
  exact Set.ext fun z => and_congr_right' ⟨fun a => sub_add_sub_cancel z x y ▸ add_mem a h.2,
    fun a => sub_sub_sub_cancel_right z x y ▸ sub_mem a h.2⟩
theorem map_mulVecLin_commutes (h : preserves_structure D.L D.y₀ γ) : (D.exists_commute U).map (int_vec_to_rat γ).mulVecLin = D.exists_commute (U.map (int_vec_to_rat γ).mulVecLin) := by
  have i : ∀ a, gl_int_to_matrix_R ℚ γ *ᵥ a = 0 ↔ a = 0 := fun a => ⟨fun e => by
    rw [← one_mulVec a, ← (gl_int_to_matrix_R_inv γ).2, ← mulVec_mulVec, e, mulVec_zero], fun e => by rw [e, mulVec_zero]⟩
  have k : ∀ z, gl_int_to_matrix_R ℚ γ *ᵥ z ∈ D.exists_commute (U.map (int_vec_to_rat γ).mulVecLin) ↔ z ∈ D.exists_commute U := fun z => by
    rw [mem_iff_ad_zero, mem_iff_ad_zero]
    exact Set.forall_mem_image.trans (forall₂_congr fun a _ => (congrArg (· = 0) (parabolic_automorphism_structure.commutator_x (ad_int_equivariance h) a z)).to_iff.symm.trans (i _))
  refine le_antisymm (Submodule.map_le_iff_le_comap.2 fun z m => (k z).2 m) fun z m => ?_
  have e : gl_int_to_matrix_R ℚ γ *ᵥ gl_int_to_matrix_R ℚ γ⁻¹ *ᵥ z = z := by rw [mulVec_mulVec, (gl_int_to_matrix_R_inv γ).1, one_mulVec]
  exact ⟨_, (k _).1 (e.symm ▸ m), e⟩
theorem order_reversal (h : V ≤ D.exists_commute U) : U ≤ D.exists_commute V := by
  exact fun a m => mem_iff_ad_zero.2 fun b k => by rw [ad_antisymmetric_simultaneous_diagonalization_lie, mem_iff_ad_zero.1 (h k) a m, neg_zero]
theorem joint_condition_transfer (h : x ∈ D.shifted_set (D.exists_commute U) y) : ∀ w ∈ real_span_lie U, ad D.L ℝ x *ᵥ w = ad D.L ℝ y *ᵥ w := by
  intro w m
  rw [← sub_eq_zero, ← sub_mulVec, ← ad_subtractive_simultaneous_diagonalization_lie, ad_antisymmetric_simultaneous_diagonalization_lie, mem_span_iff_ad_zero.1 h.2 w m, neg_zero]
theorem exists_intermediate_set (sc_inv_lam_pow_c : D.stewart_theorem_identity U y) (h : x ∈ D.shifted_set (D.exists_commute U) y) : D.stewart_theorem_identity U x := by
  exact ⟨⟨h.1, sc_inv_lam_pow_c.1.2.1, fun a m => joint_condition_transfer h _ (coe_mem_real_span m) ▸ sc_inv_lam_pow_c.1.2.2 a m⟩, fun W s l => sc_inv_lam_pow_c.2 W s fun w m => l ⟨m.1,
    -(ad D.L ℝ y *ᵥ w), by rw [mulVecLin_apply, mulVec_neg, joint_condition_transfer h _ (ad_real_span_closure sc_inv_lam_pow_c.1.2.2 w m.1), ad_y_squared_neg_one sc_inv_lam_pow_c.1.1 m.2, neg_neg]⟩⟩
theorem invariance_under_gamma (g : preserves_structure D.L D.y₀ γ) : fixed_subfield_def D (γ.1 *ᵥ t) (γ.1 *ᵥ t) = fixed_subfield_def D t t := by
  conv_rhs => rw [fixed_subfield_def, ← M_invariant_under_int_symplectic g, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  rfl

theorem finite_set_bound_existence (monomial_inverse_map : def_integral_approximation_bound) (lv : F.theta_abelian_variety_heights) (le_H_plus_one_times_pi : F.gram_matrix_determinant) (galois_gl_finite_fiber_3 : F.galois_gl_finite_fiber) (field_descent_valuation_3 : F.field_descent_valuation) (action_preserves_subspace_and_rank : F.axiom_equivariance) (M_of : step_2_commutator_property) (submatrix_2 : Ab_condition_def) (bs : existence_of_special_jets)
    (P P' : gl_int D.n) {c : ℝ} (hc : 0 < c) : ∃ k : ℕ, ∀ y U (B : ℕ), D.approximable_by_witness P c y → D.stewart_theorem_identity U y → D.valuation_divisibility_property_bounded_integer_matrix_constructions U B →
    ∃ S : Finset (vec_2 D.n ℝ), S.card ≤ (B + 2) ^ k ∧ ∀ t, ∀ x ∈ D.shifted_set (D.exists_commute U) y, ∀ γ ∈ D.tag_of 3, transfer_structure_congruence.root_data_structure D (D.exists_commute U) t x →
      |fixed_subfield_def D t t| ≤ B → D.approximable_by_witness P' c (multiplicative_action_instance γ x) → multiplicative_action_instance γ x ∈ S := by
  obtain ⟨a, ha⟩ := submatrix_2 D
  obtain ⟨C1, h1⟩ := existence_of_bounded_coefficients_bounded_approximation_properties_3 monomial_inverse_map P hc
  obtain ⟨main_rank_bound, h2⟩ := existence_of_bounded_coefficients_bounded_approximation_properties_3 monomial_inverse_map P' hc
  obtain ⟨ring_hom_commutes, h3⟩ := bs D P P' c hc
  obtain ⟨m_def_11, h4⟩ := bs D P' P' c hc
  obtain ⟨k, hk⟩ := polynomial_nat_bounded_by_power ((2 * (C main_rank_bound * (((C C1 * .X ^ 2 + 2) ^ a + 2) ^ a) ^ 2 + C ⌈m_def_11⌉₊ * (.X + 1) + C ⌈ring_hom_commutes⌉₊ * (C D.n * .X ^ 2 + 1)) + 1) ^
    Fintype.card (Fin 3 × Fin D.n × Fin D.n))
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat, eval_one] at hk
  refine ⟨k, fun y U B r sc_inv_lam_pow_c d => ?_⟩
  obtain ⟨-, -, ⟨u, hu, hz⟩, gamma_bound_to_self_bound, -⟩ := le_H_plus_one_times_pi D U y sc_inv_lam_pow_c.1
  obtain ⟨s, v, predicate_from_base_condition, -⟩ := h1 U y B r sc_inv_lam_pow_c.1 d
  obtain ⟨N, nb, mk_derivative_from_leibniz⟩ := (ha (D.exists_commute U) _ ((ha U _ s).2 ⊥ (show (⊥ : nat_le_mul_class D.n) ≤ _ from bot_le)).2).1 y gamma_bound_to_self_bound
  obtain ⟨S, S1, extended_structure_polynomial_ring_hom_triangulation⟩ := floor_log_theta_inverse_over_f (main_rank_bound * N ^ 2 + ⌈m_def_11⌉₊ * (B + 1) + ⌈ring_hom_commutes⌉₊ * (D.n * B ^ 2 + 1))
    (fun (d : Fin 3 × Fin D.n × Fin D.n → ℤ) (p : vec_2 D.n ℝ) => ∃ V t, D.compatible_tau_lie V p ∧ D.projection_structure_step_filtration_projection V N (of fun i j => d (0, i, j)) ∧
      transfer_structure_congruence.root_data_structure D V t p ∧ ad D.L ℤ t = (of fun i j => d (1, i, j)) ∧ (B : ℝ) • p - int_matrix_to_real_matrix_quadratic_form_bounds (of fun i j => d (2, i, j)) *ᵥ y ∈ real_span_lie V) (by
    rintro d p q ⟨V, t, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A⟩ ⟨V', t', bound_iterated, k_leq_R_bound, card_le_two_pow_T, block_matrix_assembly, le_two_pow_T⟩
    obtain rfl := le_antisymm (computable_pred_nat_le_computable_function_closure_5 a2 a1 fun _ => (k_leq_R_bound.2 _).1) (computable_pred_nat_le_computable_function_closure_5 k_leq_R_bound bound_iterated fun _ => (a2.2 _).1)
    obtain rfl : t = t' := funext fun i => Int.cast_injective (α := ℚ) (congrFun (ad_L_injective_char_zero D.mem
      (by rw [adjoint_commutes_with_coe, adjoint_commutes_with_coe, a_le_t_minus_invR_times_J_with_Q, block_matrix_assembly] : ad D.L ℚ (cast_vec_int_to_rat t) = ad D.L ℚ (cast_vec_int_to_rat t'))) i)
    refine injectivity_on_fiber galois_gl_finite_fiber_3 bound_iterated ⟨a1.1, ((real_span_lie V).smul_mem_iff (zeta_eval_pair predicate_from_base_condition).ne').1 ?_⟩ a3 card_le_two_pow_T
    simpa only [smul_sub, sub_sub_sub_cancel_right] using sub_mem ackermann_bound_by_A le_two_pow_T)
  refine ⟨S, S1.trans (le_trans (by gcongr) (hk _)), fun t x m γ hγ pi hY r' => ?_⟩
  have g := (((lv D 3).1 γ).1 hγ).1
  have o' := (bounded_lattice_approximation.transpose_2 lv action_preserves_subspace_and_rank g ((galois_gl_finite_fiber_3 D _ y gamma_bound_to_self_bound).1 x m).1).1
  obtain ⟨-, v', h_ev_submodule_transfer, bound_iterated⟩ := h2 _ _ N r' o' (bounded_lattice_approximation.map_preserves_dependence g mk_derivative_from_leibniz)
  have p' := group_action_preserves_relation_bounded_approximation_properties_3 g pi
  have k_leq_R_bound := h4 _ _ _ _ (B + 1 : ℕ) r' r' (ad_L_anticommutes_with (computable_snd_snd_triple p')) (by positivity) (by
    rw [neg_mul, trace_neg, ← ad_trace_bilinear_form, ← fixed_subfield_def, invariance_under_gamma g]
    exact_mod_cast ((neg_le_abs _).trans hY).trans (Int.le_add_one le_rfl))
  have card_le_two_pow_T := h3 _ _ (γ.1 * v) (v * γ⁻¹.1) (D.n * B ^ 2 + 1 : ℕ) r r' (by
    rw [determinant_mul_lie_lattice_entry_bounds, determinant_mul_lie_lattice_entry_bounds, transpose_mul, mul_assoc, inverse_transform_action g, ← mul_assoc, pow_four_le_two_pow predicate_from_base_condition (exists_intermediate_set sc_inv_lam_pow_c m).1, ← mul_assoc]
    refine congrArg (· * _) (matrix_bilinear_form_injective fun a b => ?_)
    rw [← mulVec_mulVec, ← mulVec_mulVec, bounded_lattice_approximation.bilinear_form_antisymmetry_bounded_lattice_approximation, bounded_lattice_approximation.bilinear_form_antisymmetry_bounded_lattice_approximation, bounded_lattice_approximation.linear_form_agrees_on_coset (le_H_plus_one_times_pi D _ y gamma_bound_to_self_bound).2.2.2.1 m.2
      (real_span_mono.2 (order_reversal le_rfl) (poly_q_is predicate_from_base_condition b))]) (by positivity) (by
    rw [mul_assoc, Units.inv_mul_cancel_left]
    exact ad_H_is_diagonalizable predicate_from_base_condition sc_inv_lam_pow_c.1)
  refine extended_structure_polynomial_ring_hom_triangulation (fun q => ![v', ad D.L ℤ (γ.1 *ᵥ t), γ.1 * v] q.1 q.2.1 q.2.2) _ ?_ ⟨_, _, o', h_ev_submodule_transfer, p', rfl, ?_⟩
  · rintro ⟨l, i, j⟩
    fin_cases l
    exacts [(bound_iterated i j).trans (Nat.cast_le.2 (by omega)), (e_is (k_leq_R_bound i j)).trans (Nat.cast_le.2 (by omega)),
      (e_is (card_le_two_pow_T i j)).trans (Nat.cast_le.2 (by omega))]
  · have e := Q_to_B sc_inv_lam_pow_c.1 (poly_q_is predicate_from_base_condition (y - u)) fun z k => (p_ne_two_jet_integral_uniqueness predicate_from_base_condition _ k).trans (mul_eq_zero_of_right _ ((dot_product_symmetry _ _).trans
      (((M_of D).2 y sc_inv_lam_pow_c.1.1).2.2 U ((field_descent_valuation_3 D U y).2 sc_inv_lam_pow_c).2.1 z k _ hz)))
    rw [mulVec_sub, sub_eq_zero, two_pow_le_ack_three predicate_from_base_condition sc_inv_lam_pow_c.1 hu] at e
    change (B : ℝ) • int_matrix_to_real_matrix_quadratic_form_bounds γ.1 *ᵥ x - int_matrix_to_real_matrix_quadratic_form_bounds (γ.1 * v) *ᵥ y ∈ _
    rw [determinant_mul_lie_lattice_entry_bounds, ← mulVec_mulVec, ← mulVec_smul, ← mulVec_sub, e, ← smul_sub, ← sub_add_sub_cancel x y u]
    exact bounded_lattice_approximation.span_membership_under_map (Submodule.smul_mem _ _ (add_mem m.2 hz))

theorem preservation_under_equivalence (m0 : galois_analytic_division_framework) (span_of_algebra_map_image : frobenius_lift_framework) (pc : expressible_by_small_circuit) (specialized_chart_implication : pair_transition_existence) (mv : differential_matrix_data.is_Galois_equivariant_pair σ x x' v) (matrix_map_subtype : perm_agreeing_below v V V) (p : transfer_structure_congruence.root_data_structure D V t x) :
    ∃ t', transfer_structure_congruence.root_data_structure D V t' x' ∧ fixed_subfield_def D t' t' = fixed_subfield_def D t t := by
  have hx := (differential_matrix_data.wf _ _ _ _ mv).2.1
  obtain ⟨v', index_map_apply, -⟩ := (m0 D (transfer_from_class differential_matrix_data) σ x x' v mv).1
  obtain ⟨l1, choice_q_H_pi_bound, -⟩ := span_of_algebra_map_image D v v' index_map_apply
  have hd := fun a h => specialized_chart_implication D (transfer_from_class differential_matrix_data) σ x x' v a (pc D D differential_matrix_data differential_matrix_data) mv h
  obtain ⟨s, -, lt⟩ := hd _ (p.2 _ p.1 (ad_self_zero _))
  obtain ⟨t', rfl, -⟩ := (l1 _ _ lt).2.2.2.2.2 t rfl
  refine ⟨t', ⟨(l1 _ _ lt).2.2.2.1 V V matrix_map_subtype p.1, fun a ha e => ?_⟩, ?_⟩
  · have d1 : perm_agreeing_below v (Submodule.span ℚ {cast_vec_int_to_rat t}) (Submodule.span ℚ {cast_vec_int_to_rat t'}) := choice_q_H_pi_bound _ _ fun a ha => by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 ha
      exact ⟨_, Submodule.mem_span_singleton.2 ⟨c, rfl⟩, (l1 _ _ lt).2.1 c⟩
    have d2 := (k D v' v (relation_symmetric_algebraic_bounds_and_galois_orbit_estimates index_map_apply) _ _ ((k D v' v (relation_symmetric_algebraic_bounds_and_galois_orbit_estimates index_map_apply) V V ((k D v v' index_map_apply V V matrix_map_subtype).2.2.2.2 le_rfl).1).2.1 _ _
      (k D v v' index_map_apply _ _ d1).2.2.2.1).1).1
    have d3 : perm_agreeing_below v (V ⊓ D.exists_commute (Submodule.span ℚ {cast_vec_int_to_rat t})) (V ⊓ D.exists_commute (Submodule.span ℚ {cast_vec_int_to_rat t'}) ⊓ D.exists_commute (D.minimal_sub_object x')) :=
      choice_q_H_pi_bound _ _ fun b hb => by
        have e := span_orthogonality_characterization.1 hb.2
        obtain ⟨b', h1, h2⟩ := hd b (p.2 b hb.1 e)
        refine ⟨b', ⟨⟨(l1 _ _ h2).2.2.2.1 V V matrix_map_subtype hb.1, span_orthogonality_characterization.2 ?_⟩, (membership_iff_algebraic_bounds_and_galois_orbit_estimates hx).2 h1⟩, h2⟩
        exact (((l1 _ _ ((l1 _ _ h2).2.2.1 _ _ lt).2.1).2.2.1 _ _ ((l1 _ _ h2).2.1 0)).2.2.2
          (e.trans (zero_smul ℚ b).symm)).trans (zero_smul ℚ b')
    have D4_vec_mul_injective := Submodule.eq_of_le_of_finrank_le inf_le_left (d2.trans (k D v v' index_map_apply _ _ d3).1)
    exact (membership_iff_algebraic_bounds_and_galois_orbit_estimates hx).1 (D4_vec_mul_injective.ge ⟨ha, span_orthogonality_characterization.2 e⟩).2
  · have := ((l1 _ _ lt).2.2.1 _ _ lt).2.2.1
    rw [pairing_compatibility_with_map, pairing_compatibility_with_map] at this
    exact_mod_cast this.symm

variable (lv : F.theta_abelian_variety_heights) (le_H_plus_one_times_pi : F.gram_matrix_determinant) (galois_gl_finite_fiber_3 : F.galois_gl_finite_fiber) (field_descent_valuation_3 : F.field_descent_valuation) (action_preserves_subspace_and_rank : F.axiom_equivariance) (c2 : F.main_rank_bound) (m0 : galois_analytic_division_framework) (c1 : zero_sum_existence) (matrix_entry_bound_conjTranspose : pair_zmod_function_space) (cartan_element_bracket_action : relation_preservation_under_U)
include le_H_plus_one_times_pi field_descent_valuation_3 c2 m0 c1 matrix_entry_bound_conjTranspose cartan_element_bracket_action
theorem existence_compatible_element (m : differential_matrix_data.is_Galois_equivariant_pair σ y y u) (sc_inv_lam_pow_c : D.stewart_theorem_identity U y) (h : x ∈ D.shifted_set (D.exists_commute U) y) : ∃ x' ∈ D.shifted_set (D.exists_commute U) y, ∃ v v',
    differential_matrix_data.is_Galois_equivariant_pair σ x x' v ∧ unit_congruence_pair D v v' ∧ perm_agreeing_below v' U U ∧ ∀ w ∈ sum_x_coords U, ad_mul_vec_swap_right v *ᵥ w = ad_mul_vec_swap_right u *ᵥ w := by
  obtain ⟨W, le, iterated_power_tower_bounded_height_finiteness, e⟩ := (field_descent_valuation_3 D _ y).1 (le_H_plus_one_times_pi D U y sc_inv_lam_pow_c.1).2.2.2.1
  obtain ⟨W', -, a1, a2, -, a3⟩ := matrix_entry_bound_conjTranspose D (transfer_from_class differential_matrix_data) σ y y u W (c1 D differential_matrix_data) m iterated_power_tower_bounded_height_finiteness
  obtain ⟨u', unit_of_not_dvd, -⟩ := (m0 D (transfer_from_class differential_matrix_data) σ y y u m).1
  obtain rfl : W = W' := by
    have b := (k D u u' unit_of_not_dvd _ _ ((k D u u' unit_of_not_dvd W W' a1).2.1 W W (cartan_element_bracket_action D differential_matrix_data σ y u W m iterated_power_tower_bounded_height_finiteness)).1).1
    rw [inf_idem] at b
    exact (Submodule.eq_of_le_of_finrank_le inf_le_right b).symm.trans
      (Submodule.eq_of_le_of_finrank_le inf_le_left (a2.trans_le b))
  obtain ⟨x', hx, v, mv, a_le_t_minus_invR_times_J_with_Q⟩ := a3 x (e.ge h)
  obtain ⟨v', index_map_apply, -⟩ := (m0 D (transfer_from_class differential_matrix_data) σ x x' v mv).1
  have wronskian_growth_bound := cartan_element_bracket_action D differential_matrix_data σ y u U m sc_inv_lam_pow_c
  have z : ∀ w ∈ sum_x_coords U, ad_mul_vec_swap_right v *ᵥ w = ad_mul_vec_swap_right u *ᵥ w := fun w s => by
    rw [← sub_eq_zero, ← sub_mulVec, ← approx_to_adic_matrix_sub]
    refine mul_le' (W := ⊥) (fun a ha => (limit_mul_vec_eq_zero_iff (index_map_apply.c.sub_2 unit_of_not_dvd.c)).1 fun N p i => ?_) w s
    obtain ⟨γ, hγ, e1, e2⟩ := a_le_t_minus_invR_times_J_with_Q N p
    obtain ⟨b, hb, g_inverse_lipschitz⟩ := wronskian_growth_bound N p a ha
    rw [show (v N - u N) *ᵥ a = v N *ᵥ a - (γ.1 * u N) *ᵥ a + γ.1 *ᵥ (u N *ᵥ a - b) - (u N *ᵥ a - b) by
      rw [sub_mulVec, mulVec_sub, mulVec_mulVec, embedding_injective_transfer_structure_congruence ((transfer_structure_congruence.embedding_mul_vec γ.1 b).trans ((c2 D W y γ hγ iterated_power_tower_bounded_height_finiteness e1).2 _ (order_reversal le hb)))]; abel]
    exact dvd_sub (dvd_add (approx_cong_vec_mul e2 a i) (by
      rw [mulVec, dotProduct]; exact Finset.dvd_sum fun j _ => (g_inverse_lipschitz j).mul_left _)) (g_inverse_lipschitz i)
  exact ⟨x', e.le hx, v, v', mv, index_map_apply, ((k D v v' index_map_apply U U ((equiv_iff_span_map index_map_apply.c).2 fun w s =>
    z w s ▸ (equiv_iff_span_map unit_of_not_dvd.c).1 wronskian_growth_bound w s)).2.2.2.2 le_rfl).1, z⟩
include lv galois_gl_finite_fiber_3 action_preserves_subspace_and_rank
theorem property_under_scaling (m : differential_matrix_data.is_Galois_equivariant_pair σ y y u) (m' : differential_matrix_data.is_Galois_equivariant_pair σ x x v) (sc_inv_lam_pow_c : D.stewart_theorem_identity U y) (h : x ∈ D.shifted_set (D.exists_commute U) y) :
    ∀ N : ℕ, 0 < N → ∀ a, cast_vec_int_to_rat a ∈ U → ∀ i, (N : ℤ) ∣ ((u N - v N) *ᵥ a) i := by
  obtain ⟨x', hx, w, w', complement_wrt_subalgebra_sup, ww, matrix_to_complex, z⟩ := existence_compatible_element le_H_plus_one_times_pi field_descent_valuation_3 c2 m0 c1 matrix_entry_bound_conjTranspose cartan_element_bracket_action m sc_inv_lam_pow_c h
  obtain ⟨β, hβ, e, s⟩ := (m0 D (transfer_from_class differential_matrix_data) σ x x' w complement_wrt_subalgebra_sup).2.1 1 (one_mem _) x v ((bounded_lattice_approximation.gl_rep_one x).symm ▸ m')
  have wronskian_growth_bound : approx_sequence u := (differential_matrix_data.wf _ _ _ _ m).2.2.2.1
  have matrix_map_subtype : approx_sequence v := (differential_matrix_data.wf _ _ _ _ m').2.2.2.1
  replace s : ad_mul_vec_swap_right v = mod_p_map (int_vec_to_rat β) * ad_mul_vec_swap_right w := (adjoint_map_commutes (by simpa only [Units.val_one, mul_one] using s)).trans
    ((approx_to_adic_matrix_mul _ _).trans (congrArg (· * _) (of_real_implies_complex _)))
  have g := (((lv D 3).1 β).1 hβ).1
  have gamma_bound_to_self_bound := (le_H_plus_one_times_pi D U y sc_inv_lam_pow_c.1).2.2.2.1
  have b : U.map (int_vec_to_rat β).mulVecLin = U := Submodule.eq_of_le_of_finrank_le (Submodule.map_le_iff_le_comap.2 fun a ha => by
    have := (equiv_iff_span_map matrix_map_subtype).1 (cartan_element_bracket_action D differential_matrix_data σ x v U m' (exists_intermediate_set sc_inv_lam_pow_c h)) _ ((equiv_iff_span_map ww.symm.c).1 matrix_to_complex _ (dual_submodule_rational_iff.2 ha))
    rwa [s, ← mulVec_mulVec, ww.inv_apply_2, rat_matrix_mul_vec_embedding, dual_submodule_rational_iff] at this) (Submodule.equivMapOfInjective _
      (mulVec_injective_iff_isUnit.2 (.of_mul_eq_one _ (gl_int_to_matrix_R_inv β).1)) U).finrank_eq.le
  obtain ⟨W, le, iterated_power_tower_bounded_height_finiteness, e'⟩ := (field_descent_valuation_3 D _ y).1 gamma_bound_to_self_bound
  have f := (c2 D W y β hβ iterated_power_tower_bounded_height_finiteness (by
    rw [e', ← equivalence_of_members hx, (bounded_lattice_approximation.transpose_2 lv action_preserves_subspace_and_rank g ((galois_gl_finite_fiber_3 D _ y gamma_bound_to_self_bound).1 x' hx).1).2.1, map_mulVecLin_commutes g, b, ← e, equivalence_of_members h, equivalence_of_members hx])).2
  refine fun N p a ha => (limit_mul_vec_eq_zero_iff (wronskian_growth_bound.sub_2 matrix_map_subtype)).2 ?_ N p
  rw [approx_to_adic_matrix_sub, sub_mulVec, s, ← mulVec_mulVec, z _ (dual_submodule_rational_iff.2 ha), sub_eq_zero]
  exact inst_mem_setOf fun φ => ((linear_map_commutes_with_matrix φ _ _).trans (f _ (order_reversal le ((equiv_iff_span_map wronskian_growth_bound).1 (cartan_element_bracket_action D differential_matrix_data σ y u U m sc_inv_lam_pow_c) _ (dual_submodule_rational_iff.2 ha) φ)))).symm

theorem field_extension_congruence_under_assumptions (re : self_referential_property) (monomial_inverse_map : def_integral_approximation_bound) (M_of : step_2_commutator_property) (submatrix_2 : Ab_condition_def) (bs : existence_of_special_jets) (span_of_algebra_map_image : frobenius_lift_framework) (pc : expressible_by_small_circuit) (specialized_chart_implication : pair_transition_existence) (opaque_implication_3 : diophantine_approximation_and_covering) (S : zeta_measure_structure) :
    field_extension_congruence S := by
  classical
  intro D
  obtain ⟨c, PP, c0, re⟩ := re D
  choose κ sum_bounded_by_next_growth using fun P P' => finite_set_bound_existence (D := D) monomial_inverse_map lv le_H_plus_one_times_pi galois_gl_finite_fiber_3 field_descent_valuation_3 action_preserves_subspace_and_rank M_of submatrix_2 bs P P' c0
  obtain ⟨K, hK⟩ : ∃ K : ℕ, ∀ P ∈ PP, ∀ P' ∈ PP, κ P P' ≤ K := ⟨PP.sup fun P => PP.sup (κ P), fun P h P' h' =>
    (Finset.le_sup h').trans (Finset.le_sup (f := fun P => PP.sup (κ P)) h)⟩
  obtain ⟨e, he⟩ := polynomial_nat_bounded_by_power (.X * (.X * (C PP.card * (.X + 2) ^ K)))
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat] at he
  refine ⟨e, fun y k₀ U t x B hk sc_inv_lam_pow_c de h pi hB => ?_⟩
  obtain ⟨γ, hγ, P, hP, hr⟩ := re y hk.1
  have g := (((lv D 3).1 γ).1 hγ).1
  have j_is_integral := (action_preserves_subspace_and_rank D D _ U y ((lv D 3).2 γ g) sc_inv_lam_pow_c.1).2.2.2.2 sc_inv_lam_pow_c
  rw [bounded_lattice_approximation.linear_action_on_integer_vector_matches_real_embedding] at j_is_integral
  choose Q box_theta_transform hQ using fun P' => sum_bounded_by_next_growth P P' _ _ B hr j_is_integral (bounded_lattice_approximation.map_preserves_dependence g de)
  obtain ⟨k₁, i₁, d₁⟩ := (opaque_implication_3 D _ k₀ y hk).2.2 x (PP.biUnion Q) fun σ hσ => by
    obtain ⟨u, m⟩ := (opaque_implication_3 D _ k₀ y hk).2.1 σ hσ
    obtain ⟨x', hx, v, v', mv, index_map_apply, matrix_map_subtype, -⟩ := existence_compatible_element le_H_plus_one_times_pi field_descent_valuation_3 c2 m0 c1 matrix_entry_bound_conjTranspose cartan_element_bracket_action m sc_inv_lam_pow_c h
    obtain ⟨t', p, q⟩ := preservation_under_equivalence m0 span_of_algebra_map_image pc specialized_chart_implication mv (k D v' v index_map_apply.symm U U matrix_map_subtype).2.2.2.1 pi
    obtain ⟨β, hβ, P', hP', r⟩ := re _ (bounded_lattice_approximation.action_preserves_parabolic g hx.1)
    refine ⟨_, Finset.mem_biUnion.2 ⟨P', hP', hQ P' _ _ (map_mulVecLin_commutes g ▸ (bounded_lattice_approximation.transpose_2 lv action_preserves_subspace_and_rank g (le_H_plus_one_times_pi D U y sc_inv_lam_pow_c.1).2.2.2.1).2.1.le ⟨x', hx, rfl⟩)
      β hβ (map_mulVecLin_commutes g ▸ group_action_preserves_relation_bounded_approximation_properties_3 g p) (by rwa [invariance_under_gamma g, q]) r⟩, _, bounded_lattice_approximation.action_composition_group_action_height_bounds_2 β γ x' ▸
        ((m0 D (transfer_from_class _) σ x x' v mv).2.2.1 _ (mul_mem hβ hγ)).1⟩
  have := hk.2.1
  have := i₁.2.1
  refine ⟨k₀ ⊔ k₁, le_sup_left, (IntermediateField.finrank_sup_le k₀ k₁).trans (le_trans (Nat.mul_le_mul le_self_add
    (d₁.trans (Nat.mul_le_mul le_self_add (Finset.card_biUnion_le_card_mul _ _ _ fun P' h' => (box_theta_transform P').trans
      ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (hK P hP P' h'))))))) (he _)),
    ⟨h.1, inferInstance, (le_sup_left : k₀ ≤ _) hk.2.2.1, fun i j => (le_sup_right : k₁ ≤ _) (i₁.2.2.2 i j)⟩,
    fun σ u u' _ m m' => property_under_scaling lv le_H_plus_one_times_pi galois_gl_finite_fiber_3 field_descent_valuation_3 action_preserves_subspace_and_rank c2 m0 c1 matrix_entry_bound_conjTranspose cartan_element_bracket_action m m' sc_inv_lam_pow_c h⟩

end almost_complex_lattice_automorphic.lie_adjugation_intertwining.matrix_eigenspace_communication
