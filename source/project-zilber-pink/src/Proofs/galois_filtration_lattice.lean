import Proofs.matrix_flat_index_symplectic
import Proofs.tale_specialization_bound

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.integer_matrix_properties
open Matrix Complex matrix_quadratic_form_bounds matrix_quadratic_form_bounds.torus_fourier_theta_series
open matrix_quadratic_form_bounds.gaussian_sum_period_domain (vector_field_and_frame_conditions diophantine_approximation_and_covering standard_and_rational_evaluation lie_module_property and_of_null_sets)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ} (k : vector_field_and_frame_conditions) (τ : triplet_structure g) {N N' : ℕ}

def special_set_def (N : ℕ) : Set (matrix_over g ℤ) := {w | ∃ σ v, (∀ a ∈ k, σ a = a) ∧ is_Galois_equivariant_pair σ τ τ v ∧ approx_mod_integer 3 (v 3) 1 ∧ w = v N}
def subring_def (N : ℕ) : Subring (matrix_over g ℤ) := ((Subring.closure (special_set_def k τ N)).map (t_pow_r_eq N)).comap (t_pow_r_eq N)
variable {k τ}
theorem subring_membership_under_map {x y : matrix_over g ℤ} (h : t_pow_r_eq N x = t_pow_r_eq N y) (m : y ∈ subring_def k τ N) : x ∈ subring_def k τ N := by
  rw [subring_def, Subring.mem_comap] at m ⊢; rwa [h]
theorem divisibility_implies_subring_membership {σ : ℂ ≃+* ℂ} {v : ℕ → matrix_over g ℤ} (s : ∀ a ∈ k, σ a = a) (h : is_Galois_equivariant_pair σ τ τ v) (h3 : approx_mod_integer 3 (v 3) 1)
    (h0 : 0 < N') (d : N ∣ N') : v N' ∈ subring_def k τ N :=
  ⟨v N, Subring.subset_closure ⟨σ, v, s, h, h3, rfl⟩, zmod_matrix_equiv_iff.1 (h.galois_equivariant_pair_implies_approx_sequence N N' h0 d)⟩
theorem monotone_in_n_integer_matrix_properties (h0 : 0 < N') (d : N ∣ N') : subring_def k τ N' ≤ subring_def k τ N := by
  rintro x ⟨y, m, e⟩
  refine subring_membership_under_map (zmod_matrix_equiv_iff.1 ((zmod_matrix_equiv_iff.2 e.symm).congruent_mod_divisor d)) (Subring.closure_le.2 ?_ m)
  rintro _ ⟨σ, v, s, h, h3, rfl⟩
  exact divisibility_implies_subring_membership s h h3 h0 d
theorem scalar_matrix_in_filtration (l1 : inverse_sq_list) {σ : ℂ ≃+* ℂ} {v : ℕ → matrix_over g ℤ} (s : ∀ a ∈ k, σ a = a) (h : is_Galois_equivariant_pair σ τ τ v)
    (h3 : approx_mod_integer 3 (v 3) 1) (h0 : 0 < N) : J (Fin g) ℤ * (v N)ᵀ * -J (Fin g) ℤ ∈ subring_def k τ N := by
  obtain ⟨w, a, b⟩ := (equiv_iff_symplectic_conj.1 h).2.2.action_preserves_membership (lattice_polarization_property l1 h.tgt)
  obtain ⟨c, -, hc⟩ := h.mul N h0
  refine subring_membership_under_map ?_ (zsmul_mem (divisibility_implies_subring_membership (σ := σ.symm) (fun x m => σ.symm_apply_eq.2 (s x m).symm)
    (equiv_iff_symplectic_conj.2 ⟨h.tgt, h.src, a⟩) (zmod_matrix_equiv_iff.2 (by simpa [zmod_matrix_equiv_iff.1 h3] using (b 3 three_pos).1)) h0 dvd_rfl) c)
  have e : c • w N = -J (Fin g) ℤ * (c • J (Fin g) ℤ) * w N := by
    rw [mul_smul_comm, neg_mul, J_squared, neg_neg, smul_mul_assoc, one_mul]
  rw [e, map_mul _ _ (w N), map_mul _ (-_), ← zmod_matrix_equiv_iff.1 hc]
  simp only [map_mul, map_neg, mul_assoc, (b N h0).2, mul_one, mul_neg, neg_mul]
theorem exists_lattice_element_congruent (l1 : inverse_sq_list) (choice_q_H_pi_bound : symplectic_action_axiom) (h : τ ∈ symm_implies g) {x : matrix_over g ℤ} (m : x ∈ subring_def k τ N) :
    ∃ B ∈ AddSubgroup.closure (special_set_def k τ N), approx_mod_integer N x B := by
  obtain ⟨y, m, e⟩ := m
  let S : Submonoid (matrix_over g ℤ) :=
    { carrier := special_set_def k τ N
      one_mem' := ⟨.refl ℂ, fun _ => 1, fun _ _ => rfl, by
        have := (automorphism_transitivity_and_group_action_torus_fourier_theta_series l1 choice_q_H_pi_bound g).2 1 τ h (.inl fun i j => by simp)
        rwa [(choice_q_H_pi_bound g).1, show omega_is_good (1 : multiplicative_submultiplicative g).1 = 1 from rank_one_integer_matrix_properties, ((choice_q_H_pi_bound g).2.2.1 τ).1] at this, zmod_matrix_equiv_iff.2 rfl, rfl⟩
      mul_mem' := by
        rintro _ _ ⟨σ, v, s, a, b, rfl⟩ ⟨σ', v', s', a', b', rfl⟩
        exact ⟨_, _, fun x m => by rw [RingEquiv.trans_apply, s' x m, s x m], (automorphism_transitivity_and_group_action_torus_fourier_theta_series l1 choice_q_H_pi_bound g).1 _ _ _ _ _ _ _ a' a,
          zmod_matrix_equiv_iff.2 (by rw [map_mul, zmod_matrix_equiv_iff.1 b, zmod_matrix_equiv_iff.1 b', ← map_mul, mul_one]), rfl⟩ }
  have := Subring.mem_closure_iff.1 m
  rw [show Submonoid.closure (special_set_def k τ N) = S from S.closure_eq] at this
  exact ⟨y, this, zmod_matrix_equiv_iff.2 e.symm⟩

theorem approximate_function (l1 : inverse_sq_list) (choice_q_H_pi_bound : symplectic_action_axiom) (choice_cp_log_q_bound : analytic_coordinate_subalgebra) (le_H_plus_one_times_pi : gram_matrix_determinant) (action_preserves_subspace_and_rank : axiom_equivariance) (a1 : self_referential_minimal_divisor) {X : ℕ} {𝔩 : Lie g} {k' : vector_field_and_frame_conditions}
    (ceil_t_pow : k ≤ k') (H : ∀ (τ : triplet_structure (height_growth_structure g)) (𝔩 : Lie (height_growth_structure g)), (∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k', σ a = a) → galois_equivariance_relation σ τ) → stewart_theorem_identity 𝔩 τ → 𝔩 ≤ matrix_quadratic_form_bounds.minimal_sub_object τ →
      ∃ N ≤ X, valuation_divisibility_property_bounded_integer_matrix_constructions (𝔩 : Set (matrix_over (height_growth_structure g) ℚ)) N)
    (o : ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k', σ a = a) → ∃ v, is_Galois_equivariant_pair σ τ τ v ∧ approx_mod_integer 3 (v 3) 1)
    (t : stewart_theorem_identity 𝔩 τ) (m : 𝔩 ≤ matrix_quadratic_form_bounds.minimal_sub_object τ) (h0 : 0 < N) :
    ∃ b, 0 < b ∧ b ≤ X ∧ ∀ A, omega_is_good A ∈ 𝔩 → b • A ∈ subring_def k τ N := by
  obtain ⟨α, a0, a2, a3, a_le_t_minus_invR_times_J_with_Q⟩ := symplectic_subring_embedding (subring_def k τ N) h0 fun x => subring_membership_under_map (zmod_matrix_equiv_iff.1 (equiv_mod_iff_map_eq.2 ⟨x, (zero_add _).symm⟩)) (zero_mem _)
  obtain ⟨t1, t2⟩ := lie_algebra_map_and_order_preservation (term_soudpy g) choice_cp_log_q_bound (fun i => (i, .inl 0)) t
  obtain ⟨c1, c2, abs_le_one_cases⟩ := action_preserves_subspace_and_rank _ α a0
  obtain ⟨coset_elem, matrix_conjugate⟩ := c1 (𝔩.map (lie_algebra_map_abbrev (term_soudpy g)))
  have u := SymplecticGroup.symplectic_det a0
  have back : ∀ Y ∈ coset_elem, ∃ Y₀ ∈ 𝔩, α * evaluate_group_homomorphism_at_point (exp_decay_factor (term_soudpy g)) ℚ Y₀ * α⁻¹ = Y := fun Y y => by
    have e : α * (α⁻¹ * Y * α) * α⁻¹ = Y := by
      rw [← mul_assoc, mul_nonsing_inv_cancel_left _ _ u, mul_nonsing_inv_cancel_right _ _ u]
    obtain ⟨Y₀, y0_in_domain_X, one_le_y_x⟩ := (matrix_conjugate _).2 (e ▸ y)
    exact ⟨Y₀, y0_in_domain_X, by rw [← e, ← one_le_y_x]; rfl⟩
  obtain ⟨b, bound_iterated, index_three, k_leq_R_bound⟩ := H (mobius_transform_matrix_quadratic_form_bounds α (evaluate_group_homomorphism_at_point (term_soudpy g) ℂ τ)) coset_elem (fun σ s => by
      obtain ⟨v, boolean_component_weight, h3⟩ := o σ s
      replace s := fun a m => s a (ceil_t_pow m)
      refine lift_map_ring_equiv_compat l1 choice_q_H_pi_bound a1 (functional_relation_lift_under_complex_map (term_soudpy g) l1 boolean_component_weight) a0 h0 fun N' p d => ?_
      rw [integer_to_rational_commutes_with_map]
      exact a2 _ (divisibility_implies_subring_membership s boolean_component_weight h3 p d) (monotone_in_n_integer_matrix_properties p d (scalar_matrix_in_filtration l1 s boolean_component_weight h3 p)))
    (((abs_le_one_cases _ _ matrix_conjugate).2.2 _ t1.1.1).2.1 t1) fun Y y => by
      obtain ⟨Y₀, y0_in_domain_X, rfl⟩ := back Y y
      exact ((c2 _ t1.1.1).1 _).1 (t2 m ⟨Y₀, y0_in_domain_X, rfl⟩)
  refine ⟨b, index_three, bound_iterated, fun A hA => ?_⟩
  obtain ⟨A', e⟩ := a_le_t_minus_invR_times_J_with_Q A
  obtain ⟨B, p, q⟩ := k_leq_R_bound A'
  obtain ⟨Y₀, y0_in_domain_X, one_le_y_x⟩ := back _ p
  obtain ⟨w, w_of_EE_identity, rfl⟩ := a3 Y₀ (one_le_y_x ▸ int_matrix_to_rat_is_integer B)
  have : b • A = Fintype.card (peirce_condition g) • w := by
    refine rank_injective_integer_matrix_properties ?_
    rw [rank_smul_nat, rank_smul_nat]
    refine sub_eq_zero.1 (lie_module_property le_H_plus_one_times_pi t.1 _ (sub_mem (𝔩.smul_mem _ hA) (𝔩.smul_mem _ y0_in_domain_X)) fun Y y => ?_)
    have := q _ ((matrix_conjugate _).1 ⟨Y, y, rfl⟩)
    change ((_ - _) * (α * evaluate_group_homomorphism_at_point (exp_decay_factor (term_soudpy g)) ℚ Y * α⁻¹)).trace = 0 at this
    rw [sub_mul, trace_sub, smul_mul_assoc, trace_smul, e, ← one_le_y_x, ← mul_assoc, trace_mul_comm _ α⁻¹, mul_assoc _ α⁻¹,
      nonsing_inv_mul_cancel_left _ _ u, mul_assoc α, nonsing_inv_mul_cancel_left _ _ u, ← map_mul, alg_hom_kronecker_submatrix_trace] at this
    rw [sub_mul, trace_sub, smul_mul_assoc, smul_mul_assoc, trace_smul, trace_smul]
    exact this
  rw [this]; exact nsmul_mem w_of_EE_identity _

theorem equals_gram_projection (l1 : inverse_sq_list) (choice_q_H_pi_bound : symplectic_action_axiom) (choice_cp_log_q_bound : analytic_coordinate_subalgebra) (le_H_plus_one_times_pi : gram_matrix_determinant) (galois_gl_finite_fiber_3 : galois_gl_finite_fiber) (field_descent_valuation_3 : field_descent_valuation) (lie_algebra_decomp : axiom_dimension_formula) (action_preserves_subspace_and_rank : axiom_equivariance) (witt_ideal : lie_ideal_nerette_bound)
    (base : matrix_quadratic_form_bounds.divisibility_base_property) (a1 : self_referential_minimal_divisor) (matrix_product_linear_growth_bound : matrix_quadratic_form_bounds.trivial_spectrum) (fourier_transform_sum_b_identity : standard_and_rational_evaluation) (c2 : bilinear_form_shift_operator.connected_component_subgroup) (f1 : bilinear_form_shift_operator.solve_linear_system) (g : ℕ) :
    ∃ c : ℕ, ∀ (k : vector_field_and_frame_conditions) (τ : triplet_structure g) (𝔩 : Lie g),
    (FiniteDimensional ℚ k ∧ ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k, σ a = a) → ∃ v, is_Galois_equivariant_pair σ τ τ v) → stewart_theorem_identity 𝔩 τ → 𝔩 ≤ matrix_quadratic_form_bounds.minimal_sub_object τ →
      ∃ b : ℕ, b ≤ (Module.finrank ℚ k + 2) ^ c ∧ valuation_divisibility_property_bounded_integer_matrix_constructions (𝔩 : Set (matrix_over g ℚ)) b ∧ ∀ A, omega_is_good A ∈ 𝔩 → ∀ N, 0 < N →
        ∃ B ∈ AddSubgroup.closure (special_set_def k τ N), approx_mod_integer N (b • A) B := by
  have opaque_implication_3 := matrix_quadratic_form_bounds.gaussian_sum_period_domain.T.opaque_implication_3 choice_q_H_pi_bound fourier_transform_sum_b_identity f1
  obtain ⟨c, d1⟩ := den choice_cp_log_q_bound galois_gl_finite_fiber_3 field_descent_valuation_3 lie_algebra_decomp witt_ideal base opaque_implication_3 matrix_product_linear_growth_bound g
  obtain ⟨e, d2⟩ := den choice_cp_log_q_bound galois_gl_finite_fiber_3 field_descent_valuation_3 lie_algebra_decomp witt_ideal base opaque_implication_3 matrix_product_linear_growth_bound (height_growth_structure g)
  obtain ⟨C, d3⟩ := galois_field_degree_bound l1 choice_q_H_pi_bound base a1 fourier_transform_sum_b_identity c2 f1 g
  obtain ⟨c', hc⟩ := polynomial_nat_bounded_by_power ((Polynomial.C C * Polynomial.X + 2) ^ e)
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_ofNat] at hc
  refine ⟨c' + c, fun k τ 𝔩 ⟨f, o⟩ t m => ?_⟩
  have sf : ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k, σ a = a) → galois_equivariance_relation σ τ := fun σ s => by
    obtain ⟨v, boolean_component_weight⟩ := o σ s
    exact ⟨τ, v, 1, boolean_component_weight, by rw [(choice_q_H_pi_bound g).1, show omega_is_good (1 : multiplicative_submultiplicative g).1 = 1 from rank_one_integer_matrix_properties, ((choice_q_H_pi_bound g).2.2.1 τ).1]⟩
  obtain ⟨n, n1, n0, shift_two⟩ := d1 k τ 𝔩 f sf t m
  obtain ⟨k', matrix_right_inverse, matrix_left_inverse, unit_shift_lemma, o'⟩ := d3 k τ {τ} f fun σ s => by simpa only [Finset.mem_singleton, galois_equivariance_relation] using sf σ s
  rw [Finset.card_singleton, mul_one] at unit_shift_lemma
  obtain ⟨b, index_three, bound_iterated, k_leq_R_bound⟩ : ∃ b, 0 < b ∧ b ≤ (Module.finrank ℚ k + 2) ^ c' ∧
      ∀ N, 0 < N → ∀ A, omega_is_good A ∈ 𝔩 → b • A ∈ subring_def k τ N := by
    by_contra! hn
    choose! F ackermann_13 A hA hF using hn
    have p : 0 < ∏ b ∈ Finset.Icc 1 ((Module.finrank ℚ k + 2) ^ c'), F b :=
      Finset.prod_pos fun b h => ackermann_13 b (Finset.mem_Icc.1 h).1 (Finset.mem_Icc.1 h).2
    obtain ⟨b, index_three, bound_iterated, k_leq_R_bound⟩ := approximate_function l1 choice_q_H_pi_bound choice_cp_log_q_bound le_H_plus_one_times_pi action_preserves_subspace_and_rank a1 matrix_right_inverse (fun τ 𝔩 => d2 k' τ 𝔩 matrix_left_inverse) o' t m p
    replace bound_iterated := bound_iterated.trans ((Nat.pow_le_pow_left (Nat.add_le_add_right unit_shift_lemma 2) e).trans (hc _))
    exact hF b index_three bound_iterated (monotone_in_n_integer_matrix_properties p (Finset.dvd_prod_of_mem _ (Finset.mem_Icc.2 ⟨index_three, bound_iterated⟩)) (k_leq_R_bound _ (hA b index_three bound_iterated)))
  refine ⟨b * n, by rw [pow_add]; exact Nat.mul_le_mul bound_iterated n1, ⟨by positivity, fun A => ?_⟩, fun A a N h0 =>
    exists_lattice_element_congruent l1 choice_q_H_pi_bound t.1.1 ?_⟩
  · obtain ⟨B, p, q⟩ := shift_two (b • A)
    refine ⟨B, p, fun Y y => ?_⟩
    rw [← q Y y, show omega_is_good (b • A) = _ from rank_smul_nat b A, smul_smul, Nat.cast_mul, mul_comm (b : ℚ)]; rfl
  · rw [mul_comm, mul_smul]; exact nsmul_mem (k_leq_R_bound N h0 A a) _

end almost_complex_lattice_automorphic.integer_matrix_properties
