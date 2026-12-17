import Proofs.seminorm_approximation

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.separation_and_homogeneous_bound_structure
open Matrix Complex Finset almost_complex_lattice_automorphic.L
open matrix_determinant_diophantine_approximation (evaluation_norm_bound coercion_difference t_pow_r_eq domain_regular_axiom ackermann_growth_bounds_3)
open matrix_entrywise_analytic_complex_structure_analytic_matrices (proj_second_component)
open NormedSpace (exp)

theorem ad_joint_eigenvector_bound (D : data_bundle_almost_complex_lattice_automorphic) : ∀ x ∈ D.X, ∀ v, (400 : ℕ) * coercion_difference D x v ≤ 1 → ∃ x' ∈ D.X, coercion_difference D x x' ≤ (400 : ℕ) * coercion_difference D x v ∧
    (∀ y ∈ D.X, ad D.L ℝ v *ᵥ y = 0 ↔ y = x') ∧ ∀ w, ad D.L ℝ v *ᵥ w = 0 → ad D.L ℝ x' *ᵥ w = 0 := fun x hx v boolean_component_weight => (by
  have h := X_mem_domain_of_L hx
  obtain ⟨N, m⟩ := seminorm_existence h
  have e : ∀ v, coercion_difference D x v = N (v - x) ^ 2 := fun v => (m.sq _).symm
  have eta_pos := apply_nonneg N (v - x)
  have η : N (v - x) ≤ 1 / 20 := sq_le_implies_le_seminorm_approximation_decomposition (by rw [e] at boolean_component_weight; push_cast at boolean_component_weight; linarith)
  have H : ∀ z ∈ D.X, -(z ⬝ᵥ transpose_relation D.L ℝ *ᵥ v) ≤ -(x ⬝ᵥ transpose_relation D.L ℝ *ᵥ v) → N (z - x) ≤ 3 * N (v - x) := fun z hz l => by
    obtain ⟨-, a, b⟩ := theta_ratio_finset hz hx (Nat.lt_succ_self _)
    have c : (z - x) ⬝ᵥ neg_j_times_tau D.L x *ᵥ x ≤ N (z - x) * N (v - x) := le_trans (by
      rw [twisted_bilinear_form_eval, left_inverse_on_vector, mulVec_sub, dotProduct_sub, sub_dotProduct z x (_ *ᵥ v)]; linarith) (abs_le.1 (m.kl (z - x) (v - x))).2
    have d := apply_nonneg N (z - x)
    rw [e] at a
    have := pow_le_pow_left₀ b (c.trans (mul_le_mul_of_nonneg_left η d)) 2
    by_contra o
    nlinarith
  have cf : Continuous fun z => -(z ⬝ᵥ transpose_relation D.L ℝ *ᵥ v) := (continuous_id.dotProduct continuous_const).neg
  obtain ⟨y, ⟨hy, one_le_y_x⟩, basis_product⟩ := (annihilator_is_zero (posDef_simultaneous_diagonalization_lie h) ((1 + N x) ^ 2) (S := {z ∈ D.X | -(z ⬝ᵥ transpose_relation D.L ℝ *ᵥ v) ≤ -(x ⬝ᵥ transpose_relation D.L ℝ *ᵥ v)})
    ((complexify_cone_eq_image D.mem).2.inter (isClosed_le cf continuous_const)) fun z hz => (m.sq z).ge.trans (pow_le_pow_left₀ (apply_nonneg _ _) (by
      have := map_add_le_add N (z - x) x
      rw [sub_add_cancel] at this
      linarith [H z hz.1 hz.2]) 2)).exists_isMinOn ⟨x, hx, le_rfl⟩ cf.continuousOn
  have h' := X_mem_domain_of_L hy
  have y2 := H y hy one_le_y_x
  have h_zero_set_cover : ad D.L ℝ y *ᵥ v = 0 := eq_zero_of_mulVec_eq_zero (M_nonsingular h) (dotProduct_eq_zero _ fun w => by
    have : -((ad D.L ℝ w * 1 + 1 * 0) *ᵥ y ⬝ᵥ transpose_relation D.L ℝ *ᵥ v) = 0 := problem_valid.fixed_point_iff_commute_lift (ad D.L ℝ w) 0 1
      ⟨⟨fun M => -(M *ᵥ y ⬝ᵥ transpose_relation D.L ℝ *ᵥ v), fun A B => by rw [add_mulVec, add_dotProduct, neg_add]⟩, fun r A => by
        simp only [smul_mulVec, smul_dotProduct, smul_neg, RingHom.id_apply]⟩ fun s => by
      rw [smul_zero, NormedSpace.exp_zero, mul_one, mul_one, ← ad_smul_linear_bilinear_symplectic_bounds]
      refine (congrArg (fun z => -(z ⬝ᵥ transpose_relation D.L ℝ *ᵥ v)) (one_mulVec y)).trans_le ?_
      exact (le_total _ _).elim (fun o => basis_product ⟨exp_ad_preserves_set _ hy, o⟩) one_le_y_x.trans
    rwa [mul_one, mul_zero, add_zero, ad_antisymmetric_simultaneous_diagonalization_lie, neg_dotProduct, neg_neg, ad_skew_orthogonality, neg_eq_zero, dotProduct_comm] at this)
  have def_delta_weighted_term : ad D.L ℝ v *ᵥ y = 0 := by rw [ad_antisymmetric_simultaneous_diagonalization_lie, h_zero_set_cover, neg_zero]
  obtain ⟨N', m'⟩ := seminorm_existence h'
  have h_self_of_nhds_2 : N' (y - v) ≤ 1 / 2 := sq_le_implies_le_seminorm_approximation_decomposition (by
    have := map_sub_le_add N (y - x) (v - x)
    rw [sub_sub_sub_cancel_right] at this
    refine (m'.sq _).trans_le ((m.swap_sum_components y _).trans (le_trans (b := (1 + 1 / 5) ^ 4 * (1 / 5) ^ 2) ?_ (by norm_num)))
    gcongr <;> linarith)
  have h_pred : ∀ w, ad D.L ℝ v *ᵥ w = 0 → ad D.L ℝ y *ᵥ w = 0 := fun w z => m'.z _ (by
    have a := m'.commutator_x (y - v) (ad D.L ℝ y *ᵥ w)
    rw [ad_subtractive_simultaneous_diagonalization_lie, sub_mulVec, twisted_discriminant v, def_delta_weighted_term, z, ad_zero_simultaneous_diagonalization_lie, zero_mulVec, mulVec_zero, add_zero, sub_zero, ad_antisymmetric_simultaneous_diagonalization_lie, map_neg_eq_map,
      (m'.pp _ (ad_y_in_range h' w)).1] at a
    nlinarith [apply_nonneg N' (ad D.L ℝ y *ᵥ w)])
  refine ⟨y, hy, by rw [e, e]; push_cast; nlinarith [apply_nonneg N (y - x)], fun z hz => ⟨fun o => ?_, fun o => o ▸ def_delta_weighted_term⟩, h_pred⟩
  obtain ⟨b, k, rfl⟩ := surjectivity_onto_X hz hy
  have t : left_mult_conjugation D.L y *ᵥ (real_to_complex D.L y b - y) = real_to_complex D.L y b - y := by
    rw [mulVec_sub, left_inverse_on_vector, left_mult_conjugation, add_mulVec, smul_mulVec, sq, ← mulVec_mulVec, h_pred _ o, mulVec_zero, smul_zero, add_zero,
      one_mulVec]
  have a := congrArg (left_mult_conjugation D.L y *ᵥ ·) (exponential_map_identity k)
  simp only [mulVec_sub _ _ (_ *ᵥ _), mulVec_smul, (left_mult_matrix_is_invertible h'.1).commutator_x, t, show left_mult_conjugation D.L y *ᵥ b = -b from k.1, left_inverse_on_vector, ad_negation_simultaneous_diagonalization_lie,
    neg_mulVec] at a
  linear_combination (norm := module) (2⁻¹ : ℝ) • a + (2⁻¹ : ℝ) • exponential_map_identity k)
end almost_complex_lattice_automorphic.separation_and_homogeneous_bound_structure
