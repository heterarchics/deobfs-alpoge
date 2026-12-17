import Proofs.symplectic_height_bounds
import Proofs.growth_bound_predicates_2
import Proofs.conjecture_ratios_lattice
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.Sc]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.T.H
open Matrix Complex matrix_quadratic_form_bounds
open matrix_quadratic_form_bounds.torus_fourier_theta_series hiding map_ofReal_formula over_morphism_component_properties cast_vec_int_to_rat
open conjecture_hypothesis_coercions (bounded_integral_element_conjecture_hypothesis_coercions)
open conjecture_hypothesis_coercions.P integer_matrix_properties
open Polynomial (aeval)
theorem implication_chain_T_H : conjecture_hypothesis_coercions.conjecture_symplectic_quadratic_forms → spectral_matrix_decomposition_property_matrix_determinant_diophantine_approximation → conjecture_hypothesis_coercions.hypothesis_dim20_bound := fun coefficient_true_branch cf g => by
  obtain ⟨c₀, r, height_zero_real, cf⟩ := cf (g + g)
  obtain ⟨M₀, m0, coefficient_true_branch⟩ := coefficient_true_branch (g * r)
  refine ⟨M₀, m0, fun M hM hd => ?_⟩
  obtain ⟨c₁, coefficient_true_branch⟩ := coefficient_true_branch M hM hd
  refine ⟨g * r + 1 + ((r + 2 + (3 * c₀ + 3 * (g + g) + 1)) * c₁ + 3) + (r * (g * (g + g)) + 2 + r) + 1,
    fun τ hτ τ' hτ' φ N B Λ hB ⟨phi_is_nonzero, ⟨q₀, q0, h_adjoint_rel, hq⟩, first_coord_increases, homogeneous_dynamical_system⟩ hΛ
    ⟨n0, s, s0, hs⟩ => ?_⟩
  let ε : Fin (g * r) ≃ Fin g × Fin r := finProdFinEquiv.symm
  obtain ⟨F, hF : omega_is_good F = _⟩ := clear hq
  obtain ⟨F', hF'⟩ : ∃ F', F' = -(J (Fin g) ℤ * Fᵀ * J (Fin g) ℤ) := ⟨_, rfl⟩
  try have h_eq_10 := fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.shift_le_x.eq hF'
  obtain ⟨h1, W, h2⟩ := symplectic_transpose_intertwining hτ.1 hτ'.1 (X := torus_fourier_theta_series.map_ofReal_formula F) (Λ := (q₀ : ℂ) • Λ) (by
    rw [← integral_map_commutes_with_reduction, hF, numerator_map_smul, Matrix.mul_smul, hΛ, Matrix.smul_mul, Rat.cast_natCast])
  rw [← Matrix.map_J _ (Int.castRingHom ℂ)] at h1
  replace h1 : torus_fourier_theta_series.map_ofReal_formula F' * extract_row_from_torus τ' = extract_row_from_torus τ * ((q₀ : ℂ) • Λ)ᵀ := by rw [hF', map_neg, map_mul, map_mul]; exact h1
  have sp : ∀ x ∈ spectrum ℂ ((F' * F).map (Int.cast : ℤ → ℂ)), x.im = 0 ∧ 0 < x.re ∧ x.re ≤ (N ^ 3 : ℕ) := fun x hx => by
    obtain ⟨-, i_two_ge_one, inv_gamma_mul_eq_one, -⟩ := (period_domain_axiom_holds_matrix_quadratic_form_bounds g).1 τ hτ
    obtain ⟨-, delta_x_expansion_sum, delta_eq_difference, -⟩ := (period_domain_axiom_holds_matrix_quadratic_form_bounds g).1 τ' hτ'
    have c1 : torus_fourier_theta_series.over_morphism_component_properties F * cast_to_complex τ = cast_to_complex τ' * torus_fourier_theta_series.over_morphism_component_properties F := by rw [← toR_map_int_cast, hF, toR_map_smul, smul_mul_assoc, mul_smul_comm, homogeneous_dynamical_system]
    have c2 : neg_j_times_tau τ * torus_fourier_theta_series.over_morphism_component_properties (F' * F) = (torus_fourier_theta_series.over_morphism_component_properties F)ᴴ * neg_j_times_tau τ' * torus_fourier_theta_series.over_morphism_component_properties F := by
      rw [neg_j_times_tau, neg_j_times_tau, ← eq_neg_of_add_eq_zero_left i_two_ge_one, ← eq_neg_of_add_eq_zero_left delta_x_expansion_sum, conjTranspose_eq_transpose_of_trivial,
        ← mul_assoc, ← transpose_mul, ← c1, transpose_mul, hF', map_mul, map_neg, map_mul, map_mul, scalar_extension_of_symplectic_form, int_to_real_matrix_transpose]
      simp only [mul_assoc, neg_mul, mul_neg, ← mul_assoc (J (Fin g) ℝ) (J _ _), J_squared, neg_neg, one_mul]
    have f_i_nonzero : (torus_fourier_theta_series.over_morphism_component_properties F).det ≠ 0 := by
      rw [← toR_map_int_cast, hF, toR_map_smul, det_smul, show (toR φ).det = φ.det from ((Rat.castHom ℝ).map_det φ).symm]
      simp [phi_is_nonzero, q0.ne']
    obtain ⟨matrix_right_inverse, matrix_left_inverse, unit_shift_lemma⟩ := spec inv_gamma_mul_eq_one (c2 ▸ delta_eq_difference.conjTranspose_mul_mul_same (mulVec_injective_iff_isUnit.2
      ((isUnit_iff_isUnit_det _).2 f_i_nonzero.isUnit))) x (by convert hx using 2; exact ofReal_conj_compatibility _)
    refine ⟨matrix_right_inverse, matrix_left_inverse, unit_shift_lemma.trans ?_⟩
    have : (omega_is_good (F' * F)).trace = q₀ ^ 2 * transformed_trace_formula φ := by
      rw [hF', neg_mul, ← neg_one_smul ℤ, int_to_rat_smul, int_to_rat_mul, int_to_rat_mul, int_to_rat_mul, intEmbed_transpose, intEmbed_symplectic_form, hF, transformed_trace_formula]
      simp
      ring
    rw [← toR_map_int_cast, gaussian_sum_period_domain.T.toR_preserves_trace, this]
    have : (q₀ : ℚ) ^ 2 * transformed_trace_formula φ ≤ N ^ 2 * N := (mul_le_mul_of_nonneg_left first_coord_increases (by positivity)).trans (by gcongr)
    exact_mod_cast this
  have snoc_extend : ∀ x ∈ spectrum ℂ ((F' * F).map (Int.cast : ℤ → ℂ)), x ≠ 0 ∧ ‖x‖ ≤ (N ^ 3 : ℕ) := fun x hx => by
    obtain ⟨matrix_right_inverse, matrix_left_inverse, unit_shift_lemma⟩ := sp x hx
    exact ⟨fun h => by simp [h] at matrix_left_inverse, by rwa [← abs_re_eq_norm.2 matrix_right_inverse, abs_of_pos matrix_left_inverse]⟩
  obtain ⟨d1, -, d2⟩ := det_nonzero_integral_bounded_by_spectrum _ _ snoc_extend subset_rfl
  obtain ⟨e1, e2⟩ := det_height_bound_from_spectrum _ (((q₀ : ℂ) • Λ)ᵀ * W) snoc_extend fun x hx => by
    obtain ⟨v, v0, boolean_component_weight⟩ := span_covers_top.1 hx
    refine span_covers_top.2 ⟨extract_row_from_torus τ *ᵥ v, fun h => v0 (funext fun i => by simpa [extract_row_from_torus] using congrFun h (.inr i)), ?_⟩
    change torus_fourier_theta_series.map_ofReal_formula (F' * F) *ᵥ _ = _
    rw [mulVec_mulVec, map_mul, Matrix.mul_assoc, h2, ← Matrix.mul_assoc, h1, Matrix.mul_assoc, ← mulVec_mulVec, boolean_component_weight, mulVec_smul]
  replace d2 := d2 (RingEquiv.refl ℂ)
  rw [← Int.cast_det, det_mul] at d1 d2
  have d3 : F'.det.natAbs ≤ (N ^ 3) ^ (g + g) := by
    refine (Int.natAbs_le_of_dvd_ne_zero (dvd_mul_right _ F.det) (by exact_mod_cast d1)).trans ?_
    rw [RingEquiv.refl_apply, Complex.norm_intCast, ← Int.cast_abs, ← Nat.cast_natAbs, Fintype.card_sum, Fintype.card_fin] at d2
    exact_mod_cast d2
  have d0 : F'.det ≠ 0 := fun h => d1 (by simp [h])
  let ρ := reindexAlgEquiv ℤ ℤ (finSumFinEquiv (m := g) (n := g))
  obtain ⟨T, q, hq, qc, t1, -, t2⟩ := cf (ρ (F' * F)) (N ^ 3) fun x hx =>
    sp x (AlgHom.spectrum_apply_subset (reindexAlgEquiv ℂ ℂ (finSumFinEquiv (m := g) (n := g))) _ hx)
  obtain ⟨α, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q⟩ := index_type_constructor ε F F' hF' d0 h1 h2 e1 T hq t1 (by
    ext1 k l
    have := congrFun (congrFun t2 k) l
    rw [map_apply, Polynomial.aeval_algHom_apply, diagonal_apply] at this
    refine ρ.injective (this.trans ?_)
    rw [diagonal_apply]
    split_ifs
    exacts [(map_nsmul _ _ _).symm, (map_zero _).symm])
  obtain ⟨i₀, hi⟩ := Function.ne_iff.1 n0
  have dg : ∀ σ ∈ symm_implies g, ∀ i : separating_model_data g M, rational_theta_series M (evaluate_group_homomorphism_at_point ε ℂ σ) (fun j => i (exp_decay_factor ε j).1) = rational_theta_series M σ i ^ r := fun σ h i => by
    rw [tau_product_decomposition ε h, ← Fin.prod_const]
    exact Finset.prod_congr rfl fun k _ => congrArg _ (funext fun j => by simp [definable_x])
  obtain ⟨-, t, t0, ht⟩ := (coefficient_true_branch _ (tau_membership_and_trace_preservation ε hτ).1 (r * B) _ (by positivity) (Nat.mul_pos hq (Int.natAbs_pos.2 d0))
    ⟨Function.ne_iff.2 ⟨_, (dg τ hτ i₀).trans_ne (pow_ne_zero r hi)⟩, s ^ r, pow_ne_zero r s0, fun c => by
      simpa [tau_product_decomposition ε hτ, Finset.prod_mul_distrib] using
        height_prod_le Finset.univ _ (fun _ => B) fun k _ => hs (definable_x (exp_decay_factor ε) c k)⟩).2 α a1 a2
  rw [a3] at ht
  generalize ((map_ofReal_formula α).toBlocks₂₁ * evaluate_group_homomorphism_at_point ε ℂ τ + (map_ofReal_formula α).toBlocks₂₂).det = Δ at a_le_t_minus_invR_times_J_with_Q ht
  rw [det_transpose, det_smul, Fintype.card_fin] at a_le_t_minus_invR_times_J_with_Q
  have triangular_action_conditions : (0 : ℝ) ≤ N := N.cast_nonneg
  have c0_prime_bound : 2 ≤ B + N + 2 := by linarith
  have x1 := one_le_two.trans c0_prime_bound
  have h_zero_set_cover : (N : ℝ) ^ 3 + 2 ≤ (B + N + 2) ^ 3 := le_trans (by nlinarith [sq_nonneg (N : ℝ)])
    (pow_le_pow_left₀ (by positivity) (show (N : ℝ) + 2 ≤ B + N + 2 by linarith) 3)
  have extract_witness_from_existential_bounded_field_degree_framework : (g * r : ℕ) * (N ^ 3 : ℕ) + (r * B + (q * F'.det.natAbs : ℕ) + 2) ^ c₁ ≤
      (B + N + 2) ^ (g * r + 1 + ((r + 2 + (3 * c₀ + 3 * (g + g) + 1)) * c₁ + 3)) := by
    have integer_matrix_one : ((q * F'.det.natAbs : ℕ) : ℝ) ≤ (B + N + 2) ^ (3 * c₀ + 3 * (g + g) + 1) := by
      refine le_trans (by exact_mod_cast Nat.mul_le_mul qc d3) (le_trans (b := (B + N + 2) ^ (3 * c₀ + 3 * (g + g))) ?_
        (pow_le_pow_right₀ x1 (Nat.le_succ _))) (b := ((N : ℝ) ^ 3 + 2) ^ c₀ * (N ^ 3) ^ (g + g))
      rw [pow_add _ (3 * c₀), pow_mul, pow_mul]
      gcongr
      linarith
    have total_scale := le_self_pow₀ x1 (n := 3 * c₀ + 3 * (g + g) + 1) (by omega)
    have power_p_minus_one_in_closure : r * B + (q * F'.det.natAbs : ℕ) + 2 ≤ (B + N + 2) ^ (r + 2 + (3 * c₀ + 3 * (g + g) + 1)) := by
      refine le_trans ?_ (poly_eval_comp _ _ c0_prime_bound)
      rw [Nat.cast_add, Nat.cast_two]
      nlinarith [mul_le_mul_of_nonneg_left (show B ≤ _ from le_trans (by linarith) total_scale) (r.cast_nonneg (α := ℝ))]
    have four_vector_interleave := (pow_le_pow_left₀ (by positivity) power_p_minus_one_in_closure c₁).trans ((pow_mul _ _ _).ge.trans (pow_le_pow_right₀ x1 (Nat.le_add_right _ 3)))
    have convexity_bound := h_zero_set_cover.trans (pow_le_pow_right₀ x1 (Nat.le_add_left 3 ((r + 2 + (3 * c₀ + 3 * (g + g) + 1)) * c₁)))
    refine le_trans ?_ (poly_eval_comp _ _ c0_prime_bound)
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, Nat.cast_pow]
    exact add_le_add (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)) four_vector_interleave
  obtain ⟨s', hs'⟩ := IsAlgClosed.exists_pow_nat_eq (t * Δ * q₀ ^ (g * r)) height_zero_real
  have delta_ne_zero : Δ ≠ 0 := fun h => pow_ne_zero r e1 (by rw [← a_le_t_minus_invR_times_J_with_Q, h]; simp)
  refine ⟨Function.ne_iff.2 ⟨.inl i₀, pow_ne_zero 2 hi⟩, s', fun h => ?_, fun i => mono (support_power_descends (B := (g * r : ℕ) * (N ^ 3 : ℕ) + (r * (g * (g + g)) : ℕ) +
    (2 : ℕ) + (r * B + (q * F'.det.natAbs : ℕ) + 2) ^ c₁) height_zero_real (by positivity) ?_) (le_of_eq_of_le (by push_cast; ring) (exp_commutation_with_correction c0_prime_bound extract_witness_from_existential_bounded_field_degree_framework _))⟩
  · rw [h, zero_pow height_zero_real.ne'] at hs'
    exact absurd hs'.symm (by simp [t0, delta_ne_zero, q0.ne'])
  rw [mul_pow, hs']
  obtain i | i := i
  · convert mul (mono (B' := (g * r : ℕ) * (N ^ 3 : ℕ) + (r * (g * (g + g)) : ℕ) + (2 : ℕ))
      (height_bound_for_power q₀ (g * r)) ?_) (ht (.inr fun j => i (exp_decay_factor ε j).1)) using 1
    · rw [Sum.elim_inl, Sum.elim_inr, dg τ hτ]
      ring
    · exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left (by
        exact_mod_cast h_adjoint_rel.trans (Nat.le_self_pow three_ne_zero N)) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  · convert mul (support_power_descends (B := (g * r : ℕ) * (N ^ 3 : ℕ) + (r * (g * (g + g)) : ℕ)) two_pos (by positivity)
      (a_le_t_minus_invR_times_J_with_Q.symm ▸ mono (pow e2 r) ?_))
      (ht (.inl fun j => i (exp_decay_factor ε j).1)) using 1
    · rw [Sum.elim_inl, Sum.elim_inr, dg τ' hτ']
      ring
    · simp only [Fintype.card_sum, Fintype.card_fin]
      exact le_of_eq (by push_cast; ring)
end almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.T.H
