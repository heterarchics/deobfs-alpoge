import Proofs.block_matrix_determinant
import Proofs.diophantine_approximation_bounds_5

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.T.H
open Matrix Complex matrix_quadratic_form_bounds
open matrix_quadratic_form_bounds.torus_fourier_theta_series hiding map_ofReal_formula over_morphism_component_properties cast_vec_int_to_rat
open conjecture_hypothesis_coercions (bounded_integral_element_conjecture_hypothesis_coercions)
open conjecture_hypothesis_coercions.P integer_matrix_properties
open Polynomial (aeval)
theorem height_bound_for_power (R k : ℕ) : bounded_integral_element_conjecture_hypothesis_coercions (k * R) ((R : ℂ) ^ k) := by simpa using int (B := k * R) (R ^ k) (by simpa using nat_pow_le_exp R k)
theorem exp_commutation_with_correction {x a : ℝ} {c : ℕ} (c0_prime_bound : 2 ≤ x) (h : a ≤ x ^ c) (E : ℕ) : a + E ≤ x ^ (c + E + 1) := by
  have x1 := one_le_two.trans c0_prime_bound
  have : (E : ℝ) ≤ x ^ E := le_trans (by exact_mod_cast Nat.lt_two_pow_self.le) (pow_le_pow_left₀ zero_le_two c0_prime_bound E)
  rw [pow_succ]
  nlinarith [pow_le_pow_right₀ x1 (Nat.le_add_right c E), pow_le_pow_right₀ x1 (Nat.le_add_left E c), one_le_pow₀ (n := c + E) x1]
theorem det_height_bound_from_spectrum {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (β : Matrix ι ι ℤ) {X : ℝ} (b : Matrix κ κ ℂ)
    (h : ∀ x ∈ spectrum ℂ (β.map (Int.cast : ℤ → ℂ)), x ≠ 0 ∧ ‖x‖ ≤ X) (hb : spectrum ℂ b ⊆ spectrum ℂ (β.map (Int.cast : ℤ → ℂ))) :
    b.det ≠ 0 ∧ bounded_integral_element_conjecture_hypothesis_coercions (Fintype.card κ * (X + Fintype.card ι)) b.det := by
  have m : ∀ x, x ∈ spectrum ℂ (β.map (Int.cast : ℤ → ℂ)) ↔ Polynomial.aeval x β.charpoly = 0 := fun x => by
    rw [mem_spectrum_iff_isRoot_charpoly, ← Polynomial.eval_map_algebraMap, ← charpoly_map]; rfl
  have k : ∀ x ∈ b.charpoly.roots, x ∈ spectrum ℂ (β.map (Int.cast : ℤ → ℂ)) := fun x hx =>
    hb (mem_spectrum_iff_isRoot_charpoly.2 (Polynomial.isRoot_of_mem_roots hx))
  rw [det_eq_prod_roots_charpoly, ← b.charpoly_natDegree_eq_dim, ← IsAlgClosed.card_roots_eq_natDegree]
  generalize b.charpoly.roots = s at k
  induction s using Multiset.induction_on with
  | empty => simpa using one_2
  | cons a s ih =>
    obtain ⟨i_two_ge_one, inv_gamma_mul_eq_one⟩ := ih fun x hx => k x (Multiset.mem_cons_of_mem hx)
    have preserves_mem := k a (Multiset.mem_cons_self _ _)
    rw [Multiset.prod_cons, Multiset.card_cons, Nat.cast_succ, add_one_mul, add_comm]
    have c0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
    obtain ⟨L, l1, -, choice_q_H_pi_bound⟩ := conjecture_hypothesis_coercions.zero_has_bounded_measure.factorization_exponent_stability_result (y := Fintype.card ι) (β.charpoly_monic.map (algebraMap ℤ ℂ)).ne_zero
      (fun i => by rw [Polynomial.coeff_map]; exact intCast_mem _ _) ((Polynomial.eval_map_algebraMap _ _).trans ((m a).1 preserves_mem)) (by
        rw [β.charpoly_monic.natDegree_map, charpoly_natDegree_eq_dim]; linarith [conjecture_hypothesis_coercions.le_exp_sub_one (Fintype.card ι)])
    exact ⟨mul_ne_zero (h a preserves_mem).1 i_two_ge_one, mul (.of_exists_and_bound ⟨⟨_, β.charpoly_monic, (m a).1 preserves_mem⟩, fun σ => (h (σ a) ((m _).2
      ((Polynomial.aeval_algHom_apply σ.toRingHom.toIntAlgHom a _).trans (by rw [(m a).1 preserves_mem, map_zero])))).2.trans (by
        linarith [conjecture_hypothesis_coercions.le_exp_sub_one (X + Fintype.card ι)])⟩ l1 choice_q_H_pi_bound (by
          linarith [conjecture_hypothesis_coercions.le_exp_sub_one (X + Fintype.card ι), (norm_nonneg a).trans (h a preserves_mem).2])) inv_gamma_mul_eq_one⟩
theorem lift_map_ring_equiv_compat : conjecture_hypothesis_coercions.quadratic_form_bound_under_symplectic_action_matrix_determinant_diophantine_approximation → diagonalization_of_integer_matrices → conjecture_hypothesis_coercions.def_conjecture_hypothesis_coercions_4 := fun coefficient_true_branch cf g => by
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
