import Proofs.tripotent_eigenspace_det
import Proofs.adjugate_matrix_idempotent
import Proofs.pp_radical_adjoint_eigenvalues

set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
namespace almost_complex_lattice_automorphic.L
open Matrix Complex Finset
variable {n : ℕ} {L : structure_alt_jac n} {y u v w : Fin n → ℝ}

theorem commutator_product_eq_image (e : ad L ℝ u *ᵥ v = w) : ad L ℂ (unit_conjugate u) * ad L ℂ (unit_conjugate v) - ad L ℂ (unit_conjugate v) * ad L ℂ (unit_conjugate u) = ad L ℂ (unit_conjugate w) := by
  rw [← ad_antisymmetry_lie_algebra_adjoint_properties, ← e, mat_vec_mul_commutes_real_embedding, ad_complex_lifts_real u]
theorem commutator_product_eq_neg_image (e : ad L ℝ u *ᵥ v = -w) : ad L ℂ (unit_conjugate u) * ad L ℂ (unit_conjugate v) - ad L ℂ (unit_conjugate v) * ad L ℂ (unit_conjugate u) = -ad L ℂ (unit_conjugate w) := by
  rw [commutator_product_eq_image e, ← ad_negation_simultaneous_diagonalization_lie]; exact congrArg _ (funext fun _ => ofReal_neg _)
theorem commutator_zero_implies_commute (e : ad L ℝ u *ᵥ v = 0) : Commute (ad L ℂ (unit_conjugate u)) (ad L ℂ (unit_conjugate v)) := sub_eq_zero.1 ((commutator_product_eq_image e).trans ad_zero_simultaneous_diagonalization_lie)
theorem triple_commutator_trace_zero (h : y ∈ special_mu_set L) (a b : Fin n → ℂ) : (ad L ℂ a * (ad L ℂ a * ad L ℂ b)).trace = 0 := by
  have i := (M_nonsingular (R := ℂ) h).isUnit
  have e : (ad L ℂ a * (ad L ℂ a * ad L ℂ b))ᵀ * transpose_relation L ℂ = -(transpose_relation L ℂ * (ad L ℂ b * ad L ℂ a * ad L ℂ a)) := by
    rw [transpose_mul, transpose_mul]
    linear_combination (norm := noncomm_ring) (ad L ℂ b)ᵀ * (ad L ℂ a)ᵀ * ad_antisymmetry_simultaneous_diagonalization_lie a - (ad L ℂ b)ᵀ * ad_antisymmetry_simultaneous_diagonalization_lie a * ad L ℂ a +
      ad_antisymmetry_simultaneous_diagonalization_lie b * ad L ℂ a * ad L ℂ a
  have := congrArg (fun M => (M * (transpose_relation L ℂ)⁻¹).trace) e
  simp only [mul_nonsing_inv_cancel_right _ _ i, trace_transpose, neg_mul, trace_neg] at this
  rw [trace_mul_comm _ (transpose_relation L ℂ)⁻¹, nonsing_inv_mul_cancel_left _ _ i, mul_assoc, trace_mul_comm (ad L ℂ b), mul_assoc] at this
  exact CharZero.eq_neg_self_iff.1 this
theorem hermitian_conjugate_anti_commute {X Y K : Matrix (Fin n) (Fin n) ℂ} (e : Yᴴ * K = -(K * X)) : (truncated_expansion Y)ᴴ * K = K * truncated_expansion (-X) := by
  simp only [truncated_expansion, pow_two, conjTranspose_add, conjTranspose_one, conjTranspose_smul, conjTranspose_mul, star_inv₀, star_ofNat]
  linear_combination (norm := (simp only [p_plus, p_minus, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module)) e + (2 : ℂ)⁻¹ • (Yᴴ * e - e * X)
theorem adjoint_anti_commute_with_form (u : Fin n → ℝ) : (ad L ℂ (unit_conjugate u))ᴴ * transpose_relation L ℂ = -(transpose_relation L ℂ * ad L ℂ (unit_conjugate u)) := by
  rw [← ad_transpose_anti_commute, ad_complex_lifts_real]
  exact congrArg (· * _) (Matrix.ext fun _ _ => conj_ofReal _)

theorem lie_tower_existence_property : Lie.m_def_14 := by
  rintro n L y h b - s t c ⟨f1, f2, l_fixes_vector_c, -⟩ B hB
  simp only [Lie.commutator_x] at l_fixes_vector_c
  have pair_element : ∀ a, ad L ℝ y *ᵥ ad L ℝ y *ᵥ c a = -c a := fun a => anti_commutation_iff.1 (pp_radical_membership_iff_commuting_power_condition.1 (f2 a).2.2.1)
  have matrix_conjugate : ∀ a b, a ≠ b → ad L ℝ (c a) *ᵥ ad L ℝ y *ᵥ c b = 0 := fun a b d => by
    rw [ad_antisymmetric_simultaneous_diagonalization_lie y, mulVec_neg, (l_fixes_vector_c a b d).2, neg_zero]
  have delta_eq_difference : ∀ a b, a ≠ b → ad L ℝ (ad L ℝ y *ᵥ c a) *ᵥ ad L ℝ y *ᵥ c b = 0 := fun a b d => by
    have := twisted_discriminant (L := L) y (c a) (ad L ℝ y *ᵥ c b)
    rwa [matrix_conjugate a b d, pair_element, mulVec_neg, (l_fixes_vector_c a b d).1, mulVec_zero, neg_zero, add_zero, eq_comm] at this
  have derivation_vanishes_on_k0 : ∀ a, ad L ℝ (ad L ℝ (c a) *ᵥ ad L ℝ y *ᵥ c a) *ᵥ c a = -(ad L ℝ y *ᵥ c a) := fun a => by
    rw [ad_antisymmetric_simultaneous_diagonalization_lie, ad_antisymmetric_simultaneous_diagonalization_lie y, mulVec_neg, mulVec_neg, mulVec_mulVec, mulVec_mulVec, ← pow_three', (f2 a).2.2.2]
  have mul_decompose_succ : ∀ a, ad L ℝ (ad L ℝ (c a) *ᵥ ad L ℝ y *ᵥ c a) *ᵥ ad L ℝ y *ᵥ c a = c a := fun a => by
    rw [twisted_discriminant, derivation_vanishes_on_k0, ad_antisymmetric_simultaneous_diagonalization_lie _ y, twisted_discriminant y (c a), ad_self_zero, mulVec_neg, pair_element, mulVec_neg, ad_self_zero]
    simp [ad_zero_simultaneous_diagonalization_lie]
  have tr : ∀ a, (ad L ℂ (unit_conjugate y) * ad L ℂ (unit_conjugate (ad L ℝ (c a) *ᵥ ad L ℝ y *ᵥ c a))).trace = (c a ⬝ᵥ transpose_relation L ℝ *ᵥ c a : ℝ) := fun a => by
    have matrix_right_inverse := ad_skew_orthogonality (L := L) (c a) y (ad L ℝ y *ᵥ c a)
    rw [ad_antisymmetric_simultaneous_diagonalization_lie (c a) y, neg_dotProduct, neg_inj, ad_skew_orthogonality, pair_element, mulVec_neg, dotProduct_neg, neg_neg, ad_trace_bilinear_form y] at matrix_right_inverse
    rw [matrix_right_inverse]
    generalize ad L ℝ (c a) *ᵥ ad L ℝ y *ᵥ c a = k
    simp [ad_complex_lifts_real, trace, mul_apply]
  have g := (automorphic_forms_lie_algebra.compact_range_matrix_bounds.inner_product_of_Z_up hB).isUnit
  obtain ⟨k, matrix_right_inverse, matrix_left_inverse⟩ := determinant_product_formula_for_exponential_products (H := adjoin_matrix L (unit_conjugate y)) (X := fun a => ad L ℂ (unit_conjugate (c a)) - I • ad L ℂ (unit_conjugate (ad L ℝ y *ᵥ c a)))
    (Y := fun a => ad L ℂ (unit_conjugate (c a)) + I • ad L ℂ (unit_conjugate (ad L ℝ y *ᵥ c a)))
    (h := fun a => (2 * I) • ad L ℂ (unit_conjugate (ad L ℝ (c a) *ᵥ ad L ℝ y *ᵥ c a))) (real_vector_in_range h)
    ((automorphic_forms_lie_algebra.compact_range_matrix_bounds.equals_gram_projection hB).symm.trans (by rw [p_minus, square_of_exponential_eq_neg_adjugate_sq, adjoin_matrix, ad_complex_lifts_real, pow_two]; rfl))
    (by rw [Matrix.mul_assoc, nonsing_inv_mul _ g])
    (fun a => eigenspace_membership_characterization.2 (by
      rw [adjoin_matrix]
      linear_combination (norm := (simp only [p_plus, p_minus, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module))
        I • commutator_product_eq_image (L := L) (u := y) (v := c a) rfl - (I * I) • commutator_product_eq_neg_image (pair_element a) + I_mul_I • ad L ℂ (unit_conjugate (c a))))
    (fun a => eigenspace_membership_characterization.2 (by
      rw [adjoin_matrix]
      linear_combination (norm := (simp only [p_plus, p_minus, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module))
        -(I • commutator_product_eq_image (L := L) (u := y) (v := c a) rfl) - (I * I) • commutator_product_eq_neg_image (pair_element a) + I_mul_I • ad L ℂ (unit_conjugate (c a))))
    (fun a => by
      constructor
      · linear_combination (norm := (simp only [p_plus, p_minus, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module))
          (2 * I) • commutator_product_eq_image (L := L) (u := c a) (v := ad L ℝ y *ᵥ c a) rfl
      · linear_combination (norm := (simp only [p_plus, p_minus, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module))
          (2 * I) • commutator_product_eq_neg_image (derivation_vanishes_on_k0 a) + (2 * I * I) • commutator_product_eq_image (mul_decompose_succ a) + (2 * I_mul_I) • ad L ℂ (unit_conjugate (c a)))
    fun a b d => by
      have q_bracket_bound := commutator_zero_implies_commute (l_fixes_vector_c a b d).1
      have pm_identity := (commutator_zero_implies_commute (matrix_conjugate a b d)).smul_right I
      have ev_negation_identity := (commutator_zero_implies_commute (matrix_conjugate b a d.symm)).symm.smul_left I
      have four_arg_typed_product := ((commutator_zero_implies_commute (delta_eq_difference a b d)).smul_left I).smul_right I
      exact ⟨(q_bracket_bound.sub_left ev_negation_identity).sub_right (pm_identity.sub_left four_arg_typed_product), (q_bracket_bound.add_left ev_negation_identity).add_right (pm_identity.add_left four_arg_typed_product),
        (q_bracket_bound.sub_left ev_negation_identity).add_right (pm_identity.sub_left four_arg_typed_product)⟩
  have unit_shift_lemma : ∀ a, c a ⬝ᵥ transpose_relation L ℝ *ᵥ c a = k a := fun a => ofReal_injective (by
    rw [ofReal_natCast, ← matrix_right_inverse, ← tr]
    simp only [p_minus, adjoin_matrix, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, trace_smul, trace_sub, triple_commutator_trace_zero h, smul_eq_mul]
    linear_combination (ad L ℂ (unit_conjugate y) * ad L ℂ (unit_conjugate (ad L ℝ (c a) *ᵥ ad L ℝ y *ᵥ c a))).trace * I_mul_I)
  have cs : ∀ f : Fin s → Fin n → ℝ, ∑ a, (t a : ℂ) • ad L ℂ (unit_conjugate (f a)) = ad L ℂ (unit_conjugate (∑ a, t a • f a)) := fun f => by
    simp only [← ad_smul_linear_bilinear_symplectic_bounds, ← ad_finset_sum]
    exact congrArg _ (funext fun i => by simp [unit_conjugate])
  replace matrix_left_inverse := matrix_left_inverse (fun a => t a) univ
  simp only [smul_sub, smul_add, sum_sub_distrib, sum_add_distrib, smul_comm _ I, ← smul_sum, cs, ← mulVec_smul,
    ← mulVec_sum, ← f1] at matrix_left_inverse
  have e : Lie.nat_mul_exp_sub_one_le L (Lie.evaluated_family_in_kernel L y b) = truncated_expansion (ad L ℂ (unit_conjugate b) + I • ad L ℂ (unit_conjugate (ad L ℝ y *ᵥ b))) := by
    rw [← ad_smul_linear_bilinear_symplectic_bounds, ← ad_additive_adjoint_structure_constants]; rfl
  simp only [unit_shift_lemma, Real.rpow_natCast]
  push_cast
  rw [e, ← matrix_left_inverse, mul_comm, ← det_mul, conjTranspose_mul, Matrix.mul_assoc (of B)ᴴ (truncated_expansion _)ᴴ,
    hermitian_conjugate_anti_commute (X := ad L ℂ (unit_conjugate b) - I • ad L ℂ (unit_conjugate (ad L ℝ y *ᵥ b))) (by
      rw [conjTranspose_add, conjTranspose_smul, add_mul, smul_mul_assoc, adjoint_anti_commute_with_form, adjoint_anti_commute_with_form, mul_sub, mul_smul_comm, star_def, conj_I]
      module), Matrix.mul_assoc (_ * _)⁻¹, Matrix.mul_assoc (_ * _)⁻¹, mul_nonsing_inv_cancel_left _ _ g]
  simp only [Matrix.mul_assoc]

end almost_complex_lattice_automorphic.L
