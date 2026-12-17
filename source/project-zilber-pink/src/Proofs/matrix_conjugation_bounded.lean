import Proofs.adjugate_det_spectral

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.spectral_decomposition_core
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.transfer_structure_congruence

theorem property_C_monotone : boundedness_from_base := fun ap cl S to_onnf_abbrev la D ℓ _ y m s c => by
  classical
  obtain ⟨g1, g2, -⟩ := to_onnf_abbrev D ℓ y m
  obtain ⟨s', f⟩ := g2 _ (one_le_pow_2 (ℓ := ℓ) c)
  obtain ⟨𝒟, d1, d2⟩ := cl D.n (transpose_relation D.L ℤ).det
  choose! N n0 n1 using la D y m (s ∪ s')
  obtain ⟨B, hB⟩ := (d1.image fun p => ‖((N p.1 p.2 : ℚ_[ℓ]))⁻¹‖).bddAbove
  refine ⟨B, fun g a t x w => ?_⟩
  obtain ⟨L', J, j, e, A, A', α, i, k, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q⟩ := ap ℓ D g a
  obtain ⟨q, q_bracket_bound, j', κ, i'⟩ := d2 L' J j k
  have u := (isUnit_iff_isUnit_det _).1 a.1
  have valuation_prime_not_dvd := is_unit_mod_p_adic i.1
  obtain ⟨b, r⟩ := n1 _ _ j' (ℓ ^ e) (κ.1 * A) (A' * κ⁻¹.1) (int_vec_to_rat κ * α) (one_le_pow_2 e) ⟨(rank_mul_eq_left_of_isUnit_det _ _ valuation_prime_not_dvd).trans i'.1, rfl,
    fun z => by rw [mul_assoc, i.2.2.1, ← mul_assoc, i'.2.2.1, mulVec_mulVec, mul_assoc], fun z o => (congrArg (· ∈ _)
      ((mulVec_mulVec _ _ _).trans (congrArg (· *ᵥ z) (rat_det_mul _ _).symm))).mp (i'.2.2.2 _ (i.2.2.2 z o))⟩
    ((mul_integral_extension_automorphism_2 _ _).trans ((congrArg _ a1).trans (by rw [mul_smul_comm, Nat.cast_pow]; rfl)))
    ((mul_integral_extension_automorphism_2 _ _).trans ((congrArg (· * _) a2).trans (by
      rw [smul_mul_assoc, Nat.cast_pow, Matrix.mul_inv_rev, inv_eq_right_inv (A := int_vec_to_rat κ) (gl_int_to_matrix_R_inv κ).1]))) (fun σ o => by
    obtain ⟨v, v1, v2⟩ := f σ fun z w => o z (Finset.mem_union_right _ w)
    obtain ⟨h, h1, -⟩ := (g1 σ v v1).1
    refine ⟨v, v1, ?_⟩
    rw [← pow_mul, mul_assoc κ.1, mul_assoc κ.1, ← mul_assoc _ A', ← mul_zero κ.1, ← zero_mul κ⁻¹.1]
    refine approx_cong_mul congruent_mod_N_refl (approx_cong_mul (congruent_iff_valuation_diff.2 ?_) congruent_mod_N_refl)
    have := ((((a3.smul e).mul (t h ⟨σ, v, fun z w => o z (Finset.mem_union_left _ w), v1, h1⟩ (cauchy_unit_valuation h1 v2))).mul (a_le_t_minus_invR_times_J_with_Q.smul e)).mono
      (b := (e * 2 : ℕ)) (by omega)).add ((((valuation_of_integer_matrix A).mul (cauchy_error_valuation h1 (e * 2))).mul (valuation_of_integer_matrix A')).mono (by omega)).neg_2
    refine (congrArg (p_adic_valuation_bound_spectral_decomposition_core ℓ _) ?_).mp this
    rw [← smul_mul_assoc, ← mul_smul_comm]
    simp only [mul_assoc, nonsing_inv_mul_cancel_left _ _ u, Matrix.map_mul, Matrix.map_zero _ (map_zero _)]
    rw [show (ℓ : ℚ_[ℓ]) ^ (e : ℤ) • α.map Rat.cast = zeta_eval_triple ℓ A from (valuation_rational_scaling a1).symm,
      show (ℓ : ℚ_[ℓ]) ^ (e : ℤ) • α⁻¹.map Rat.cast = zeta_eval_triple ℓ A' from (valuation_rational_scaling a2).symm]
    noncomm_ring) x w
  have triangular_action_conditions : (N q.1 q.2 : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (n0 _ _ j').ne'
  have z : cast_vec_int_to_rat x = (N q.1 q.2 : ℚ)⁻¹ • α⁻¹ *ᵥ cast_vec_int_to_rat (κ⁻¹.1 *ᵥ b) := by
    rw [embedding_mul_vec, ← r, mulVec_smul, mulVec_smul, inv_smul_smul₀ triangular_action_conditions, mulVec_mulVec, mulVec_mulVec, mul_assoc, ← mul_assoc (map_int_to_rat _),
      show map_int_to_rat κ⁻¹.1 * int_vec_to_rat κ = 1 from (gl_int_to_matrix_R_inv κ).2, one_mul, nonsing_inv_mul _ valuation_prime_not_dvd, one_mulVec]
  rw [show (fun i => (x i : ℚ_[ℓ])) = (N q.1 q.2 : ℚ_[ℓ])⁻¹ • α⁻¹.map Rat.cast *ᵥ fun i => (((κ⁻¹.1 *ᵥ b) i : ℤ) : ℚ_[ℓ]) from
    funext fun i => by
      generalize κ⁻¹.1 *ᵥ b = b' at z
      simpa [cast_vec_int_to_rat, mulVec, dotProduct] using congrArg (Rat.cast : ℚ → ℚ_[ℓ]) (congrFun z i), mulVec_smul, mulVec_mulVec, norm_smul]
  exact (mul_le_of_le_one_right (norm_nonneg _) ((a_le_t_minus_invR_times_J_with_Q.fin_enum_to_poly_ring _).trans (by
    simpa using (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => Padic.norm_int_le_one _))).trans (hB ⟨q, q_bracket_bound, rfl⟩)

end almost_complex_lattice_automorphic.spectral_decomposition_core
