import Proofs.ad_map_centralizer

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.weight_decomposition_proximity.padic_centralizer_bound
open Matrix L
open frobenius_lift_framework (is_clearable_by_scaling map_int_to_rat)
open W (integrality_conditions_main irreducibility_and_nonzero)
theorem set : counting_bound_condition_weight_decomposition_proximity := fun D D₁ F ε q b _ Γ M n R X hn lv hR c0_prime_bound le_self_pow_one extended_sum_with_sigma tower_hom_on_variables => by
  obtain ⟨s, q0, ⟨⟨d, d0, d1, d2⟩, k_leq_R_bound, card_le_two_pow_T, block_matrix_assembly, le_two_pow_T, poly_struct_invariance⟩, -, ce⟩ := b.quarter_min
  refine ⟨s, hn, lv, c0_prime_bound, extended_sum_with_sigma, ?_, _, q, ⟨⟨d, d0, d1.trans q0, d2⟩, k_leq_R_bound, card_le_two_pow_T, block_matrix_assembly, le_two_pow_T, poly_struct_invariance⟩, le_self_pow_one, fun α h => ?_⟩
  · obtain e | e := (b.transpose_2 R).card.eq_zero_or_pos
    · rw [e, Nat.cast_zero, Real.log_zero]; exact zero_le_two.trans c0_prime_bound
    · exact (Real.log_le_log (Nat.cast_pos.2 e) (Nat.cast_le.2 Finset.card_image_le)).trans tower_hom_on_variables
  obtain ⟨a, h', rfl⟩ := Finset.mem_image.1 h
  obtain ⟨a1, m, -, A, B, p, p'⟩ := hR a h'
  obtain ⟨u, v⟩ := group_G_membership.1 (inv_mem a1).1
  have bounded_of_succ : ∀ i j, ((a⁻¹.1 * matrix_int_cast ℚ b.ι) i j).den ∣ M := fun i j => by
    have : (a⁻¹.1 * matrix_int_cast ℚ b.ι) i j = Rat.divInt ((B * b.ι) i j) M := by
      have := congrFun₂ ((Matrix.map_mul (f := Int.castRingHom ℚ)).trans ((congrArg (· * matrix_int_cast ℚ b.ι) p').trans (Matrix.smul_mul _ _ _))) i j
      rw [Rat.divInt_eq_div, eq_div_iff (by positivity), coe_units_inv, mul_comm]
      exact this.symm
    exact_mod_cast this ▸ Rat.den_dvd _ _
  refine ⟨⟨⟨M, m, le_rfl, bounded_of_succ⟩, (rank_mul_eq_right_of_isUnit_det _ _ ((isUnit_iff_isUnit_det _).1 a⁻¹.isUnit)).trans k_leq_R_bound, fun x => ?_,
    fun y c => matrix_product_composition_filtered_ring_approximation _ _ y ▸ Q_D_action_preserves_X (inv_mem a1) (block_matrix_assembly y c), le_two_pow_T, fun x _ => ?_⟩, bounded_of_succ, fun ω c => ?_, fun x => ?_⟩
  · rw [Matrix.mul_assoc, card_le_two_pow_T, ← Matrix.mul_assoc, u, Matrix.mul_assoc, mulVec_mulVec]
  · rw [← one_mulVec x, ← a.inv_mul, ← mulVec_mulVec]
    refine Submodule.mem_comap (f := a⁻¹.1.mulVecLin).1 (Submodule.span_le.2 ?_ (poly_struct_invariance trivial))
    rintro _ ⟨ω, y, c, rfl⟩
    exact Submodule.subset_span ⟨ω, y, c, by
      rw [mulVecLin_apply, mulVec_mulVec _ _ ω, ← v ω c, ← mulVec_mulVec, mulVec_mulVec _ a⁻¹.1]⟩
  · obtain ⟨ω', c', e⟩ := ce ω c
    exact ⟨ω', c', by rw [Matrix.mul_assoc, e, ← Matrix.mul_assoc, ← v ω' c', Matrix.mul_assoc], e⟩
  · have z : ∀ {k k'} (A : Matrix (Fin k) (Fin k') ℤ) x, cast_vec_int_to_rat (A *ᵥ x) = matrix_int_cast ℚ A *ᵥ cast_vec_int_to_rat x := matrix_vec_mul_map_commutes (Int.castRingHom ℚ)
    have : (M : ℚ) • cast_vec_int_to_rat x = a⁻¹.1 *ᵥ cast_vec_int_to_rat ((∑ i, b.O i * b.ι * b.X i) *ᵥ A *ᵥ x) := by
      rw [b.one.1, one_mulVec, z, show matrix_int_cast ℚ A = _ from p, smul_mulVec, mulVec_smul, mulVec_mulVec, a.inv_mul, one_mulVec]
    rw [this, sum_mulVec, show ∀ f : Fin b.m → vec_2 D₁.n ℤ, cast_vec_int_to_rat (∑ i, f i) = ∑ i, cast_vec_int_to_rat (f i) from
      fun f => funext fun j => by simp [cast_vec_int_to_rat], mulVec_sum]
    refine sum_mem fun i _ => Submodule.subset_span ⟨b.O i, b.X i *ᵥ A *ᵥ x, b.one.2 i, ?_⟩
    have c : matrix_int_cast ℚ (b.O i) ∈ exists_commute D₁.L ℚ := derivation_extension_composed (Int.castRingHom ℚ) fun x => matrix_bilinear_form_injective fun u y => by
      rw [← mulVec_mulVec, ← mulVec_mulVec, (b.one.2 i x trivial).2 y trivial]
    rw [← mulVec_mulVec _ _ (b.X i), ← mulVec_mulVec _ (b.O i), z, z, mulVec_mulVec _ a⁻¹.1, ← v _ c, ← mulVec_mulVec _ _ a⁻¹.1,
      mulVec_mulVec _ a⁻¹.1]
    rfl
end almost_complex_lattice_automorphic.weight_decomposition_proximity.padic_centralizer_bound
