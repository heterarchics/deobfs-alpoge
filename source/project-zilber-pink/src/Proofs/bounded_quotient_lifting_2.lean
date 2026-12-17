import Proofs.integral_matrix_lattice
import Proofs.growth_bound_predicates_2
import Proofs.bounded_quotient_lifting
import Proofs.centralizer_involution
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.Sc]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.descent_approximation_framework.integral_lattice_transfer
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.galois_descent_framework.adjoint_action_invariant_subspace almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.A almost_complex_lattice_automorphic.descent_approximation_framework.transfer_data_structure_weight_decomposition_proximity
open W (commutant_of_lie_element over_morphism_component_properties integrality_conditions_main irreducibility_and_nonzero theta_functoriality denominators_bounded_by)
variable {D D' : data_bundle_almost_complex_lattice_automorphic} {p : Matrix (Fin D.n) (Fin D'.n) ℚ} {N X M : ℕ} {e : sq_matrix D.n ℝ}
theorem bounded_quotient_lifting_property_instance : bounded_quotient_lifting_property_descent_approximation_framework := fun n => ⟨5, fun D D' p N _ s s' b k' => by
  obtain ⟨q, q0, q_bracket_bound, hq⟩ := integer_matrix_iff_scalar_multiple.1 b.1
  choose P eisenstein_e2 using fun i j => Subring.mem_bot.1 (hq i j)
  have d0 : ∀ D : data_bundle_almost_complex_lattice_automorphic, (transpose_relation D.L ℤ).det ≠ 0 := fun D z => M_nonsingular (R := ℚ) D.mem (((Int.castRingHom ℚ).map_det (transpose_relation D.L ℤ)).symm.trans (by rw [z, map_zero]))
  obtain ⟨d, finset_product_norm_ratio⟩ : ∃ d, d = (transpose_relation D.L ℤ).det * (transpose_relation D'.L ℤ).det * q ^ 2 := ⟨_, rfl⟩
  try have h_eq_10 := fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.shift_le_x.eq finset_product_norm_ratio
  refine ⟨3 * d.natAbs, mul_pos three_pos (Int.natAbs_pos.2 (finset_product_norm_ratio ▸ mul_ne_zero (mul_ne_zero (d0 D) (d0 D')) (by positivity))), ?_, fun M => ?_⟩
  · have a : ∀ x : ℤ, |x| ≤ N → x.natAbs ≤ N + 2 := fun x h => by rw [Int.abs_eq_natAbs] at h; omega
    rw [finset_product_norm_ratio, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast, show (N + 2) ^ 5 = (N + 2) * ((N + 2) * (N + 2) * (N + 2) ^ 2) by ring]
    exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul (Nat.mul_le_mul (a _ b.2.2.2.2.1) (a _ k')) (Nat.pow_le_pow_left (by omega) 2))
  have map_int_poly_to_rat : ∀ {n} (A B : sq_matrix n ℤ), transfer_structure_congruence.map_int_to_rat (A * B) = transfer_structure_congruence.map_int_to_rat A * transfer_structure_congruence.map_int_to_rat B := fun A B => Matrix.map_mul (f := Int.castRingHom ℚ)
  have q_bracket_bound : ∀ {n}, transfer_structure_congruence.map_int_to_rat (1 : sq_matrix n ℤ) = 1 := map_one (Int.castRingHom ℚ).mapMatrix
  have az : ∀ {n} (t : ℤ) (A : sq_matrix n ℤ), transfer_structure_congruence.map_int_to_rat (1 + t • A) = 1 + t • transfer_structure_congruence.map_int_to_rat A := fun t A =>
    (map_add (Int.castRingHom ℚ).mapMatrix _ _).trans (by rw [map_one, map_zsmul]; rfl)
  have A : ∀ γ' ∈ D'.tag_of (M * (3 * d.natAbs)), ∃ G, congruent_mod_n (3 * M) G 1 ∧ transfer_structure_congruence.map_int_to_rat G * p = p * map_int_to_rat γ' ∧ ∀ ω ∈ commutant_of_lie_element D, ω * transfer_structure_congruence.map_int_to_rat G = transfer_structure_congruence.map_int_to_rat G * ω := fun γ' h => by
    choose Z z using (((field_property_instance D' _).1 γ').1 h).2
    have e : map_int_to_rat γ' = 1 + ((M * (3 * d.natAbs) : ℕ) : ℤ) • transfer_structure_congruence.map_int_to_rat (of Z) :=
      (congrArg transfer_structure_congruence.map_int_to_rat (eq_add_of_sub_eq' (Matrix.ext z))).trans (az _ _)
    by_cases M0 : M * (3 * d.natAbs) = 0
    · exact ⟨1, transfer_structure_congruence.congruent_mod_N_refl, by simp [e, M0], by simp⟩
    obtain ⟨_, c⟩ := centralizer_extension s' (s := transfer_structure_congruence.map_int_to_rat (of Z)) fun ω w => (transfer_structure_congruence.lift_factorization_existence (Nat.pos_of_ne_zero M0)).1 (by
      have := commutation_divisibility ((dvd_mul_right 3 _).mul_left M) h ω w
      rwa [e, mul_add, add_mul, mul_one, one_mul, add_right_inj, mul_smul_comm, smul_mul_assoc, natCast_zsmul, natCast_zsmul,
        ← Nat.cast_smul_eq_nsmul ℚ, ← Nat.cast_smul_eq_nsmul ℚ] at this)
    obtain ⟨T, t1, t2, -⟩ := c D p N N b
    obtain ⟨B, eB⟩ := den s s' b (P := of P) (q := q) (Matrix.ext fun i j => by
      simpa [map_to_real_x] using congrArg (Rat.cast : ℚ → ℝ) (eisenstein_e2 i j)) t1 t2
    have g : transfer_structure_congruence.map_int_to_rat (1 + (3 * M * d.sign : ℤ) • B) = 1 + ((M * (3 * d.natAbs) : ℕ) : ℤ) • T := by
      rw [az, eB, ← finset_product_norm_ratio, smul_smul, mul_assoc, Int.sign_mul_self_eq_natAbs, mul_comm 3, mul_assoc, Nat.cast_mul, Nat.cast_mul]
      rfl
    exact ⟨1 + (3 * M * d.sign : ℤ) • B, fun i j => ⟨d.sign * B i j, by simp [mul_assoc, -zsmul_eq_mul]⟩, by
      rw [g, e, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, t1, Matrix.one_mul, Matrix.mul_one],
      fun ω w => by rw [g, mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, t2 ω w]⟩
  intro γ' h
  obtain ⟨G, g1, g2, eta2_over_eta3_cubed⟩ := A γ' h
  obtain ⟨G', -, f2, l_fixes_vector_c⟩ := A _ (inv_mem h)
  have property_N := (((field_property_instance D' _).1 γ').1 h).1
  have gamma_in_level3_implies := Matrix.map_injective (m := Fin D.n) (n := Fin D.n) (f := (Int.cast : ℤ → ℚ)) Int.cast_injective
  have i : G * G' = 1 := gamma_in_level3_implies ((map_int_poly_to_rat ..).trans ((is_lift_unique b (fun ω w => by rw [← mul_assoc, eta2_over_eta3_cubed ω w, mul_assoc, l_fixes_vector_c ω w, mul_assoc]) (by simp) (by
    rw [Matrix.mul_assoc, f2, ← Matrix.mul_assoc, g2, Matrix.mul_assoc, show map_int_to_rat γ' * map_int_to_rat γ'⁻¹ = 1 from (gl_int_to_matrix_R_inv γ').1, Matrix.mul_one,
      Matrix.one_mul])).trans q_bracket_bound.symm))
  let γ : gl_int D.n := ⟨G, G', i, mul_eq_one_comm.1 i⟩
  have hm : L.parabolic_automorphism_structure D.L (transfer_structure_congruence.map_int_to_rat G) := gen b (P := LinearMap.eqLocus (LinearMap.mulLeft ℚ (transfer_structure_congruence.map_int_to_rat G) ∘ₗ ad_linear_map_simultaneous_diagonalization_lie D.L ℚ)
      (LinearMap.mulRight ℚ (transfer_structure_congruence.map_int_to_rat G) ∘ₗ ad_linear_map_simultaneous_diagonalization_lie D.L ℚ ∘ₗ (transfer_structure_congruence.map_int_to_rat G).mulVecLin)) fun ω w x => by
    change transfer_structure_congruence.map_int_to_rat G * ad D.L ℚ _ = ad D.L ℚ (transfer_structure_congruence.map_int_to_rat G *ᵥ _) * transfer_structure_congruence.map_int_to_rat G
    rw [mulVec_mulVec _ _ ω, ← eta2_over_eta3_cubed ω w, ← mulVec_mulVec, (e_is w).ad, (e_is w).ad, ← mul_assoc, ← eta2_over_eta3_cubed ω w, mul_assoc, mul_assoc, mulVec_mulVec, g2, ← mulVec_mulVec]
    refine congrArg _ (is_lift_unique b (fun ω w => by rw [← mul_assoc, eta2_over_eta3_cubed ω w, mul_assoc, w, mul_assoc])
      (fun ω w => by rw [← mul_assoc, w, mul_assoc, eta2_over_eta3_cubed ω w, mul_assoc]) ?_)
    rw [Matrix.mul_assoc, ← b.2.2.1, ← Matrix.mul_assoc, g2, Matrix.mul_assoc, show map_int_to_rat γ' * _ = _ from ad_int_equivariance property_N x, Matrix.mul_assoc, g2,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, b.2.2.1]
    rfl
  have hz : L.parabolic_automorphism_structure D.L G := fun x => gamma_in_level3_implies ((map_int_poly_to_rat ..).trans (Eq.trans (by
    rw [show transfer_structure_congruence.map_int_to_rat (ad D.L ℤ x) = ad D.L ℚ (cast_vec_int_to_rat x) from transfer_structure_congruence.map_matrix_adjoint_commutes D.L (Int.castRingHom ℚ) x, hm, ← transfer_structure_congruence.embedding_mul_vec]
    exact congrArg (· * _) (transfer_structure_congruence.map_matrix_adjoint_commutes D.L (Int.castRingHom ℚ) _).symm) (map_int_poly_to_rat ..).symm))
  have y0_in_domain_X : D'.y₀ ∈ D'.X := mem_connectedComponentIn D'.mem
  have mv : ∀ (g : gl_int D.n) (g' : gl_int D'.n), L.parabolic_automorphism_structure D.L g.1 → map_int_to_rat g * p = p * map_int_to_rat g' → g' ∈ D'.tag_of (M * (3 * d.natAbs)) → multiplicative_action_instance g '' D.X ⊆ D.X := fun g g' a e m => by
    have r : ∀ {n} (g : gl_int n), map_to_real_x (map_int_to_rat g) = gl_int_to_matrix_R ℝ g := fun g => Matrix.ext fun _ _ => Rat.cast_intCast _
    have u : multiplicative_action_instance g (integrality_conditions_main p D'.y₀) = integrality_conditions_main p (multiplicative_action_instance g' D'.y₀) := (mulVec_mulVec ..).trans (Eq.trans (congrArg (· *ᵥ _) (show gl_int_to_matrix_R ℝ g * map_to_real_x p = map_to_real_x p * gl_int_to_matrix_R ℝ g' by
      simpa only [rat_det_mul, r] using congrArg map_to_real_x e)) (mulVec_mulVec ..).symm)
    refine ((isPreconnected_connectedComponentIn.image (gl_int_to_matrix_R ℝ g *ᵥ ·) (by fun_prop)).subset_connectedComponentIn
      ⟨_, b.2.2.2.1 _ y0_in_domain_X, u⟩ (Set.forall_mem_image.2 fun _ c => L.parabolic_automorphism_structure.special_mu_set (fun x => ?_) (gl_int_to_matrix_R_inv g).1 (X_mem_domain_of_L c))).trans_eq
        (connectedComponentIn_eq (b.2.2.2.1 _ ((((field_property_instance D' _).1 g').1 m).1.2.le ⟨_, y0_in_domain_X, rfl⟩))).symm
    rw [ad_eq_linear_map, ad_eq_linear_map, pi_eq_sum_univ' x]
    simp only [map_sum, map_smul, mulVec_sum, mulVec_smul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
    refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
    have := congrArg transfer_structure_congruence.modular_matrix_reduction.int_to_real_matrix_map (a (Pi.single i 1))
    rw [map_mul, map_mul, transfer_structure_congruence.modular_matrix_reduction.ad_cast_compat, transfer_structure_congruence.modular_matrix_reduction.ad_cast_compat, transfer_structure_congruence.modular_matrix_reduction.mul_integral_extension_automorphism_2, show int_to_rat_coe (cast_vec_int_to_rat (Pi.single i 1)) = Pi.single i 1 from
      funext fun k => by simp [int_to_rat_coe, cast_vec_int_to_rat, Pi.single_apply, apply_ite (Rat.cast : ℚ → ℝ)]] at this
    exact this
  exact ⟨γ, Subgroup.subset_closure ⟨⟨hz, (mv γ γ' hz g2 h).antisymm (by
    conv_lhs => rw [← gl_rep_one D.X, ← mul_inv_cancel γ, action_composition_group_action_height_bounds_2]
    exact Set.image_mono (mv γ⁻¹ _ (hz.action_preserves_membership i) f2 (inv_mem h)))⟩, g1⟩, g2⟩⟩
end almost_complex_lattice_automorphic.descent_approximation_framework.integral_lattice_transfer
