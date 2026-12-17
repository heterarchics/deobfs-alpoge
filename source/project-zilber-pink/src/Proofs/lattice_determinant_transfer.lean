import Proofs.cone_pullback_descent
import Proofs.integral_matrix_lattice

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.descent_approximation_framework.integral_lattice_transfer
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.galois_descent_framework.adjoint_action_invariant_subspace almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.A almost_complex_lattice_automorphic.descent_approximation_framework.transfer_data_structure_weight_decomposition_proximity
open W (commutant_of_lie_element over_morphism_component_properties integrality_conditions_main irreducibility_and_nonzero theta_functoriality denominators_bounded_by)
theorem lattice_determinant_transfer (D D' : data_bundle_almost_complex_lattice_automorphic) (p : Matrix (Fin D.n) (Fin D'.n) ℚ) (N : ℕ) (s : irreducibility_and_nonzero D) (s' : irreducibility_and_nonzero D') (b : theta_functoriality D' D p N N)
    (k' : |(transpose_relation D'.L ℤ).det| ≤ N) :
    ∃ q, 0 < q ∧ q ≤ (N + 2) ^ 5 ∧ ∀ M, ∀ γ' ∈ D'.tag_of (M * q), ∃ γ ∈ D.tag_of (3 * M), map_int_to_rat γ * p = p * map_int_to_rat γ' := by
  obtain ⟨q, q0, q_bracket_bound, hq⟩ := integer_matrix_iff_scalar_multiple.1 b.1
  choose P eisenstein_e2 using fun i j => Subring.mem_bot.1 (hq i j)
  have d0 : ∀ D : data_bundle_almost_complex_lattice_automorphic, (transpose_relation D.L ℤ).det ≠ 0 := fun D z => M_nonsingular (R := ℚ) D.mem (((Int.castRingHom ℚ).map_det (transpose_relation D.L ℤ)).symm.trans (by rw [z, map_zero]))
  obtain ⟨d, finset_product_norm_ratio⟩ : ∃ d, d = (transpose_relation D.L ℤ).det * (transpose_relation D'.L ℤ).det * q ^ 2 := ⟨_, rfl⟩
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
    obtain ⟨_, c⟩ := ext s' (s := transfer_structure_congruence.map_int_to_rat (of Z)) fun ω w => (transfer_structure_congruence.lift_factorization_existence (Nat.pos_of_ne_zero M0)).1 (by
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
    exact Set.image_mono (mv γ⁻¹ _ (hz.action_preserves_membership i) f2 (inv_mem h)))⟩, g1⟩, g2⟩
end almost_complex_lattice_automorphic.descent_approximation_framework.integral_lattice_transfer
namespace almost_complex_lattice_automorphic.descent_approximation_framework.cone_pullback_descent
open Matrix Complex almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.A
open W (height_growth_structure irreducibility_and_nonzero theta_functoriality integrality_conditions_main embedding_data_automorphic_transfer_framework Int)
open matrix_entrywise_analytic_complex_structure_analytic_matrices (image_density_property integer_cast_bound_at_level main_arithmetic_geometry_results)
open matrix_entrywise_analytic_complex_structure_analytic_matrices.P (zero_mem_V)
open N (is_good_transform is_fixed_point_condition)
open Z.ultraproduct_germs_and_hyperfilter (congruence_element_maps_to_group map_ofReal_preserves map_ofReal_preserves_action)
theorem transfer_function_existence (cn : image_density_property) (k : domain_regular_axiom) (property_downward : joint_property_prop) (red : self_referential_property) (twist_map : F.axiom_finite_level_set) (h_algebra_closure_prop : matrix_entrywise_analytic_complex_structure_analytic_matrices.algebra_closure_property) (bp : matrix_entrywise_analytic_complex_structure_analytic_matrices.existence_of_spanning_family_with_growth_bound) (sl : matrix_entrywise_analytic_complex_structure_analytic_matrices.slice_decomposition_height_growth_analytic) (block_embed : matrix_entrywise_analytic_complex_structure_analytic_matrices.assignment_family)
    (fg : commuting_set_cardinality_bound) (lifting_ring_hom_adic_complete : bounded_denominator_condition_descent_approximation_framework) (D H : data_bundle_almost_complex_lattice_automorphic) (φ : Matrix (Fin D.n) (Fin H.n) ℚ) (N X : ℕ) (s : irreducibility_and_nonzero D) (s' : irreducibility_and_nonzero H) (b : theta_functoriality H D φ N X) :
    ∃ j : vec_2 H.n ℝ → ℂ, (∀ y ∈ H.X, j y ≠ 0) ∧ (∀ M w f, 3 ∣ M → D.symplectic_change_of_basis M w f → ∀ γ ∈ D.tag_of M, ∀ M', ∀ γ' ∈ H.tag_of M',
      map_int_to_rat γ * φ = φ * map_int_to_rat γ' → ∀ y ∈ H.X, j (multiplicative_action_instance γ' y) ^ w * f (map_to_real_x φ *ᵥ multiplicative_action_instance γ' y) =
        H.twisted_determinant (integer_cast_bound_at_level H γ') y ^ (D.n / H.n * w) * (j y ^ w * f (map_to_real_x φ *ᵥ y))) ∧ (∀ M M' w f, 3 ∣ M → (∀ γ' ∈ H.tag_of M', ∃ γ ∈ D.tag_of M, map_int_to_rat γ * φ = φ * map_int_to_rat γ') →
      D.symplectic_change_of_basis M w f → H.symplectic_change_of_basis M' (D.n / H.n * w) fun y => j y ^ w * f (integrality_conditions_main φ y)) ∧ ∀ M w r (z : vec_2 D.n ℝ → Fin r → ℂ) Δ M' k f,
        embedding_data_automorphic_transfer_framework D M w z Δ → 0 < M' → H.symplectic_change_of_basis M' (D.n / H.n * w * k) f → Int H.X Set.univ k f fun y => j y ^ w • z (integrality_conditions_main φ y) := by
  obtain ⟨h, e0, -⟩ := scaled_factorization s' s b
  obtain ⟨u, u1, ⟨-, auxiliary_structure_parametric_polynomial_construction_3, wronskian_growth_bound, double_submodule_via_product⟩, triple_product_of_t_minus_one_is_zero⟩ := index_type_constructor s' s b cn k property_downward
  generalize D.n / H.n = e at *
  have lm : ∀ {M M' γ}, M ∣ M' → γ ∈ D.tag_of M' → γ ∈ D.tag_of M := fun d => by
    apply Subgroup.closure_mono fun γ h => ?_
    exact ⟨h.1, fun i j => (Int.natCast_dvd_natCast.2 d).trans (h.2 i j)⟩
  have law : ∀ M w f, 3 ∣ M → D.symplectic_change_of_basis M w f → ∀ γ ∈ D.tag_of M, ∀ M', ∀ γ' ∈ H.tag_of M', map_int_to_rat γ * φ = φ * map_int_to_rat γ' → ∀ y ∈ H.X,
      u (multiplicative_action_instance γ' y) ^ w * f (map_to_real_x φ *ᵥ multiplicative_action_instance γ' y) = H.twisted_determinant (integer_cast_bound_at_level H γ') y ^ (e * w) * (u y ^ w * f (map_to_real_x φ *ᵥ y)) := fun M w f d a γ g M' γ' g' t y m => by
    obtain ⟨p, r⟩ := (triple_product_of_t_minus_one_is_zero y m).2.1 γ (lm d g) γ' (((field_property_instance H M').1 _).1 g').1 t
    rw [← p, a.2 γ g (map_to_real_x φ *ᵥ y) (b.2.2.2.1 y m), pow_mul, ← mul_assoc, ← mul_assoc, ← mul_pow, ← mul_pow, ← r]; rfl
  have theta_specialization : ∀ M M' w f, 3 ∣ M → (∀ γ' ∈ H.tag_of M', ∃ γ ∈ D.tag_of M, map_int_to_rat γ * φ = φ * map_int_to_rat γ') → D.symplectic_change_of_basis M w f →
      H.symplectic_change_of_basis M' (e * w) fun y => u y ^ w * f (integrality_conditions_main φ y) := fun M M' w f d l a => ⟨matrix_entrywise_analytic_complex_structure_analytic_matrices.P.membership_preserved_on_X ((matrix_entrywise_analytic_complex_structure_analytic_matrices.P.symplectic_family_condition H).mul_mem (pow_mem u1 w)
        (h.tempered_analytic_functions k a.1)) fun y _ => by simp [integrality_conditions_main, map_to_real_x], fun γ' g' y m => let ⟨γ, g, t⟩ := l γ' g'; law M w f d a γ g M' γ' g' t y m⟩
  refine ⟨u, fun y m => (triple_product_of_t_minus_one_is_zero y m).1, law, theta_specialization, fun M w r z Δ M' k f E M0 F => ?_⟩
  obtain ⟨-, good_point_struct, block_matrix_type, w_is_grade_zero, -⟩ := E.pos
  obtain ⟨c, lifting_ring_hom_adic_complete⟩ := lifting_ring_hom_adic_complete D.n
  obtain ⟨q, q0, -, lifting_ring_hom_adic_complete⟩ := lifting_ring_hom_adic_complete D H φ (N + X + (transpose_relation H.L ℤ).det.natAbs) le_rfl s s' ⟨transfer_data_structure_weight_decomposition_proximity.denominator_bound_monotone b.1 (by omega), b.2.1, b.2.2.1,
    b.2.2.2.1, b.2.2.2.2.1.trans (by omega), b.2.2.2.2.2⟩ (by rw [Int.abs_eq_natAbs]; omega)
  refine (fg H _ _ (e * w) _ _ s' (modular_forms_units_bounds.compatible_structure_canonical_family (mul_pos good_point_struct q0) (block_matrix_type.mul_right q)) (mul_pos e0 w_is_grade_zero) (fun i => filtered_ring_approximation.equivariant_function_characterization_filtered_ring_approximation.2 (theta_specialization M _ w _ block_matrix_type
    (fun γ' g => (lifting_ring_hom_adic_complete M γ' g).imp fun _ p => ⟨lm (dvd_mul_left _ _) p.1, p.2⟩) (E.theta_specialization i))) fun k f F => ?_).2 _ _ k f
      (modular_forms_units_bounds.compatible_structure_canonical_family (mul_pos three_pos M0) (dvd_mul_right _ _)) (filtered_ring_approximation.equivariant_function_characterization_filtered_ring_approximation.2 (smoothness_elimination_density.K.bound_monotone_in_modulus F (dvd_mul_left _ _)))
  obtain ⟨K, K0, hK⟩ := analytic_subset s' b.2.1 b.2.2.1
  obtain ⟨n, ws⟩ := equivalence_of_members s' s b
  obtain ⟨𝒞, f1, f2, l_fixes_vector_c⟩ := matrix_entrywise_analytic_complex_structure_analytic_matrices.Y.finite_chart_cover_existence red twist_map cn h_algebra_closure_prop bp D (M * K) _ _ (mul_pos good_point_struct K0) n
  rw [ws] at f2 l_fixes_vector_c
  have key : ∀ a ∈ 𝒞, ∃ C : ℝ, ∀ y ∈ H.X, map_to_real_x φ *ᵥ y ∈ a.set → ‖f y‖ ≤ C * ‖u y ^ w • z (map_to_real_x φ *ᵥ y)‖ ^ k := fun a ha => by
    obtain ⟨a1, a2, k₀, G, kappa_injective, h_main_conjunction, ε, ε0, G2⟩ := l_fixes_vector_c a ha
    obtain ⟨a', ζ, p⟩ := pull s' s b sl a a2
    have c1 : IsCompact ((map_to_real_x φ).mulVec ⁻¹' a.K) := (LinearMap.isClosedEmbedding_of_injective (f := (map_to_real_x φ).mulVecLin)
      (LinearMap.ker_eq_bot.2 h.inj)).isCompact_preimage a.annihilator_is_zero.1
    have c2 : (map_to_real_x φ).mulVec ⁻¹' a.K ⊆ H.X := fun x m => let ⟨y, t, r⟩ := a1 m; h.inj r ▸ t
    obtain ⟨η, eta_pos, O, -, is_special_vector_id, -, linear_map_algebraic_identities⟩ := block_embed H 3 a' _ three_pos c1 c2
    obtain ⟨Θ, t1, t2, -⟩ := linear_map_algebraic_identities _ f F
    obtain ⟨T, hT⟩ := ((isCompact_closedBall 0 1).prod (c1.image_of_continuousOn (((arc_relation_property_instance H).1 _ zero_mem_V).1.mono
      c2))).exists_bound_of_continuousOn (t1.continuousOn.mono (Set.prod_mono (Metric.closedBall_subset_ball
        (Real.one_lt_exp_iff.2 (by positivity))) is_special_vector_id))
    obtain ⟨R, hR⟩ := c1.isBounded.exists_norm_le
    obtain ⟨C, hC⟩ := bounded_ratio_by_degree_k (E.int _ k₀ _ (mul_pos good_point_struct K0) (smoothness_elimination_density.K.power_of_bounded_function_q_submodule_and_formal_series h_main_conjunction w))
    refine ⟨|T| * ((|auxiliary_structure_parametric_polynomial_construction_3| * (1 + |R|) ^ wronskian_growth_bound) ^ w * (1 + |C| / ε ^ w)) ^ k, fun y m ⟨t, t0, x, x1, tr⟩ => ?_⟩
    obtain ⟨x, c0_prime_bound, rfl⟩ := a1 x1
    have i0 : ∀ j, 0 ≤ (I * t j).im := fun j => by simpa using t0 j
    obtain ⟨p1, p2⟩ := p fun j => I * t j
    have group_action_jet_inverse_transfer := (trace_scaling_relation s' s b m).1 (p1 ▸ tr :)
    have bound_iterated := G2 _ x1 _ _ i0 tr
    have k_leq_R_bound := congrArg norm ((div_eq_iff (triple_product_of_t_minus_one_is_zero x c0_prime_bound).1).2 ((triple_product_of_t_minus_one_is_zero x c0_prime_bound).2.2 a a' _ _ y p1 (p2 i0) group_action_jet_inverse_transfer))
    have card_le_two_pow_T : ‖(u x)⁻¹‖ ≤ |auxiliary_structure_parametric_polynomial_construction_3| * (1 + |R|) ^ wronskian_growth_bound := (double_submodule_via_product x c0_prime_bound).trans (by
      gcongr
      exacts [le_abs_self _, (hR x x1).trans (le_abs_self R)])
    have block_matrix_assembly := hC _ tr.1
    rw [← t2 x c0_prime_bound (is_special_vector_id ⟨x, x1, rfl⟩) _ y (fun j => (neg_lt_zero.2 eta_pos).trans_le (p2 i0 j)) group_action_jet_inverse_transfer, norm_mul, pow_mul, pow_mul, norm_pow,
      norm_pow, ← k_leq_R_bound, div_eq_mul_inv, norm_mul, norm_mul, mul_assoc |T|, ← mul_pow, norm_smul, norm_pow]
    have eisenstein_lambert_series := norm_nonneg (D.twisted_determinant (D.e2 (a.cone_vector fun j => I * t j)) (map_to_real_x φ *ᵥ x))
    generalize ‖D.twisted_determinant _ _‖ = J at bound_iterated eisenstein_lambert_series ⊢
    have le_two_pow_T : J ^ w ≤ (1 + |C| / ε ^ w) * ‖z (map_to_real_x φ *ᵥ y)‖ := le_of_pow_le_pow_left₀ kappa_injective.ne' (by positivity) (by
      rw [mul_pow, pow_right_comm]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right ((le_add_of_nonneg_left zero_le_one).trans (le_self_pow₀
        (le_add_of_nonneg_right (by positivity)) kappa_injective.ne')) (by positivity))
      rw [div_mul_eq_mul_div, le_div_iff₀' (by positivity), ← mul_pow]
      exact (pow_le_pow_left₀ (by positivity) bound_iterated w).trans ((norm_pow _ _).ge.trans (block_matrix_assembly.trans (by gcongr; exact le_abs_self C))))
    refine mul_le_mul ((hT _ ⟨mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => ?_), x, x1, rfl⟩).trans
      (le_abs_self T)) (pow_le_pow_left₀ (by positivity) ?_ k) (by positivity) (abs_nonneg T)
    · dsimp only
      rw [matrix_quadratic_form_bounds.ex, norm_exp, Real.exp_le_one_iff, show (2 * (3 : ℕ) : ℂ) = (6 : ℝ) by norm_num]
      simpa using mul_nonneg Real.two_pi_pos.le (div_nonneg (p2 i0 j) (by norm_num : (0 : ℝ) ≤ 6))
    · rw [mul_pow, mul_pow]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left le_two_pow_T (by positivity)) (pow_le_pow_left₀ (norm_nonneg _) card_le_two_pow_T w) (by positivity)
        (by positivity)).trans_eq (by ring)
  choose! C hC using key
  obtain ⟨B, hB⟩ := (f1.image C).bddAbove
  refine ⟨B, fun y m => ?_⟩
  obtain ⟨γ, g, st, a, ha, t⟩ := f2 _ ⟨y, m, rfl⟩
  obtain ⟨γ', g', l⟩ := hK γ (lm (dvd_mul_left _ _) g) st
  have i := (((field_property_instance H 3).1 _).1 g').1
  have := (hC a ha _ (matrix_entrywise_analytic_complex_structure_analytic_matrices.Y.action_preserves_set_analytic_inverse_branch i m) (((triple_product_of_t_minus_one_is_zero y m).2.1 γ (lm (block_matrix_type.mul_right K) g) γ' i l).1 ▸ t)).trans
    (mul_le_mul_of_nonneg_right (hB ⟨a, ha, rfl⟩) (by positivity))
  rw [F.2 γ' g' y m, show u _ ^ w • z _ = H.twisted_determinant (integer_cast_bound_at_level H γ') y ^ (e * w) • u y ^ w • z (map_to_real_x φ *ᵥ y) from funext fun j =>
    law M w _ block_matrix_type (E.theta_specialization j) γ (lm (dvd_mul_right _ _) g) 3 γ' g' l y m, norm_smul, mul_pow, mul_left_comm, norm_mul, pow_mul,
    norm_pow] at this
  exact le_of_mul_le_mul_left this (pow_pos (norm_pos_iff.2 (pow_ne_zero _ (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.vector_x cn i m).1)) k)
end almost_complex_lattice_automorphic.descent_approximation_framework.cone_pullback_descent
