import Proofs.cubic_matrix_eigenvectors
import Proofs.matrix_entry_bounds
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices.G
open Matrix Complex Filter Topology Metric
open almost_complex_lattice_automorphic.L NormedSpace
theorem uniformly_expressible_family.mul {D : data_bundle_almost_complex_lattice_automorphic} {g g' : sq_matrix D.n ℝ} (h : uniformly_expressible_family D g) (h' : uniformly_expressible_family D g') : uniformly_expressible_family D (g * g') :=
  ⟨⟨by rw [det_mul]; exact h.1.1.mul h'.1.1, parabolic_automorphism_structure.mul h.1.2 h'.1.2⟩, fun y hy => mulVec_mulVec y g g' ▸ h.2 _ (h'.2 y hy)⟩
theorem uniformly_expressible_family.c {D : data_bundle_almost_complex_lattice_automorphic} {g : sq_matrix D.n ℝ} (h : uniformly_expressible_family D g) : N.is_good_transform D (g.map ofRealHom) :=
  ⟨(ofRealHom.map_det g) ▸ h.1.1.map ofRealHom, of_real_implies_complex h.1.2⟩
theorem phi_galois_inverse {n : ℕ} {g g' : sq_matrix n ℝ} (e : g * g' = 1) : g.map ofRealHom * g'.map ofRealHom = 1 := by
  rw [← Matrix.map_mul, e, Matrix.map_one _ (map_zero _) (map_one _)]
theorem commutation_with_adjoint_action {n : ℕ} {L : structure_alt_jac n} {G : sq_matrix n ℂ} (h : parabolic_automorphism_structure L G) (s : ℂ) (v : vec_2 n ℂ) :
    G * linear_map_lift s (ad L ℂ v) = linear_map_lift s (ad L ℂ (G *ᵥ v)) * G := by
  simp only [linear_map_lift, sq, mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc, mul_add, add_mul, ← mul_assoc, h v]
  rw [mul_assoc _ G, h v, mul_assoc]
theorem uniformly_expressible_family.p_adic_norm_formula (cone : image_density_property) {D : data_bundle_almost_complex_lattice_automorphic} {p : sq_matrix D.n ℝ} (h : uniformly_expressible_family D p) : inner_product_of_Z_up D (p *ᵥ D.y₀) * ‖D.twisted_determinant (p.map ofRealHom) D.y₀‖ ^ 2 =
    inner_product_of_Z_up D D.y₀ ∧ ∀ g, D.twisted_determinant (g * p.map ofRealHom) D.y₀ = D.twisted_determinant g (p *ᵥ D.y₀) * D.twisted_determinant (p.map ofRealHom) D.y₀ := by
  have ho : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  obtain ⟨-, h1, h2⟩ := (cone D).1 _ (uniformly_expressible_family.c h) _ ho _ (((cone D).2.1 p h).2 _ ho)
  rw [show (p.map ofRealHom).map star = p.map ofRealHom from Matrix.ext fun _ _ => conj_ofReal _,
    nonsing_inv_mul_cancel_right _ _ (uniformly_expressible_family.c h).1] at h2
  exact ⟨h2, h1⟩

theorem mem_open_map_mul (hc : Lie.main_structural_properties) (coe : Lie.coefficient_integral_formula) (aut : N.structural_axioms) (cone : image_density_property) (D : data_bundle_almost_complex_lattice_automorphic) (b : D.cone_data_approximation_admissibility) (x h : vec_2 D.n ℝ)
    (hP : special_direction_structure b x h) : ∃ (g : sq_matrix D.n ℂ) (N d : ℕ) (W : Matrix (Fin d) (Fin N → Fin D.n) ℤ) (g₁ : sq_matrix D.n ℝ), d ≠ 0 ∧
      Function.Injective (W.map (Int.castRingHom ℂ)).vecMul ∧ (∀ z, D.filter_add_step D.y₀ * g * D.e2 (b.cone_vector z) = D.filter_add_step D.y₀ * g) ∧
      (∀ γ γ' : gl_int D.n, W * t_pow_r_eq (Fin N) γ.1 = W * t_pow_r_eq (Fin N) γ'.1 → D.twisted_determinant (g * integer_cast_bound_at_level D γ) = D.twisted_determinant (g * integer_cast_bound_at_level D γ')) ∧
      ∀ y ∈ D.X, ∀ γ, preserves_structure D.L D.y₀ γ → ∃ (σ : ℝ) (p k q : sq_matrix D.n ℝ) (R : Matrix (Fin d) (Fin d) ℂ), 0 < σ ∧ uniformly_expressible_family D p ∧
        uniformly_expressible_family D k ∧ uniformly_expressible_family D q ∧ k *ᵥ D.y₀ = D.y₀ ∧ q *ᵥ D.y₀ = y ∧ R.det ^ 2 = 1 ∧
        (W * t_pow_r_eq (Fin N) γ.1).map (Int.castRingHom ℝ) = σ • (W.map (Int.castRingHom ℝ) * t_pow_r_eq (Fin N) (g₁ * p * q⁻¹)) ∧
        (W * t_pow_r_eq (Fin N) γ.1).map (Int.castRingHom ℂ) =
          (σ : ℂ) • (R * (W.map (Int.castRingHom ℝ) * t_pow_r_eq (Fin N) (g₁ * k * q⁻¹)).map ofRealHom) ∧
        ‖D.twisted_determinant (g * integer_cast_bound_at_level D γ) y‖ ^ 2 * inner_product_of_Z_up D (p *ᵥ D.y₀) = σ ^ 2 * inner_product_of_Z_up D y := by
  have ho : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  have hx : x ∈ special_mu_set D.L := connectedComponentIn_subset _ _ hP.mem.1
  have t : principal_element_conditions D.L x h := ⟨hx, by
    obtain ⟨v, rfl⟩ := hP.mem.2
    rw [mulVecLin_apply, mulVec_mulVec, left_mult_anticommutes_ad_left hx.1, neg_mulVec], hP.three_way_shifted_sum, hP.scale_factor⟩
  have hX := (coe D x hP.mem.1).1
  have exp_nilpotent_intertiner : ∀ x ∈ special_mu_set D.L, ∀ y ∈ affine_set D.L x, ∃ Y, left_mult_conjugation D.L x *ᵥ Y = -Y ∧ y = exp (ad D.L ℝ Y) *ᵥ x := fun x hx y hy => by
    obtain ⟨Y, h1, -, h2⟩ := (hc _ D.L x hx).2.2.2.2.2.1 y hy
    have h3 : (1 + ad D.L ℝ x ^ 2) *ᵥ Y = 0 := h1
    rw [add_mulVec, one_mulVec] at h3
    refine ⟨Y, ?_, h2⟩
    rw [left_mult_conjugation, add_mulVec, one_mulVec, smul_mulVec]
    linear_combination (norm := module) (2 : ℝ) • h3
  obtain ⟨g₀, g₁, height_zero_real, r1, h_upper_unipotent_apply, e0⟩ : ∃ g₀ g₁, uniformly_expressible_family D g₀ ∧ uniformly_expressible_family D g₁ ∧ g₀ * g₁ = 1 ∧ g₀ *ᵥ x = D.y₀ := by
    obtain ⟨Y, -, h1⟩ := exp_nilpotent_intertiner x hx _ (hX ▸ ho)
    exact ⟨_, _, exp_ad_preserves_data_structure D Y, exp_ad_preserves_data_structure D (-Y), by rw [ad_negation_simultaneous_diagonalization_lie, exp_delta_mul_exp_neg_delta], h1.symm⟩
  have frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant := mul_eq_one_comm.1 h_upper_unipotent_apply
  have e1 : g₁ *ᵥ D.y₀ = x := by rw [← e0, mulVec_mulVec, frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant, one_mulVec]
  obtain ⟨η, degree_triple, n1, h_bound_123, z_j_not_in_T⟩ := uniform_bound_product_norm aut D t
  have exp_decay_factor := e2_product_one D degree_triple
  have ee' := mul_eq_one_comm.1 exp_decay_factor
  have hp : parabolic_automorphism_structure D.L (D.e2 η) := ((aut D).1 η degree_triple).2
  obtain ⟨T, hT⟩ : ∃ T, T = D.e2 η *ᵥ unit_conjugate x := ⟨_, rfl⟩
  rw [← hT] at z_j_not_in_T
  have c_k_in_T : ad D.L ℂ T ^ 3 = -ad D.L ℂ T := by
    rw [hT, hp.ad_linear_expansion exp_decay_factor, ← neg_mul, ← mul_neg, ← ad_left_cubed_is_neg_self hx]
    simp only [pow_three, mul_assoc, ← mul_assoc (D.e2 (-η)) (D.e2 η), ee', one_mul]
  have hE : D.filter_add_step D.y₀ * D.filter_add_step D.y₀ = D.filter_add_step D.y₀ := eigenvector_action_on_W I_sq (cubic_inverse_candidate_two_sided (ad_left_cubed_is_neg_self D.mem) I_sq).2
  obtain ⟨N, A, B, hBA, hAB, differentiability_of_matrix_determinant⟩ := idempotent_matrix_determinant_factorization _ hE
  obtain ⟨G, hG⟩ : ∃ G : sq_matrix D.n ℂ, G = g₀.map ofRealHom * D.e2 (-η) := ⟨_, rfl⟩
  have gb_result : D.e2 η * g₁.map ofRealHom * G = 1 := by rw [hG, mul_assoc, ← mul_assoc _ _ (D.e2 _), phi_galois_inverse frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant, one_mul, exp_decay_factor]
  have all_evals_vanish : G * linear_map_lift I (ad D.L ℂ T) = D.filter_add_step D.y₀ * G := by
    rw [hG, commutation_with_adjoint_action ((of_real_implies_complex height_zero_real.1.2).mul (hp.action_preserves_membership exp_decay_factor)), ← mulVec_mulVec, hT, mulVec_mulVec (unit_conjugate x), ee', one_mulVec,
      show g₀.map ofRealHom *ᵥ unit_conjugate x = _ from (mat_vec_mul_commutes_real_embedding _ _).symm, e0]
    rfl
  have a1 : D.e2 η * g₁.map ofRealHom * B * (A * G) = linear_map_lift I (ad D.L ℂ T) := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc B, hBA, ← all_evals_vanish, ← mul_assoc, gb_result, one_mul]
  have a2 : A * G * linear_map_lift I (ad D.L ℂ T) = A * G := by
    rw [Matrix.mul_assoc, all_evals_vanish, ← hBA, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hAB, Matrix.one_mul]
  have h_twisted_det_eq : ∀ m y, D.twisted_determinant (G * m) y = (minor_determinant_lie_algebra_matrix_bounds (A * G) ᵥ* t_pow_r_eq (Fin N) m ᵥ* t_pow_r_eq (Fin N) (D.e2 (D.co D.y₀ y) * B)) id := fun m y => by
    rw [minor_determinant_constant_kronecker_product, minor_determinant_constant_kronecker_product, data_bundle_almost_complex_lattice_automorphic.twisted_determinant, mul_assoc (D.filter_add_step _), differentiability_of_matrix_determinant]
    simp only [minor_determinant_lie_algebra_matrix_bounds, submatrix_id_id, Matrix.mul_assoc]
  have hN : ∀ j, Int.castRingHom ℝ ∘ b.N j = int_to_rat_coe (cast_vec_int_to_rat (b.N j)) ∧
      Int.castRingHom ℂ ∘ b.N j = unit_conjugate (int_to_rat_coe (cast_vec_int_to_rat (b.N j))) ∧ int_to_rat_coe (cast_vec_int_to_rat (b.N j)) ∈ p_adic_condition D.L h 1 := fun j =>
    ⟨funext fun i => by simp [int_to_rat_coe, cast_vec_int_to_rat], funext fun i => by simp [unit_conjugate, int_to_rat_coe, cast_vec_int_to_rat],
      mem_wt_iff_eigenvalue.2 (((hP.top _).2 (Submodule.subset_span ⟨j, rfl⟩)).trans (one_smul _ _).symm)⟩
  have hU : ∀ u, ad D.L ℂ T *ᵥ u = -I • u → ad D.L ℂ T * ad D.L ℂ u - ad D.L ℂ u * ad D.L ℂ T = -I • ad D.L ℂ u :=
    fun u hu => by rw [← ad_antisymmetry_lie_algebra_adjoint_properties, hu, ad_smul_linear_bilinear_symplectic_bounds]
  obtain ⟨d, W, h_w_nonneg, h_surj_3, hWs⟩ := exists_int_annihilator_and_dense fun e : Fin b.m × Fin D.n => approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition D.L (Fin N) ℤ (b.N e.1) (Pi.single e.2 1)
  have noetherian_implies_local_constancy : ∀ (R : Type) [CommRing R] j z, W.map (Int.castRingHom R) * approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition D.L (Fin N) R (Int.castRingHom R ∘ b.N j) z = 0 :=
    fun R _ j => bilinear_form_vanishing_extension_lie_algebra_matrix_bounds fun i => by
      have := congrArg (·.map (Int.castRingHom R)) (h_w_nonneg (j, i))
      simp only [Matrix.map_mul, poly_product_map_compat, Matrix.map_zero _ (map_zero _)] at this
      rwa [show Int.castRingHom R ∘ Pi.single i 1 = Pi.single i 1 from funext fun k => by simp [Pi.single_apply]] at this
  obtain ⟨τ, hτ⟩ := hWs (minor_determinant_lie_algebra_matrix_bounds (A * G)) fun e => by
    have h1 := z_j_not_in_T _ (hN e.1).2.2
    rw [poly_product_map_compat, (hN e.1).2.1]
    generalize Int.castRingHom ℂ ∘ Pi.single e.2 1 = z
    generalize unit_conjugate _ = u at h1 ⊢
    have h2 := idempotent_like_property_of c_k_in_T (hU u h1) (ad_cubic_commute c_k_in_T z) (ad_cubic_quadratic_identity c_k_in_T z)
    rw [← ad_antisymmetry_lie_algebra_adjoint_properties] at h2
    have h3 := eigenvector_of_intertwining (A := A * G) (x := ad D.L ℂ (ad D.L ℂ u *ᵥ z))
      (C := A * G * ad D.L ℂ (ad D.L ℂ u *ᵥ z) * (D.e2 η * g₁.map ofRealHom * B)) (by
        rw [Matrix.mul_assoc _ _ (A * G), a1, ← a2, Matrix.mul_assoc (A * G), Matrix.mul_assoc (A * G), ← h2])
    rw [trace_mul_comm, ← Matrix.mul_assoc, a1] at h3
    rw [approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition, LinearMap.mk₂_apply, vecMul_add, vecMul_smul, vecMul_smul, h3, vecMul_one, smul_smul, ← add_smul,
      trace_identity_for_adjoint hx h1, zero_smul]
  set W_x_T_l := W.map (Int.castRingHom ℂ) with w_continuous_on
  set special_element_condition_special_element_closure_congruence := W.map (Int.castRingHom ℝ) with hWr
  have h_basis_ext : ∀ {p q : Type} (M : Matrix p q ℤ), (M.map (Int.castRingHom ℝ)).map ofRealHom = M.map (Int.castRingHom ℂ) :=
    fun M => Matrix.ext fun _ _ => ofReal_intCast _
  have rep : ∀ p p' : sq_matrix D.n ℂ, parabolic_automorphism_structure D.L p → p * p' = 1 → (∀ u ∈ p_adic_condition D.L h 1, ∃ s : ℂ, p *ᵥ unit_conjugate u = s • unit_conjugate u) →
      ∃ R : Matrix (Fin d) (Fin d) ℂ, W_x_T_l * t_pow_r_eq (Fin N) p = R * W_x_T_l := fun p p' h1 h2 h3 => by
    choose R hR using fun k => hWs ((W_x_T_l * t_pow_r_eq (Fin N) p) k) fun e => by
      obtain ⟨s, hs⟩ := h3 _ (hN e.1).2.2
      refine congrFun (?_ : W_x_T_l * t_pow_r_eq (Fin N) p * (approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition D.L (Fin N) ℤ (b.N e.1) (Pi.single e.2 1)).map (Int.castRingHom ℂ) = 0) k
      rw [poly_product_map_compat, Matrix.mul_assoc, group_action_equivariance_lie_algebra_matrix_bounds h1 h2, (hN _).2.1, hs, map_smul, LinearMap.smul_apply, ← (hN _).2.1,
        ← Matrix.mul_assoc, Matrix.mul_smul, noetherian_implies_local_constancy, smul_zero, Matrix.zero_mul]
    exact ⟨of R, funext hR⟩
  have mul_sub_2 : ∀ (p : sq_matrix D.n ℂ) (R : Matrix (Fin d) (Fin d) ℂ), p * p = 1 → W_x_T_l * t_pow_r_eq (Fin N) p = R * W_x_T_l → R.det ^ 2 = 1 :=
    fun p R h1 h2 => by
      have h3 : R * R * W_x_T_l = (1 : Matrix (Fin d) (Fin d) ℂ) * W_x_T_l := by
        rw [Matrix.mul_assoc, ← h2, ← Matrix.mul_assoc, ← h2, Matrix.mul_assoc, ← constant_kronecker_product_multiplicative, h1, C_ratio_one, Matrix.mul_one,
          Matrix.one_mul]
      rw [sq, ← det_mul, show R * R = 1 from funext fun k => h_surj_3 (congrFun h3 k), det_one]
  have of_equals : ∀ v ∈ twist_unit D.L h, ∃ σ : ℝ, 0 < σ ∧ special_element_condition_special_element_closure_congruence * t_pow_r_eq (Fin N) (exp (ad D.L ℝ v)) = σ • special_element_condition_special_element_closure_congruence := fun v boolean_component_weight => by
    suffices h1 : ∃ c : ℝ, special_element_condition_special_element_closure_congruence * kronecker_derivative_map (Fin N) (ad D.L ℝ v) = c • special_element_condition_special_element_closure_congruence from
      h1.elim fun c h1 => ⟨_, Real.exp_pos c, funext fun k => eigenvector_of_matrix_exponential (congrFun h1 k)⟩
    induction boolean_component_weight using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨u, hu, z, rfl⟩ := hw
      have h1 : special_element_condition_special_element_closure_congruence * approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition D.L (Fin N) ℝ u z = 0 := by
        obtain ⟨s, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1
          ((hP.top u).1 ((mem_wt_iff_eigenvalue.1 hu).trans (one_smul _ _)))
        rw [map_sum, LinearMap.sum_apply, Matrix.mul_sum]
        exact Finset.sum_eq_zero fun j _ => by
          rw [map_smul, LinearMap.smul_apply, Matrix.mul_smul, ← (hN j).1, noetherian_implies_local_constancy, smul_zero]
      rw [approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition, LinearMap.mk₂_apply, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one] at h1
      exact ⟨-2⁻¹ * (u ⬝ᵥ transpose_relation D.L ℝ *ᵥ z), by linear_combination (norm := module) (2⁻¹ : ℝ) • h1⟩
    | zero => exact ⟨0, by rw [ad_zero_simultaneous_diagonalization_lie, map_zero, Matrix.mul_zero, zero_smul]⟩
    | add u v _ _ h1 h2 =>
      obtain ⟨⟨c, h1⟩, c', h2⟩ := And.intro h1 h2
      exact ⟨c + c', by rw [ad_additive_adjoint_structure_constants, map_add, Matrix.mul_add, h1, h2, add_smul]⟩
    | smul s u _ h1 =>
      obtain ⟨c, h1⟩ := h1
      exact ⟨s * c, by rw [ad_smul_linear_bilinear_symplectic_bounds, map_smul, Matrix.mul_smul, h1, smul_smul]⟩
  obtain ⟨adjoin_set, h_eval_zero_12⟩ := rep _ _ (left_mult_matrix_is_invertible c_k_in_T) (left_mult_involution c_k_in_T) fun u hu => ⟨-1, by
    rw [left_mult_conjugation, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, z_j_not_in_T u hu, mulVec_smul, z_j_not_in_T u hu]
    linear_combination (norm := module) (2 * I_sq) • unit_conjugate u⟩
  refine ⟨G, N, d, W, g₁, ?_, h_surj_3, fun z => ?_, fun γ γ' e => funext fun y => ?_, fun y hy γ hγ => ?_⟩
  · rintro rfl
    have := congrFun (minor_determinant_constant_kronecker_product (A * G) (D.e2 η * g₁.map ofRealHom * B)) id
    rw [hτ, Matrix.mul_assoc A, ← Matrix.mul_assoc G, mul_eq_one_comm.1 gb_result, Matrix.one_mul, hAB] at this
    simp [minor_determinant_lie_algebra_matrix_bounds, vecMul, dotProduct] at this
  · have h1 := (commutator_element_annihilates_U c_k_in_T (by rw [neg_sq, I_sq]) (hU (b.cone_vector z) (by
      rw [data_bundle_almost_complex_lattice_automorphic.cone_data_approximation_admissibility.cone_vector, mulVec_sum, Finset.smul_sum]
      exact Finset.sum_congr rfl fun j _ => by
        rw [mulVec_smul, show (fun i => (b.N j i : ℂ)) = _ from (hN j).2.1, z_j_not_in_T _ (hN j).2.2, smul_comm]))).2
    rw [neg_neg] at h1
    rw [← all_evals_vanish, mul_assoc, data_bundle_almost_complex_lattice_automorphic.e2, mul_add (linear_map_lift _ _), mul_add (linear_map_lift _ _), mul_one, sq, mul_smul_comm, ← mul_assoc (linear_map_lift _ _), h1]
    simp
  · have := congrArg (·.map (Int.castRingHom ℂ)) e
    simp only [Matrix.map_mul, coefficient_map_commutes] at this
    rw [h_twisted_det_eq, h_twisted_det_eq, hτ, vecMul_vecMul τ, vecMul_vecMul τ W_x_T_l]
    exact congrArg (fun M => (τ ᵥ* M ᵥ* _) id) this
  obtain ⟨q, integrality_conditions_main, hq⟩ : ∃ q, uniformly_expressible_family D q ∧ q *ᵥ D.y₀ = y := (exp_nilpotent_intertiner _ D.mem y hy).elim fun Y h1 => ⟨_, exp_ad_preserves_data_structure D Y, h1.2.symm⟩
  have uniform_expr_family : uniformly_expressible_family D (γ.1.map (Int.castRingHom ℝ)) := (cone D).2.2.1 γ hγ
  obtain ⟨v1, m1, v2, double_poly_map, v3, ad_J_is_idempotent_cubed, Y, one_le_y_x, y2, h_zero_set_cover, def_delta_weighted_term, h_self_of_nhds_2⟩ := t.Iwasawa_decomposition (exp_nilpotent_intertiner x hx) (hX ▸ uniform_expr_family.2 y hy)
  obtain ⟨z, σ, matrix_int_to_zmod, hσ, hz, h_self_of_nhds_2⟩ : ∃ z, ∃ σ : ℝ, uniformly_expressible_family D z ∧ 0 < σ ∧ special_element_condition_special_element_closure_congruence * t_pow_r_eq (Fin N) z = σ • special_element_condition_special_element_closure_congruence ∧
      γ.1.map (Int.castRingHom ℝ) *ᵥ y = (z * exp (ad D.L ℝ Y)) *ᵥ x := by
    obtain ⟨⟨s1, p1, h1⟩, ⟨s2, p2, h2⟩, cancellation_mod_three, two_pow_le_ack_three, h3⟩ := And.intro (of_equals _ m1) (And.intro (of_equals _ double_poly_map) (of_equals _ ad_J_is_idempotent_cubed))
    exact ⟨_, s1 * s2 * cancellation_mod_three, uniformly_expressible_family.mul (uniformly_expressible_family.mul (exp_ad_preserves_data_structure D v1) (exp_ad_preserves_data_structure D v2)) (exp_ad_preserves_data_structure D v3), by positivity, by
      simp only [constant_kronecker_product_multiplicative, ← Matrix.mul_assoc, h1, h2, h3, Matrix.smul_mul, smul_smul], h_self_of_nhds_2⟩
  have re : uniformly_expressible_family D (exp (ad D.L ℝ Y)) := exp_ad_preserves_data_structure D Y
  have fx : ∀ u, ad D.L ℝ Y *ᵥ u = 0 → (exp (ad D.L ℝ Y)).map ofRealHom *ᵥ unit_conjugate u = unit_conjugate u := fun u hu =>
    (mat_vec_mul_commutes_real_embedding _ _).symm.trans (by rw [exp_le_two_pow (by rw [hu, mulVec_zero]), hu, add_zero])
  have h_exp_conj_bounds := exp_conjugation_identity_lie_algebra_matrix_bounds hx one_le_y_x
  have block_index_injection := exp_delta_mul_exp_neg_delta (ad D.L ℝ Y)
  generalize exp (-ad D.L ℝ Y) = e' at h_exp_conj_bounds block_index_injection
  generalize exp (ad D.L ℝ Y) = e at *
  have cm : ∀ s : ℂ, e.map ofRealHom * D.e2 (s • η) = D.e2 (s • η) * e.map ofRealHom := fun s => by
    have h1 : Commute (e.map ofRealHom) (ad D.L ℂ (s • η)) := by
      have := of_real_implies_complex re.1.2 (s • η)
      rwa [mulVec_smul, show e.map ofRealHom *ᵥ η = η by rw [h_bound_123, mulVec_add, mulVec_smul, fx _ h_zero_set_cover, fx _ def_delta_weighted_term]] at this
    exact ((Commute.one_right _).add_right h1).add_right ((h1.pow_right 2).smul_right _)
  have c1 := cm 1
  have c2 := cm (-1)
  rw [one_smul] at c1
  rw [neg_one_smul] at c2
  obtain ⟨R, hR⟩ := rep _ _ (of_real_implies_complex re.1.2) (phi_galois_inverse block_index_injection) fun u hu => ⟨1, by rw [fx u (y2 u hu), one_smul]⟩
  have valuation_compat : R.det ^ 2 = 1 := by
    have h1 := mul_sub_2 (left_mult_conjugation D.L T * e.map ofRealHom) (adjoin_set * R) (by
      have h2 : left_mult_conjugation D.L (unit_conjugate x) = (left_mult_conjugation D.L x).map ofRealHom := by
        rw [left_mult_conjugation, left_mult_conjugation, ad_complex_lifts_real, two_smul, two_smul, ← RingHom.mapMatrix_apply, map_add, map_add, map_one, map_pow]
        rfl
      have h3 : left_mult_conjugation D.L x * e * (left_mult_conjugation D.L x * e) = 1 := by
        nth_rw 1 [← h_exp_conj_bounds]
        simp only [← mul_assoc, left_mult_involution hx.1, one_mul]
        rw [mul_assoc e', left_mult_involution hx.1, mul_one, mul_eq_one_comm.1 block_index_injection]
      rw [hT, hp.left_mult_conjugation exp_decay_factor, h2, mul_assoc _ (D.e2 (-η)), ← c2, ← mul_assoc _ (e.map _), mul_assoc (D.e2 η) _ (e.map _), ← Matrix.map_mul]
      simp only [mul_assoc, ← mul_assoc (D.e2 (-η)) (D.e2 η), ee', one_mul]
      rw [← mul_assoc _ _ (D.e2 (-η)), phi_galois_inverse h3, one_mul, exp_decay_factor])
      (by rw [constant_kronecker_product_multiplicative, ← Matrix.mul_assoc, h_eval_zero_12, Matrix.mul_assoc, hR, Matrix.mul_assoc])
    rwa [det_mul, mul_pow, mul_sub_2 _ _ (left_mult_involution c_k_in_T) h_eval_zero_12, one_mul] at h1
  have mul_unique_result := uniformly_expressible_family.mul matrix_int_to_zmod re
  obtain ⟨k, rk, hk, eγ⟩ : ∃ k, uniformly_expressible_family D k ∧ k *ᵥ D.y₀ = D.y₀ ∧ γ.1.map (Int.castRingHom ℝ) * q = z * (e * (g₁ * k)) :=
    ⟨_, uniformly_expressible_family.mul height_zero_real (uniformly_expressible_family.mul ((cone D).2.1 _ mul_unique_result).1 (uniformly_expressible_family.mul uniform_expr_family integrality_conditions_main)), by
      rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hq, h_self_of_nhds_2, mulVec_mulVec x, nonsing_inv_mul _ mul_unique_result.1.1,
        one_mulVec, e0], by rw [← mul_assoc g₁, frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant, one_mul, ← mul_assoc z, mul_nonsing_inv_cancel_left _ _ mul_unique_result.1.1]⟩
  have ad_scaling_real_extended := uniformly_expressible_family.mul height_zero_real (uniformly_expressible_family.mul re (uniformly_expressible_family.mul r1 rk))
  have h1 : (W * t_pow_r_eq (Fin N) γ.1).map (Int.castRingHom ℝ) = σ • (special_element_condition_special_element_closure_congruence * t_pow_r_eq (Fin N) e * t_pow_r_eq (Fin N) (g₁ * k * q⁻¹)) := by
    rw [Matrix.map_mul, coefficient_map_commutes, ← mul_nonsing_inv_cancel_right q (γ.1.map _) integrality_conditions_main.1.1, eγ, mul_assoc, mul_assoc e, constant_kronecker_product_multiplicative,
      constant_kronecker_product_multiplicative, ← Matrix.mul_assoc, ← hWr, hz, Matrix.smul_mul, Matrix.mul_assoc special_element_condition_special_element_closure_congruence]
  have submatrix_2 : ∀ {p q : Type} (M : Matrix p q ℝ), (σ • M).map ofRealHom = (σ : ℂ) • M.map ofRealHom :=
    fun M => Matrix.ext fun _ _ => ofReal_mul _ _
  refine ⟨σ, _, k, q, R, hσ, ad_scaling_real_extended, rk, integrality_conditions_main, hk, hq, valuation_compat, ?_, ?_, ?_⟩
  · rw [h1, ← mul_assoc g₁, frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant, one_mul, mul_assoc e, constant_kronecker_product_multiplicative e, Matrix.mul_assoc]
  · rw [← h_basis_ext, h1, submatrix_2, Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, h_basis_ext, coefficient_map_commutes _ e, hR, Matrix.mul_assoc R]
  have h2 : D.twisted_determinant (G * (z.map ofRealHom * (e * (g₁ * k)).map ofRealHom)) D.y₀ =
      σ * D.twisted_determinant ((g₀ * (e * (g₁ * k))).map ofRealHom) D.y₀ := by
    have h3 := congrArg (·.map ofRealHom) hz
    simp only [Matrix.map_mul, coefficient_map_commutes, submatrix_2, hWr, h_basis_ext] at h3
    have h4 : D.e2 (D.co D.y₀ D.y₀) = 1 := by
      simp only [data_bundle_almost_complex_lattice_automorphic.co, data_bundle_almost_complex_lattice_automorphic.pm, data_bundle_almost_complex_lattice_automorphic.embed_right_real, smul_mulVec, sub_mulVec, sq, ← mulVec_mulVec, ad_self_zero, mulVec_zero, smul_zero,
        sub_zero, data_bundle_almost_complex_lattice_automorphic.e2, ad_zero_simultaneous_diagonalization_lie, mul_zero, add_zero]
    have h5 : (g₁ * k).map ofRealHom * D.filter_add_step D.y₀ = D.filter_add_step x * (g₁ * k).map ofRealHom := by
      have := commutation_with_adjoint_action (of_real_implies_complex (uniformly_expressible_family.mul r1 rk).1.2) I (unit_conjugate D.y₀)
      rwa [show (g₁ * k).map ofRealHom *ᵥ unit_conjugate D.y₀ = _ from (mat_vec_mul_commutes_real_embedding _ _).symm, ← mulVec_mulVec, hk, e1] at this
    rw [h_twisted_det_eq, constant_kronecker_product_multiplicative, ← vecMul_vecMul, hτ, vecMul_vecMul τ, h3, vecMul_smul, smul_vecMul, smul_vecMul, ← hτ,
      Pi.smul_apply, ← h_twisted_det_eq, smul_eq_mul]
    unfold data_bundle_almost_complex_lattice_automorphic.twisted_determinant
    rw [h4, hG, Matrix.map_mul (L := g₀), Matrix.map_mul (L := e)]
    simp only [mul_one, mul_assoc, h5]
    rw [← mul_assoc (D.e2 _), ← c2, mul_assoc, ← mul_assoc (D.e2 _), n1]
  obtain ⟨h3, h4⟩ := uniformly_expressible_family.p_adic_norm_formula cone integrality_conditions_main
  have h5 := (uniformly_expressible_family.p_adic_norm_formula cone ad_scaling_real_extended).1
  have reduction_coordinate_height_dichotomy := congrArg norm (h4 (G * integer_cast_bound_at_level D γ))
  rw [hq] at h3 reduction_coordinate_height_dichotomy
  rw [mul_assoc, show integer_cast_bound_at_level D γ = _ from (h_basis_ext γ.1).symm, ← Matrix.map_mul, eγ, Matrix.map_mul, h2, norm_mul, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg hσ.le, h_basis_ext] at reduction_coordinate_height_dichotomy
  obtain ⟨C, c, h7, -⟩ := (cone D).2.2.2.2
  refine mul_right_cancel₀ (h7 _ ho).1.ne' ?_
  change _ = ‖D.twisted_determinant (G * integer_cast_bound_at_level D γ) y‖ * _ at reduction_coordinate_height_dichotomy
  generalize ‖D.twisted_determinant (G * integer_cast_bound_at_level D γ) y‖ = j at *
  generalize ‖D.twisted_determinant (q.map ofRealHom) D.y₀‖ = eval_nonvanishing at *
  generalize ‖D.twisted_determinant ((g₀ * (e * (g₁ * k))).map ofRealHom) D.y₀‖ = jp at *
  generalize inner_product_of_Z_up D ((g₀ * (e * (g₁ * k))) *ᵥ D.y₀) = gp at *
  linear_combination (-j ^ 2 * gp) * h3 + σ ^ 2 * inner_product_of_Z_up D y * h5 - gp * inner_product_of_Z_up D y * (σ * jp + j * eval_nonvanishing) * reduction_coordinate_height_dichotomy

end almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices.G
