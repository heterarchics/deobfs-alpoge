import Proofs.galois_poly_coeff_bound

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.transcendence_flatness_framework.matrix_subring_valuation_approximation
open Matrix Complex Polynomial almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.H almost_complex_lattice_automorphic.H.matrix_eigenspace_communication
open almost_complex_lattice_automorphic.N.bounded_integrality (bounded_integral_element_bounded_integrality nat_is_integral_bounded_integrality)
open fast_growing_bounds_algebraic (A growth_param_conditions)
open fast_growing_bounds_algebraic.gl_scaling_invariance (up tower_one_lower_bound ring_hom_agreement_on_vanishing_elements A_monotone_lie_algebra_determinant_bounds)
variable {D : data_bundle_almost_complex_lattice_automorphic} {y : vec_2 D.n ℝ}

set_option maxHeartbeats 800000 in
theorem galois_valuation_construction_2 (property_N : matrix_quadratic_form_bounds.F.structural_axioms) (kf : fast_growing_bounds_algebraic.transcendence_flatness_framework.cyclotomic_field_properties) (p_prime_in_ring : fast_growing_bounds_algebraic.transcendence_flatness_framework.prime_nondivisor_existence) {R N₀ : ℕ} (sd : fast_growing_bounds_algebraic.bounded_integral_element_bounded_integrality D R) (cayley_transform_cayley_transform_exponential : fast_growing_bounds_algebraic.irreducible_triple_structure.main_structure_valuation_subgroup_factorization D R y) (triangular_action_conditions : 0 < N₀)
    (n_ne_zero : N₀ ≤ R) {K : vector_field_and_frame_conditions} [FiniteDimensional ℚ K] [IsGalois ℚ K] (rk : Module.finrank ℚ K ≤ A 9 R) (scaling_factor_is_one_and_matrix_factorization : I ∈ K)
    (derivation_vanishes_on_k0 : ∀ i, unit_conjugate y i ∈ K) (θ : K) (t0 : fast_growing_bounds_algebraic.vanishing_ideal_cone_geometry (A 1 R) θ) (t1 : IsIntegral ℤ θ)
    (t2 : Function.Injective fun τ : K ≃ₐ[ℚ] K => (τ θ : ℂ)) : ∃ c ≤ A 60 R, ∀ Z N : ℕ, 2 ≤ Z →
    0 < N → N ≤ 2 ^ Z → ∃ (l q : ℕ) (O : ValuationSubring ℂ), l.Prime ∧ Z < l ∧ ¬ l ∣ N ∧ l ∣ q ∧ 0 < q ∧ q ≤ Z ^ c ∧
      O.valuation (l : ℂ) < 1 ∧ O.valuation (N₀ : ℂ) = 1 ∧ ∀ σ : ℂ ≃+* ℂ, ∃ g, diophantine_approx_class D q g ∧ map_submodule_by_linear D g y = y ∧
        (∀ i j, bounded_integral_element_bounded_integrality K q (le_pow_base_bound g i j)) ∧ (∀ v, (∀ σ : ℂ ≃+* ℂ, theta_operator_algebra D y (σ ∘ v)) → ∃ l, bounded_integral_element_bounded_integrality K q l ∧ le_pow_base_bound g *ᵥ v = l • v) ∧
        Commute (le_pow_base_bound g) (D.embed_right_real y) ∧
        Module.End.IsSemisimple (toLinAlgEquiv' (le_pow_base_bound g)) ∧ ∃ π, ∃ H ∈ of_entries _ O.toSubring, ∃ H' ∈ of_entries _ O.toSubring, π ≠ 0 ∧
          O.valuation (σ π) < 1 ∧ H * H' = 1 ∧ le_pow_base_bound g = H * (filter_mul_step D y π).map σ ∧ le_pow_base_bound g⁻¹ = (filter_mul_step D y π⁻¹).map σ * H' ∧
          (D.filter_add_step y).map σ ∈ of_entries _ O.toSubring ∧ (D.pm y).map σ ∈ of_entries _ O.toSubring := by
  have c := cayley_transform_cayley_transform_exponential.1
  have f_preserves_bound := sd.1
  have nR : D.n ≤ R := sd.2.1.1
  obtain ⟨s, sl, matrix_right_inverse, matrix_left_inverse, unit_shift_lemma⟩ := surjectivity_bound property_N c K scaling_factor_is_one_and_matrix_factorization derivation_vanishes_on_k0
  replace sl := sl.trans rk
  have real_span_lie := galois_equiv_extension_to_complex K
  have map_int_poly_to_rat := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ t1
  have height_zero_real : ∀ τ : K ≃ₐ[ℚ] K, IsIntegral ℤ (τ θ : ℂ) ∧ aeval (τ θ : ℂ) (minpoly ℤ θ) = 0 := fun τ =>
    ⟨t1.map ((K.val.comp (τ : K →ₐ[ℚ] K)).restrictScalars ℤ), (aeval_algHom_apply
      ((K.val.comp (τ : K →ₐ[ℚ] K)).restrictScalars ℤ) θ _).trans (by rw [minpoly.aeval, map_zero])⟩
  have r1 : ∀ (O : ValuationSubring ℂ) (a : ℤ), O.valuation ((minpoly ℤ θ).eval a : ℤ) < 1 →
      ∃ τ : K ≃ₐ[ℚ] K, O.valuation (a - τ θ) < 1 := fun O a h => by
    by_contra! k
    have e := congrArg (fun z : K => O.valuation z) ((Normal.splits inferInstance θ).eval_eq_prod_roots_of_monic
      ((minpoly.monic (t1.tower_top (A := ℚ))).map (algebraMap ℚ K)) a)
    refine h.not_ge (le_of_le_of_eq ?_ (e.symm.trans (congrArg O.valuation ?_)))
    · refine Multiset.prod_induction (fun z : K => 1 ≤ O.valuation z) _ (fun a b p q => (one_le_mul p q).trans_eq
        (map_mul _ _ _).symm) (map_one _).ge (Multiset.forall_mem_map_iff.2 fun r m => ?_)
      obtain ⟨τ, rfl⟩ := minpoly.exists_algEquiv_of_root' (Algebra.IsAlgebraic.isAlgebraic θ)
        ((eval_map_algebraMap _ r).symm.trans (isRoot_of_mem_roots m))
      exact k τ
    · rw [map_int_poly_to_rat, Polynomial.map_map, eval_intCast_map, eq_intCast]
      rfl
  obtain ⟨fd, submonoid_element_is_nonsingular⟩ : (minpoly ℤ θ).natDegree ≤ A 1 R ∧ ∀ z : ℂ, aeval z (minpoly ℤ θ) = 0 → fast_growing_bounds_algebraic.vanishing_ideal_cone_geometry (A 1 R) z := by
    obtain ⟨P, P0, poly_q, lie_adjoint_and_bilinear_forms, gaussian_sum_period_domain⟩ := t0
    have dvd_map := minpoly.isIntegrallyClosed_dvd t1 gaussian_sum_period_domain
    exact ⟨(natDegree_le_of_dvd dvd_map P0).trans poly_q, fun z e => ⟨P, P0, poly_q, lie_adjoint_and_bilinear_forms, aeval_eq_zero_of_dvd_aeval_eq_zero dvd_map e⟩⟩
  have monomial_to_poly := minpoly.monic t1
  have proj_omega_action := minpoly.natDegree_pos t1
  clear map_int_poly_to_rat
  generalize minpoly ℤ θ = f at height_zero_real r1 fd submonoid_element_is_nonsingular monomial_to_poly proj_omega_action
  obtain ⟨c₁, c1, h1⟩ := p_prime_in_ring (A 4 R) f (tower_one_lower_bound f_preserves_bound) (up fd) (base_case_zero_index f_preserves_bound monomial_to_poly fd submonoid_element_is_nonsingular) monomial_to_poly proj_omega_action
  replace c1 : c₁ ≤ A 34 R := c1.trans_eq fast_growing_bounds_algebraic.gl_scaling_invariance.A_composition_law_bounded_growth_height_transcendence
  obtain ⟨T, diophantine_approximation_and_covering, param_power, A_factorial_bound, bool_flag_fin4⟩ : ∃ T ≤ A 4 R, f.natDegree ≤ T ∧ (∀ i, |f.coeff i| ≤ T) ∧ ∀ z : ℂ, aeval z f = 0 → ‖z‖ + 1 ≤ T :=
    ⟨_, le_rfl, up fd, base_case_zero_index f_preserves_bound monomial_to_poly fd submonoid_element_is_nonsingular, fun z e => by
      have u := (fast_growing_bounds_algebraic.K.holds_free_lattice_evaluation.bounded_complex_number_property_holds_root_norm_and_integrality _ z (submonoid_element_is_nonsingular z e)).1
      have v : ((A 1 R + 2 : ℕ) : ℝ) ≤ A 4 R := Nat.cast_le.2 (up (fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound le_rfl (ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide))))
      push_cast at v
      linarith⟩
  obtain ⟨N₁, N2, height_bound_implications, sk⟩ : ∃ N₁ ≤ A 4 R, 0 < N₁ ∧ ∀ z ∈ K, fast_growing_bounds_algebraic.vanishing_ideal_cone_geometry (A 2 R) z → bounded_integral_element_bounded_integrality K N₁ z :=
    ⟨_, fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound (fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound le_rfl (ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide))), Nat.factorial_pos (A 2 R + 1),
      fun z m h => ⟨m, ((kf _ (tower_one_lower_bound f_preserves_bound)).2.2.1 z h).2⟩⟩
  have h2 := fun i j => And.intro (sk _ (matrix_right_inverse i j).1 (fast_growing_bounds_algebraic.transcendence_flatness_framework.and_pm_satisfy sd cayley_transform_cayley_transform_exponential.2 i j).1) (sk _ (matrix_right_inverse i j).2 (fast_growing_bounds_algebraic.transcendence_flatness_framework.and_pm_satisfy sd cayley_transform_cayley_transform_exponential.2 i j).2)
  have h3 := fun τ τ' : K ≃ₐ[ℚ] K => (sk _ (inv_mem (sub_mem (τ θ).2 (τ' θ).2))
    (fast_growing_bounds_algebraic.tower_exp_and_integral_bounds.property_preserved_under_inverse (fast_growing_bounds_algebraic.transcendence_flatness_framework.mem_A_j_sub_mem_A_j f_preserves_bound (submonoid_element_is_nonsingular _ (height_zero_real τ).2) (submonoid_element_is_nonsingular _ (height_zero_real τ').2)))).2.1
  obtain ⟨e₀, mu_prime_at_base, he₀⟩ : ∃ e ≤ A 35 R, (1 + N₀ * N₁ + 1) * c₁ = e := ⟨_, by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound, rfl⟩
  obtain ⟨e₂, E2, he₂⟩ : ∃ e ≤ A 40 R, e₀ + ((T + 1) * T + e₀ * T + (T + e₀ + 1)) + 1 = e := ⟨_, by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound, rfl⟩
  refine ⟨((T + 1) * T + e₂ * T + (2 + e₂) + 2 + N₁ + 2 + 2 + (D.n + 1)) * s.length, by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound, fun Z N z n0 n1 => ?_⟩
  have bound_iterated : N₀ * N₁ < 2 ^ (N₀ * N₁) := Nat.lt_two_pow_self
  obtain ⟨l, a₀, l1, choice_q_H_pi_bound, m_divisible_by_three, a1, a2, a3⟩ := h1 (Z + N₀ * N₁) (N * (N₀ * N₁) : ℕ) (by omega) (by positivity) (by
    rw [Nat.abs_cast, pow_add]; exact_mod_cast Nat.mul_le_mul n1 bound_iterated.le)
  rw [Int.natCast_dvd_natCast] at m_divisible_by_three
  obtain ⟨a, sum_selected_in_T, a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A⟩ := shift_indicator_def param_power A_factorial_bound z (e := e₀) (x := a₀) (by
    rw [← Int.natCast_natAbs] at a1
    rw [← he₀, pow_mul]
    exact le_trans (by exact_mod_cast a1) (Nat.pow_le_pow_left (prime_in_base_ring z (pow_one Z).ge (conditional_select z (N₀ * N₁))) c₁)) a2
  rw [he₂] at a_le_t_minus_invR_times_J_with_Q
  replace a3 := a3.trans ackermann_bound_by_A
  have hs : ∀ w : ℂ, aeval w f = 0 → 1 ≤ ‖a - w‖ ∧ ‖a - w‖ ≤ (2 * a.natAbs : ℕ) := fun w e => by
    have u := bool_flag_fin4 w e
    have v : (T : ℝ) ≤ a.natAbs := Nat.cast_le.2 sum_selected_in_T
    have x : ‖(a : ℂ)‖ = a.natAbs := by rw [Complex.norm_intCast, Nat.cast_natAbs, Int.cast_abs]
    rw [Nat.cast_mul, Nat.cast_ofNat]
    exact ⟨by linarith [norm_sub_norm_le (a : ℂ) w], by linarith [norm_sub_le (a : ℂ) w]⟩
  replace a2 : f.eval a ≠ 0 := fun e => by
    have := (hs a ((aeval_algebraMap_apply_eq_algebraMap_eval a f).trans (by rw [e, map_zero]))).1
    rw [sub_self, norm_zero] at this
    exact this.not_gt one_pos
  clear a1 ackermann_bound_by_A
  obtain ⟨m₀, hm⟩ : ∃ m₀, (f.eval a).natAbs * (2 * a.natAbs) = m₀ := ⟨_, rfl⟩
  have m0 : 0 < m₀ := hm ▸ mul_pos (Int.natAbs_pos.2 a2) (by omega)
  obtain ⟨O, one_le_I_one, one_le_two_pow_nat, positive_definite_preserved_by⟩ := index_to_variable l1
  have v1 := one_le_two_pow_nat N₁ fun d => m_divisible_by_three ((d.mul_left _).mul_left _)
  have io : ∀ (σ : ℂ ≃+* ℂ) (x : ℂ), IsIntegral ℤ (N₁ * x) → σ x ∈ O := fun σ x h => (O.valuation_le_one_iff _).1 (by
    simpa [v1] using (O.valuation_le_one_iff _).2 (positive_definite_preserved_by _ (h.map σ.toRingHom.toIntAlgHom)))
  have embed_to_r_vector : ∀ σ : ℂ ≃+* ℂ, D.filter_add_step y ∈ of_entries _ (O.toSubring.comap σ.toRingHom) ∧ D.pm y ∈ of_entries _ (O.toSubring.comap σ.toRingHom) :=
    fun σ => ⟨matrix_subring_entrywise_iff.2 fun i j => io σ _ (h2 i j).1.2.1, matrix_subring_entrywise_iff.2 fun i j => io σ _ (h2 i j).2.2.1⟩
  obtain ⟨τ₀, h0⟩ := r1 O a (by
    obtain ⟨b, e⟩ := a3
    rw [e, Int.cast_mul, map_mul]
    exact (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (intCast_mem _ b))).trans_lt one_le_I_one)
  have q0 : 0 < m₀ * 2 * N₁ * 2 * 2 * (D.n + 1) := by positivity
  have good_dim : m₀ ∣ m₀ * 2 * N₁ * 2 * 2 * (D.n + 1) := ⟨2 * N₁ * 2 * 2 * (D.n + 1), by ring⟩
  refine ⟨l, (m₀ * 2 * N₁ * 2 * 2 * (D.n + 1)) ^ s.length, O, l1, by have := mul_pos triangular_action_conditions height_bound_implications; omega, fun d => m_divisible_by_three (d.mul_right _),
    dvd_pow ((hm ▸ (Int.natCast_dvd.1 a3).mul_right _ : l ∣ m₀).trans good_dim) (matrix_left_inverse 1).exists.choose.pos.ne', pow_pos q0 _,
    (Nat.pow_le_pow_left (p_is_unit (p_is_unit (p_is_unit (p_is_unit (p_is_unit (hm.ge.trans (p_is_unit (int_poly_eval_abs_bound param_power A_factorial_bound z a_le_t_minus_invR_times_J_with_Q) (p_is_unit (conditional_select z 2) a_le_t_minus_invR_times_J_with_Q))) (conditional_select z 2)) (conditional_select z _)) (conditional_select z 2))
      (conditional_select z 2)) (conditional_select z _)) _).trans_eq (pow_mul ..).symm, one_le_I_one,
    one_le_two_pow_nat _ fun d => m_divisible_by_three ((d.mul_right _).mul_left _), fun σ => ?_⟩
  obtain ⟨τ, hτ⟩ := real_span_lie σ
  obtain ⟨i₀, i_two_ge_one, inv_gamma_mul_eq_one⟩ := matrix_left_inverse τ
  obtain ⟨π, hπ⟩ : ∃ π : ℂ, π = a - (τ⁻¹ * τ₀) θ := ⟨_, rfl⟩
  have p1 : π ∈ K := hπ ▸ sub_mem (intCast_mem _ a) (SetLike.coe_mem _)
  have p2 : IsIntegral ℤ π := hπ ▸ (isIntegral_intCast a).sub (height_zero_real _).1
  obtain ⟨ρ, two_pow_le_ack_three, pow_four_le_two_pow⟩ : ∃ ρ : ℂ, IsIntegral ℤ ρ ∧ ((f.eval a).natAbs : ℂ) = π * ρ := by
    obtain ⟨ρ, e⟩ := sub_dvd_eval_sub (a : integralClosure ℤ ℂ) ⟨_, (height_zero_real (τ⁻¹ * τ₀)).1⟩ (f.map (Int.castRingHom _))
    obtain ⟨u, hu⟩ := Int.dvd_natAbs.2 (dvd_refl (f.eval a))
    have z : eval (⟨_, (height_zero_real (τ⁻¹ * τ₀)).1⟩ : integralClosure ℤ ℂ) (f.map (Int.castRingHom _)) = 0 :=
      (eval_map_algebraMap f _).trans (Subtype.ext ((aeval_algHom_apply (integralClosure ℤ ℂ).val _ f).symm.trans (height_zero_real _).2))
    rw [eval_intCast_map, z, sub_zero] at e
    exact ⟨ρ * u, ρ.2.mul (isIntegral_intCast u), by
      rw [← Int.cast_natCast, hu, Int.cast_mul, ← mul_assoc, hπ]; exact congrArg (· * _) (congrArg Subtype.val e)⟩
  have pi_ne_zero_3 : π ≠ 0 := left_ne_zero_of_mul (pow_four_le_two_pow ▸ Nat.cast_ne_zero.2 (Int.natAbs_ne_zero.2 a2))
  have matrix_conjugate : ∀ (σ' : ℂ ≃+* ℂ) (τ' : K ≃ₐ[ℚ] K), (∀ a : K, σ' a = τ' a) → σ' π = a - (τ' * (τ⁻¹ * τ₀)) θ := fun σ' τ' h => by
    rw [hπ, map_sub, map_intCast, h]; rfl
  have log_house_bound_11 : bounded_integral_element_bounded_integrality K m₀ π ∧ bounded_integral_element_bounded_integrality K m₀ π⁻¹ := by
    have hh : ∀ σ' : ℂ ≃+* ℂ, 1 ≤ ‖σ' π‖ ∧ ‖σ' π‖ ≤ (2 * a.natAbs : ℕ) := fun σ' => (real_span_lie σ').elim fun τ' h => by
      rw [matrix_conjugate σ' τ' h]
      exact hs _ (height_zero_real _).2
    refine ⟨bounded_integral_element_bounded_integrality.up ⟨p1, (nat_is_integral_bounded_integrality _).mul p2, fun σ' => (hh σ').2⟩ (hm ▸ dvd_mul_left _ _) m0,
      bounded_integral_element_bounded_integrality.up (D := (f.eval a).natAbs) ⟨inv_mem p1, by rwa [pow_four_le_two_pow, mul_right_comm, mul_inv_cancel₀ pi_ne_zero_3, one_mul], fun σ' => ?_⟩
        (hm ▸ dvd_mul_right _ _) m0⟩
    rw [map_inv₀, norm_inv]
    exact (inv_le_one_of_one_le₀ (hh σ').1).trans (Nat.one_le_cast.2 (Int.natAbs_pos.2 a2))
  have cc' : ∀ a b (σ σ' : ℂ ≃+* ℂ), Commute ((filter_mul_step D y a).map σ) ((filter_mul_step D y b).map σ') := fun a b σ σ' =>
    (congrArg (Commute · _) (Matrix.ext fun i j => σ'.apply_symm_apply _)).mp
      ((commute_scalar_matrix b (zero_implies_property c (σ.trans σ'.symm) a)).map σ'.mapMatrix)
  have inv_apply_2 := list_prod_in_group (cc' π π⁻¹) fun σ => (map_mul σ.mapMatrix _ _).symm.trans (by rw [(involutory_ad_unitary c.1 pi_ne_zero_3).2, map_one])
  have period_domain_implies_product_expansion : ∀ b, b = π ∨ b = π⁻¹ → ∃ g, (character_span_and_polynomial_separation D ((m₀ * 2 * N₁ * 2 * 2 * (D.n + 1)) ^ s.length) g ∧
      ∀ i j, bounded_integral_element_bounded_integrality K ((m₀ * 2 * N₁ * 2 * 2 * (D.n + 1)) ^ s.length) (le_pow_base_bound g i j)) ∧ map_submodule_by_linear D g y = y ∧
      le_pow_base_bound g = (s.map fun σ : ℂ ≃+* ℂ => (filter_mul_step D y b).map σ).prod ∧ ∀ H, H = ((s.eraseIdx i₀).map fun σ : ℂ ≃+* ℂ =>
        (filter_mul_step D y b).map σ).prod → H ∈ of_entries _ O.toSubring ∧ le_pow_base_bound g = (filter_mul_step D y b).map σ * H := fun b hb => by
    have witt_trunc_lift : ∀ P : ℂ → Prop, P π → P π⁻¹ → P b ∧ P b⁻¹ := fun P p q => by
      obtain rfl | rfl := hb
      exacts [⟨p, q⟩, ⟨q, (inv_inv π).symm ▸ p⟩]
    have witt_frobenius_correction_poly := witt_trunc_lift (· ∈ K) p1 (inv_mem p1)
    obtain ⟨g, g1, g2, eta2_over_eta3_cubed⟩ := unit_shift_lemma b witt_frobenius_correction_poly.1 (witt_trunc_lift (· ≠ 0) pi_ne_zero_3 (inv_ne_zero pi_ne_zero_3)).1
    have weight_function_for_triple := witt_trunc_lift (bounded_integral_element_bounded_integrality K m₀) log_house_bound_11.1 log_house_bound_11.2
    have m1 := matrix_product_algebraic_integer_bound (s.map fun σ : ℂ ≃+* ℂ => (filter_mul_step D y b).map σ)
      (List.forall_mem_map.2 fun σ' _ i j => algebraic_int_closed_under_ring_equiv σ' (entry_algebraic_integer_bound weight_function_for_triple.1 weight_function_for_triple.2 h2 m0 height_bound_implications i j))
    rw [List.length_map, ← eta2_over_eta3_cubed] at m1
    refine ⟨g, ⟨⟨g1, fun i j => (rational_algebraic_integer_denominator_divides (pow_pos q0 _) (m1 i j)).1⟩, m1⟩, g2, eta2_over_eta3_cubed,
      fun H e => ⟨e ▸ list_prod_mem (List.forall_mem_map.2 fun σ' m => ?_), ?_⟩⟩
    · obtain ⟨i, p, ne, rfl⟩ := List.mem_eraseIdx_iff_getElem.1 m
      obtain ⟨τ', h'⟩ := real_span_lie s[i]
      have d : (τ₀ θ : ℂ) - (τ' * (τ⁻¹ * τ₀)) θ ≠ 0 := fun e => ne (congrArg Fin.val (inv_gamma_mul_eq_one ⟨i, p⟩ (by
        rwa [show τ = τ' from mul_right_cancel ((mul_inv_cancel_left τ τ₀).trans (t2 (sub_eq_zero.1 e)))])))
      have u : O.valuation (s[i] π) = 1 := by
        have u1 := (O.valuation_le_one_iff _).2 (io (.refl ℂ) _ (h3 τ₀ (τ' * (τ⁻¹ * τ₀))))
        have double_submodule_via_product := ((O.valuation_le_one_iff _).2 (positive_definite_preserved_by _ ((height_zero_real τ₀).1.sub (height_zero_real (τ' * (τ⁻¹ * τ₀))).1))).antisymm
          ((inv_le_one₀ (O.valuation.pos_iff.2 d)).1 ((map_inv₀ _ _).symm.trans_le u1))
        rw [matrix_conjugate _ _ h', ← sub_add_sub_cancel _ (τ₀ θ : ℂ), O.valuation.map_add_eq_of_lt_right (h0.trans_eq double_submodule_via_product.symm), double_submodule_via_product]
      have w := witt_trunc_lift (· ∈ O.toSubring.comap s[i].toRingHom) ((O.valuation_le_one_iff _).1 u.le)
        ((O.valuation_le_one_iff _).1 ((congrArg _ (map_inv₀ s[i] π)).trans_le (by rw [map_inv₀, u, inv_one])))
      exact matrix_subring_entrywise_iff.2 fun i j => (matrix_subring_entrywise_iff.1 (adjoint_entry_in_matrix_subring w.1 w.2 (embed_to_r_vector _).1 (embed_to_r_vector _).2) i j :)
    · rw [le_pow_base_bound, eta2_over_eta3_cubed, e, ← (((List.getElem_cons_eraseIdx_perm i₀.2).map _).prod_eq' (List.pairwise_map.2
        (List.pairwise_of_forall (cc' b b)))), List.map_cons, List.prod_cons]
      exact congrArg (· * _) (Matrix.ext fun i j => (i_two_ge_one ⟨_, matrix_subring_entrywise_iff.1 (adjoint_entry_in_matrix_subring (S := K.toSubring) witt_frobenius_correction_poly.1 witt_frobenius_correction_poly.2
        (matrix_subring_entrywise_iff.2 fun i j => (matrix_right_inverse i j).1) (matrix_subring_entrywise_iff.2 fun i j => (matrix_right_inverse i j).2)) i j⟩).trans (hτ _).symm)
  obtain ⟨g, g1, g2, eta2_over_eta3_cubed, analytic_zeta_polynomial_dependence_result⟩ := period_domain_implies_product_expansion π (.inl rfl)
  obtain ⟨g', f1, -, l_fixes_vector_c, bracket_mul_vec_commute_phi⟩ := period_domain_implies_product_expansion π⁻¹ (.inr rfl)
  obtain rfl : g⁻¹ = g' := inv_eq_right_inv (map_injective (Rat.cast_injective (α := ℂ)) (((map_mul
    (Rat.castHom ℂ).mapMatrix g g').trans ((congrArg₂ _ eta2_over_eta3_cubed l_fixes_vector_c).trans (inv_apply_2 s))).trans (map_one (Rat.castHom ℂ).mapMatrix).symm))
  refine ⟨g, ⟨g1.1, f1.1, fun t h => funext fun i => Rat.cast_injective (α := ℂ) (((Rat.castHom ℂ).map_mulVec g t i).trans
    (congrFun (?_ : le_pow_base_bound g *ᵥ _ = Rat.castHom ℂ ∘ t) i))⟩, g2, g1.2, fun v u => eta2_over_eta3_cubed ▸ galois_orbit_eigenvector_product q0 (log_house_bound_11.1.up good_dim q0) (log_house_bound_11.2.up good_dim q0) u s,
      eta2_over_eta3_cubed ▸ Commute.list_prod_left _ _ (List.forall_mem_map.2 fun σ' _ => zero_implies_property c σ' π), ?_, π, _, (analytic_zeta_polynomial_dependence_result _ rfl).1, _, (bracket_mul_vec_commute_phi _ rfl).1, pi_ne_zero_3, by
      rwa [matrix_conjugate σ τ hτ, mul_inv_cancel_left], inv_apply_2 _, (analytic_zeta_polynomial_dependence_result _ rfl).2.trans (Commute.list_prod_right _ _
        (List.forall_mem_map.2 fun σ' _ => cc' π π σ σ')).eq, (bracket_mul_vec_commute_phi _ rfl).2, matrix_subring_entrywise_iff.2 fun i j => (matrix_subring_entrywise_iff.1 (embed_to_r_vector σ).1 i j :),
          matrix_subring_entrywise_iff.2 fun i j => (matrix_subring_entrywise_iff.1 (embed_to_r_vector σ).2 i j :)⟩
  · have z : filter_mul_step D y π *ᵥ (Rat.castHom ℂ ∘ t) = Rat.castHom ℂ ∘ t := by
      rw [eigenvector_scaling_formula π (s := 0) (by
        rw [adjoin_matrix, smul_mulVec, show Rat.castHom ℂ ∘ t = unit_conjugate (int_to_rat_coe t) from funext fun i => (ofReal_ratCast _).symm, ad_complex_lifts_real,
          ← mat_vec_mul_commutes_real_embedding, h y c.1, zero_smul]
        exact funext fun _ => mul_zero _)]
      simp [prod_pow_units]
    rw [eta2_over_eta3_cubed]
    refine List.prod_induction (fun M => M *ᵥ _ = Rat.castHom ℂ ∘ t) (fun M M' p q => by rw [← mulVec_mulVec, q, p])
      (one_mulVec _) (List.forall_mem_map.2 fun σ _ => funext fun i => ?_)
    have := σ.toRingHom.map_mulVec (filter_mul_step D y π) (Rat.castHom ℂ ∘ t) i
    rw [z, show σ.toRingHom ∘ Rat.castHom ℂ ∘ t = Rat.castHom ℂ ∘ t from funext fun j => map_ratCast σ _] at this
    exact this.symm.trans (map_ratCast σ _)
  · rw [eta2_over_eta3_cubed]
    generalize s = s'
    induction s' with
    | nil => exact (congrArg _ (map_one _)).mpr Module.End.isSemisimple_id
    | cons σ s' ih =>
      rw [List.map_cons, List.prod_cons, map_mul]
      exact .mul_of_commute ((Commute.list_prod_right _ _ (List.forall_mem_map.2 fun σ' _ => cc' π π σ σ')).map _)
        (semisimple_after_field_automorphism c.1 π σ) ih

theorem valuation_approximation_result_matrix_subring_valuation_approximation (property_N : matrix_quadratic_form_bounds.F.structural_axioms) (kf : fast_growing_bounds_algebraic.transcendence_flatness_framework.cyclotomic_field_properties) (p_prime_in_ring : fast_growing_bounds_algebraic.transcendence_flatness_framework.prime_nondivisor_existence) : fast_growing_bounds_algebraic.transcendence_flatness_framework.step_two_vanishing_transfer := fun D R y N₀ sd cayley_transform_cayley_transform_exponential triangular_action_conditions n_ne_zero => by
  have f_preserves_bound := sd.1
  have c := cayley_transform_cayley_transform_exponential.1
  obtain ⟨⟨_, rk, -⟩, _, -, θ, t0, t1, t2⟩ := kf R f_preserves_bound
  have gamma_def : θ ∈ fast_growing_bounds_algebraic.transcendence_flatness_framework.cyclotomic_field_class R := t2 ▸ IntermediateField.mem_adjoin_simple_self ℚ θ
  obtain ⟨c₀, c0, h⟩ := galois_valuation_construction_2 property_N kf p_prime_in_ring sd cayley_transform_cayley_transform_exponential triangular_action_conditions n_ne_zero rk (IntermediateField.subset_adjoin _ _ (integral_i f_preserves_bound))
    (fun i => IntermediateField.subset_adjoin _ _ (fast_growing_bounds_algebraic.K.P.algebraic_element_preserved_forward ofRealHom (cayley_transform_cayley_transform_exponential.2 (i, ())))) ⟨θ, gamma_def⟩
    (fast_growing_bounds_algebraic.K.P.height_of_map_injective (algebraMap _ ℂ) t0) ((isIntegral_algebraMap_iff (B := ℂ)).1 t1) fun τ τ' e => AlgEquiv.coe_algHom_injective
      (IntermediateField.algHom_ext_of_eq_adjoin ℚ t2.symm fun x m => by obtain rfl := m; exact Subtype.ext e)
  obtain ⟨-, q, O, -, -, -, -, q0, q_bracket_bound, -, -, h'⟩ := h 2 1 le_rfl one_pos (by norm_num)
  obtain ⟨α, g1, g2, eta2_over_eta3_cubed, -, integer_null_vector_existence_result, s, π, H, h1, H', h2, pi_ne_zero_3, p1 : O.valuation π < 1, i, e : _ = H * filter_mul_step D y π, -⟩ := h' (.refl ℂ)
  have pm_identity : q ≤ A 61 R := q_bracket_bound.trans (fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound (ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide)) c0)
  have dg : ∀ v (μ : ℂ), le_pow_base_bound α *ᵥ v = μ • v → ∀ σ : ℂ ≃+* ℂ, theta_operator_algebra D y (σ ∘ v) := fun v μ b σ =>
    nondegenerate_implies_pure c.1 h1 h2 i e integer_null_vector_existence_result pi_ne_zero_3 p1 (μ := σ μ) (funext fun j => by
      have := σ.toRingHom.map_mulVec (le_pow_base_bound α) v j
      rw [b, show (le_pow_base_bound α).map σ.toRingHom = le_pow_base_bound α from Matrix.ext fun i j => map_ratCast σ _] at this
      exact this.symm.trans (map_mul σ _ _))
  refine ⟨α, ⟨q, up pm_identity, q0, g1⟩, fun i j => fast_growing_bounds_algebraic.tower_exp_and_integral_bounds.denominator_monotone ((rational_algebraic_integer_denominator_divides q0 (eta2_over_eta3_cubed i j)).2 f_preserves_bound pm_identity) (A_monotone_lie_algebra_determinant_bounds (by decide)),
    ⟨g1.1.1, g2, s.iSup_eigenspace_eq_top, O, _, (one_lt_inv₀ (O.valuation.pos_iff.2 pi_ne_zero_3)).2 p1, fun v μ v0 a b =>
      (smul_linear_map h1 h2 i v0 (inv_ne_zero pi_ne_zero_3) (by rw [← congrArg (filter_mul_step D y π *ᵥ ·) a, mulVec_mulVec, (adjoint_matrix_identities c.1 π).2.1, smul_mulVec, a])
        (e ▸ b)).trans (map_inv₀ _ _)⟩, c₀, up c0, fun Z N z n0 n1 => ?_⟩
  obtain ⟨l, q, O, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A, iterate_ack_four_le_ack_six, a7, iterated_ackermann_bound_galois_descent_iterated_bounds, h⟩ := h Z N z n0 n1
  refine ⟨l, q, O, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A, iterate_ack_four_le_ack_six, a7, iterated_ackermann_bound_galois_descent_iterated_bounds, fun σ => ?_⟩
  obtain ⟨g, g1, g2, -, analytic_zeta_polynomial_dependence_result, -, -, π, H, h1, H', h2, -, p1, -, e1, e2, p, q⟩ := h σ
  have submatrix_2 : ∀ (b : ℂ) (M : sq_matrix D.n ℂ), σ.mapMatrix (b • M) = σ b • σ.mapMatrix M := fun b M =>
    Matrix.ext fun i j => map_mul σ _ _
  have matrix_right_inverse := congrArg σ.mapMatrix (adjoint_matrix_identities c.1 π).1
  have matrix_left_inverse := congrArg σ.mapMatrix (adjoint_matrix_identities c.1 π⁻¹).2.2
  simp only [map_mul, map_add, map_sub, map_one, submatrix_2, inv_inv] at matrix_right_inverse matrix_left_inverse
  simp only [RingEquiv.mapMatrix_apply] at matrix_right_inverse matrix_left_inverse
  refine ⟨g, g1, ⟨g2, fun v μ b => analytic_zeta_polynomial_dependence_result v (dg v μ b)⟩, fun i j => ⟨?_, ?_⟩⟩
  · rw [e1, mul_assoc, matrix_right_inverse, mul_smul_comm, Matrix.smul_apply, smul_eq_mul, map_mul]
    exact (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (matrix_subring_entrywise_iff.1 (mul_mem h1 p) i j))).trans_lt p1
  · rw [e2, ← mul_assoc, matrix_left_inverse]
    exact matrix_subring_entrywise_iff.1 (mul_mem (add_mem (scalar_mul_preserves_matrix_subring ((O.valuation_le_one_iff _).1 p1.le) q)
      (sub_mem (sub_mem (one_mem _) p) q)) h2) i j

end almost_complex_lattice_automorphic.transcendence_flatness_framework.matrix_subring_valuation_approximation
