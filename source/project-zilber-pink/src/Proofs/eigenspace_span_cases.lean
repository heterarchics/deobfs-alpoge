import Proofs.lie_bound_elimination

set_option autoImplicit false
open fast_growing_bounds_algebraic.master_hypotheses_and_witness_extraction (exists_le_A_k_R triangular_action_conditions rho_image_in_adjoin mul_le_pow_add pow_le_pow_mul_master_hypotheses_and_witness_extraction le_self_pow_one evaluate_symmetric_form)
variable {R₀ : ℕ} (B₀ : fast_growing_bounds_algebraic.growth_param_conditions R₀)

section

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.R
open Matrix matrix_quadratic_form_bounds
variable {κ : Type} [Fintype κ] [DecidableEq κ] {n : ℕ}
theorem implies_property_from {κ : Type} [Fintype κ] [DecidableEq κ] {c C : ℝ} (H : fast_growing_bounds_algebraic.master_hypotheses_and_witness_extraction.parametric_predicate_via_witness_extraction κ c C) : fast_growing_bounds_algebraic.master_hypotheses_and_witness_extraction.positive_constant_conjugated_matrix_bound κ c C := by
  intro Q A P P' χ ν e w d s h0 t
  have e1 : int_matrix_to_real_matrix_quadratic_form_bounds P * int_matrix_to_real_matrix_quadratic_form_bounds P' = 1 := by rw [← map_preserves_matrix_multiplication, e]; exact Matrix.map_one _ Int.cast_zero Int.cast_one
  have e2 : ∀ X, int_matrix_to_real_matrix_quadratic_form_bounds P * (int_matrix_to_real_matrix_quadratic_form_bounds P' * X) = X := fun X => by rw [← mul_assoc, e1, one_mul]
  have g_inverse_lipschitz : ∀ X, (int_matrix_to_real_matrix_quadratic_form_bounds P')ᵀ * ((int_matrix_to_real_matrix_quadratic_form_bounds P)ᵀ * X) = X := fun X => by rw [← mul_assoc, ← transpose_mul, e1, transpose_one, one_mul]
  have u : IsUnit ((int_matrix_to_real_matrix_quadratic_form_bounds P)ᵀ * Q * int_matrix_to_real_matrix_quadratic_form_bounds P).det := by
    have := isUnit_det_of_right_inverse e1
    rw [det_mul, det_mul, det_transpose]; exact (this.mul d.isUnit).mul this
  have s' : (int_matrix_to_real_matrix_quadratic_form_bounds (P' * A * P))ᵀ * ((int_matrix_to_real_matrix_quadratic_form_bounds P)ᵀ * Q * int_matrix_to_real_matrix_quadratic_form_bounds P) = (int_matrix_to_real_matrix_quadratic_form_bounds P)ᵀ * Q * int_matrix_to_real_matrix_quadratic_form_bounds P * int_matrix_to_real_matrix_quadratic_form_bounds (P' * A * P) := by
    simp only [map_preserves_matrix_multiplication, transpose_mul, mul_assoc, e2, g_inverse_lipschitz]
    rw [← mul_assoc _ Q, s, mul_assoc]
  refine H _ χ ν {P' * A * P} w h0 (fun _ h => ?_) _ rfl (Submodule.subset_span ⟨_, rfl, ?_⟩)
  · rw [h, s', trace_mul_comm, mul_assoc _ _ (int_matrix_to_real_matrix_quadratic_form_bounds (P' * A * P)), nonsing_inv_mul_cancel_left _ _ u]
    simp only [map_preserves_matrix_multiplication, mul_assoc, e2]
    rwa [trace_mul_comm, mul_assoc, mul_assoc, e1, mul_one]
  · rw [mul_assoc _⁻¹, s', nonsing_inv_mul_cancel_left _ _ u]
end almost_complex_lattice_automorphic.R
end
end
section

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.integer_matrix_properties
open Matrix Complex matrix_quadratic_form_bounds matrix_quadratic_form_bounds.gaussian_sum_period_domain IntermediateField
variable {g : ℕ}
open bilinear_form_shift_operator in
theorem existence_of_special_element_under_base (choice_q_H_pi_bound : symplectic_action_axiom) (a_le_t_minus_invR_times_J_with_Q : automorphism_transitivity_and_group_action_matrix_quadratic_form_bounds) (d : standard_and_rational_evaluation) (c2 : bilinear_form_shift_operator.connected_component_subgroup) {g M : ℕ} {c₁ : ℝ} {𝒯 : _} (hM : 0 < M) (galois_division_valuation : 4 ∣ M) (B : Base g M c₁ 𝒯)
    (a1 : galois_conjugation_condition g M) : ∀ (τ : triplet_structure g) k σ, monotone_predicate_le M k τ → stabilizer_of_coloring k σ → ∃ u, is_Galois_equivariant_pair σ τ τ u ∧ matrix_quadratic_form_bounds.approx_mod_integer M (u M) 1 := by
  intro τ k σ hk hσ
  obtain ⟨τ', u, mk, l, hu, hl⟩ := a1 σ τ hk.1
  have z : IsPrimitiveRoot (ex (1 / (2 * M ^ 2))) (2 * M ^ 2) := by
    exact_mod_cast primitive_root_exp_one_over_n (n := 2 * M ^ 2) (by positivity)
  rw [hσ _ (root_of_unity_in_k hM hk.2.2.1 ((z.pow_eq_one_iff_dvd _).2 ⟨4, by ring⟩)), ex_power_rule_gaussian_sum_period_domain] at hl
  have dl := (z.zpow_eq_one_iff_dvd (l - 1)).1 (by
    rw [zpow_sub_one₀ (z.ne_zero (by positivity)), ← hl, mul_inv_cancel₀ (z.ne_zero (by positivity))])
  have u1 : matrix_quadratic_form_bounds.approx_mod_integer (2 * M ^ 2) (u (2 * M ^ 2)) 1 := by
    rw [hu, ← fromBlocks_one]
    rintro (i | i) (j | j)
    · exact (dl.mul_right ((1 : Matrix _ _ ℤ) i j)).trans (dvd_of_eq (sub_one_mul _ _))
    all_goals simp [-fromBlocks_one]
  obtain ⟨κ, kappa_witness, h⟩ := mk.val
  replace h : ∀ c, σ (rational_theta_series M τ c) = κ * rational_theta_series M τ' c := fun c => by
    have p := (c2 _ _ _ _ ((d g).2 τ' mk.tgt).1).1 M hM 0
    rw [one_zero_id] at p
    rw [gauss_sum_nat_to_lattice_scaling d hk.1, gauss_sum_nat_to_lattice_scaling d mk.tgt, ← gauss_sum_rational_to_lattice_scaling d hk.1, h M _ (by positivity) dvd_rfl, gauss_sum_rational_to_lattice_scaling d mk.tgt, ← p, ← p]
    obtain ⟨m, hm⟩ := bilinear_form_shift_operator.equiv_mod_iff_map_eq.1 u1
    congr 2
    ext i
    rw [hm, add_mulVec, smul_mulVec, one_mulVec, truncated_composition_in_kernel, truncated_composition_in_kernel, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add,
      Int.cast_mul, Int.cast_natCast (2 * M ^ 2), ZMod.natCast_self, zero_mul, add_zero]
  obtain ⟨T, hT, spec_condition_a⟩ := B.Z_F_family τ hk.1
  obtain ⟨c₀, hc⟩ := Finset.card_pos.1 (B.card T hT ▸ (by positivity) : 0 < T.card)
  have n0 := Finset.prod_ne_zero_iff.1 spec_condition_a c₀ hc
  have n1 := (map_ne_zero σ).2 n0
  obtain ⟨γ, hγ, rfl⟩ := B.sep τ' mk.tgt τ hk.1 ⟨κ * rational_theta_series M τ c₀ / σ (rational_theta_series M τ c₀), div_ne_zero (mul_ne_zero kappa_witness n0) n1, funext fun c => by
    have := hσ _ (hk.2.2.2 c₀ c)
    rw [growth_factor_growth_sequence_moments, map_div₀, h c, div_eq_div_iff n1 n0] at this
    rw [Pi.smul_apply, smul_eq_mul]
    field_simp
    linear_combination -this⟩
  have congruent_implies_div := (B.gamma_component_divisibility γ hγ).imp (rel_dvd_of_dvd (galois_division_valuation.mul_left 2)) (rel_dvd_of_dvd (galois_division_valuation.mul_left 2))
  have D4_vec_mul_injective : M ∣ 2 * M ^ 2 := (dvd_pow_self M two_ne_zero).mul_left 2
  have u4 := (equiv_iff_mod_n_matrix_eq.1 (mk.galois_equivariant_pair_implies_approx_sequence M _ (by positivity) D4_vec_mul_injective)).trans (equiv_iff_mod_n_matrix_eq.1 (rel_dvd_of_dvd D4_vec_mul_injective u1))
  have m1 := (a_le_t_minus_invR_times_J_with_Q g).1 σ _ _ _ _ _ _ mk ((a_le_t_minus_invR_times_J_with_Q g).2 γ τ' mk.tgt congruent_implies_div)
  obtain e | e := (B.gamma_component_divisibility γ hγ).imp (rel_dvd_of_dvd (Dvd.intro_left 2 rfl)) (rel_dvd_of_dvd (Dvd.intro_left 2 rfl))
  · exact ⟨_, m1, by simpa only [equiv_iff_mod_n_matrix_eq, map_mul, u4, map_one, mul_one] using e⟩
  · have double_poly_map := (a_le_t_minus_invR_times_J_with_Q g).2 ⟨-1, SymplecticGroup.neg_mem (one_mem _)⟩ _ hk.1 (.inr (equiv_iff_mod_n_matrix_eq.2 rfl))
    rw [(choice_q_H_pi_bound g).1 (Subtype.val (⟨-1, _⟩ : multiplicative_submultiplicative g)), show omega_is_good (-1 : matrix_over g ℤ) = -1 from (rank_neg _).trans (congrArg _ rank_one_integer_matrix_properties),
      ((choice_q_H_pi_bound g).2.2.1 _).2] at double_poly_map
    exact ⟨_, (a_le_t_minus_invR_times_J_with_Q g).1 σ _ _ _ _ _ _ m1 double_poly_map, by
      simp only [equiv_iff_mod_n_matrix_eq, map_mul, u4, equiv_iff_mod_n_matrix_eq.1 e, map_one, map_neg, mul_one, neg_mul_neg]⟩
end almost_complex_lattice_automorphic.integer_matrix_properties
end
end
section

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.integer_matrix_properties.adic_convergence_intertwining
open Matrix
open matrix_quadratic_form_bounds (matrix_over triplet_structure fin_g_coproduct ex omega_is_good)
theorem property_for_small_exponent {g M : ℕ} (hM : 0 < M) (d3 : 3 ∣ M) (H : matrix_quadratic_form_bounds.galois_conjugation_condition g M) : fast_growing_bounds_algebraic.master_hypotheses_and_witness_extraction.integral_root_of_unity_existence_application g (ex (1 / (2 * M ^ 2))) := by
  have n0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  refine ⟨IsIntegral.of_pow (n := 2 * M ^ 2) (by positivity) ?_, fun σ s τ t => ?_⟩
  · have : ((2 * M ^ 2 : ℕ) : ℂ) * (2 * Real.pi * Complex.I * (1 / (2 * M ^ 2))) = 2 * Real.pi * Complex.I := by
      push_cast; field_simp
    rw [ex, ← Complex.exp_nat_mul, this, Complex.exp_two_pi_mul_I]; exact isIntegral_one
  obtain ⟨τ', v, m, k, e1, e2⟩ := H σ τ t
  rw [s, ex, ex, Complex.exp_eq_exp_iff_exists_int] at e2
  obtain ⟨j, e2⟩ := e2
  have g_inverse_lipschitz : (1 : ℂ) = k + j * (2 * M ^ 2) := by
    have := mul_left_cancel₀ Complex.two_pi_I_ne_zero
      (e2.trans (show _ = 2 * Real.pi * Complex.I * (k / (2 * M ^ 2) + j) by ring))
    field_simp at this; linear_combination this
  have eventually_property_c_at_top : (1 : ℤ) = k + j * (2 * M ^ 2) := by exact_mod_cast g_inverse_lipschitz
  refine ⟨τ', v, m, fun a b => ?_⟩
  have c := m.galois_equivariant_pair_implies_approx_sequence 3 (2 * M ^ 2) (by positivity) (Dvd.dvd.mul_left (dvd_pow d3 two_ne_zero) 2) a b
  obtain ⟨r, rfl⟩ := d3
  have d : (3 : ℤ) ∣ k - 1 := ⟨-(j * 6 * r ^ 2), by push_cast at eventually_property_c_at_top; linear_combination -eventually_property_c_at_top⟩
  have : ((3 : ℕ) : ℤ) ∣ (fromBlocks (k • 1) 0 0 1 - 1 : matrix_over g ℤ) a b := by
    rcases a with a | a <;> rcases b with b | b
    · by_cases h : a = b
      · subst h; simpa only [Matrix.sub_apply, fromBlocks_apply₁₁, Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one, Nat.cast_ofNat] using d
      · simp only [Matrix.sub_apply, fromBlocks_apply₁₁, Matrix.smul_apply, one_apply_ne h, one_apply_ne (Sum.inl_injective.ne h), smul_zero, sub_zero, dvd_zero]
    all_goals simp [one_apply]
  rw [e1] at c
  simpa only [Matrix.sub_apply, sub_add_sub_cancel] using dvd_add c this
end almost_complex_lattice_automorphic.integer_matrix_properties.adic_convergence_intertwining
end
end
include B₀
section

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.integer_matrix_properties
open Matrix matrix_quadratic_form_bounds matrix_quadratic_form_bounds.torus_fourier_theta_series
open scoped Kronecker
variable {g : ℕ}
theorem property_case_20 (l1 : inverse_sq_list) (choice_q_H_pi_bound : symplectic_action_axiom) (cancellation_mod_three : sl2_triple_structure_matrix_determinant_diophantine_approximation) {g : ℕ} (z₀ : fast_growing_bounds_algebraic.master_hypotheses_and_witness_extraction.pure_shimura_bounds_composite_structure g R₀) : exists_le_A_k_R 20 R₀ (fast_growing_bounds_algebraic.master_hypotheses_and_witness_extraction.false_elimination_base g) := by
  obtain ⟨c₀, c₁, c₂, C, ⟨c0, red⟩, ⟨c1, existence_bound_nat_param⟩, ⟨c2, s1⟩, property_B_monotone_in_R, hA⟩ := z₀.red
  have abs_le_one_cases := lt_min c1 c2
  replace property_B_monotone_in_R := almost_complex_lattice_automorphic.R.implies_property_from property_B_monotone_in_R
  have io := z₀.io
  obtain ⟨A, hA, complexity_ratio⟩ : ∃ A : ℕ, C ≤ A ∧ A ≤ R₀ := ⟨_, hA, le_rfl⟩
  obtain ⟨c, hc, tuple_x⟩ : ∃ c, (∀ x : ℕ, ((2 * (A * (x * (x * Fintype.card (fin_g_coproduct g × fin_g_coproduct g)) + 1)) + 1) ^ Fintype.card (fin_g_coproduct g × fin_g_coproduct g)) ^
      Fintype.card (fin_g_coproduct g × fin_g_coproduct g) ≤ (x + 2) ^ c) ∧ c ≤ fast_growing_bounds_algebraic.A 20 R₀ :=
    ⟨_, fun x => pow_le_pow_mul_master_hypotheses_and_witness_extraction (pow_le_pow_mul_master_hypotheses_and_witness_extraction (rho_image_in_adjoin (mul_le_pow_add (evaluate_symmetric_form 2) (mul_le_pow_add (evaluate_symmetric_form A) (rho_image_in_adjoin (mul_le_pow_add le_self_pow_one (mul_le_pow_add le_self_pow_one (evaluate_symmetric_form _))) (evaluate_symmetric_form 1)))) (evaluate_symmetric_form 1)) _) _, by
      rw [Fintype.card_prod]; exact (by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | with_reducible (first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad B₀ | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step B₀ | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates B₀ | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound B₀ | apply fast_growing_bounds_algebraic.master_hypotheses_and_witness_extraction.lie_ideal_is_full) | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements B₀ (by decide))⟩
  refine ⟨c, tuple_x, fun δ d0 τ₁ h₁ => ?_⟩
  obtain ⟨γ₁, r₁⟩ := red τ₁ h₁
  suffices H : transfer_structure_embedding_tower_proportionality _ fun τ => hermite_reduction_conditions c₀ τ ∧ delta_approximation_relation δ (matrix_quadratic_form_bounds.multiplicative_action_instance γ₁.1 τ₁) τ by
    obtain ⟨F, a, b⟩ := H
    exact ⟨F, a.trans (hc δ), fun τ₂ h₂ i => (red τ₂ h₂).imp fun γ r => b _ ⟨r, i.multiplicative_action_instance choice_q_H_pi_bound h₁ h₂ _ _⟩⟩
  generalize matrix_quadratic_form_bounds.multiplicative_action_instance γ₁.1 τ₁ = τ₁ at r₁
  generalize hX : A * (δ * (δ * Fintype.card (fin_g_coproduct g × fin_g_coproduct g)) + 1) = X
  have : ∀ τ, hermite_reduction_conditions c₀ τ ∧ delta_approximation_relation δ τ₁ τ → ∃ M : Matrix (fin_g_coproduct g × fin_g_coproduct g) (fin_g_coproduct g × fin_g_coproduct g) ℤ, (∀ p q, M p q ∈ Finset.Icc (-X : ℤ) X) ∧
      (∀ T w, int_matrix_to_real_matrix_quadratic_form_bounds M *ᵥ w = abs_ev T → T * cast_to_complex τ₁ = cast_to_complex τ * T) ∧ ∃ φ w, IsUnit φ ∧ int_matrix_to_real_matrix_quadratic_form_bounds M *ᵥ w = abs_ev φ := by
    rintro τ ⟨r, 𝔞, ⟨φ₀, a, u⟩, b, e⟩
    choose φ e1 e2 g_inverse_lipschitz using fun q : fin_g_coproduct g × fin_g_coproduct g => e (matrix_int_cast (single q.1 q.2 1)) (int_matrix_to_rat_is_integer _)
    choose Z one_point_weighted_sum_probabilistic_independence_bounds using fun q => (e2 q).ex
    obtain ⟨P, hP⟩ : ∃ P : Matrix (fin_g_coproduct g × fin_g_coproduct g) (fin_g_coproduct g × fin_g_coproduct g) ℝ, P = Matrix.of fun p q => abs_ev (semiconj_map ℝ (φ q)) p := ⟨_, rfl⟩
    have m1 : int_matrix_to_real_matrix_quadratic_form_bounds (Matrix.of fun p q : fin_g_coproduct g × fin_g_coproduct g => Z q p.1 p.2) = (δ : ℝ) • P := by
      ext p q
      simpa [int_matrix_to_real_matrix_quadratic_form_bounds, matrix_int_cast, hP, abs_ev] using congrArg (Rat.cast : ℚ → ℝ) (congrFun (congrFun (one_point_weighted_sum_probabilistic_independence_bounds q) p.1) p.2)
    have p1 := ((l1 g).1 _ r₁.1).2.2.1
    have w := ((cancellation_mod_three _ (fin_g_coproduct g) _ _ _ abs_le_one_cases ((cancellation_mod_three _ (fin_g_coproduct g) _ _ _ c1 (existence_bound_nat_param τ r).1).1 _ abs_le_one_cases (min_le_left _ _))).2 _ _
      ((cancellation_mod_three _ (fin_g_coproduct g) _ _ _ c2 (s1 _ _ (existence_bound_nat_param τ₁ r₁).1).2).1 _ abs_le_one_cases (min_le_right _ _))).1
    have section_map_morphism_pullback := ((l1 g).1 _ r.1).2.2.1.kronecker p1.inv
    have k : ∀ ψ ∈ 𝔞, abs_ev (semiconj_map ℝ ψ) ᵥ* (neg_j_times_tau τ ⊗ₖ (neg_j_times_tau τ₁)⁻¹ * P) = abs_ev (semiconj_map ℝ ψ) ᵥ* (neg_j_times_tau τ ⊗ₖ (neg_j_times_tau τ₁)⁻¹) := fun ψ m => funext fun q => by
      have := vec_kronecker_inv_trace_identity p1 (transpose_intertwining_symmetry l1 r₁.1 r.1 (b ψ m))
      rw [hP]
      refine (this (semiconj_map ℝ (φ q))).trans ?_
      rw [← valuation_commutes_with_scalar_lift, ← map_mul, rat_matrix_cast_trace_preserved, g_inverse_lipschitz q ψ m, ← rat_matrix_cast_trace_preserved, map_mul, valuation_commutes_with_scalar_lift, ← this,
        show abs_ev (semiconj_map ℝ (matrix_int_cast (single q.1 q.2 1))) = Pi.single q 1 by
          ext p
          by_cases o : q = p
          · subst o; simp [abs_ev, matrix_int_cast]
          · have n : ¬(q.1 = p.1 ∧ q.2 = p.2) := fun k => o (Prod.ext k.1 k.2)
            simp [abs_ev, matrix_int_cast, single_apply, n, Pi.single_eq_of_ne' o], mulVec_single_one]
      rfl
    generalize neg_j_times_tau τ ⊗ₖ (neg_j_times_tau τ₁)⁻¹ = G at w section_map_morphism_pullback k
    have s : Gᵀ = G := section_map_morphism_pullback.1
    have matrix_right_inverse : Pᵀ * (G * P) = Pᵀ * G := Matrix.ext fun p q => by
      have := congrFun (k _ (e1 p)) q
      rw [hP] at this ⊢; exact this
    have matrix_left_inverse : Pᵀ * G = G * P := by
      have := congrArg transpose matrix_right_inverse
      rwa [transpose_mul, transpose_mul, transpose_transpose, s, mul_assoc, matrix_right_inverse, transpose_mul, s, transpose_transpose] at this
    obtain ⟨j, delta_x_expansion_sum, delta_eq_difference⟩ := almost_complex_lattice_automorphic.R.idempotent_matrix_trace_is_integer_matrix_lie_algebra_results (section_map_morphism_pullback.isUnit.mul_left_cancel (by rw [← mul_assoc, ← matrix_left_inverse, mul_assoc, matrix_right_inverse]) : P * P = P)
    have unit_shift_lemma : P * P = P := section_map_morphism_pullback.isUnit.mul_left_cancel (by rw [← mul_assoc, ← matrix_left_inverse, mul_assoc, matrix_right_inverse])
    have d1 : (δ : ℝ) ≠ 0 := by positivity
    refine ⟨Matrix.of fun p q => Z q p.1 p.2, fun p q => Finset.mem_Icc.2 (abs_le.1 ?_), fun T v h => ?_, _,
      (δ : ℝ)⁻¹ • abs_ev (semiconj_map ℝ φ₀), u.map (semiconj_map ℝ), ?_⟩
    · have := property_B_monotone_in_R G _ 1 1 _ (δ * (δ * Fintype.card (fin_g_coproduct g × fin_g_coproduct g)) + 1) (one_mul 1) (by simpa [int_matrix_to_real_matrix_quadratic_form_bounds] using w) section_map_morphism_pullback.det_pos.ne'
        (by rw [m1, transpose_smul, smul_mul_assoc, matrix_left_inverse, mul_smul_comm]) (by positivity) (by
          rw [m1, smul_mul_assoc, mul_smul_comm, unit_shift_lemma, trace_smul, trace_smul, delta_eq_difference, smul_eq_mul, smul_eq_mul]
          refine le_trans ?_ (le_add_of_nonneg_right zero_le_one); gcongr) p q
      rw [one_mul, mul_one] at this
      rw [← hX]
      exact_mod_cast this.trans (mul_le_mul_of_nonneg_right hA (by positivity))
    · have : T = ∑ q, (δ * v q) • semiconj_map ℝ (φ q) := Matrix.ext fun a b => (congrFun h (a, b)).symm.trans (by
        simp only [m1, hP, mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, of_apply, abs_ev, smul_eq_mul, mul_right_comm])
      simp only [this, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, b _ (e1 _)]
    · rw [m1, smul_mulVec, mulVec_smul, smul_inv_smul₀ d1]
      have := k φ₀ a
      rw [← matrix_left_inverse, ← vecMul_vecMul, vecMul_transpose] at this
      exact vecMul_injective_of_isUnit section_map_morphism_pullback.isUnit this
  choose! f f1 f2 l_fixes_vector_c using this
  refine matrix_map_subtype_injective (product_covering_number_bound fun _ => product_covering_number_bound fun _ => ⟨Finset.Icc (-X : ℤ) X, by rw [Int.card_Icc]; omega, fun _ => id⟩) f f1
    fun τ τ' a b e => (l1 g).2.1 a.1.1 b.1.1 ?_
  obtain ⟨φ, w, u, k⟩ := l_fixes_vector_c τ a
  exact u.mul_right_cancel ((f2 τ a φ w k).symm.trans (f2 τ' b φ w (e ▸ k)))
end almost_complex_lattice_automorphic.integer_matrix_properties
end
end
section

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.integer_matrix_properties
open Matrix Complex matrix_quadratic_form_bounds matrix_quadratic_form_bounds.gaussian_sum_period_domain IntermediateField
variable {g : ℕ}
open matrix_quadratic_form_bounds.gaussian_sum_period_domain.T in
theorem property_case_9 (h2 : symplectic_action_axiom) (d1 : standard_and_rational_evaluation) (f1 : bilinear_form_shift_operator.solve_linear_system) {M : ℕ} {c : ℝ} {𝒯 : _} (b : Base g M c 𝒯) (hM : 0 < M) (m₀ : M ≤ R₀)
    (io : Fintype.card (fin_g_coproduct g) ≤ R₀) : exists_le_A_k_R 9 R₀ (fast_growing_bounds_algebraic.master_hypotheses_and_witness_extraction.false_elimination_with_params g M) := by
  classical
  have galois_pullback_actions : 0 < 8 * M ^ 2 := by positivity
  let F := (Finset.univ : Finset (separating_model_data g M → separating_model_data g M)) ×ˢ
    Fintype.piFinset fun _ : separating_model_data g M => Polynomial.nthRootsFinset (8 * M ^ 2) (1 : ℂ)
  refine ⟨F.card, by
    simp only [F, Finset.card_product, Finset.card_univ, Fintype.card_piFinset, Finset.prod_const, Fintype.card_fun,
      Fintype.card_fin, (primitive_root_exp_one_over_8M2 hM).card_nthRootsFinset]
    exact (by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | with_reducible (first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad B₀ | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step B₀ | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates B₀ | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound B₀ | apply fast_growing_bounds_algebraic.master_hypotheses_and_witness_extraction.lie_ideal_is_full) | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements B₀ (by decide)), fun τ k S hk hζ H => ?_⟩
  obtain ⟨_, _, -, m, -⟩ := H (RingEquiv.refl ℂ) fun _ _ => rfl
  obtain ⟨k₁, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q⟩ := f1 k (separating_model_data g M × separating_model_data g M) (fun p => growth_factor_growth_sequence_moments M p.1 τ p.2) ((F ×ˢ S).image
    fun w p => w.1.2 p.2 * rational_theta_series M w.2 (w.1.1 p.2) / (w.1.2 p.1 * rational_theta_series M w.2 (w.1.1 p.1))) fun σ hσ => by
      obtain ⟨τ', u, γ, m, hS⟩ := H σ hσ
      obtain ⟨κ, kappa_witness, v⟩ := m.val
      obtain ⟨π, ζ, integer_matrix_one, -, total_scale⟩ := b.mono γ
      obtain ⟨s, s1, s2⟩ := total_scale τ' m.tgt
      have s0 : s ≠ 0 := fun h => (((h2 g).2.1 γ).2 τ' m.tgt).1 (pow_eq_zero_iff galois_pullback_actions.ne' |>.1 (by
        rw [← s1, h, zero_pow (by positivity)]))
      choose f ξ x1 c0_prime_bound using fun c : separating_model_data g M => shift d1 hM m.tgt (u (2 * M ^ 2) *ᵥ fun i => (c i : ℕ))
      have k : ∀ c, σ (rational_theta_series M τ c) = κ / s * (ξ c / ζ (f c) * rational_theta_series M (matrix_quadratic_form_bounds.multiplicative_action_instance γ.1 τ') (π (f c))) := fun c => by
        have := v M _ (by positivity) dvd_rfl fun i => (c i : ℕ)
        have z0 : ζ (f c) ≠ 0 := fun h => by simpa [h, hM.ne'] using integer_matrix_one (f c)
        rw [c0_prime_bound] at this
        rw [s2, show σ (rational_theta_series M τ c) = _ from this]
        field_simp
      refine Finset.mem_image.2 ⟨((fun c => π (f c), fun c => ξ c / ζ (f c)), matrix_quadratic_form_bounds.multiplicative_action_instance γ.1 τ'),
        Finset.mem_product.2 ⟨Finset.mem_product.2 ⟨Finset.mem_univ _, Fintype.mem_piFinset.2 fun c =>
          (Polynomial.mem_nthRootsFinset galois_pullback_actions _).2 (by rw [div_pow, x1, integer_matrix_one, div_one])⟩, hS⟩,
        funext fun p => ?_⟩
      rw [growth_factor_growth_sequence_moments, map_div₀, k, k, mul_div_mul_left _ _ (div_ne_zero kappa_witness s0)]
  exact ⟨k₁, a2, ⟨m.src, a1, a2 hζ, fun c₀ c => a_le_t_minus_invR_times_J_with_Q (c₀, c)⟩, a3.trans (Nat.mul_le_mul_left _
    (Finset.card_image_le.trans (Finset.card_product _ _).le))⟩
end almost_complex_lattice_automorphic.integer_matrix_properties
end
end
section

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.integer_matrix_properties
open Matrix Complex matrix_quadratic_form_bounds matrix_quadratic_form_bounds.gaussian_sum_period_domain IntermediateField
variable {g : ℕ}
theorem property_case_10 (l1 : inverse_sq_list) (choice_q_H_pi_bound : symplectic_action_axiom) (fourier_transform_sum_b_identity : standard_and_rational_evaluation) (c2 : bilinear_form_shift_operator.connected_component_subgroup) (f1 : bilinear_form_shift_operator.solve_linear_system) {g : ℕ} (z₀ : fast_growing_bounds_algebraic.master_hypotheses_and_witness_extraction.pure_shimura_bounds_composite_structure g R₀) : exists_le_A_k_R 10 R₀ (fast_growing_bounds_algebraic.master_hypotheses_and_witness_extraction.false_elimination_variant_1 g) := by
  obtain ⟨M, m₀, hM, d, ⟨_, 𝒯, b⟩, a1, -⟩ := z₀.tag_of
  have d3 : 3 ∣ M := dvd_trans ⟨4, rfl⟩ d
  have eta2_over_eta3_cubed := existence_of_special_element_under_base choice_q_H_pi_bound (torus_fourier_theta_series.automorphism_transitivity_and_group_action_torus_fourier_theta_series l1 choice_q_H_pi_bound) fourier_transform_sum_b_identity c2 hM (dvd_trans ⟨3, rfl⟩ d) b a1
  obtain ⟨C, tuple_x, opaque_implication_3⟩ := property_case_9 B₀ choice_q_H_pi_bound fourier_transform_sum_b_identity f1 b hM m₀ z₀.io
  have gamma_in_level3_implies : IsIntegral ℚ _ := ((primitive_root_exp_one_over_8M2 hM).isIntegral (by positivity)).tower_top
  have := adjoin.finiteDimensional gamma_in_level3_implies
  refine ⟨Module.finrank ℚ ℚ⟮ex (1 / (8 * M ^ 2))⟯ * C, fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step B₀ ((fast_growing_bounds_algebraic.master_hypotheses_and_witness_extraction.apply_group_element_at_index (primitive_root_exp_one_over_8M2 hM) (by positivity)).trans (by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | with_reducible (first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad B₀ | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step B₀ | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates B₀ | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound B₀ | apply fast_growing_bounds_algebraic.master_hypotheses_and_witness_extraction.lie_ideal_is_full) | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements B₀ (by decide))) tuple_x,
    fun k τ S f h => ?_⟩
  obtain ⟨k₁, a, b, c⟩ := opaque_implication_3 τ (ℚ⟮ex (1 / (8 * M ^ 2))⟯ ⊔ k) S inferInstance (le_sup_left (b := k) (mem_adjoin_simple_self _ _))
    fun σ s => h σ fun a m => s a (le_sup_right (b := k) m)
  refine ⟨k₁, le_sup_right.trans a, b.2.1, c.trans ?_, fun σ s => ?_⟩
  · exact (Nat.mul_le_mul_right _ (finrank_sup_le _ k)).trans (le_of_eq (by ring))
  · obtain ⟨v, x, y⟩ := eta2_over_eta3_cubed τ k₁ σ b s
    exact ⟨v, x, equiv_iff_mod_n_matrix_eq.2 ((equiv_iff_mod_n_matrix_eq.1 (x.galois_equivariant_pair_implies_approx_sequence 3 M hM d3)).trans (equiv_iff_mod_n_matrix_eq.1 (rel_dvd_of_dvd d3 y)))⟩
end almost_complex_lattice_automorphic.integer_matrix_properties
end
end
section

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.integer_matrix_properties
open Matrix Complex matrix_quadratic_form_bounds matrix_quadratic_form_bounds.torus_fourier_theta_series IntermediateField
open matrix_quadratic_form_bounds.gaussian_sum_period_domain (vector_field_and_frame_conditions monotone_predicate_le diophantine_approximation_and_covering and_of_null_sets primitive_root_exp_one_over_8M2)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
theorem field_degree_bound_from_case_9 {g M : ℕ} (hM : 0 < M) (m₀ : M ≤ R₀) (opaque_implication_3 : exists_le_A_k_R 9 R₀ (fast_growing_bounds_algebraic.master_hypotheses_and_witness_extraction.false_elimination_with_params g M)) : exists_le_A_k_R 10 R₀ fun C => ∀ (k : vector_field_and_frame_conditions) (τ : triplet_structure g),
    FiniteDimensional ℚ k → (∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k, σ a = a) → galois_equivariance_relation σ τ) →
      ∃ k₁, monotone_predicate_le M k₁ τ ∧ Module.finrank ℚ k₁ ≤ C * Module.finrank ℚ k := by
  obtain ⟨C, tuple_x, opaque_implication_3⟩ := opaque_implication_3
  have gamma_in_level3_implies : IsIntegral ℚ _ := ((primitive_root_exp_one_over_8M2 hM).isIntegral (by positivity)).tower_top
  have := adjoin.finiteDimensional gamma_in_level3_implies
  refine ⟨Module.finrank ℚ ℚ⟮ex (1 / (8 * M ^ 2))⟯ * C, fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step B₀ ((fast_growing_bounds_algebraic.master_hypotheses_and_witness_extraction.apply_group_element_at_index (primitive_root_exp_one_over_8M2 hM) (by positivity)).trans (by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | with_reducible (first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad B₀ | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step B₀ | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates B₀ | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound B₀ | apply fast_growing_bounds_algebraic.master_hypotheses_and_witness_extraction.lie_ideal_is_full) | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements B₀ (by decide))) tuple_x,
    fun k τ f h => ?_⟩
  obtain ⟨k₁, -, a, b⟩ := opaque_implication_3 τ (ℚ⟮ex (1 / (8 * M ^ 2))⟯ ⊔ k) {τ} inferInstance (le_sup_left (b := k) (mem_adjoin_simple_self _ _))
    fun σ s => by
      obtain ⟨τ', u, γ, x, y⟩ := h σ fun a m => s a (le_sup_right (b := k) m)
      exact ⟨τ', u, γ, x, Finset.mem_singleton.2 y⟩
  refine ⟨k₁, a, b.trans ?_⟩
  rw [Finset.card_singleton, mul_one, mul_right_comm]
  exact Nat.mul_le_mul_right _ (finrank_sup_le _ _)
end almost_complex_lattice_automorphic.integer_matrix_properties
end
end
section

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.integer_matrix_properties
open Matrix Complex matrix_quadratic_form_bounds matrix_quadratic_form_bounds.torus_fourier_theta_series IntermediateField
open matrix_quadratic_form_bounds.gaussian_sum_period_domain (vector_field_and_frame_conditions monotone_predicate_le diophantine_approximation_and_covering and_of_null_sets primitive_root_exp_one_over_8M2)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
theorem property_case_25 (choice_q_H_pi_bound : symplectic_action_axiom) (choice_cp_log_q_bound : analytic_coordinate_subalgebra) (galois_gl_finite_fiber_3 : galois_gl_finite_fiber) (field_descent_valuation_3 : field_descent_valuation) (lie_algebra_decomp : axiom_dimension_formula) (fourier_transform_sum_b_identity : gaussian_sum_period_domain.standard_and_rational_evaluation) (f1 : bilinear_form_shift_operator.solve_linear_system) {g : ℕ} (z₀ : fast_growing_bounds_algebraic.master_hypotheses_and_witness_extraction.pure_shimura_bounds_composite_structure g R₀) :
    exists_le_A_k_R 25 R₀ (fast_growing_bounds_algebraic.master_hypotheses_and_witness_extraction.false_elimination_variant_2 g) := by
  obtain ⟨M, m₀, hM, -, ⟨_, 𝒯, sign_form⟩, -, a, a₀, b, b₀, tuple_x⟩ := z₀.tag_of
  obtain ⟨C, c₀, dg⟩ := field_degree_bound_from_case_9 B₀ hM m₀ (property_case_9 B₀ choice_q_H_pi_bound fourier_transform_sum_b_identity f1 sign_form hM m₀ z₀.io)
  obtain ⟨e, e₀, witt_ideal⟩ := z₀.witt_ideal
  obtain ⟨c, hc, c₁⟩ : ∃ c, (∀ x : ℕ, ((a * (C * x) ^ b + 2) ^ e + 2) ^ e ≤ (x + 2) ^ c) ∧ c ≤ fast_growing_bounds_algebraic.A 25 R₀ :=
    ⟨_, fun x => pow_le_pow_mul_master_hypotheses_and_witness_extraction (rho_image_in_adjoin (pow_le_pow_mul_master_hypotheses_and_witness_extraction (rho_image_in_adjoin (mul_le_pow_add (evaluate_symmetric_form a) (pow_le_pow_mul_master_hypotheses_and_witness_extraction (mul_le_pow_add (evaluate_symmetric_form C) le_self_pow_one) b)) (evaluate_symmetric_form 2)) e) (evaluate_symmetric_form 2)) e, (by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | with_reducible (first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad B₀ | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step B₀ | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates B₀ | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound B₀ | apply fast_growing_bounds_algebraic.master_hypotheses_and_witness_extraction.lie_ideal_is_full) | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements B₀ (by decide))⟩
  refine ⟨c, c₁, fun k τ 𝔩 f s t m => ?_⟩
  obtain ⟨k₁, i, d⟩ := dg k τ f s
  obtain ⟨𝔥, N, h1, h2, h3, h4⟩ := tuple_x _ τ i.1 (field_extension_degree_bound_integer_matrix_properties i)
  obtain ⟨m1, double_poly_map⟩ := (choice_cp_log_q_bound g).2.2.2.2 τ i.1
  have n1 := ((lie_algebra_decomp g τ).2.1 _ h1).1
  have shift_two := ((lie_algebra_decomp g τ).2.1 _ m1).1
  have mono : ∀ {x y : Lie g}, x ≤ y → shifted_set x τ ⊆ shifted_set y τ := fun l _ p =>
    ⟨p.1, Submodule.span_mono (Set.image_mono l) p.2⟩
  have w : shifted_set (matrix_quadratic_form_bounds.minimal_sub_object τ) τ = shifted_set 𝔥 τ := ((((galois_gl_finite_fiber_3 g _ τ shift_two).2.2.2.1 _ n1).2 (mono (double_poly_map _ h1.2.2))).2 h2.le)
  obtain ⟨w_lie_elem, one_le_I_one, one_le_two_pow_nat, positive_definite_preserved_by, k_times_Co_le⟩ := (field_descent_valuation_3 g 𝔥 τ).1 n1
  obtain ⟨-, p1, p2⟩ := (field_descent_valuation_3 g w_lie_elem τ).2 one_le_two_pow_nat
  obtain ⟨-, q_bracket_bound, pm_identity⟩ := (field_descent_valuation_3 g 𝔩 τ).2 t
  obtain ⟨N₁, r1, r2⟩ := witt_ideal 𝔥 w_lie_elem τ N n1 one_le_two_pow_nat.1 one_le_I_one k_times_Co_le p1 h3
  obtain ⟨N₂, minimum_exponential_sum_implies_zero_derivative, fin24_to_fin4_integer_table⟩ := witt_ideal w_lie_elem 𝔩 τ N₁ one_le_two_pow_nat.1 t.1 (pm_identity _ τ one_le_two_pow_nat.1 (by rw [positive_definite_preserved_by, ← w]; exact mono m))
    ((p2 _ τ shift_two (by rw [positive_definite_preserved_by, w])).trans (double_poly_map _ (((choice_cp_log_q_bound g).2.2.1 𝔩 _).2 t.1.2.2))) q_bracket_bound r2
  refine ⟨N₂, minimum_exponential_sum_implies_zero_derivative.trans (le_trans ?_ (hc _)), fin24_to_fin4_integer_table⟩
  gcongr
  refine r1.trans ?_
  gcongr
  refine h4.trans ?_
  gcongr
end almost_complex_lattice_automorphic.integer_matrix_properties
end
end
section

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.integer_matrix_properties
open Matrix Complex matrix_quadratic_form_bounds matrix_quadratic_form_bounds.torus_fourier_theta_series
open matrix_quadratic_form_bounds.gaussian_sum_period_domain (vector_field_and_frame_conditions diophantine_approximation_and_covering standard_and_rational_evaluation lie_module_property and_of_null_sets)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ} (k : vector_field_and_frame_conditions) (τ : triplet_structure g) {N N' : ℕ}
variable {k τ}
theorem property_case_30 (l1 : inverse_sq_list) (choice_q_H_pi_bound : symplectic_action_axiom) (choice_cp_log_q_bound : analytic_coordinate_subalgebra) (le_H_plus_one_times_pi : gram_matrix_determinant) (galois_gl_finite_fiber_3 : galois_gl_finite_fiber) (field_descent_valuation_3 : field_descent_valuation) (lie_algebra_decomp : axiom_dimension_formula) (action_preserves_subspace_and_rank : axiom_equivariance) (a1 : self_referential_minimal_divisor) (fourier_transform_sum_b_identity : standard_and_rational_evaluation)
    (c2 : bilinear_form_shift_operator.connected_component_subgroup) (f1 : bilinear_form_shift_operator.solve_linear_system) {g : ℕ} (z₀ : fast_growing_bounds_algebraic.master_hypotheses_and_witness_extraction.pure_shimura_bounds_composite_structure g R₀) (z₁ : fast_growing_bounds_algebraic.master_hypotheses_and_witness_extraction.pure_shimura_bounds_composite_structure (height_growth_structure g) R₀) : exists_le_A_k_R 30 R₀ (fast_growing_bounds_algebraic.master_hypotheses_and_witness_extraction.false_elimination_variant_3 g) := by
  obtain ⟨c, c₀, d1⟩ := property_case_25 B₀ choice_q_H_pi_bound choice_cp_log_q_bound galois_gl_finite_fiber_3 field_descent_valuation_3 lie_algebra_decomp fourier_transform_sum_b_identity f1 z₀
  obtain ⟨e, e₀, d2⟩ := property_case_25 B₀ choice_q_H_pi_bound choice_cp_log_q_bound galois_gl_finite_fiber_3 field_descent_valuation_3 lie_algebra_decomp fourier_transform_sum_b_identity f1 z₁
  obtain ⟨C, C₀, d3⟩ := property_case_10 B₀ l1 choice_q_H_pi_bound fourier_transform_sum_b_identity c2 f1 z₀
  obtain ⟨c', hc, c₁⟩ : ∃ c, (∀ x : ℕ, (C * x + 2) ^ e ≤ (x + 2) ^ c) ∧ c ≤ fast_growing_bounds_algebraic.A 29 R₀ :=
    ⟨_, fun x => pow_le_pow_mul_master_hypotheses_and_witness_extraction (rho_image_in_adjoin (mul_le_pow_add (evaluate_symmetric_form C) le_self_pow_one) (evaluate_symmetric_form 2)) e, (by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | with_reducible (first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad B₀ | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step B₀ | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates B₀ | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound B₀ | apply fast_growing_bounds_algebraic.master_hypotheses_and_witness_extraction.lie_ideal_is_full) | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements B₀ (by decide))⟩
  refine ⟨c' + c, (by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | with_reducible (first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad B₀ | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step B₀ | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates B₀ | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound B₀ | apply fast_growing_bounds_algebraic.master_hypotheses_and_witness_extraction.lie_ideal_is_full) | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements B₀ (by decide)), fun k τ 𝔩 ⟨f, o⟩ t m => ?_⟩
  have sf : ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k, σ a = a) → galois_equivariance_relation σ τ := fun σ s => by
    obtain ⟨v, boolean_component_weight⟩ := o σ s
    exact ⟨τ, v, 1, boolean_component_weight, by rw [(choice_q_H_pi_bound g).1, show omega_is_good (1 : multiplicative_submultiplicative g).1 = 1 from rank_one_integer_matrix_properties, ((choice_q_H_pi_bound g).2.2.1 τ).1]⟩
  obtain ⟨n, n1, n0, shift_two⟩ := d1 k τ 𝔩 f sf t m
  obtain ⟨k', matrix_right_inverse, matrix_left_inverse, unit_shift_lemma, o'⟩ := d3 k τ {τ} f fun σ s => by simpa only [Finset.mem_singleton, galois_equivariance_relation] using sf σ s
  rw [Finset.card_singleton, mul_one] at unit_shift_lemma
  obtain ⟨b, index_three, bound_iterated, k_leq_R_bound⟩ : ∃ b, 0 < b ∧ b ≤ (Module.finrank ℚ k + 2) ^ c' ∧
      ∀ N, 0 < N → ∀ A, omega_is_good A ∈ 𝔩 → b • A ∈ subring_def k τ N := by
    by_contra! hn
    choose! F ackermann_13 A hA hF using hn
    have p : 0 < ∏ b ∈ Finset.Icc 1 ((Module.finrank ℚ k + 2) ^ c'), F b :=
      Finset.prod_pos fun b h => ackermann_13 b (Finset.mem_Icc.1 h).1 (Finset.mem_Icc.1 h).2
    obtain ⟨b, index_three, bound_iterated, k_leq_R_bound⟩ := approximate_function l1 choice_q_H_pi_bound choice_cp_log_q_bound le_H_plus_one_times_pi action_preserves_subspace_and_rank a1 matrix_right_inverse (fun τ 𝔩 => d2 k' τ 𝔩 matrix_left_inverse) o' t m p
    replace bound_iterated := bound_iterated.trans ((Nat.pow_le_pow_left (Nat.add_le_add_right unit_shift_lemma 2) e).trans (hc _))
    exact hF b index_three bound_iterated (monotone_in_n_integer_matrix_properties p (Finset.dvd_prod_of_mem _ (Finset.mem_Icc.2 ⟨index_three, bound_iterated⟩)) (k_leq_R_bound _ (hA b index_three bound_iterated)))
  refine ⟨b * n, by rw [pow_add]; exact Nat.mul_le_mul bound_iterated n1, ⟨by positivity, fun A => ?_⟩, fun A a N h0 =>
    exists_lattice_element_congruent l1 choice_q_H_pi_bound t.1.1 ?_⟩
  · obtain ⟨B, p, q⟩ := shift_two (b • A)
    refine ⟨B, p, fun Y y => ?_⟩
    rw [← q Y y, show omega_is_good (b • A) = _ from rank_smul_nat b A, smul_smul, Nat.cast_mul, mul_comm (b : ℚ)]; rfl
  · rw [mul_comm, mul_smul]; exact nsmul_mem (k_leq_R_bound N h0 A a) _
end almost_complex_lattice_automorphic.integer_matrix_properties
end
end
section

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.integer_matrix_properties.adic_convergence_intertwining
open Matrix lie_adjoint_and_bilinear_forms Filter Topology IntermediateField
open matrix_quadratic_form_bounds (matrix_over triplet_structure fin_g_coproduct cast_to_complex omega_is_good)
theorem property_case_9_with_S_D (a3 : matrix_quadratic_form_bounds.automorphism_inverse_symplectic_matrix_quadratic_form_bounds) (opaque_implication_3 : transfer_structure_congruence.diophantine_approximation_and_covering) (t_is_divisible_by_p : real_transfer_property) (mk_indexed_function : transfer_structure_congruence.relation_preservation_under_U) (matrix_int_to_zmod : uniform_algebraic_conditions) (S : zeta_measure_structure) (D : data_bundle_almost_complex_lattice_automorphic) {g : ℕ} (z₀ : fast_growing_bounds_algebraic.master_hypotheses_and_witness_extraction.pure_shimura_bounds_composite_structure g R₀) :
    exists_le_A_k_R 9 R₀ (fast_growing_bounds_algebraic.master_hypotheses_and_witness_extraction.apply_finite_dim_galois_bound_to_D_g S D g) := by
  obtain ⟨M, m₀, hM, d₀, -, a1, -⟩ := z₀.tag_of
  obtain ⟨ζ, ⟨gamma_in_level3_implies, mk⟩, z₁⟩ : ∃ ζ, fast_growing_bounds_algebraic.master_hypotheses_and_witness_extraction.integral_root_of_unity_existence_application g ζ ∧ Module.finrank ℚ ℚ⟮ζ⟯ ≤ 2 * M ^ 2 := ⟨_, property_for_small_exponent hM (dvd_trans ⟨4, rfl⟩ d₀) a1,
    fast_growing_bounds_algebraic.master_hypotheses_and_witness_extraction.apply_group_element_at_index (by exact_mod_cast matrix_quadratic_form_bounds.gaussian_sum_period_domain.primitive_root_exp_one_over_n (n := 2 * M ^ 2) (by positivity)) (by positivity)⟩
  obtain ⟨_, matrix_int_to_zmod⟩ := matrix_int_to_zmod D g
  have := adjoin.finiteDimensional gamma_in_level3_implies
  refine ⟨Module.finrank ℚ ℚ⟮ζ⟯, z₁.trans (by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | with_reducible (first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad B₀ | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step B₀ | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates B₀ | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound B₀ | apply fast_growing_bounds_algebraic.master_hypotheses_and_witness_extraction.lie_ideal_is_full) | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements B₀ (by decide)), fun y U ρ τ i un k hk => ?_⟩
  have := hk.2.1
  refine ⟨ℚ⟮ζ⟯ ⊔ k, le_sup_right, inferInstance, finrank_sup_le _ k, fun σ s => ?_⟩
  obtain ⟨u, mu⟩ := (opaque_implication_3 D _ k y hk).2.1 σ fun a m => s a (le_sup_right (b := k) m)
  obtain ⟨τ', v, mv, abs_le_one_cases⟩ := mk σ (s _ (le_sup_left (b := k) (mem_adjoin_simple_self _ _))) τ un.re.2.1
  obtain ⟨U', ρ', re, action_preserves_C, d, p, H⟩ := t_is_divisible_by_p S D g U ρ σ y y u τ τ' v un.re mu mv abs_le_one_cases
  obtain ⟨u', mu', valuation_prime_not_dvd⟩ := (S.C D).inv _ _ _ _ mu
  obtain ⟨⟨v', h_exists_32, inv_apply_2⟩, en⟩ := a3 g σ τ τ' v mv
  choose V eval_subst_valuation gl_lift_valuation_cover _ using fun (l : ℕ) (_ : Fact l.Prime) => adic_matrix_inverse_pair l mv.galois_equivariant_pair_implies_approx_sequence h_exists_32.galois_equivariant_pair_implies_approx_sequence inv_apply_2
  choose w w_of_EE_identity w_of_WEx_identity W_cubed_zero using fun (l : ℕ) (_ : Fact l.Prime) =>
    adic_matrix_inverse_pair l ((S.C D).wf _ _ _ _ mu).2.2.2.1 ((S.C D).wf _ _ _ _ mu').2.2.2.1 valuation_prime_not_dvd
  have c1 := mk_indexed_function _ _ _ _ _ _ mu un.re.1
  have c2 := mk_indexed_function _ _ _ _ _ _ mu' un.re.1
  have f := Nat.fact_prime_two
  have le : U ≤ U' := fun x m => element_in_set_if_embedding_in_span (K := ℚ_[2]) (by
    have := eval_shift_hom (w_of_WEx_identity 2 f) action_preserves_C _ (eval_shift_hom (W_cubed_zero 2 f) c2 _ (Submodule.subset_span ⟨x, m, rfl⟩))
    rwa [mulVec_mulVec, Units.mul_inv, one_mulVec] at this)
  obtain ⟨γ, hγ⟩ := proportional_entries_from (V 2 f)
  have k : ∀ b ∈ matrix_entrywise_norm_bound_p_adic_valuation_galois_2 U ρ i, (∀ l h, (V l h).1 * semiconj_map _ b = semiconj_map _ (γ.1 * b * γ⁻¹.1) * (V l h).1) ∧
      semiconj_map ℝ (γ.1 * b * γ⁻¹.1) * cast_to_complex τ' = cast_to_complex τ' * semiconj_map ℝ (γ.1 * b * γ⁻¹.1) := fun b m => by
    obtain ⟨b', matrix_right_inverse, matrix_left_inverse⟩ := en b ((matrix_int_to_zmod y U ρ τ i un).inverse_jacobian_column b m).1.symm
    rw [hγ b b' (span_of_algebra_map_image (gl_lift_valuation_cover 2 f) matrix_right_inverse)]
    exact ⟨fun l h => span_of_algebra_map_image (gl_lift_valuation_cover l h) matrix_right_inverse, matrix_left_inverse.symm⟩
  refine ⟨⟨τ', ρ', γ, fun l h => V l h, fun l h => w l h, ⟨un.re.1, re.2.1, re.2.2.1.mono le,
    fun x m => ⟨(re.2.2.2.1 x (le m)).1, fun x' m' => (re.2.2.2.1 x (le m)).2 x' (le m')⟩,
    re.2.2.2.2.imp fun r h => ⟨h.1, fun x m => h.2 x (Submodule.span_mono (Set.image_mono le) m)⟩⟩,
    fun b m => ⟨(k b m).2, (hγ _ _ ?_).symm⟩, fun l h => ⟨eval_subst_valuation l h, w_of_EE_identity l h⟩, fun l h b m => (k b m).1 l h,
    fun l h x m => ⟨⟨eval_shift_hom (w_of_WEx_identity l h) c1 x m, eval_shift_hom (W_cubed_zero l h) c2 x m⟩, commutation_with_action (w_of_WEx_identity l h) (gl_lift_valuation_cover l h) action_preserves_C p H x m⟩⟩, v, mv⟩
  have e : digit_weighted_with_piecewise_gamma (V 2 f)⁻¹.1 * digit_weighted_with_piecewise_gamma (V 2 f).1 = 1 := by rw [← mul_reverses_order, Units.mul_inv, conj_one_eq_one]
  rw [valuation_commutes_with_scalar_lift, valuation_commutes_with_scalar_lift, ← one_mul ((V 2 f).1 * _), ← one_mul (digit_weighted_with_piecewise_gamma _ * (V 2 f).1), ← e, mul_assoc, mul_assoc, ← mul_assoc (digit_weighted_with_piecewise_gamma (V 2 f).1),
    exists_commute mv (gl_lift_valuation_cover 2 f), ← mul_assoc (digit_weighted_with_piecewise_gamma (V 2 f).1), symplectic_conjugate_intertwine ((k b m).1 2 f) rfl rfl, mul_assoc]
end almost_complex_lattice_automorphic.integer_matrix_properties.adic_convergence_intertwining
end
end
