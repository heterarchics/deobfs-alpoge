import Proofs.torus_submodule_membership
import Proofs.growth_bound_predicates_2
import Proofs.cardinality_existence_bounds
import Proofs.lattice_point_bounds
import Proofs.conjecture_ratios_lattice
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.Sc]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.T.H
open Matrix Complex matrix_quadratic_form_bounds matrix_quadratic_form_bounds.gaussian_sum_period_domain matrix_quadratic_form_bounds.gaussian_sum_period_domain.T IntermediateField
theorem opaque_conjecture_commuting_submodule_bound (base : fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.divisibility_base_property) (gamma_existence_2 : fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.self_referential_property) (g1 : self_referential_minimal_divisor) (ht : fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.number_theoretic_transfer) : conjecture_hypothesis_coercions.conjecture_commuting_submodule_bound := fun g => by
  obtain ⟨c, hc, gamma_existence_2⟩ := gamma_existence_2 g
  obtain ⟨M₀, m0, bs⟩ := base g c hc
  obtain ⟨M₁, m1, ht⟩ := ht g
  obtain ⟨M₂, double_poly_map, g1⟩ := g1 g
  obtain ⟨C, en⟩ := matrix_entry_bound_for_lattice_points g hc
  obtain ⟨κ, cs⟩ := bounded_commuting_generators_span_bound base g hc
  refine ⟨M₀ * M₁, by positivity, fun M hM hd => ?_⟩
  obtain ⟨-, 𝒯, b⟩ := bs M hM (dvd_of_mul_right_dvd hd)
  obtain ⟨c₁, ht⟩ := ht M hM (dvd_of_mul_left_dvd hd)
  obtain ⟨C', opaque_implication_3⟩ := fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.cardinality_existence_bounds.opaque_implication_3 helper_lemma (period_domain_gaussian_sum_triple_product period_domain_axiom_holds_matrix_quadratic_form_bounds base (D1_lt_d period_domain_axiom_holds_matrix_quadratic_form_bounds)) (bilinear_form_shift_operator.factorial_le_f bilinear_form_shift_operator.hypothesis_implication_opaque) g M c 𝒯 b hM
  have gamma_in_level3_implies : IsIntegral ℚ _ := ((primitive_root_exp_one_over_8M2 hM).isIntegral (by positivity)).tower_top
  have cayley_transform_cayley_transform_exponential := fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.shift_le_x.relation_monotone_zero_level (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.cardinality_existence_bounds.perm_constant_on_fibers (primitive_root_exp_one_over_8M2 hM) (by positivity))
  have := adjoin.finiteDimensional gamma_in_level3_implies
  refine ⟨(Module.finrank ℚ ℚ⟮ex (1 / (8 * M ^ 2))⟯ * C' * 3 + ((2 * C + 1 + 1) * (g + g) ^ 4 + κ) + 2) * c₁ +
    (Module.finrank ℚ ℚ⟮ex (1 / (8 * M ^ 2))⟯ * C' * 3 + ((2 * C + 1 + 1) * (g + g) ^ 4 + κ)),
    fun τ hτ N U hU hs => ?_⟩
  obtain ⟨f, f1, f2, -⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ ((fun A : matrix_over g ℤ => A.map (Int.cast : ℤ → ℝ)) '' U)
  choose V v1 v2 using f1
  have hm := (Submodule.span ℝ ((fun A : matrix_over g ℤ => A.map (Int.cast : ℤ → ℝ)) '' U)).finrank_le
  rw [← f2, ← funext v2] at hs
  clear v2 f2 f
  generalize Module.finrank ℝ (Submodule.span ℝ ((fun A : matrix_over g ℤ => A.map (Int.cast : ℤ → ℝ)) '' U)) = m at hm V v1 hs
  have p : bounded_commuting_family N τ V := ⟨hτ, fun k => ⟨show _ = _ from toR_jacobian_eq (V k) ▸ (hU _ (v1 k)).2.1, (hU _ (v1 k)).2.2⟩, fun A hA =>
    (Commute.span_left (by
      rintro _ ⟨k, rfl⟩
      rw [toR_jacobian_eq]
      exact (determinant_mul_lie_lattice_entry_bounds _ _).symm.trans ((congrArg int_matrix_to_real_matrix_quadratic_form_bounds (hA k).symm).trans (determinant_mul_lie_lattice_entry_bounds _ _))) _ hs).eq⟩
  have orbit_embedding : ∀ k l, V k * V l = V l * V k := fun k l => (hU _ (v1 k)).1 _ (v1 l)
  obtain ⟨S, s1, s2⟩ := T.floor_log_theta_inverse_over_f (ι := Fin m × fin_g_coproduct g × fin_g_coproduct g) (C * (N + 1))
    (fun d (σ : triplet_structure g) => bounded_commuting_family N σ fun k => Matrix.of fun i j => d (k, i, j)) fun d p q hp hq => hq.relation_B_unique hp
  obtain ⟨k₁, matrix_right_inverse, matrix_left_inverse⟩ := opaque_implication_3 τ _ S this (mem_adjoin_simple_self _ _) fun σ _ => by
    obtain ⟨τ', u, mk, -⟩ := g1 M₂ double_poly_map dvd_rfl σ τ hτ
    obtain ⟨γ, r⟩ := gamma_existence_2 τ' mk.tgt
    obtain ⟨u', -, inv_apply_2⟩ := (torus_fourier_theta_series.automorphism_inverse_symplectic_torus_fourier_theta_series period_domain_axiom_holds_matrix_quadratic_form_bounds g σ τ τ' u mk).1
    obtain ⟨V', p'⟩ := p.transpose_2 mk.tgt inv_apply_2 (fun n hn => (mk.mul n hn).imp fun _ h => h.2) fun φ => T.opaque_ext_implies_bound (torus_fourier_theta_series.automorphism_inverse_symplectic_torus_fourier_theta_series period_domain_axiom_holds_matrix_quadratic_form_bounds) mk
    obtain ⟨V'', p''⟩ := p'.transpose_2 r.1 (fun n _ => (gamma_symplectic_properties γ n).1) (fun n _ => ⟨1, (gamma_symplectic_properties γ n).2.1⟩) fun φ h =>
      ⟨_, matrix_conjugate γ mk.tgt h, fun n _ => (gamma_symplectic_properties γ n).2.2 φ⟩
    exact ⟨τ', u, γ, mk, s2 (fun q => V'' q.1 q.2.1 q.2.2) _ (fun q => en _ _ N r (p''.en _).1 (p''.en _).2 _ _) p''⟩
  obtain ⟨γ, r⟩ := gamma_existence_2 τ hτ
  obtain ⟨N', n1, shift_two⟩ := cs _ m (fun k => γ.1 * V k * γ⁻¹.1) N r (fun k => ⟨matrix_conjugate γ hτ (p.en k).1, le_of_eq_of_le (by
      rw [norm_via_symplectic_trace, norm_via_symplectic_trace, int_equality_from_all_zmod fun n _ => trace_congruence_modular (gamma_symplectic_properties γ n).2.1 (gamma_symplectic_properties γ n).1 ((gamma_symplectic_properties γ n).2.2 _) ((gamma_symplectic_properties γ n).2.2 _)]) (p.en k).2⟩)
    (fun k l => by
      linear_combination (norm := noncomm_ring) γ.1 * (V k * T.approx_mul_inv γ * V l - V l * T.approx_mul_inv γ * V k + orbit_embedding k l) * γ⁻¹.1) (by
      rw [T.equivariance_of_embedding helper_lemma γ hτ]
      refine Submodule.mem_comap (f := LinearMap.mulRight ℝ (int_matrix_to_real_matrix_quadratic_form_bounds γ⁻¹.1) ∘ₗ LinearMap.mulLeft ℝ (int_matrix_to_real_matrix_quadratic_form_bounds γ.1)).1
        (Submodule.span_le.2 ?_ hs)
      rintro _ ⟨k, rfl⟩
      exact Submodule.subset_span ⟨k, (determinant_mul_lie_lattice_entry_bounds _ _).trans (congrArg (· * _) (determinant_mul_lie_lattice_entry_bounds _ _))⟩)
  replace n1 := (analytic_zeta_polynomial_dependence_result helper_lemma symplectic_group_preserves_slices g γ⁻¹ _).1 _ n1
  obtain ⟨l1, choice_q_H_pi_bound, m_divisible_by_three, choice_cp_log_q_bound⟩ := helper_lemma g
  rw [l1, l1, ← ((choice_cp_log_q_bound _ (choice_q_H_pi_bound γ).1).2 τ hτ).2.2 _ (choice_q_H_pi_bound γ⁻¹).1, ← T.int_to_rat_mul, T.approx_mul_inv, ring_hom_one_matrix_quadratic_form_bounds_2, (m_divisible_by_three τ).1] at n1
  obtain ⟨-, s, s0, hs⟩ | ⟨𝔫, X, x0, x1, c0_prime_bound, -⟩ := ht τ k₁ N' matrix_right_inverse n1
  · refine ⟨Function.ne_iff.2 (nonzero_coordinate_exists_symplectic_block_embedding b hτ), s, s0, fun i => ?_⟩
    have triangular_action_conditions : (0 : ℝ) ≤ N := N.cast_nonneg
    have c0_prime_bound : (2 : ℝ) ≤ N + 2 := by linarith
    have theta_log_map : 0 ≤ Real.log (3 * N') := by exact_mod_cast Real.log_natCast_nonneg (3 * N')
    have y2 : Real.log (3 * N') ≤ 3 * (N + 2) ^ κ := (Real.log_le_self (by positivity)).trans (by linarith)
    have x1 := one_le_two.trans c0_prime_bound
    suffices h : (Module.finrank ℚ k₁ : ℝ) * (3 * (N + 2) ^ κ) ≤ (N + 2) ^ (Module.finrank ℚ ℚ⟮ex (1 / (8 * M ^ 2))⟯ * C' * 3 + ((2 * C + 1 + 1) * (g + g) ^ 4 + κ)) from
      conjecture_hypothesis_coercions.P.degree_2 (i := matrix_right_inverse.2.1) (W.matrix_determinant_and_nullspace.mono (hs i).2 ((T.up c0_prime_bound (by positivity) ((mul_le_mul_of_nonneg_left y2 (Nat.cast_nonneg _)).trans h) _).trans
        (pow_le_pow_right₀ x1 le_self_add))) (hs i).1 (((le_mul_of_one_le_right (Nat.cast_nonneg _) (by
          linarith [one_le_pow₀ (n := κ) x1])).trans h).trans ((pow_le_pow_right₀ x1 le_add_self).trans
            ((conjecture_hypothesis_coercions.le_exp_sub_one _).trans (sub_le_self _ zero_le_one))))
    refine le_trans ?_ (poly_eval_comp _ _ c0_prime_bound)
    have one_le_y_x : (S.card : ℝ) ≤ (N + 2) ^ ((2 * C + 1 + 1) * (g + g) ^ 4) := by
      have : S.card ≤ ((2 * C + 1) * (N + 2) ^ 1) ^ (g + g) ^ 4 := s1.trans ((Nat.pow_le_pow_left (by nlinarith) _).trans
        (Nat.pow_le_pow_right (by positivity) (by
          simp only [Module.finrank_matrix, Module.finrank_self, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin] at hm ⊢
          nlinarith [Nat.mul_le_mul_right ((g + g) * (g + g)) hm])))
      rw [pow_mul]
      exact le_trans (by exact_mod_cast this) (pow_le_pow_left₀ (by positivity) (poly_eval_comp (2 * C + 1) 1 c0_prime_bound) _)
    refine (mul_le_mul (Nat.cast_le.2 matrix_left_inverse) le_rfl (by positivity) (by positivity)).trans ?_
    rw [pow_add]
    push_cast
    refine le_of_le_of_eq (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left one_le_y_x C'.cast_nonneg)
      (Nat.cast_nonneg _)) (by positivity)) (by ring)
  · obtain ⟨𝔞, -, a2, a3⟩ := abel orbit_embedding hs
    have le := c0_prime_bound.trans (((gl_secondary_theorem g).2.2.2.2 τ hτ).2 𝔞 a2)
    refine absurd (eq_bot_iff.2 fun A hA => Submodule.span_le (p := ⊥).2 ?_ (x1 hA)) x0
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact a3 x (le hx) y (le hy)
end almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.T.H
