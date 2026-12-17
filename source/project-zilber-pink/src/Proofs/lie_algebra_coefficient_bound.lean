import Proofs.lie_algebra_growth_bounds
import Proofs.diophantine_approximation_bound_2
import Proofs.block_matrix_quadratic_form
import Proofs.gauss_sum_lattice_scaling

set_option autoImplicit false
noncomputable section
namespace matrix_quadratic_form_bounds.gaussian_sum_period_domain
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra


theorem lie_algebra_growth_bound_from_invariant_and_analytic (le_H_plus_one_times_pi : gram_matrix_determinant) (phi_one_is_lift : approximation_growth_bounds.analytic_bound_hypothesis) : lie_algebra_growth_bound_property := by
  intro g c c0 R₀ hR hκ hcR
  obtain ⟨C, A, bound_iterated, hA, phi_one_is_lift⟩ : ∃ (C : ℝ) (A : ℕ), A ≤ approximation_growth_bounds.E 12 R₀ ∧ C ≤ A ∧ approximation_growth_bounds.lie_lattice_approximation_property g c C :=
    ⟨_, _, le_rfl, le_rfl, phi_one_is_lift g c R₀ hR hκ c0 hcR⟩
  obtain ⟨a, k_leq_R_bound, integer_matrix_one⟩ := bilinear_form_shift_operator.Z.submodule_diophantine_bound_matrix_diophantine_approximation (fin_g_coproduct g) _ (hR.E 1) (approximation_growth_bounds.card_sigma_le_bound hR hκ)
  rw [approximation_growth_bounds.E_add_cancel] at k_leq_R_bound
  refine ⟨A + 2 + a, approximation_growth_bounds.approximate_function (k := 12) hR (by have := approximation_growth_bounds.up (k := 12) k_leq_R_bound; repeat' first | exact approximation_growth_bounds.Le.le_of_le_R (by with_reducible assumption) | exact approximation_growth_bounds.abs_le_iterated_F.approx_of_leq_R (by with_reducible assumption) (by positivity) | exact approximation_growth_bounds.abs_le_iterated_F.approx_sqrt (by with_reducible assumption) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.le_factorial | apply approximation_growth_bounds.abs_le_iterated_F.bounded_of_le | apply approximation_growth_bounds.abs_le_iterated_F.add | apply approximation_growth_bounds.abs_le_iterated_F.mul | apply approximation_growth_bounds.abs_le_iterated_F.pow | apply approximation_growth_bounds.abs_le_iterated_F.bounded_div_instance | apply approximation_growth_bounds.abs_le_iterated_F.sub_2 | apply approximation_growth_bounds.abs_le_iterated_F.implies_X | apply approximation_growth_bounds.abs_le_iterated_F.approx_log | apply approximation_growth_bounds.abs_le_iterated_F.approx_mul_inv | apply approximation_growth_bounds.abs_le_iterated_F.approx_pow_inv | apply approximation_growth_bounds.abs_le_iterated_F.approx_div_inv) | exact approximation_growth_bounds.Le.rational_num_bound | exact approximation_growth_bounds.abs_le_iterated_F.rational_num_bound), fun 𝔩 τ h => ⟨fun N hr hd => ?_, fun X schwarz_form_and_metric_smoothness hs => ?_⟩⟩
  · obtain ⟨v, boolean_component_weight, predicate_from_base_condition⟩ := phi_one_is_lift 𝔩 τ N hr h hd
    have triangular_action_conditions : (N : ℚ) ≠ 0 := by exact_mod_cast hd.1.ne'
    have e : ∀ i j a b, (N : ℚ) * ((N : ℚ)⁻¹ • bilinear_form_shift_operator.cauchy_approximation (bilinear_form_shift_operator.map_int_to_rat v)) (single i j 1) a b = v (a, b) (i, j) := by
      intro i j a b
      simp [bilinear_form_shift_operator.cauchy_approximation, bilinear_form_shift_operator.orbit_embedding, bilinear_form_shift_operator.map_int_to_rat, mulVec, dotProduct, Fintype.sum_prod_type, single, ite_and, triangular_action_conditions,
        -Fintype.sum_sum_type]
    refine bilinear_form_shift_operator.bounded_projection_implies_bounded_set (C := 𝔩.toSubmodule) hd.1 (fun x => Submodule.smul_mem _ _ ?_) (fun x hx => ?_)
      (fun i j a b => ?_) fun i j a b => ⟨_, e i j a b⟩
    · rw [bilinear_form_shift_operator.constraint_edge_eval]
      refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
      rw [← bilinear_form_shift_operator.single_id, ← bilinear_form_shift_operator.pair_matrix_int_reduction]
      exact (predicate_from_base_condition _).1
    · obtain ⟨e, z, e0, hz⟩ := bilinear_form_shift_operator.rational_finite_set_common_denominator x
      have : (N : ℚ) • bilinear_form_shift_operator.map_int_to_rat z = bilinear_form_shift_operator.map_int_to_rat (bilinear_form_shift_operator.cauchy_approximation v z) := sub_eq_zero.1 (lie_module_property le_H_plus_one_times_pi h _
        (sub_mem (𝔩.smul_mem _ (hz ▸ 𝔩.smul_mem _ hx)) (predicate_from_base_condition z).1) (predicate_from_base_condition z).2)
      rw [bilinear_form_shift_operator.pair_matrix_int_reduction, ← hz, map_smul, smul_comm] at this
      rw [LinearMap.smul_apply, ← smul_right_injective _ (show (e : ℚ) ≠ 0 by positivity) this, inv_smul_smul₀ triangular_action_conditions]
    · have p2 : (2 : ℝ) ≤ N + 2 := by simp
      rw [← Nat.abs_cast N, ← abs_mul, Nat.abs_cast, ← Rat.cast_natCast N, ← Rat.cast_mul, e, Rat.cast_intCast,
        Rat.cast_natCast]
      refine (boolean_component_weight _ _).trans (le_trans ?_ (pow_le_pow_right₀ (by linarith) (Nat.le_add_right _ _)))
      rw [pow_add]
      exact mul_le_mul (hA.trans (bilinear_form_shift_operator.nat_le_pow_of_two_le_bilinear_form_shift_operator p2 A)) (by gcongr; linarith) (by positivity) (by positivity)
  · obtain ⟨N, h1, h2⟩ := (integer_matrix_one 𝔩.toSubmodule X schwarz_form_and_metric_smoothness hs).2 (lie_module_property le_H_plus_one_times_pi h)
    exact ⟨N, h1, h2.trans (pow_le_pow_right₀ (by linarith) (by omega))⟩

theorem coefficient_bound_polynomial (f2 : bilinear_form_shift_operator.zmod_two) {g M R₀ : ℕ} (G : approximation_growth_bounds.good_function_structure_probabilistic_independence_bounds g M R₀) : ∃ C : ℝ, C ≤ approximation_growth_bounds.E 3 R₀ ∧ ∀ (τ : triplet_structure g) k η,
    hermite_reduction_conditions (1 / N.truncated_composition_in_kernel g) τ → monotone_predicate_le M k τ → bounded_growth_embeddings M k τ η → ∀ i j, |cast_to_complex τ i j| ≤ C * ((Module.finrank ℚ k + 1) * η + 1) := by
  obtain ⟨hR, hκ⟩ := approximation_growth_bounds.graph_properties G
  obtain ⟨c, C, δ, e_map_i_idempotent, c0, hcR, B, -, C0, δ0, bound_iterated, k_leq_R_bound, card_le_two_pow_T, block_matrix_assembly, de⟩ := approximation_growth_bounds.graph_spectral_bound G
  rw [← e_map_i_idempotent]
  obtain ⟨c', le_two_pow_T, c1, existence_bound_nat_param⟩ := transform_inverse_bound_unconditional g c c0 R₀ hR hκ hcR
  refine ⟨1 / c' + (|Real.log C - (4 ^ g : ℕ) * Real.log δ| + (4 ^ g : ℕ)) / δ / c, approximation_growth_bounds.ninety_nine_le_E_succ (k := 2) hR (by
    have := approximation_growth_bounds.le_R_implies_le_E_real 2 bound_iterated; have := approximation_growth_bounds.le_R_implies_le_E_real 2 k_leq_R_bound; have := approximation_growth_bounds.le_R_implies_le_E_real 2 card_le_two_pow_T; have := approximation_growth_bounds.le_R_implies_le_E_real 2 block_matrix_assembly
    have := approximation_growth_bounds.le_R_implies_le_E_real 2 hcR; have := approximation_growth_bounds.le_R_implies_le_E 2 hκ; repeat' first | exact approximation_growth_bounds.Le.le_of_le_R (by with_reducible assumption) | exact approximation_growth_bounds.abs_le_iterated_F.approx_of_leq_R (by with_reducible assumption) (by positivity) | exact approximation_growth_bounds.abs_le_iterated_F.approx_sqrt (by with_reducible assumption) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.le_factorial | apply approximation_growth_bounds.abs_le_iterated_F.bounded_of_le | apply approximation_growth_bounds.abs_le_iterated_F.add | apply approximation_growth_bounds.abs_le_iterated_F.mul | apply approximation_growth_bounds.abs_le_iterated_F.pow | apply approximation_growth_bounds.abs_le_iterated_F.bounded_div_instance | apply approximation_growth_bounds.abs_le_iterated_F.sub_2 | apply approximation_growth_bounds.abs_le_iterated_F.implies_X | apply approximation_growth_bounds.abs_le_iterated_F.approx_log | apply approximation_growth_bounds.abs_le_iterated_F.approx_mul_inv | apply approximation_growth_bounds.abs_le_iterated_F.approx_pow_inv | apply approximation_growth_bounds.abs_le_iterated_F.approx_div_inv) | exact approximation_growth_bounds.Le.rational_num_bound | exact approximation_growth_bounds.abs_le_iterated_F.rational_num_bound),
    fun τ k η hr hk ⟨eta_pos, s, s0, hs⟩ i j => ?_⟩
  clear bound_iterated k_leq_R_bound card_le_two_pow_T block_matrix_assembly le_two_pow_T hcR hκ hR e_map_i_idempotent G
  obtain ⟨⟨l, hl⟩, -, de⟩ := de τ hr
  obtain ⟨T, hT, spec_condition_a⟩ := B.Z_F_family τ hk.1
  have := hk.2.1
  have x0 : (0 : ℝ) ≤ (Module.finrank ℚ k + 1) * η := by positivity
  have h1 : ∀ i ∈ T, δ * Real.exp (-((Module.finrank ℚ k + 1) * η)) ≤ ‖rational_theta_series M τ i‖ := fun i hi => by
    have a := f2 k _ η (hs i).1 (mul_ne_zero s0 (Finset.prod_ne_zero_iff.1 spec_condition_a i hi)) eta_pos (hs i).2.1 (hs i).2.2
    have b : ‖s * rational_theta_series M τ l‖ ≤ _ := (hs l).2.2 (RingEquiv.refl ℂ)
    rw [norm_mul] at a b
    rw [add_one_mul, neg_add', Real.exp_sub, ← mul_div_assoc, div_le_iff₀ (Real.exp_pos η)]
    calc _ ≤ ‖rational_theta_series M τ l‖ * (‖s‖ * ‖rational_theta_series M τ i‖) := mul_le_mul hl a (Real.exp_pos _).le (norm_nonneg _)
      _ = ‖rational_theta_series M τ i‖ * (‖s‖ * ‖rational_theta_series M τ l‖) := by ring
      _ ≤ _ := by gcongr
  generalize (Module.finrank ℚ k + 1) * η = x at x0 h1 ⊢
  have h2 := (Finset.prod_le_prod₀ (fun _ _ => by positivity) h1).trans ((norm_prod _ _).symm.trans_le (de T hT))
  rw [Finset.prod_const, B.card T hT] at h2
  have C0 : 0 < C := (mul_pos_iff_of_pos_right (Real.exp_pos _)).1 (lt_of_lt_of_le (by positivity) h2)
  replace h2 := Real.log_le_log (by positivity) h2
  rw [Real.log_pow, Real.log_mul δ0.ne' (Real.exp_ne_zero _), Real.log_mul C0.ne' (Real.exp_ne_zero _), Real.log_exp,
    Real.log_exp] at h2
  have y0_in_domain_X := fun i (_ : i ∈ Finset.univ) => c0.le.trans (hr.2.1 i)
  have h3 : |multiplicative_map_preserves_nilpotent (τ.map im) i j| ≤ (∑ i, (τ i i).im) / c := by
    have := div_nonneg (Finset.sum_nonneg y0_in_domain_X) c0.le
    obtain i | i := i <;> obtain j | j := j
    exacts [abs_zero.trans_le this, (le_div_iff₀' c0).2 ((hr.2.2.1 i j).trans
      (Finset.single_le_sum y0_in_domain_X (Finset.mem_univ i))), abs_zero.trans_le this, abs_zero.trans_le this]
  have h4 := (le_div_iff₀' c1).2 ((existence_bound_nat_param τ hr).2 i j)
  have h5 := abs_sub (cast_to_complex τ i j + multiplicative_map_preserves_nilpotent (τ.map im) i j) (multiplicative_map_preserves_nilpotent (τ.map im) i j)
  rw [add_sub_cancel_right] at h5
  rw [add_mul]
  refine h5.trans (add_le_add (h4.trans (le_mul_of_one_le_right (by positivity) (by linarith))) (h3.trans ?_))
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
  gcongr
  rw [le_div_iff₀' δ0]
  nlinarith [le_abs_self (Real.log C - (4 ^ g : ℕ) * Real.log δ), Nat.cast_nonneg (α := ℝ) (4 ^ g),
    mul_nonneg (abs_nonneg (Real.log C - (4 ^ g : ℕ) * Real.log δ)) x0]

theorem coefficient_bound_from_hypothesis_f2 (f2 : bilinear_form_shift_operator.zmod_two) : approximation_growth_bounds.coefficient_bound_approximation_growth_bounds := fun _ _ _ G τ k η h1 h2 h3 i j =>
  let ⟨_, b, H⟩ := coefficient_bound_polynomial f2 G
  (H τ k η h1 h2 h3 i j).trans (mul_le_mul_of_nonneg_right (approximation_growth_bounds.le_E_up_real b) (by have := h3.1; positivity))

theorem log_bound_to_power_bound (a d N : ℕ) (h : (N : ℝ) ≤ (d * Real.log (3 * N) + 2) ^ a) :
    N ≤ (d + 2) ^ ((2 + (2 * (a + 1) + 1) * (a + 1)) * 2) := by
  obtain rfl | triangular_action_conditions := N.eq_zero_or_pos
  · exact Nat.zero_le _
  have n1 : (1 : ℝ) ≤ N := by exact_mod_cast triangular_action_conditions
  have d0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  obtain ⟨y, one_le_y_x, hy⟩ : ∃ y : ℝ, 1 ≤ y ∧ y ^ (2 * (a + 1)) = 3 * N :=
    ⟨_, Real.one_le_rpow (by linarith) (by positivity), Real.rpow_inv_natCast_pow (by positivity) (by omega)⟩
  have p_adic_prime_nonzero := Real.log_nonneg one_le_y_x
  have l1 := Real.log_le_self (zero_le_one.trans one_le_y_x)
  have p2 : (2 : ℝ) ≤ d + 2 := by linarith
  have m1 := bilinear_form_shift_operator.nat_le_pow_of_two_le_bilinear_form_shift_operator p2 (2 * (a + 1))
  have double_poly_map : (1 : ℝ) ≤ (2 * (a + 1) : ℕ) := by exact_mod_cast (by omega)
  rw [← hy, Real.log_pow] at h
  have h1 : d * ((2 * (a + 1) : ℕ) * Real.log y) + 2 ≤ (d + 2) ^ (2 * (a + 1) + 1) * y := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right m1 (by linarith)) (by linarith))
    generalize ((2 * (a + 1) : ℕ) : ℝ) = m at double_poly_map
    nlinarith [mul_le_mul_of_nonneg_left l1 (mul_nonneg d0 (zero_le_one.trans double_poly_map)), one_le_mul_of_one_le_of_one_le double_poly_map one_le_y_x]
  replace h := h.trans ((pow_le_pow_right₀ (by nlinarith [mul_nonneg d0 (mul_nonneg (zero_le_one.trans double_poly_map) p_adic_prime_nonzero)])
    a.le_succ).trans (pow_le_pow_left₀ (by positivity) h1 _))
  rw [mul_pow, ← pow_mul] at h
  rw [pow_mul'] at hy
  have h2 : y ^ (a + 1) ≤ (d + 2) ^ (2 + (2 * (a + 1) + 1) * (a + 1)) := by
    refine le_of_mul_le_mul_right ?_ (show 0 < y ^ (a + 1) by positivity)
    rw [← sq, hy, pow_add, mul_assoc]
    exact mul_le_mul (by nlinarith) h (by linarith) (by positivity)
  exact_mod_cast (show (N : ℝ) ≤ _ by linarith).trans (hy.symm.trans_le (pow_le_pow_of_le_pow (by positivity) h2 2))

open bilinear_form_shift_operator in
theorem conjugate_root_of_unity_exists (a_le_t_minus_invR_times_J_with_Q : automorphism_transitivity_and_group_action_matrix_quadratic_form_bounds) (d : standard_and_rational_evaluation) (c2 : bilinear_form_shift_operator.connected_component_subgroup) {g M : ℕ} {c' : ℝ} {𝒯 : Finset (Finset (separating_model_data g M))} (hM : 0 < M) (galois_division_valuation : 4 ∣ M)
    (B : Base g M c' 𝒯) (a1 : galois_conjugation_condition g M) (τ : triplet_structure g) (k : vector_field_and_frame_conditions) (σ : ℂ ≃+* ℂ) (hk : monotone_predicate_le M k τ) (hσ : stabilizer_of_coloring k σ) :
    ∃ u, is_Galois_equivariant_pair σ τ τ u ∧ (matrix_quadratic_form_bounds.approx_mod_integer 4 (u 4) 1 ∨ matrix_quadratic_form_bounds.approx_mod_integer 4 (u 4) (-1)) := by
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
    obtain ⟨m, hm⟩ := equiv_mod_iff_map_eq.1 u1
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
  have D4_vec_mul_injective : 4 ∣ 2 * M ^ 2 := (galois_division_valuation.pow two_ne_zero).mul_left 2
  have u4 := (equiv_iff_mod_n_matrix_eq.1 (mk.galois_equivariant_pair_implies_approx_sequence 4 _ (by positivity) D4_vec_mul_injective)).trans (equiv_iff_mod_n_matrix_eq.1 (rel_dvd_of_dvd D4_vec_mul_injective u1))
  refine ⟨_, (a_le_t_minus_invR_times_J_with_Q g).1 σ _ _ _ _ _ _ mk ((a_le_t_minus_invR_times_J_with_Q g).2 γ τ' mk.tgt congruent_implies_div), ?_⟩
  simpa only [equiv_iff_mod_n_matrix_eq, map_mul, u4, map_one, mul_one] using congruent_implies_div

end matrix_quadratic_form_bounds.gaussian_sum_period_domain
