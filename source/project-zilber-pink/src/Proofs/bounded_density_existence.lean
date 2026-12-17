import Proofs.valuation_integrality_spectral
import Proofs.adic_matrix_norm_bounds

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace almost_complex_lattice_automorphic.valuation_integrality_spectral
open Matrix
open Polynomial lie_adjugation_intertwining.matrix_eigenspace_communication almost_complex_lattice_automorphic.L
open frobenius_lift_framework (map_int_to_rat is_clearable_by_scaling)
theorem bounded_existence_from_density {normalized_valuation_ratio_diophantine_approximation_and_valuation : ℕ} (f_preserves_bound : fast_growing_bounds_algebraic.growth_param_conditions normalized_valuation_ratio_diophantine_approximation_and_valuation) (D : data_bundle_almost_complex_lattice_automorphic) (hn : D.n ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation) {mm : ℕ} (_ : mm ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation) (h_existence_2 : ∃ c ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation, fast_growing_bounds_algebraic.gl_scaling_invariance.apply_to_n ((mm + 1) * (1 + D.n + D.n)) c) :
    ∃ c ≤ fast_growing_bounds_algebraic.A 14 normalized_valuation_ratio_diophantine_approximation_and_valuation, fast_growing_bounds_algebraic.gl_scaling_invariance.specialize_auxiliary D mm c := by
  obtain ⟨c, _, h_existence_2⟩ := h_existence_2
  obtain ⟨e1, he1⟩ : ∃ e, e = (c + 1) + c + (c + 1) * c := ⟨_, rfl⟩
  obtain ⟨e2, e2_intertwining⟩ : ∃ e, e = (c + 1) + (1 + e1) + c := ⟨_, rfl⟩
  refine ⟨(mm + 1) * (c + e1 + e2 * D.n), by subst e2_intertwining he1; exact by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound, fun 𝔱 x B₀ a f d normalized_cross_term hT mp => ?_⟩
  obtain ⟨B, hB⟩ : ∃ B, B = mm * B₀ := ⟨_, rfl⟩
  set ι := Int.castRingHom ℂ
  set matrix_def_3 := ad D.L ℤ a
  set local_chart_independence_structure := matrix_def_3.map ι
  have q_bracket_bound : ad D.L ℚ (cast_vec_int_to_rat a) = map_int_to_rat matrix_def_3 := (galois_descent_framework.galois_eigenvalue_adjoint_action.map_ad_map (Int.castRingHom ℚ) a).symm
  have hA : (ad D.L ℚ (cast_vec_int_to_rat a)).map (Rat.cast : ℚ → ℂ) = local_chart_independence_structure := q_bracket_bound ▸ Matrix.ext fun _ _ => Rat.cast_intCast _
  have hx : x ∈ D.X := normalized_cross_term.1
  have H : transfer_structure_congruence.spectral_sl2_analytic D x (cast_vec_int_to_rat a) := by
    show ad D.L ℝ x *ᵥ int_to_rat_coe (cast_vec_int_to_rat a) = 0
    refine Submodule.span_induction (p := fun y _ => ad D.L ℝ y *ᵥ int_to_rat_coe (cast_vec_int_to_rat a) = 0) ?_ ?_ ?_ ?_ normalized_cross_term.2.2
    · rintro _ ⟨b, hb, rfl⟩
      rw [ad_antisymmetric_simultaneous_diagonalization_lie, ad_real_commutes_with_coe, coe_matrix_vecMul_commute, show ad D.L ℚ (cast_vec_int_to_rat a) *ᵥ b = 0 from ((hT.ker b).1.1 hb)]
      funext i; simp [int_to_rat_coe]
    · rw [ad_zero_simultaneous_diagonalization_lie, zero_mulVec]
    · intro y z _ _ hy hz; rw [ad_additive_adjoint_structure_constants, add_mulVec, hy, hz, add_zero]
    · intro r y _ hy; rw [ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec, hy, smul_zero]
  have exponential_map_on_endomorphisms := @ex D x hx (cast_vec_int_to_rat a) H local_chart_independence_structure hA
  have ex' : ∀ good_point_struct M2 : sq_matrix D.n ℂ, (∀ μ ∈ multiplicative_submultiplicative local_chart_independence_structure, ∀ v, local_chart_independence_structure *ᵥ v = μ • v → good_point_struct *ᵥ v = M2 *ᵥ v) → good_point_struct = M2 :=
    fun good_point_struct M2 hh => exponential_map_on_endomorphisms fun μ m _ v k => hh μ m v k
  obtain ⟨s1, s2, cancellation_mod_three⟩ := closure_transfer_across_spans matrix_def_3
  have hfr : ∀ (μ : ℂ) v, v ≠ 0 → local_chart_independence_structure *ᵥ v = μ • v → ‖μ‖ ≤ B₀ := fun μ v z e => by
    have t := aeval_eigenvector_eigenvalue_parametric_polynomial_construction_3 e (f.map ι)
    rw [← map_weight_support_and_adic_conditions_3, hT.to_mvpolynomial.2.2.2.1, Matrix.map_zero _ (map_zero ι), zero_mulVec] at t
    have t' := (smul_eq_zero.1 t.symm).resolve_right z
    refine hT.to_mvpolynomial.2.2.2.2 μ (mem_rootSet.2 ⟨hT.to_mvpolynomial.1.ne_zero, ?_⟩)
    rw [aeval_def, eval₂_eq_eval_map, algebraMap_int_eq]; exact t'
  have h_exists_bound : ∀ μ ∈ multiplicative_submultiplicative local_chart_independence_structure, ‖μ‖ ≤ B₀ := fun μ m => by
    rcases m with rfl | ⟨v, z, e | e⟩
    · simp
    · exact hfr μ v z e
    · exact norm_neg μ ▸ hfr (-μ) v z (by rw [neg_smul, ← e, neg_mulVec, neg_neg])
  obtain ⟨𝓡, hR⟩ : ∃ 𝓡 : Set ℂ, 𝓡 = (fun p : ℕ × ℂ => p.1 * p.2) '' Set.Iic mm ×ˢ multiplicative_submultiplicative local_chart_independence_structure := ⟨_, rfl⟩
  have sk : ∀ k ≤ mm, ∀ {μ}, μ ∈ multiplicative_submultiplicative local_chart_independence_structure → k * μ ∈ 𝓡 := fun k h μ m => hR.ge ⟨(k, μ), ⟨h, m⟩, rfl⟩
  have block_extract_lower_right : ∀ {μ}, μ ∈ multiplicative_submultiplicative local_chart_independence_structure → μ ∈ 𝓡 := fun m => by simpa using sk 1 mp m
  have submatrix_2 : ((mm : ℂ) * ·) '' multiplicative_submultiplicative local_chart_independence_structure ⊆ 𝓡 := Set.forall_mem_image.2 fun _ => sk mm le_rfl
  have fn := (Set.finite_Iic mm).prod s1
  have hRb : ∀ μ ∈ 𝓡, IsIntegral ℤ μ ∧ ‖μ‖ ≤ B ∧ ∀ σ : ℂ ≃+* ℂ, σ μ ∈ 𝓡 := fun μ m₀ => by
    obtain ⟨⟨k, μ⟩, ⟨h, m⟩, rfl⟩ := hR.le m₀
    refine ⟨(isIntegral_natCast k).mul (cancellation_mod_three μ m).1, ?_, fun σ => by simpa using sk k h ((cancellation_mod_three μ m).2 σ)⟩
    rw [norm_mul, Complex.norm_natCast, hB, Nat.cast_mul]
    exact mul_le_mul (Nat.cast_le.2 h) (h_exists_bound μ m) (norm_nonneg _) mm.cast_nonneg
  obtain ⟨matrix_entrywise_analytic_analytic_matrix_implicit_function, h_key_result_3⟩ : ∃ matrix_entrywise_analytic_analytic_matrix_implicit_function, matrix_entrywise_analytic_analytic_matrix_implicit_function = mm • matrix_def_3 := ⟨_, rfl⟩
  have eg : ∀ (μ : ℂ) v, local_chart_independence_structure *ᵥ v = μ • v → matrix_entrywise_analytic_analytic_matrix_implicit_function.map ι *ᵥ v = (mm * μ) • v := fun μ v k => by
    rw [h_key_result_3, ← RingHom.mapMatrix_apply, map_nsmul, smul_mulVec, mul_smul, Nat.cast_smul_eq_nsmul]; exact congrArg _ k
  obtain ⟨P, q, m, z₀, u⟩ := h_existence_2 𝓡 B (hR ▸ fn.image _) (by
    rw [hR]
    refine (Set.ncard_image_le fn).trans ?_
    rw [Set.ncard_prod, ← Finset.coe_Iic, Set.ncard_coe_finset, Nat.card_Iic]
    exact Nat.mul_le_mul_left _ s2) hRb
  obtain ⟨h_divides_2, hPc, hqs, hm0, hz₀, zero_character_bounded_denominator, hqz⟩ := u.sz
  have hy0 : ∀ μ ∈ ((mm : ℂ) * ·) '' multiplicative_submultiplicative local_chart_independence_structure, ((P.map (evalRingHom (z₀ : ℤ)) - C (q.eval (z₀ : ℤ))).map ι).eval μ = 0 ↔ μ = 0 := fun μ hμ => by
    rw [bivariate_polynomial_eval_subtraction_complex, Int.cast_natCast, ← u.zero (block_extract_lower_right (.inl rfl)), sub_eq_zero]
    exact ⟨fun t => u.inj (submatrix_2 hμ) (block_extract_lower_right (.inl rfl)) t, fun t => t ▸ rfl⟩
  obtain ⟨ρ, V, h_delta_bound_3, m_le_m_sq, h_extra_26, num_den_bound⟩ := adic_integer_matrix_cofactor_bound matrix_entrywise_analytic_analytic_matrix_implicit_function _ (s1.image _) (fun good_point_struct M2 hh => ex' good_point_struct M2 fun μ m v k => hh _ ⟨μ, m, rfl⟩ v (eg μ v k)) _ hy0
  obtain ⟨C1, h_c1_eq⟩ : ∃ C1 : ℕ, C1 = (c + 1) * (B + 2) ^ c * (c + 1) ^ c := ⟨_, rfl⟩
  have hqc : ∀ i, |q.coeff i| ≤ ((B + 2) ^ c : ℕ) := hqs.2
  have hQz : |q.eval (z₀ : ℤ)| ≤ C1 := h_c1_eq ▸ eval_integer_poly_bound hqs.1 hqc hz₀
  have hPz : ∀ k, |(P.coeff k).eval (z₀ : ℤ)| ≤ C1 := fun k => h_c1_eq ▸ eval_integer_poly_bound (hPc k).1 (hPc k).2 hz₀
  have h_directed : (P.map (evalRingHom (z₀ : ℤ)) - C (q.eval (z₀ : ℤ))).natDegree ≤ c :=
    (natDegree_sub_le _ _).trans (max_le ((natDegree_map_le (f := evalRingHom (z₀ : ℤ)) (p := P)).trans h_divides_2) (by rw [natDegree_C]; exact Nat.zero_le _))
  have hyc : ∀ i, |(P.map (evalRingHom (z₀ : ℤ)) - C (q.eval (z₀ : ℤ))).coeff i| ≤ ((2 * C1 : ℕ) : ℤ) := fun i => by
    rw [coeff_sub, coeff_map, coeff_C, coe_evalRingHom, sub_eq_add_neg]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg]
    push_cast
    split_ifs
    · linarith [hPz i, hQz]
    · rw [abs_zero]; linarith [hPz i, abs_nonneg ((P.coeff i).eval (z₀ : ℤ))]
  obtain ⟨shift_le_out, h_bound_89⟩ : ∃ shift_le_out : ℕ, shift_le_out = (c + 1) * (2 * C1) * (B + 1) ^ c := ⟨_, rfl⟩
  have c1_positive : 0 < C1 := by rw [h_c1_eq]; positivity
  have h_shift_pos : 0 < shift_le_out := by rw [h_bound_89]; positivity
  have rho_pow_pos : ρ.natAbs ≤ shift_le_out ^ D.n := by
    have t := num_den_bound shift_le_out (by exact_mod_cast h_shift_pos) fun μ hμ => (polynomial_eval_bound_valuation_integrality_spectral h_directed hyc (hRb μ (submatrix_2 hμ)).2.1).trans_eq (by rw [h_bound_89]; push_cast; ring)
    have : (ρ.natAbs : ℝ) ≤ (shift_le_out : ℝ) ^ D.n := by rw [Nat.cast_natAbs]; push_cast; exact t
    exact_mod_cast this
  refine ⟨(q.eval 0 * q.eval (z₀ : ℤ) * ρ).natAbs, Int.natAbs_pos.2 (mul_ne_zero (mul_ne_zero zero_character_bounded_denominator hqz) h_delta_bound_3), ?_, ?_⟩
  · rw [Int.natAbs_mul, Int.natAbs_mul]
    have k_leq_R_bound : 2 ≤ B + 2 := by omega
    have h1 : (q.eval 0).natAbs ≤ (B + 2) ^ c := by
      have := hqc 0
      rw [coeff_zero_eq_eval_zero] at this
      exact Int.ofNat_le.1 (by rw [Int.natCast_natAbs]; exact_mod_cast this)
    have h2 : (q.eval (z₀ : ℤ)).natAbs ≤ C1 := Int.ofNat_le.1 (by rw [Int.natCast_natAbs]; exact hQz)
    have spectrum_map_comp_3 : C1 ≤ (B + 2) ^ e1 := by
      rw [h_c1_eq, he1, pow_add, pow_add, pow_mul]
      exact Nat.mul_le_mul (Nat.mul_le_mul (nat_pow_lower_bound_valuation_integrality_spectral _ _) le_rfl) (Nat.pow_le_pow_left (nat_pow_lower_bound_valuation_integrality_spectral _ _) _)
    have h_l1_norm_height : shift_le_out ≤ (B + 2) ^ e2 := by
      calc shift_le_out = (c + 1) * (2 * C1) * (B + 1) ^ c := h_bound_89
        _ ≤ (B + 2) ^ (c + 1) * ((B + 2) ^ 1 * (B + 2) ^ e1) * (B + 2) ^ c :=
          Nat.mul_le_mul (Nat.mul_le_mul (nat_pow_lower_bound_valuation_integrality_spectral _ _) (Nat.mul_le_mul (by rw [pow_one]; exact k_leq_R_bound) spectrum_map_comp_3)) (Nat.pow_le_pow_left (by omega) _)
        _ = (B + 2) ^ e2 := by rw [e2_intertwining, pow_add, pow_add, pow_add]; ring
    calc _ ≤ (B + 2) ^ c * (B + 2) ^ e1 * ((B + 2) ^ e2) ^ D.n :=
          Nat.mul_le_mul (Nat.mul_le_mul h1 (h2.trans spectrum_map_comp_3)) (rho_pow_pos.trans (Nat.pow_le_pow_left h_l1_norm_height _))
      _ = (B + 2) ^ (c + e1 + e2 * D.n) := by rw [pow_add, pow_add, pow_mul]
      _ ≤ _ := by
        rw [pow_mul]
        exact Nat.pow_le_pow_left (by have := @Nat.lt_pow_self mm (B₀ + 2) (by omega); rw [hB, pow_succ]; nlinarith) _
  · intro l _ N hl hN log_abs_ideal_bound
    have hp : l.Prime := Fact.out
    have hz : ∀ z : ℤ, (z : ZMod l) = 0 ↔ (l : ℤ) ∣ z := fun z => ZMod.intCast_zmod_eq_zero_iff_dvd z l
    have hl' : ¬ (l : ℤ) ∣ q.eval 0 * q.eval (z₀ : ℤ) * ρ := fun h => hl (Int.natCast_dvd.1 h)
    have h_eval_ne_zero_13 : ((q.eval 0 : ℤ) : ZMod l) ≠ 0 := fun h => hl' (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ((hz _).1 h) _) _)
    have eval_zmod_ne_zero : ((q.eval (z₀ : ℤ) : ℤ) : ZMod l) ≠ 0 := fun h => hl' (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ((hz _).1 h) _) _)
    have h_lift_growth_bound : ((ρ : ℤ) : ZMod l) ≠ 0 := fun h => hl' (dvd_mul_of_dvd_right ((hz _).1 h) _)
    have l_not_dvd_n : ¬ l ∣ N := (Nat.Prime.coprime_iff_not_dvd hp).1 (Nat.coprime_comm.1 log_abs_ideal_bound)
    have fN : (N : ZMod l) ≠ 0 := fun h => l_not_dvd_n ((ZMod.natCast_eq_zero_iff N l).1 h)
    obtain ⟨w, hw⟩ : ∃ w : ℤ, ((q.eval 0 * N * w : ℤ) : ZMod l) = ((z₀ : ℤ) : ZMod l) := by
      refine ⟨((((z₀ : ℤ) : ZMod l) * (((q.eval 0 : ℤ) : ZMod l) * (N : ZMod l))⁻¹ : ZMod l).val : ℤ), ?_⟩
      simp only [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
      field_simp
    set φ := Int.castRingHom (ZMod l)
    have hφt : φ (q.eval 0 * N * w) = φ (z₀ : ℤ) := hw
    have hqt : φ (q.eval (q.eval 0 * N * w)) = φ (q.eval (z₀ : ℤ)) := by rw [← eval₂_hom, hφt, eval₂_hom]
    have phi_eval_ne_zero : φ (q.eval (q.eval 0 * N * w)) ≠ 0 := hqt ▸ eval_zmod_ne_zero
    have h_eval_ne_zero : q.eval (q.eval 0 * N * w) ≠ 0 := fun h => phi_eval_ne_zero (by rw [h, map_zero])
    obtain ⟨ceil_t_pow, degree_le_x⟩ := sub_dvd_eval_sub (q.eval 0 * N * w) 0 q
    have q_le_u : q.eval (q.eval 0 * N * w) = q.eval 0 * (1 + N * w * ceil_t_pow) := by linear_combination degree_le_x
    have hu0 : (1 + N * w * ceil_t_pow : ℤ) ≠ 0 := fun h => h_eval_ne_zero (by rw [q_le_u, h, mul_zero])
    have ht' : aeval ((q.eval 0 * N * w : ℤ) : ℚ) q ≠ 0 := by rw [aeval_eq_eval_int_to_rat_valuation_integrality_spectral]; exact Int.cast_ne_zero.2 h_eval_ne_zero
    have n' := (Rat.cast_ne_zero (α := ℂ)).2 ht'
    have kappa_injective : aeval (0 : ℂ) (approx_of_leq_R P q ((q.eval 0 * N * w : ℤ) : ℚ)) = 1 := by
      rw [(aeval_composition_eval_inverse P q _ 0).1, u.zero (block_extract_lower_right (.inl rfl)), ← (aeval_composition_eval_inverse P q _ 0).2, inv_mul_cancel₀ n']
    have weight_div_mul_left : ∀ μ ∈ 𝓡, ∀ ν ∈ 𝓡, μ + ν ∈ 𝓡 → aeval (μ + ν) (approx_of_leq_R P q ((q.eval 0 * N * w : ℤ) : ℚ)) =
        aeval μ (approx_of_leq_R P q ((q.eval 0 * N * w : ℤ) : ℚ)) * aeval ν (approx_of_leq_R P q ((q.eval 0 * N * w : ℤ) : ℚ)) := fun μ m ν m' linear_le_tower => by
      have := congrArg (eval ((((q.eval 0 * N * w : ℤ) : ℚ)) : ℂ)) (u.mul μ m ν m' linear_le_tower)
      rw [eval_mul, eval_mul, ← (aeval_composition_eval_inverse P q _ 0).2] at this
      rw [(aeval_composition_eval_inverse P q _ _).1, (aeval_composition_eval_inverse P q _ _).1, (aeval_composition_eval_inverse P q _ _).1, mul_mul_mul_comm, ← this]
      field_simp
    obtain ⟨Is, inv, fix⟩ := lift_map_ring_equiv_compat hx H hA kappa_injective fun μ m ν m' h => weight_div_mul_left μ (block_extract_lower_right m) ν (block_extract_lower_right m') (block_extract_lower_right h)
    have conditional_select : ∀ μ ∈ multiplicative_submultiplicative local_chart_independence_structure, ∀ k ≤ mm, aeval (k * μ) (approx_of_leq_R P q ((q.eval 0 * N * w : ℤ) : ℚ)) = aeval μ (approx_of_leq_R P q ((q.eval 0 * N * w : ℤ) : ℚ)) ^ k := fun μ m k => by
      induction k with
      | zero => intro; rw [Nat.cast_zero, zero_mul, kappa_injective, pow_zero]
      | succ k i =>
        intro h
        have := sk _ h m
        rw [Nat.cast_succ, add_one_mul] at this ⊢
        rw [weight_div_mul_left _ (sk k (by omega) m) μ (block_extract_lower_right m) this, i (by omega), pow_succ]
    have P_holds_for_algebra_map : aeval (ad D.L ℚ (cast_vec_int_to_rat a)) (approx_of_leq_R P q ((q.eval 0 * N * w : ℤ) : ℚ)) ^ mm = aeval (map_int_to_rat matrix_entrywise_analytic_analytic_matrix_implicit_function) (approx_of_leq_R P q ((q.eval 0 * N * w : ℤ) : ℚ)) :=
      Matrix.map_injective (algebraMap ℚ ℂ).injective (exponential_map_on_endomorphisms fun μ m _ v k => by
        simp only [← map_pow, map_weight_support_and_adic_conditions_3]
        rw [aeval_eigenvector_eigenvalue_parametric_polynomial_construction_3 (M := (ad D.L ℚ (cast_vec_int_to_rat a)).map (algebraMap ℚ ℂ)) (hA.symm ▸ k :), aeval_eigenvector_eigenvalue_parametric_polynomial_construction_3 (M := (map_int_to_rat matrix_entrywise_analytic_analytic_matrix_implicit_function).map (algebraMap ℚ ℂ))
          ((congrArg (· *ᵥ v) (Matrix.ext fun _ _ => Rat.cast_intCast _)).trans (eg μ v k)), eval_map_algebraMap, eval_map_algebraMap,
          map_pow, conditional_select μ m mm le_rfl])
    set s := aeval (ad D.L ℚ (cast_vec_int_to_rat a)) (approx_of_leq_R P q ((q.eval 0 * N * w : ℤ) : ℚ))
    have left_kernel_of_one_minus_eps : ∀ (A' : sq_matrix D.n ℤ) (sg : ℂ → ℂ), (∀ μ v, local_chart_independence_structure *ᵥ v = μ • v → A'.map ι *ᵥ v = sg μ • v) →
        (∀ μ ∈ multiplicative_submultiplicative local_chart_independence_structure, -μ ∈ multiplicative_submultiplicative local_chart_independence_structure → sg μ ∈ multiplicative_submultiplicative local_chart_independence_structure) → ∀ i j, (aeval (A'.map C) P i j).coeff 0 = if i = j then q.eval 0 else 0 := by
      intro A' sg h_finrank_sum_eq finrank_dual_sum i j
      have := Matrix.map_injective (Int.castRingHom ℂ).injective_int (exponential_map_on_endomorphisms (M := (((aeval (A'.map C) P).map (·.coeff 0))).map ι)
        (M' := (q.coeff 0 • (1 : sq_matrix D.n ℤ)).map ι) fun μ m m' v k => (coeff_matrix_eigenvector_relation P 0 (h_finrank_sum_eq μ v k)).trans (by
          rw [← RingHom.mapMatrix_apply, map_zsmul, RingHom.map_one, smul_mulVec, one_mulVec, (u.cons_vector _ (block_extract_lower_right (finrank_dual_sum μ m m'))).1,
            Int.cast_smul_eq_zsmul]))
      have t := congrFun (congrFun this i) j
      simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at t
      rw [t, coeff_zero_eq_eval_zero]; split_ifs <;> simp
    have h_main_conjunction := left_kernel_of_one_minus_eps matrix_def_3 id (fun μ v k => k) fun μ m _ => m
    have G2 := left_kernel_of_one_minus_eps (-matrix_def_3) Neg.neg (fun μ v k => by rw [Matrix.map_neg _ (map_neg ι), neg_mulVec, k, neg_smul]) fun μ _ m' => m'
    obtain ⟨H1, one_le_h⟩ := matrix_eval_inverse_decomposition _ _ h_main_conjunction N w q _ q_le_u hu0 zero_character_bounded_denominator
    obtain ⟨H2, h_coeff_vanishes_3⟩ := matrix_eval_inverse_decomposition _ _ G2 N w q _ q_le_u hu0 zero_character_bounded_denominator
    have hs : s = ((1 + N * w * ceil_t_pow : ℤ) : ℚ)⁻¹ • (1 + ((N * w : ℤ) : ℚ) • map_int_to_rat H1) := by
      rw [← one_le_h, ← aeval_eq_eval_int_to_rat_valuation_integrality_spectral, ← eval_polynomial_at_pair, ← q_bracket_bound]
    have hs' : aeval (-ad D.L ℚ (cast_vec_int_to_rat a)) (approx_of_leq_R P q ((q.eval 0 * N * w : ℤ) : ℚ)) =
        ((1 + N * w * ceil_t_pow : ℤ) : ℚ)⁻¹ • (1 + ((N * w : ℤ) : ℚ) • map_int_to_rat H2) := by
      rw [← h_coeff_vanishes_3, ← aeval_eq_eval_int_to_rat_valuation_integrality_spectral, ← eval_polynomial_at_pair, q_bracket_bound, map_int_to_rat, map_int_to_rat, Matrix.map_neg _ Int.cast_neg]
    have hs0 : s = (aeval ((q.eval 0 * N * w : ℤ) : ℚ) q)⁻¹ • (aeval (matrix_def_3.map C) P).map (aeval ((q.eval 0 * N * w : ℤ) : ℚ)) := by
      show aeval (ad D.L ℚ (cast_vec_int_to_rat a)) _ = _
      rw [q_bracket_bound]; exact eval_polynomial_at_pair P q _ matrix_def_3
    generalize hu : (1 + N * w * ceil_t_pow : ℤ) = u at hs hs' q_le_u hu0
    obtain ⟨ε, epsilon_minus_one_mem, hε2⟩ : ∃ ε : ℤ, ((u.natAbs : ℤ)) = ε * u ∧ ε * ε = 1 := by
      rcases Int.natAbs_eq u with h | h
      · exact ⟨1, by linarith, by norm_num⟩
      · exact ⟨-1, by linarith, by norm_num⟩
    have h_eventually_nhds : ((u.natAbs : ℕ) : ℚ) = ε * u := by
      rw [show ((u.natAbs : ℕ) : ℚ) = ((u.natAbs : ℤ) : ℚ) from (Int.cast_natCast _).symm, epsilon_minus_one_mem, Int.cast_mul]
    have relation_B_unique : (u : ℚ) ≠ 0 := Int.cast_ne_zero.2 hu0
    have hsi : s⁻¹ = aeval (-ad D.L ℚ (cast_vec_int_to_rat a)) (approx_of_leq_R P q ((q.eval 0 * N * w : ℤ) : ℚ)) := Matrix.inv_eq_right_inv inv
    refine ⟨s, u.natAbs, (ε * w) • (H1 - ceil_t_pow • 1), Is.2.2, fun b hb => fix b ((hT.ker b).1.1 hb), ?_,
      ⟨Int.natAbs_pos.2 hu0, (isUnit_det_of_right_inverse inv).ne_zero, ε • (1 + (N * w) • H1), ε • (1 + (N * w) • H2), ?_, ?_⟩,
      ?_, aeval_mem_adjoin_singleton ℚ _, ?_⟩
    · refine Nat.Coprime.mul_right ?_ ?_
      · refine Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hp).2 fun h => phi_eval_ne_zero ?_)
        rw [q_le_u, map_mul, show φ u = 0 from (hz u).2 (Int.natCast_dvd.2 h), mul_zero]
      · show Nat.gcd u.natAbs N = 1
        have h1 : ((Nat.gcd u.natAbs N : ℕ) : ℤ) ∣ u := Int.natCast_dvd.2 (Nat.gcd_dvd_left _ _)
        have h2 : ((Nat.gcd u.natAbs N : ℕ) : ℤ) ∣ (N : ℤ) := Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_right _ _)
        have h3 : ((Nat.gcd u.natAbs N : ℕ) : ℤ) ∣ 1 := by
          have := dvd_sub h1 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h2 w) ceil_t_pow)
          rwa [show u - ↑N * w * ceil_t_pow = 1 by rw [← hu]; ring] at this
        exact Nat.dvd_one.1 (Int.natCast_dvd_natCast.1 (by simpa using h3))
    · rw [hs]
      refine Matrix.ext fun i j => ?_
      simp only [map_int_to_rat, Matrix.map_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul, h_eventually_nhds]
      split_ifs <;> push_cast <;> field_simp
    · rw [hsi, hs']
      refine Matrix.ext fun i j => ?_
      simp only [map_int_to_rat, Matrix.map_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul, h_eventually_nhds]
      split_ifs <;> push_cast <;> field_simp
    · rw [hs]
      refine Matrix.ext fun i j => ?_
      simp only [map_int_to_rat, Matrix.map_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul, h_eventually_nhds]
      have hu' : (u : ℚ) = 1 + N * w * ceil_t_pow := by rw [← hu]; push_cast; ring
      split_ifs <;> push_cast <;> field_simp <;> rw [hu'] <;> ring
    · intro a2_2 _
      set edge_valuation_dichotomy := aeval matrix_entrywise_analytic_analytic_matrix_implicit_function (P.map (evalRingHom (z₀ : ℤ)) - C (q.eval (z₀ : ℤ)))
      set is_admissible_algebraic_number := aeval matrix_entrywise_analytic_analytic_matrix_implicit_function (P.map (evalRingHom (q.eval 0 * N * w)) - C (q.eval (q.eval 0 * N * w)))
      set strong_transcendental_witness : sq_matrix D.n ℚ := 1 - (ρ : ℚ)⁻¹ • map_int_to_rat (V * edge_valuation_dichotomy)
      have quotient_lift_alg : (ρ : ℚ) ≠ 0 := Int.cast_ne_zero.2 h_delta_bound_3
      have shift_operator_mul : ∀ A X : sq_matrix D.n ℤ, map_int_to_rat A * map_int_to_rat X = map_int_to_rat (A * X) := fun A X => (Matrix.map_mul (f := Int.castRingHom ℚ)).symm
      have h_sigma_3 : map_int_to_rat matrix_entrywise_analytic_analytic_matrix_implicit_function * strong_transcendental_witness = 0 := by
        have e : strong_transcendental_witness = (ρ : ℚ)⁻¹ • map_int_to_rat (ρ • 1 - V * edge_valuation_dichotomy) := Matrix.ext fun i j => by
          simp only [strong_transcendental_witness, map_int_to_rat, Matrix.map_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul]
          split_ifs <;> push_cast <;> field_simp
        rw [e, Matrix.mul_smul, shift_operator_mul, h_extra_26]
        ext i j; simp [map_int_to_rat]
      have hcol : ∀ j, ad D.L ℚ (cast_vec_int_to_rat a) *ᵥ (fun k => strong_transcendental_witness k j) = 0 := fun j => funext fun i => by
        have := congrFun (congrFun h_sigma_3 i) j
        rw [h_key_result_3, show map_int_to_rat (mm • matrix_def_3) = (mm : ℚ) • map_int_to_rat matrix_def_3 from (map_nsmul (Int.castRingHom ℚ).mapMatrix mm matrix_def_3).trans
          (Nat.cast_smul_eq_nsmul ℚ mm _).symm, Matrix.smul_mul] at this
        rw [q_bracket_bound]; exact ((mul_eq_zero (a := (mm : ℚ)) (b := (map_int_to_rat matrix_def_3 * strong_transcendental_witness) i j)).1 this).resolve_left (Nat.cast_ne_zero.2 mp.ne')
      have hsP : s * strong_transcendental_witness = strong_transcendental_witness := Matrix.ext fun i j => by
        have := congrFun (fix _ (hcol j)) i
        simpa [Matrix.mul_apply, mulVec, dotProduct] using this
      replace hsP : s ^ mm * strong_transcendental_witness = strong_transcendental_witness := Nat.rec (motive := fun k => s ^ k * strong_transcendental_witness = strong_transcendental_witness) (by rw [pow_zero, one_mul])
        (fun k i => by rw [pow_succ, mul_assoc, hsP, i]) mm
      have hmem : (E.theta_linear_map strong_transcendental_witness : sq_matrix D.n ℚ_[l]) *ᵥ a2_2 ∈ global_lift_condition l 𝔱 := by
        have e : (E.theta_linear_map strong_transcendental_witness : sq_matrix D.n ℚ_[l]) *ᵥ a2_2 = ∑ j, a2_2 j • lie_adjugation_intertwining.option_elim_nat (fun k => strong_transcendental_witness k j) := funext fun i => by
          simp [mulVec, dotProduct, E.theta_linear_map, lie_adjugation_intertwining.option_elim_nat, Finset.sum_apply, mul_comm]
        rw [e]
        exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, (hT.ker _).1.2 (hcol j), rfl⟩)
      have h_radial_scaling_diff : map_int_to_rat is_admissible_algebraic_number = (aeval (matrix_entrywise_analytic_analytic_matrix_implicit_function.map C) P).map (aeval ((q.eval 0 * N * w : ℤ) : ℚ)) -
          ((q.eval (q.eval 0 * N * w) : ℤ) : ℚ) • 1 := by
        have h_finrank_sum_eq := map_weight_support_and_adic_conditions_3 (evalRingHom (q.eval 0 * N * w)) (matrix_entrywise_analytic_analytic_matrix_implicit_function.map C) P
        rw [show (matrix_entrywise_analytic_analytic_matrix_implicit_function.map C).map (evalRingHom (q.eval 0 * N * w)) = matrix_entrywise_analytic_analytic_matrix_implicit_function from Matrix.ext fun i j => by simp] at h_finrank_sum_eq
        ext i j
        simp only [is_admissible_algebraic_number, map_sub, aeval_C, ← h_finrank_sum_eq, Algebra.algebraMap_eq_smul_one, map_int_to_rat, Matrix.map_apply, Matrix.sub_apply,
          Matrix.smul_apply, Matrix.one_apply, aeval_eq_eval_int_to_rat_valuation_integrality_spectral, smul_eq_mul, coe_evalRingHom]
        push_cast; split_ifs <;> simp
      have h_bilinear_bound_2 : ((q.eval (q.eval 0 * N * w) : ℤ) : ℚ) • (s ^ mm - 1) = map_int_to_rat is_admissible_algebraic_number := by
        rw [h_radial_scaling_diff, P_holds_for_algebra_map, eval_polynomial_at_pair, aeval_eq_eval_int_to_rat_valuation_integrality_spectral, smul_sub, smul_smul, mul_inv_cancel₀ (Int.cast_ne_zero.2 h_eval_ne_zero), one_smul]
      have hS := exp_map_scalar_diff (l := l) h_bilinear_bound_2
      rw [exp_map_one_is_one] at hS
      have h_pow_bound_3 : ((ρ : ℤ) : ℚ) • (1 - strong_transcendental_witness) = map_int_to_rat (V * edge_valuation_dichotomy) := by
        simp only [strong_transcendental_witness, sub_sub_cancel, smul_smul, mul_inv_cancel₀ quotient_lift_alg, one_smul]
      have hP := exp_map_scalar_diff (l := l) h_pow_bound_3
      rw [exp_map_one_is_one] at hP
      have hK : V * is_admissible_algebraic_number * (V * edge_valuation_dichotomy) = (ρ • 1 + V * (is_admissible_algebraic_number - edge_valuation_dichotomy)) * (V * edge_valuation_dichotomy) := by
        calc V * is_admissible_algebraic_number * (V * edge_valuation_dichotomy) = V * edge_valuation_dichotomy * (V * edge_valuation_dichotomy) + V * (is_admissible_algebraic_number - edge_valuation_dichotomy) * (V * edge_valuation_dichotomy) := by noncomm_ring
          _ = _ := by rw [m_le_m_sq, add_mul, smul_mul, one_mul]
      have digit_weighted_surjective : is_admissible_algebraic_number.map φ = edge_valuation_dichotomy.map φ := by
        simp only [is_admissible_algebraic_number, edge_valuation_dichotomy]
        rw [map_weight_support_and_adic_conditions_3, map_weight_support_and_adic_conditions_3, bivariate_eval_subtraction_ring_hom, bivariate_eval_subtraction_ring_hom, hφt]
      have term_zufvih : φ.mapMatrix (ρ • 1 + V * (is_admissible_algebraic_number - edge_valuation_dichotomy)) = φ ρ • (1 : sq_matrix D.n (ZMod l)) := by
        rw [map_add, map_mul, map_sub, RingHom.mapMatrix_apply φ is_admissible_algebraic_number, RingHom.mapMatrix_apply φ edge_valuation_dichotomy, digit_weighted_surjective, sub_self, mul_zero, add_zero]
        ext i j
        rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.one_apply]
        split_ifs <;> simp
      have differentiability_of_matrix_determinant : ¬ (l : ℤ) ∣ (ρ • 1 + V * (is_admissible_algebraic_number - edge_valuation_dichotomy)).det := fun hd => by
        have e := (hz _).2 hd
        rw [← eq_intCast φ, RingHom.map_det, term_zufvih, det_smul, det_one, mul_one, Fintype.card_fin] at e
        exact pow_ne_zero _ h_lift_growth_bound e
      have hSP : (E.theta_linear_map (s ^ mm) : sq_matrix D.n ℚ_[l]) * E.theta_linear_map strong_transcendental_witness = E.theta_linear_map strong_transcendental_witness :=
        (Matrix.map_mul (f := Rat.castHom ℚ_[l])).symm.trans (congrArg (·.map (Rat.castHom ℚ_[l])) hsP)
      refine ⟨E.theta_linear_map strong_transcendental_witness *ᵥ a2_2, ⟨Submodule.mem_top, hmem⟩, ?_⟩
      rw [pow_zero, one_mul]
      exact p_adic_projection_norm_inequality _ _ _ V is_admissible_algebraic_number (V * edge_valuation_dichotomy) _ ρ h_eval_ne_zero h_delta_bound_3 hS hP hK differentiability_of_matrix_determinant hSP a2_2
end almost_complex_lattice_automorphic.valuation_integrality_spectral
