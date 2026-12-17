import Mathlib
import Proofs.bounded_growth_transcendence

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.bounded_growth_height_transcendence.main_hypotheses_bundle_automorphic_transfer_framework_2
open Polynomial

theorem root_norm_bound_root_norm_valuation_ideal_bound {R : ℕ} {P : ℤ[X]} (P0 : P ≠ 0) (domain_conditions : ∀ i, |P.coeff i| ≤ R) {z : ℂ}
    (hz : aeval z P = 0) : ‖z‖ ≤ R + 1 := by
  have Q_nonneg_diagonal : P.map (algebraMap ℤ ℂ) ≠ 0 := (Polynomial.map_ne_zero_iff (RingHom.injective_int _)).2 P0
  have hr : (P.map (algebraMap ℤ ℂ)).IsRoot z := by rw [IsRoot, eval_map, ← aeval_def]; exact hz
  have h := hr.norm_lt_cauchyBound Q_nonneg_diagonal
  have hs : (Finset.range (P.map (algebraMap ℤ ℂ)).natDegree).sup (fun k => ‖(P.map (algebraMap ℤ ℂ)).coeff k‖₊) ≤ (R : NNReal) :=
    Finset.sup_le fun k _ => by
      rw [← NNReal.coe_le_coe, coe_nnnorm, coeff_map, algebraMap_int_eq, eq_intCast, NNReal.coe_natCast, Complex.norm_intCast]
      exact_mod_cast domain_conditions k
  have hl : 1 ≤ ‖(P.map (algebraMap ℤ ℂ)).leadingCoeff‖₊ := by
    rw [← NNReal.coe_le_coe, coe_nnnorm, leadingCoeff_map_of_injective (RingHom.injective_int _), algebraMap_int_eq,
      eq_intCast, NNReal.coe_one, Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs (leadingCoeff_ne_zero.2 P0)
  have hc : cauchyBound (P.map (algebraMap ℤ ℂ)) ≤ R + 1 := by
    unfold cauchyBound
    exact add_le_add ((div_le_self (by positivity) hl).trans hs) le_rfl
  have := NNReal.coe_le_coe.2 (h.trans_le hc).le
  rw [coe_nnnorm] at this
  simpa using this

theorem valuation_eval_compat (O : ValuationSubring ℂ) (p : ℤ[X]) (x : O) :
    (((p.map (Int.castRingHom O)).eval x : O) : ℂ) = aeval (x : ℂ) p := by
  rw [eval_map, aeval_def, algebraMap_int_eq]
  have := Polynomial.hom_eval₂ p (Int.castRingHom O) O.subtype x
  rw [RingHom.ext_int (O.subtype.comp (Int.castRingHom O)) (Int.castRingHom ℂ)] at this
  exact this

theorem integral_element_bound_holds : integral_element_bound_bounded_growth_height_transcendence := by
  intro ζ R hR hi implies_hecke_eigenvec_and_sl2_triple_3
  obtain ⟨P, P0, subspace_data_structure, domain_conditions, valuation_subring_compatibility_p_adic_valuation_galois_3⟩ := implies_hecke_eigenvec_and_sl2_triple_3
  have hR1 : 1 ≤ R := le_trans (by norm_num) (show 65536 ≤ R from hR)
  have gl_int_to_matrix_R : (minpoly ℤ ζ).Monic := minpoly.monic hi
  have h_minpoly_dvd : minpoly ℤ ζ ∣ P := minpoly.isIntegrallyClosed_dvd hi valuation_subring_compatibility_p_adic_valuation_galois_3
  have h_mu_property : (minpoly ℤ ζ).natDegree ≤ R := (Polynomial.natDegree_le_of_dvd h_minpoly_dvd P0).trans subspace_data_structure
  have eval_norm_ratio_positive_power : 0 < (minpoly ℤ ζ).natDegree := minpoly.natDegree_pos hi
  have h_norm_bound_49 : ∀ z : ℂ, aeval z (minpoly ℤ ζ) = 0 → ‖z‖ ≤ R + 1 := fun z hz =>
    root_norm_bound_root_norm_valuation_ideal_bound P0 domain_conditions (by obtain ⟨q, hq⟩ := h_minpoly_dvd; rw [hq, map_mul, hz, zero_mul])
  have gc : ∀ i, |(minpoly ℤ ζ).coeff i| ≤ (((R + 1) ^ R * 2 ^ R : ℕ) : ℤ) := by
    intro i
    have h := coeff_le_of_roots_le (f := algebraMap ℤ ℂ) (B := R + 1) i gl_int_to_matrix_R (IsAlgClosed.splits _) (fun z hz => h_norm_bound_49 z (by
      rw [mem_roots (map_monic_ne_zero gl_int_to_matrix_R), IsRoot, eval_map, ← aeval_def] at hz; exact hz))
    rw [coeff_map, algebraMap_int_eq, eq_intCast, Complex.norm_intCast] at h
    have h2 : ((R : ℝ) + 1) ^ ((minpoly ℤ ζ).natDegree - i) * ((minpoly ℤ ζ).natDegree.choose i : ℝ) ≤
        (((R + 1) ^ R * 2 ^ R : ℕ) : ℝ) := by
      push_cast
      exact mul_le_mul (pow_le_pow_right₀ (by linarith) (by omega))
        (by exact_mod_cast (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right two_pos h_mu_property)) (by positivity) (by positivity)
    have h3 := h.trans h2
    exact_mod_cast h3
  have hB1 : 1 ≤ (R + 1) ^ R * 2 ^ R * R := Nat.mul_pos (by positivity) hR1
  have polynomial_growth_bound_on_orbit_set : ∀ i, |(minpoly ℤ ζ).coeff i| ≤ (((R + 1) ^ R * 2 ^ R * R : ℕ) : ℤ) := fun i => (gc i).trans (by
    exact_mod_cast Nat.le_mul_of_pos_right _ hR1)
  have exists_exponent_bound_for_shifted_element : ∀ i, |(derivative (minpoly ℤ ζ)).coeff i| ≤ (((R + 1) ^ R * 2 ^ R * R : ℕ) : ℤ) := by
    intro i
    rw [coeff_derivative]
    by_cases h : i + 1 ≤ (minpoly ℤ ζ).natDegree
    · rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (i : ℤ) + 1)]
      have := gc (i + 1)
      push_cast at this ⊢
      exact mul_le_mul this (by exact_mod_cast h.trans h_mu_property) (by positivity) (by positivity)
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_mul, abs_zero]; positivity
  have integrally_bounded : |(minpoly ℤ ζ).resultant (derivative (minpoly ℤ ζ))| ≤
      (((2 * R).factorial * ((R + 1) ^ R * 2 ^ R * R) ^ (2 * R) : ℕ) : ℤ) := by
    have h := Matrix.det_le (abv := AbsoluteValue.abs)
      (A := sylvester (minpoly ℤ ζ) (derivative (minpoly ℤ ζ)) (minpoly ℤ ζ).natDegree (derivative (minpoly ℤ ζ)).natDegree)
      (x := (((R + 1) ^ R * 2 ^ R * R : ℕ) : ℤ)) (fun i j => by
        rw [AbsoluteValue.abs_apply]
        unfold sylvester
        rw [Matrix.of_apply]
        induction j using Fin.addCases with
        | left j => rw [Fin.addCases_left]; split_ifs; exacts [exists_exponent_bound_for_shifted_element _, by rw [abs_zero]; positivity]
        | right j => rw [Fin.addCases_right]; split_ifs; exacts [polynomial_growth_bound_on_orbit_set _, by rw [abs_zero]; positivity])
    rw [Fintype.card_fin, AbsoluteValue.abs_apply] at h
    have hc : (minpoly ℤ ζ).natDegree + (derivative (minpoly ℤ ζ)).natDegree ≤ 2 * R := by
      have := natDegree_derivative_le (minpoly ℤ ζ); omega
    refine h.trans ?_
    rw [nsmul_eq_mul]; push_cast
    exact mul_le_mul (by exact_mod_cast Nat.factorial_le hc) (pow_le_pow_right₀ (by exact_mod_cast hB1) hc)
      (by positivity) (by positivity)
  have zero_pos_def : (minpoly ℤ ζ).resultant (derivative (minpoly ℤ ζ)) ≠ 0 := by
    intro h0
    have hQ := congrArg (Int.castRingHom ℚ) h0
    rw [← resultant_map_map, map_zero] at hQ
    have e1 := natDegree_map_eq_of_injective (RingHom.injective_int (Int.castRingHom ℚ)) (minpoly ℤ ζ)
    have e2 := natDegree_map_eq_of_injective (RingHom.injective_int (Int.castRingHom ℚ)) (derivative (minpoly ℤ ζ))
    have hs : ((minpoly ℤ ζ).map (Int.castRingHom ℚ)).Separable := by
      rw [← algebraMap_int_eq, ← minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hi]
      exact (minpoly.irreducible (hi.tower_top (A := ℚ))).separable
    rw [← e1, ← e2] at hQ
    rw [← derivative_map] at hQ
    exact resultant_ne_zero (R := ℚ) _ _ hs hQ

  have cpos : 0 < ((minpoly ℤ ζ).resultant (derivative (minpoly ℤ ζ))).natAbs := Int.natAbs_pos.2 zero_pos_def
  refine ⟨((minpoly ℤ ζ).resultant (derivative (minpoly ℤ ζ))).natAbs * (R + 1), ?_, Nat.mul_pos cpos (Nat.succ_pos R), ?_, ?_, ?_⟩
  ·
    have h_clearable_product : ((minpoly ℤ ζ).resultant (derivative (minpoly ℤ ζ))).natAbs ≤
        (2 * R).factorial * ((R + 1) ^ R * 2 ^ R * R) ^ (2 * R) := by
      have : (((minpoly ℤ ζ).resultant (derivative (minpoly ℤ ζ))).natAbs : ℤ) ≤
          (((2 * R).factorial * ((R + 1) ^ R * 2 ^ R * R) ^ (2 * R) : ℕ) : ℤ) := by rw [Int.natCast_natAbs]; exact integrally_bounded
      exact_mod_cast this
    have p_adic_prime_nonzero : approximation_growth_bounds.Le 0 R R := approximation_growth_bounds.Le.le_of_le_R le_rfl
    have l1 : approximation_growth_bounds.Le 1 R (R + 1) := p_adic_prime_nonzero.add (approximation_growth_bounds.Le.rational_num_bound (by norm_num))
    have h_dirichlet_small_exp : approximation_growth_bounds.Le 3 R ((R + 1) ^ R) := l1.pow (p_adic_prime_nonzero.mono (by norm_num))
    have h_bounded_exponent : approximation_growth_bounds.Le 3 R (2 ^ R) := (approximation_growth_bounds.Le.rational_num_bound (j := 1) (by norm_num)).pow (p_adic_prime_nonzero.mono (by norm_num))
    have le_H_plus_one_times_pi : approximation_growth_bounds.Le 5 R ((R + 1) ^ R * 2 ^ R * R) := (h_dirichlet_small_exp.mul h_bounded_exponent).mul (p_adic_prime_nonzero.mono (by norm_num))
    have h_one_le_l_2 : approximation_growth_bounds.Le 1 R (2 * R) := (approximation_growth_bounds.Le.rational_num_bound (j := 0) (by norm_num)).mul p_adic_prime_nonzero
    have choice_b_le_T : approximation_growth_bounds.Le 7 R (((R + 1) ^ R * 2 ^ R * R) ^ (2 * R)) := le_H_plus_one_times_pi.pow (h_one_le_l_2.mono (by norm_num))
    have not_dvd_eight : approximation_growth_bounds.Le 8 R ((2 * R).factorial * ((R + 1) ^ R * 2 ^ R * R) ^ (2 * R)) := (h_one_le_l_2.le_factorial.mono (by norm_num)).mul choice_b_le_T
    have galois_gl_finite_fiber_3 := not_dvd_eight.mul (l1.mono (by norm_num))
    calc _ ≤ (2 * R).factorial * ((R + 1) ^ R * 2 ^ R * R) ^ (2 * R) * (R + 1) := Nat.mul_le_mul_right _ h_clearable_product
      _ ≤ approximation_growth_bounds.iterated_power_tower_bounded_height_finiteness 9 R := galois_gl_finite_fiber_3 (by exact hR)
      _ ≤ approximation_growth_bounds.iterated_power_tower_bounded_height_finiteness R R := approximation_growth_bounds.iterated_op_monotone (le_trans (by norm_num) (show 65536 ≤ R from hR)) R
      _ = approximation_growth_bounds.E 1 R := rfl
      _ ≤ approximation_growth_bounds.E 5 R := approximation_growth_bounds.E_mono_left (by norm_num) R
  ·
    refine ⟨hi, fun σ => ?_⟩
    have hz : aeval (σ ζ) P = 0 := by
      have := Polynomial.aeval_algHom_apply (σ : ℂ →+* ℂ).toIntAlgHom ζ P
      rw [valuation_subring_compatibility_p_adic_valuation_galois_3, map_zero] at this; exact this
    calc ‖σ ζ‖ ≤ R + 1 := root_norm_bound_root_norm_valuation_ideal_bound P0 domain_conditions hz
      _ ≤ ((((minpoly ℤ ζ).resultant (derivative (minpoly ℤ ζ))).natAbs * (R + 1) : ℕ) : ℝ) := by
        exact_mod_cast Nat.le_mul_of_pos_left (R + 1) cpos
      _ ≤ _ := (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  ·
    intro O σ boolean_component_weight hI
    by_contra kernel_nonzero
    have h_nhds : ζ ∈ O := matrix_quadratic_form_bounds.valuation_gauss_sum_transcendence.integral_implies_mem_R O hi
    have hb : IsIntegral ℤ (σ ζ) := hi.map (σ : ℂ →+* ℂ).toIntAlgHom
    have hbO : σ ζ ∈ O := matrix_quadratic_form_bounds.valuation_gauss_sum_transcendence.integral_implies_mem_R O hb
    have hlt := hI ζ (hi.tower_top (A := ℚ)).isAlgebraic h_nhds
    have h_good_chart : ((minpoly ℤ ζ).map (Int.castRingHom O)).eval ⟨ζ, h_nhds⟩ = 0 :=
      Subtype.ext (by rw [valuation_eval_compat]; exact minpoly.aeval ℤ ζ)
    have gb : ((minpoly ℤ ζ).map (Int.castRingHom O)).eval ⟨σ ζ, hbO⟩ = 0 := Subtype.ext (by
      rw [valuation_eval_compat]
      have := Polynomial.aeval_algHom_apply (σ : ℂ →+* ℂ).toIntAlgHom ζ (minpoly ℤ ζ)
      rw [minpoly.aeval, map_zero] at this; exact this)
    have hfac := mul_divByMonic_eq_iff_isRoot.2 h_good_chart
    have b_is_homogeneous : (((minpoly ℤ ζ).map (Int.castRingHom O)) /ₘ (X - C ⟨ζ, h_nhds⟩)).eval ⟨σ ζ, hbO⟩ = 0 := by
      have := congrArg (eval ⟨σ ζ, hbO⟩) hfac
      rw [eval_mul, eval_sub, eval_X, eval_C, gb] at this
      exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 fun e => kernel_nonzero (congrArg Subtype.val e))
    have homogeneous_poly_deriv_at_zero : (derivative ((minpoly ℤ ζ).map (Int.castRingHom O))).eval ⟨ζ, h_nhds⟩ =
        (((minpoly ℤ ζ).map (Int.castRingHom O)) /ₘ (X - C ⟨ζ, h_nhds⟩)).eval ⟨ζ, h_nhds⟩ := by
      conv_lhs => rw [← hfac]
      rw [derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul, eval_add, eval_mul, eval_sub,
        eval_X, eval_C, sub_self, zero_mul, add_zero]
    obtain ⟨w, hw⟩ : (⟨ζ, h_nhds⟩ - ⟨σ ζ, hbO⟩ : O) ∣ (derivative ((minpoly ℤ ζ).map (Int.castRingHom O))).eval ⟨ζ, h_nhds⟩ := by
      rw [homogeneous_poly_deriv_at_zero]
      have := sub_dvd_eval_sub (⟨ζ, h_nhds⟩ : O) ⟨σ ζ, hbO⟩ (((minpoly ℤ ζ).map (Int.castRingHom O)) /ₘ (X - C ⟨ζ, h_nhds⟩))
      rwa [b_is_homogeneous, sub_zero] at this
    obtain ⟨p, q, -, -, hpq⟩ := exists_mul_add_mul_eq_C_resultant (f := minpoly ℤ ζ) (g := derivative (minpoly ℤ ζ))
      (m := (minpoly ℤ ζ).natDegree) (n := (derivative (minpoly ℤ ζ)).natDegree) (hf := le_rfl) (hg := le_rfl) (H := Or.inl eval_norm_ratio_positive_power.ne')
    have hO := congrArg (fun F => (F.map (Int.castRingHom O)).eval (⟨ζ, h_nhds⟩ : O)) hpq
    simp only [Polynomial.map_add, Polynomial.map_mul, eval_add, eval_mul, Polynomial.map_C, eval_C] at hO
    rw [h_good_chart, zero_mul, zero_add, ← derivative_map, hw] at hO
    have hD : (((minpoly ℤ ζ).resultant (derivative (minpoly ℤ ζ)) : ℤ) : ℂ) =
        (ζ - σ ζ) * ((w * (q.map (Int.castRingHom O)).eval ⟨ζ, h_nhds⟩ : O) : ℂ) := by
      have h1 := congrArg Subtype.val hO
      have e2 : ((((minpoly ℤ ζ).resultant (derivative (minpoly ℤ ζ)) : ℤ) : O) : ℂ) =
          (((minpoly ℤ ζ).resultant (derivative (minpoly ℤ ζ)) : ℤ) : ℂ) := by simp
      rw [eq_intCast, e2] at h1
      rw [← h1]
      exact congrArg Subtype.val (mul_assoc _ _ _)
    have digit_expansion_pair : O.valuation (((minpoly ℤ ζ).resultant (derivative (minpoly ℤ ζ)) : ℤ) : ℂ) < 1 := by
      rw [hD, map_mul]
      refine lt_of_le_of_lt (mul_le_of_le_one_right' (O.valuation_le_one _)) ?_
      rw [Valuation.map_sub_swap]; exact hlt
    have vA : O.valuation ((((minpoly ℤ ζ).resultant (derivative (minpoly ℤ ζ))).natAbs : ℕ) : ℂ) =
        O.valuation (((minpoly ℤ ζ).resultant (derivative (minpoly ℤ ζ)) : ℤ) : ℂ) := by
      have e : ((((minpoly ℤ ζ).resultant (derivative (minpoly ℤ ζ))).natAbs : ℕ) : ℂ) =
          ((|(minpoly ℤ ζ).resultant (derivative (minpoly ℤ ζ))| : ℤ) : ℂ) := by
        rw [← Int.natCast_natAbs, Int.cast_natCast]
      rw [e]
      rcases abs_choice ((minpoly ℤ ζ).resultant (derivative (minpoly ℤ ζ))) with h | h
      · rw [h]
      · rw [h, Int.cast_neg, Valuation.map_neg]
    have orbit_embedding : O.valuation (((((minpoly ℤ ζ).resultant (derivative (minpoly ℤ ζ))).natAbs * (R + 1) : ℕ)) : ℂ) < 1 := by
      rw [Nat.cast_mul, map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (natCast_mem O _))) (vA ▸ digit_expansion_pair)
    exact absurd boolean_component_weight (ne_of_lt orbit_embedding)
  ·
    intro k _
    obtain ⟨k', hk', a, b, c⟩ := almost_complex_lattice_automorphic.H.U.root_extension_degree_bound k (κ := Empty) (ι := Unit) (p := (minpoly ℤ ζ).map MvPolynomial.C)
      (gl_int_to_matrix_R.map _) (u := (Empty.elim : Empty → ℂ)) (fun i => i.elim) (a := fun _ => ζ) (fun _ => by
        rw [Polynomial.eval₂_map, RingHom.ext_int ((matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds.eval_ring_hom_transcendence_valuation_bounds_3 (Empty.elim : Empty → ℂ)).comp MvPolynomial.C) (algebraMap ℤ ℂ),
          ← aeval_def]
        exact minpoly.aeval ℤ ζ)
    rw [Fintype.card_unit, pow_one, natDegree_map_eq_of_injective (MvPolynomial.C_injective _ _)] at c
    refine ⟨k', hk', a, b (), c.trans (Nat.mul_le_mul_left _ ?_)⟩
    exact h_mu_property.trans ((Nat.le_succ R).trans (Nat.le_mul_of_pos_left (R + 1) cpos))

end fast_growing_bounds_algebraic.bounded_growth_height_transcendence.main_hypotheses_bundle_automorphic_transfer_framework_2
