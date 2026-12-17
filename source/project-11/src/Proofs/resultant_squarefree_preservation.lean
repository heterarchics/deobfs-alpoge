import Proofs.finsupp_homogeneous_coeff

noncomputable section
namespace multivariate_polynomial_homogeneous.liouville_witt_cardinality
open bounded_height_framework bounded_height_framework.diophantine_approximation_bounds_2
namespace height_bound_framework
open Polynomial

theorem fin_succ_equiv_commutes_with_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (f : MvPolynomial (Fin 2) R) :
    MvPolynomial.finSuccEquiv S 1 (MvPolynomial.map φ f) =
      (MvPolynomial.finSuccEquiv R 1 f).map (MvPolynomial.map φ) := by
  ext i d
  simp only [MvPolynomial.finSuccEquiv_coeff_coeff, Polynomial.coeff_map, MvPolynomial.coeff_map]

theorem ring_equiv_preserves_squarefree {A B : Type*} [CommRing A] [CommRing B] (e : A ≃+* B) {x : A}
    (hx : Squarefree x) : Squarefree (e x) := by
  intro y hy
  have h1 : e.symm y * e.symm y ∣ x := by
    have := map_dvd e.symm hy
    simpa only [map_mul, RingEquiv.symm_apply_apply] using this
  have h2 := (hx _ h1).map e
  simpa using h2

theorem resultant_nonzero_under_evaluation {d : ℕ} {F : MvPolynomial (Fin 2) ℤ} (hF : F.IsHomogeneous d)
    (hsq : Squarefree (MvPolynomial.map (Int.castRingHom ℚ) F)) (ha : eval_two_var F 1 0 ≠ 0) :
    resultant (MvPolynomial.finSuccEquiv ℤ 1 F) (derivative (MvPolynomial.finSuccEquiv ℤ 1 F)) d
        (d - 1) ≠ 0 := by
  have hQ : MvPolynomial.finSuccEquiv ℚ 1 (MvPolynomial.map (Int.castRingHom ℚ) F) =
      (MvPolynomial.finSuccEquiv ℤ 1 F).map (MvPolynomial.map (Int.castRingHom ℚ)) :=
          fin_succ_equiv_commutes_with_map _ F
  have h_squarefree : Squarefree
      ((MvPolynomial.finSuccEquiv ℤ 1 F).map (MvPolynomial.map (Int.castRingHom ℚ))) := by
    rw [← hQ]; exact ring_equiv_preserves_squarefree (MvPolynomial.finSuccEquiv ℚ 1).toRingEquiv hsq
  have hlead :
      ((MvPolynomial.finSuccEquiv ℤ 1 F).map (MvPolynomial.map (Int.castRingHom ℚ))).coeff d =
      MvPolynomial.C ((eval_two_var F 1 0 : ℤ) : ℚ) := by
    rw [coeff_map, fin_succ_equiv_coeff_of_homogeneous hF, coeff_eq_homogeneous_coeff hF, MvPolynomial.map_C]
    rfl
  have total_coeff_degree :
      ((MvPolynomial.finSuccEquiv ℤ 1 F).map
      (MvPolynomial.map (Int.castRingHom ℚ))).natDegree ≤ d :=
    natDegree_le_iff_coeff_eq_zero.mpr fun k hk
        => by rw [coeff_map, homogeneous_poly_high_coeff_zero hF hk, map_zero]
  have h_lead_ne_zero : ((MvPolynomial.finSuccEquiv ℤ 1 F).map (MvPolynomial.map (Int.castRingHom ℚ))).coeff
      d ≠ 0 := by
    rw [hlead, Ne, map_eq_zero_iff _ (MvPolynomial.C_injective _ _)]
    exact_mod_cast ha
  have const_in_ideal :
      ((MvPolynomial.finSuccEquiv ℤ 1 F).map
      (MvPolynomial.map (Int.castRingHom ℚ))).natDegree = d :=
    le_antisymm total_coeff_degree (le_natDegree_of_ne_zero h_lead_ne_zero)
  have derivative_map_eq : (derivative ((MvPolynomial.finSuccEquiv ℤ 1 F).map
      (MvPolynomial.map (Int.castRingHom ℚ)))).natDegree = d - 1 := by
    rw [derivative_nat_degree, const_in_ideal]
  intro h0
  apply resultant_nonzero_coprime_resultant_weighted_homogeneity (fun h => h_lead_ne_zero (by rw [h, coeff_zero]))
    (squarefree_no_common_prime_factor_with_derivative _ h_squarefree)
  have := congrArg (MvPolynomial.map (Int.castRingHom ℚ)) h0
  rw [map_zero, ← resultant_map_map, ← derivative_map, ← derivative_map_eq, ← const_in_ideal] at this
  exact this

theorem int_cast_nonzero_mod_prime (p : ℕ) [Fact p.Prime] {c : ℤ} (hc : ¬ (p : ℤ) ∣ c) :
    Int.castRingHom (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) c ≠ 0 := by
  have : CharP (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)).injective p
  rw [eq_intCast, Ne, CharP.intCast_eq_zero_iff (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) p]
  exact hc

theorem squarefree_preserved_under_ring_map_via_resultant {K : Type*} [Field K] (ψ : ℤ →+* K) {d : ℕ} {F : MvPolynomial (Fin 2) ℤ}
    {P : (MvPolynomial (Fin 1) ℤ)[X]} (hP : MvPolynomial.finSuccEquiv ℤ 1 F = P) (hd : 1 ≤ d)
    (total_coeff_degree : ∀ k, d < k → P.coeff k = 0) (hlead : P.coeff d = MvPolynomial.C (eval_two_var F 1 0))
    (ha : ψ (eval_two_var F 1 0) ≠ 0) (hr : MvPolynomial.map ψ (resultant P (derivative P) d (d - 1)) ≠ 0) :
    Squarefree (MvPolynomial.map ψ F) := by
  have h_adjoin_le_q : MvPolynomial.finSuccEquiv K 1 (MvPolynomial.map ψ F) = P.map (MvPolynomial.map ψ) := by
    rw [fin_succ_equiv_commutes_with_map, hP]
  have hres : MvPolynomial.map ψ (resultant P (derivative P) d (d - 1)) =
      resultant (P.map (MvPolynomial.map ψ)) (derivative (P.map (MvPolynomial.map ψ))) d
          (d - 1) := by
    rw [derivative_map, resultant_map_map]
  have hq_exists : (P.map (MvPolynomial.map ψ)).coeff d = MvPolynomial.C (ψ (eval_two_var F 1 0)) := by
    rw [coeff_map, hlead, MvPolynomial.map_C]
  have h_aeval_bound : (P.map (MvPolynomial.map ψ)).natDegree ≤ d :=
    natDegree_le_iff_coeff_eq_zero.mpr fun k hk => by rw [coeff_map, total_coeff_degree k hk, map_zero]
  generalize P.map (MvPolynomial.map ψ) = Q at h_adjoin_le_q hres hq_exists h_aeval_bound
  have deriv_nat_deg_le : (derivative Q).natDegree ≤ d - 1 :=
    (natDegree_derivative_le Q).trans (Nat.sub_le_sub_right h_aeval_bound 1)
  obtain ⟨A, B, -, -, hAB⟩ := exists_mul_add_mul_eq_C_resultant Q (derivative Q) h_aeval_bound deriv_nat_deg_le
    (Or.inl (by omega))
  have hr' : resultant Q (derivative Q) d (d - 1) ≠ 0 := hres ▸ hr
  intro x hx
  have h_tendsto_sum : MvPolynomial.finSuccEquiv K 1 x * MvPolynomial.finSuccEquiv K 1 x ∣ Q := by
    have hx' := map_dvd (MvPolynomial.finSuccEquiv K 1) hx
    rw [map_mul] at hx'
    rw [← h_adjoin_le_q]
    exact hx'
  obtain ⟨h, hh⟩ := h_tendsto_sum
  have h1 : MvPolynomial.finSuccEquiv K 1 x ∣ Q :=
      ⟨MvPolynomial.finSuccEquiv K 1 x * h, by rw [hh]; ring⟩
  have h2 : MvPolynomial.finSuccEquiv K 1 x ∣ derivative Q :=
    ⟨2 * derivative (MvPolynomial.finSuccEquiv K 1 x) * h + MvPolynomial.finSuccEquiv K 1 x
        * derivative h,
      by rw [hh, derivative_mul, derivative_mul]; ring⟩
  have h3 : MvPolynomial.finSuccEquiv K 1 x ∣ Polynomial.C
      (resultant Q (derivative Q) d (d - 1)) := by
    rw [← hAB]; exact dvd_add (dvd_mul_of_dvd_left h1 _) (dvd_mul_of_dvd_left h2 _)
  have h4 : (MvPolynomial.finSuccEquiv K 1 x).natDegree = 0 := by
    have := natDegree_le_of_dvd h3 (Polynomial.C_ne_zero.mpr hr')
    rwa [natDegree_C, Nat.le_zero] at this
  have h5 := eq_C_of_natDegree_eq_zero h4
  have reduction_coordinate_height_dichotomy : (MvPolynomial.finSuccEquiv K 1 x).coeff 0 ∣ MvPolynomial.C (ψ (eval_two_var F 1 0)) := by
    rw [← hq_exists]
    have h_coeff_eq_3 : Polynomial.C ((MvPolynomial.finSuccEquiv K 1 x).coeff 0) ∣ Q :=
        by rw [← h5]; exact h1
    exact (Polynomial.C_dvd_iff_dvd_coeff _ _).mp h_coeff_eq_3 d
  have h7 : IsUnit ((MvPolynomial.finSuccEquiv K 1 x).coeff 0) :=
    isUnit_of_dvd_unit reduction_coordinate_height_dichotomy ((Ne.isUnit ha).map MvPolynomial.C)
  have z_sub_x_ne_zero : IsUnit (MvPolynomial.finSuccEquiv K 1 x) := by rw [h5]; exact h7.map Polynomial.C
  have h_sub_ne_zero := z_sub_x_ne_zero.map (MvPolynomial.finSuccEquiv K 1).symm
  simpa using h_sub_ne_zero

theorem resultant_eq_sylvester_det {R : Type*} [CommRing R] (f g : R[X]) (m n : ℕ) :
    resultant f g m n = (sylvester f g m n).det := rfl

theorem resultant_weighted_homogeneous_univariate {R : Type*} [CommRing R] {D : ℤ} {P : (MvPolynomial (Fin 1) R)[X]}
    (hP : ∀ k : ℕ, (P.coeff k).IsWeightedHomogeneous (fun _ : Fin 1 => (1 : ℤ)) (D - k)) (m n : ℕ) :
    ∃ m0, MvPolynomial.eval (fun _ => (1 : R)) (resultant P (derivative P) m n) =
        (resultant P (derivative P) m n).coeff m0 ∧
      ∀ m', (resultant P (derivative P) m n).coeff m' ≠ 0 → m' = m0 := by
  have hW := det_weighted_homogeneous_matrix (sylvester P (derivative P) m n) (fun _ => (1 : ℤ)) _
    (sylvester_weighted_homogeneity m n hP (derivative_preserves_weighted_homogeneity_resultant_coefficient_bounds hP))
  rw [← resultant_eq_sylvester_det] at hW
  exact eval_one_weighted_homogeneous_univariate _ _ hW

theorem coeff_abs_le_max_coeff (F : MvPolynomial (Fin 2) ℤ)
    (μ : Fin 2 →₀ ℕ) : |(F.coeff μ : ℝ)| ≤ poly_coefficient_norm F := by
  by_cases h : μ ∈ F.support
  · exact Finset.single_le_sum (f := fun m => |(F.coeff m : ℝ)|) (fun m _ => abs_nonneg _) h
  · rw [MvPolynomial.mem_support_iff, not_not] at h
    rw [h, Int.cast_zero, abs_zero]
    unfold poly_coefficient_norm
    exact Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem sylvester_entry_bound_resultant_weighted_homogeneity (f g : ℤ[X]) (m n : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ k, |(f.coeff k : ℝ)| ≤ B)
    (hg : ∀ k, |(g.coeff k : ℝ)| ≤ B) (i j : Fin (m + n)) : |((sylvester f g m n i j : ℤ) : ℝ)| ≤
        B := by
  induction j using Fin.addCases <;>
    simp only [sylvester, Matrix.of_apply, Fin.addCases_left, Fin.addCases_right] <;> split_ifs <;>
    first | exact hf _ | exact hg _ | simpa using hB

theorem resultant_bound_by_factorial_times_height (f g : ℤ[X]) (m n : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ k, |(f.coeff k : ℝ)| ≤ B)
    (hg : ∀ k, |(g.coeff k : ℝ)| ≤ B) :
    |((resultant f g m n : ℤ) : ℝ)| ≤ ((m + n).factorial : ℝ) * B ^ (m + n) := by
  have h := Matrix.det_le (abv := AbsoluteValue.abs)
    (A := (Int.castRingHom ℝ).mapMatrix (sylvester f g m n)) (x := B)
    (fun i j => by simpa using sylvester_entry_bound_resultant_weighted_homogeneity f g m n hB hf hg i j)
  rw [← RingHom.map_det] at h
  simpa [resultant] using h

theorem log_product_upper_bound_resultant_coefficient_bounds {d N : ℕ} {A integral_valuation_lift L : ℝ} (hd : 1 ≤ d) (hN : N ≤ 2 * d) (hA1 : 1 ≤ A) (a_jl_decomposition : A ≤ L)
    (spectrum_map_comp : 1 ≤ integral_valuation_lift) (hC : integral_valuation_lift ≤ (N.factorial : ℝ) * ((d : ℝ) * L) ^ N) :
    Real.log (A * integral_valuation_lift) ≤ (2 * (d : ℝ)) ^ 3 * (1 + Real.log L) := by
  have complexification_tensor_lift : 1 ≤ L := hA1.trans a_jl_decomposition
  have moller_column_decomposition : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have term_ebckvh : (N : ℝ) ≤ 2 * d := by exact_mod_cast hN
  have h_log_discr : 0 ≤ Real.log L := Real.log_nonneg complexification_tensor_lift
  have log_le_id_2 : Real.log d ≤ d := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have h_log_nonneg_16 : 0 ≤ Real.log d := Real.log_nonneg moller_column_decomposition
  have hfac : Real.log (N.factorial : ℝ) ≤ N * (2 * d) := by
    rcases Nat.eq_zero_or_pos N with h0 | hpos
    · simp [h0]
    · have h_pos_n : (0 : ℝ) < N := by exact_mod_cast hpos
      have h1 : (N.factorial : ℝ) ≤ (N  : ℝ) ^ N := by exact_mod_cast Nat.factorial_le_pow N
      have h2 : Real.log (N.factorial   : ℝ) ≤ N * Real.log N := by
        rw [← Real.log_pow]; exact Real.log_le_log (by positivity) h1
      have h3 : Real.log N ≤ 2 * d :=   (Real.log_le_sub_one_of_pos h_pos_n).trans (by linarith)
      exact h2.trans (mul_le_mul_of_nonneg_left h3 h_pos_n.le)
  have pow_pow_pos : (0 : ℝ) < N.factorial := by exact_mod_cast Nat.factorial_pos N
  have l_pos : (0 : ℝ) < L := by linarith
  have moller_character_formula : (0 : ℝ) < d := by linarith
  have h_divisibility_2 : Real.log integral_valuation_lift ≤ Real.log (N.factorial : ℝ) + N * (Real.log d + Real.log L) := by
    have := Real.log_le_log (by linarith) hC
    rw [Real.log_mul pow_pow_pos.ne' (by positivity), Real.log_pow, Real.log_mul moller_character_formula.ne' l_pos.ne'] at this
    exact this
  have last_witness : Real.log A ≤ Real.log L := Real.log_le_log (by linarith) a_jl_decomposition
  rw [Real.log_mul (by linarith : (0 : ℝ) < A).ne' (by linarith : (0 : ℝ) < integral_valuation_lift).ne']
  have e1 : (N : ℝ) * (Real.log d + Real.log L) ≤ 2 * d * (d + Real.log L) :=
    mul_le_mul term_ebckvh (by linarith) (by positivity) (by positivity)
  have e2 : (N : ℝ) * (2 * d) ≤ 2 * d * (2 * d) := mul_le_mul_of_nonneg_right term_ebckvh (by positivity)
  have modular_difference_expression_derivative : (d : ℝ) ≤ d ^ 2 := by nlinarith
  have h_poly_expr : (d : ℝ) ^ 2 ≤ d ^ 3 := by nlinarith
  have term_hbqbup : 2 * (d : ℝ) + 1 ≤ 8 * d ^ 3 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right term_hbqbup h_log_discr]

theorem log_height_bound_for_resultant_coefficient {d : ℕ} {F : MvPolynomial (Fin 2) ℤ} {P : (MvPolynomial (Fin 1) ℤ)[X]}
    (hP : MvPolynomial.finSuccEquiv ℤ 1 F = P) (hd : 1 ≤ d) (hhom : F.IsHomogeneous d)
        (ha : eval_two_var F 1 0 ≠ 0)
    (m0 : Fin 1 →₀ ℕ)
    (homogeneous_form_eval_diophantine_approximation_main_2 : MvPolynomial.eval (fun _ => (1 : ℤ)) (resultant P (derivative P) d (d - 1)) =
      (resultant P (derivative P) d (d - 1)).coeff m0)
    (hc : (resultant P (derivative P) d (d - 1)).coeff m0 ≠ 0) :
    bounded_height_framework.negation_vector (eval_two_var F 1 0 * (resultant P (derivative P) d (d - 1)).coeff m0) ≤
      (2 * (d : ℝ)) ^ 3 * (1 + Real.log (poly_coefficient_norm F)) := by
  have sup_tangent_det_pos : ∀ k : ℕ, (P.coeff k).IsWeightedHomogeneous (fun _ : Fin 1 => (1 : ℤ))
      ((d : ℤ) - k) := by
    intro k; rw [← hP]; exact homogeneous_coeff_weighted_homogeneous hhom k
  generalize hf : P.map (MvPolynomial.eval fun _ : Fin 1 => (1 : ℤ)) = f
  have hcf : (resultant P (derivative P) d (d - 1)).coeff m0 = resultant f (derivative f) d
      (d - 1) := by
    rw [← homogeneous_form_eval_diophantine_approximation_main_2, ← hf, derivative_map, resultant_map_map]
  generalize (resultant P (derivative P) d (d - 1)).coeff m0 = c at hcf hc
  have l_pos : 0 ≤ poly_coefficient_norm F := by unfold poly_coefficient_norm; exact Finset.sum_nonneg fun _ _ => abs_nonneg _
  have moller_column_decomposition : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hfB : ∀ k, |((f.coeff k : ℤ) : ℝ)| ≤ poly_coefficient_norm F := by
    intro k
    obtain ⟨m, hm, -⟩ := eval_one_weighted_homogeneous_univariate (P.coeff k) _ (sup_tangent_det_pos k)
    rw [← hf, coeff_map, hm, ← hP, MvPolynomial.finSuccEquiv_coeff_coeff]
    exact coeff_abs_le_max_coeff F _
  have rational_in_zmultiples_implies_zero : ∀ k, d < k → f.coeff k = 0 := by
    intro k hk
    rw [← hf, coeff_map, ← hP, homogeneous_poly_high_coeff_zero hhom hk, map_zero]
  have h_coeff_bound_14 : ∀ k, |(((derivative f).coeff k : ℤ) : ℝ)| ≤ d * poly_coefficient_norm F := by
    intro k
    rw [coeff_derivative, Int.cast_mul, abs_mul]
    by_cases hk : k + 1 ≤ d
    · have hk' : |(((k : ℤ) + 1 : ℤ) : ℝ)| ≤ d := by
        push_cast
        rw [abs_of_nonneg (by positivity)]; exact_mod_cast hk
      calc _ ≤ poly_coefficient_norm F * d := mul_le_mul (hfB _) hk' (abs_nonneg _) l_pos
        _ = d * poly_coefficient_norm F := mul_comm _ _
    · rw [rational_in_zmultiples_implies_zero (k + 1) (by omega), Int.cast_zero, abs_zero, zero_mul]
      exact mul_nonneg (Nat.cast_nonneg _) l_pos
  have hres := resultant_bound_by_factorial_times_height f (derivative f) d (d - 1) (mul_nonneg (Nat.cast_nonneg _) l_pos)
    (fun k => (hfB k).trans (le_mul_of_one_le_left l_pos moller_column_decomposition)) h_coeff_bound_14
  rw [← hcf] at hres
  have hA1 : (1 : ℝ) ≤ |((eval_two_var F 1 0 : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs ha
  have a_jl_decomposition : |((eval_two_var F 1 0 : ℤ) : ℝ)| ≤ poly_coefficient_norm F := by rw [coeff_eq_homogeneous_coeff hhom]; exact coeff_abs_le_max_coeff F _
  have spectrum_map_comp : (1 : ℝ) ≤ |((c : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs hc
  unfold bounded_height_framework.negation_vector
  rw [Int.cast_mul, abs_mul, max_eq_right (one_le_mul_of_one_le_of_one_le hA1 spectrum_map_comp)]
  exact log_product_upper_bound_resultant_coefficient_bounds hd (by omega) hA1 a_jl_decomposition spectrum_map_comp hres

theorem squarefree_mod_p_via_resultant (p : ℕ) [Fact p.Prime] {d : ℕ} {F : MvPolynomial (Fin 2) ℤ}
    {P : (MvPolynomial (Fin 1) ℤ)[X]} (hP : MvPolynomial.finSuccEquiv ℤ 1 F = P) (hd : 1 ≤ d)
    (hhom : F.IsHomogeneous d) (m0 : Fin 1 →₀ ℕ) (hpa : ¬ (p : ℤ) ∣ eval_two_var F 1 0)
    (hpc : ¬ (p : ℤ) ∣ (resultant P (derivative P) d (d - 1)).coeff m0) :
    Squarefree (MvPolynomial.map (Int.castRingHom (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) F) := by
  refine squarefree_preserved_under_ring_map_via_resultant (K := entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (Int.castRingHom _) hP hd
    (fun k hk => by rw [← hP]; exact homogeneous_poly_high_coeff_zero hhom hk)
    (by rw [← hP, fin_succ_equiv_coeff_of_homogeneous hhom, coeff_eq_homogeneous_coeff hhom]) (int_cast_nonzero_mod_prime p hpa) ?_
  intro h
  apply int_cast_nonzero_mod_prime p hpc
  rw [← MvPolynomial.coeff_map, h]
  simp

end height_bound_framework

open Polynomial height_bound_framework in
theorem bounded_discriminant_conjecture_proved : bounded_discriminant_conjecture := by
  intro d F hd hF ha
  obtain ⟨hhom, hsq⟩ := hF
  obtain ⟨P, hP⟩ : ∃ P, MvPolynomial.finSuccEquiv ℤ 1 F = P := ⟨_, rfl⟩
  have sup_tangent_det_pos : ∀ k : ℕ, (P.coeff k).IsWeightedHomogeneous (fun _ : Fin 1 => (1 : ℤ))
      ((d : ℤ) - k) := by
    intro k; rw [← hP]; exact homogeneous_coeff_weighted_homogeneous hhom k
  have hr0 := height_bound_framework.resultant_nonzero_under_evaluation hhom hsq ha
  rw [hP] at hr0
  obtain ⟨m0, homogeneous_form_eval_diophantine_approximation_main_2, huniq⟩ := resultant_weighted_homogeneous_univariate sup_tangent_det_pos d (d - 1)
  have hc : (resultant P (derivative P) d (d - 1)).coeff m0 ≠ 0 := by
    obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.mp hr0
    rw [← huniq m hm]
    exact hm
  refine ⟨eval_two_var F 1 0 * (resultant P (derivative P) d (d - 1)).coeff m0, mul_ne_zero ha hc,
    log_height_bound_for_resultant_coefficient hP hd hhom ha m0 homogeneous_form_eval_diophantine_approximation_main_2 hc, ?_⟩
  intro p _ h_dvd_discr
  have hpa : ¬ (p : ℤ) ∣ eval_two_var F 1 0 := fun h => h_dvd_discr (dvd_mul_of_dvd_left h _)
  have hpc : ¬ (p : ℤ) ∣ (resultant P (derivative P) d (d - 1)).coeff m0 :=
    fun h => h_dvd_discr (dvd_mul_of_dvd_right h _)
  exact ⟨hpa, squarefree_mod_p_via_resultant p hP hd hhom m0 hpa hpc⟩

end multivariate_polynomial_homogeneous.liouville_witt_cardinality

end
