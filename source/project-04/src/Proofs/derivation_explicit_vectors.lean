import Mathlib
import Proofs.weierstrass_curve_points
import Proofs.sl3_derivation_taylor_series

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false

namespace elliptic_torsion_conjecture.M.explicit_xi_derivations

open MvPolynomial elliptic_torsion_conjecture elliptic_torsion_conjecture.M Finset

section
variable (k : Type) [CommRing k]

theorem e_k_Xi_explicit (i : Fin 5) : e k (X i) = ![0, 0, x2 k ^ 2 - x3 k, 4 * (x2 k * x3 k - x4 k),
    6 * (x2 k * x4 k - x3 k ^ 2)] i := by
  fin_cases i <;> simp [e, pderiv_X, Pi.single_apply]

theorem h_k_Xi_explicit (i : Fin 5) : h k (X i) = ![0, 0, 2 * x2 k, 4 * x3 k, 6 * x4 k] i := by
  fin_cases i <;> simp [h, pderiv_X, Pi.single_apply]

theorem k_Xi_explicit (i : Fin 5) : d_dx2 k (X i) = ![0, 0, 1, 0, 0] i := by
  fin_cases i <;> simp [d_dx2, pderiv_X, Pi.single_apply]

theorem e_k_Xi_in_terms_of_X (i : Fin 5) : e k (X i) = ![0, 0, X 2 ^ 2 - X 3, 4 * (X 2 * X 3 - X 4),
    6 * (X 2 * X 4 - X 3 ^ 2)] i := by
  fin_cases i <;> simp [e, pderiv_X, x2, x3, x4]

theorem h_k_Xi_in_terms_of_X (i : Fin 5) : h k (X i) = ![0, 0, 2 * X 2, 4 * X 3, 6 * X 4] i := by
  fin_cases i <;> simp [h, pderiv_X, x2, x3, x4]

theorem k_Xi_in_terms_of_X (i : Fin 5) : d_dx2 k (X i) = ![0, 0, 1, 0, 0] i := by
  fin_cases i <;> simp [d_dx2, pderiv_X]

theorem D_k_Xi_explicit (i : Fin 5) : D k (X i) = ![1, -(2 * X 1 ^ 2 * (2 * X 0 - 1)),
    X 1 * (X 2 ^ 2 - X 3) + X 1 * X 0 * (X 0 - 1), X 1 * (4 * (X 2 * X 3 - X 4)),
    X 1 * (6 * (X 2 * X 4 - X 3 ^ 2))] i := by
  fin_cases i
  · exact D_var0_eq_one k
  · exact D_coeff_eq_neg k
  · exact D_x_eq_formula k
  · exact D_y_eq_formula k
  · exact D_z_eq_formula k

theorem derivation_nat_zero (δ : Derivation k (mv_poly_fin5 k) (mv_poly_fin5 k)) (n : ℕ) [n.AtLeastTwo] :
    δ (OfNat.ofNat n : mv_poly_fin5 k) = 0 := by
  rw [← Nat.cast_ofNat (R := mv_poly_fin5 k)]
  exact δ.map_natCast _

theorem degree_bound_by_discriminant (δ : Derivation k (mv_poly_fin5 k) (mv_poly_fin5 k)) : δ 2 = 0 := derivation_nat_zero k δ 2
theorem two_le_W3_two_pow_2 (δ : Derivation k (mv_poly_fin5 k) (mv_poly_fin5 k)) : δ 4 = 0 := derivation_nat_zero k δ 4
theorem derivation_six_is_zero (δ : Derivation k (mv_poly_fin5 k) (mv_poly_fin5 k)) : δ 6 = 0 := derivation_nat_zero k δ 6

end

noncomputable def Nat_index_type (i : ℕ) : Matrix (Fin 3) (Fin 3) (mv_poly_fin5 ℚ) := (sl3_matrix_instance ℚ).map ((D ℚ)^[i])

theorem derivation_matrix_product_rule_explicit_xi_derivations (P Q : Matrix (Fin 3) (Fin 3) (mv_poly_fin5 ℚ)) :
    (P * Q).map (D ℚ) = P.map (D ℚ) * Q + P * Q.map (D ℚ) := by
  refine Matrix.ext fun m k => ?_
  simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply, map_sum, Derivation.leibniz,
    smul_eq_mul]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem derivation_matrix_sum (s : Finset (ℕ × ℕ)) (F : ℕ × ℕ → Matrix (Fin 3) (Fin 3) (mv_poly_fin5 ℚ)) :
    (∑ x ∈ s, F x).map (D ℚ) = ∑ x ∈ s, (F x).map (D ℚ) := by
  refine Matrix.ext fun m k => ?_
  simp [Matrix.sum_apply, map_sum]

theorem derivation_matrix_scalar_mul (c : ℕ) (P : Matrix (Fin 3) (Fin 3) (mv_poly_fin5 ℚ)) :
    (c • P).map (D ℚ) = c • P.map (D ℚ) := by
  refine Matrix.ext fun m k => ?_
  simp only [Matrix.map_apply, Matrix.smul_apply, map_nsmul]

theorem iterated_derivative_matrix_succ (i : ℕ) : (Nat_index_type i).map (D ℚ) = Nat_index_type (i + 1) := by
  refine Matrix.ext fun m k => ?_
  simp only [Nat_index_type, Matrix.map_apply, Function.iterate_succ_apply']

theorem matrix_power_recurrence (n : ℕ) :
    iterated_matrix_recurrence (n + 1) = ∑ nat_log_eval ∈ antidiagonal n, n.choose nat_log_eval.1 • (Nat_index_type nat_log_eval.1 * iterated_matrix_recurrence nat_log_eval.2) := by
  induction n with
  | zero =>
    refine Matrix.ext fun m k => ?_
    simp [iterated_matrix_recurrence, Nat_index_type, Matrix.one_apply, apply_ite (D ℚ)]
  | succ n ih =>
    rw [sum_antidiagonal_choose_succ_nsmul (fun i j => Nat_index_type i * iterated_matrix_recurrence j) n]
    show (iterated_matrix_recurrence (n + 1)).map (D ℚ) + iterated_matrix_recurrence (n + 1) * sl3_matrix_instance ℚ = _
    rw [ih, derivation_matrix_sum, Finset.sum_mul]
    simp only [derivation_matrix_scalar_mul, derivation_matrix_product_rule_explicit_xi_derivations, iterated_derivative_matrix_succ, smul_mul_assoc, iterated_matrix_recurrence]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun nat_log_eval hij => ?_
    rw [← n.choose_symm_of_eq_add (mem_antidiagonal.1 hij).symm]
    simp only [mul_add, smul_add, Matrix.mul_assoc]
    abel

theorem binomial_factorial_identity_explicit_xi_derivations (i j : ℕ) : ((i + j).factorial : ℚ)⁻¹ * ((i + j).choose i : ℚ) =
    (i.factorial : ℚ)⁻¹ * (j.factorial : ℚ)⁻¹ := by
  have h0 := Nat.add_choose_mul_factorial_mul_factorial i j
  rw [← Nat.choose_symm_add] at h0
  have h := congrArg (fun t : ℕ => (t : ℚ)) h0
  push_cast at h
  have hi : (i.factorial : ℚ) ≠ 0 := by positivity
  have hj : (j.factorial : ℚ) ≠ 0 := by positivity
  have hc : ((i + j).choose i : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_right i j)).ne'
  rw [← h]
  field_simp

theorem term (i j : ℕ) (x y : mv_poly_fin5 ℚ) :
    ((i + j).factorial : ℚ)⁻¹ • ((i + j).choose i • (x * y)) =
      ((i.factorial : ℚ)⁻¹ • x) * ((j.factorial : ℚ)⁻¹ • y) := by
  rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, smul_mul_smul_comm, binomial_factorial_identity_explicit_xi_derivations]

theorem factorial_succ_simplify (n : ℕ) (z : mv_poly_fin5 ℚ) :
    (((n + 1).factorial : ℚ)⁻¹ • z) * ((n : mv_poly_fin5 ℚ) + 1) = ((n.factorial : ℚ)⁻¹) • z := by
  rw [show ((n : mv_poly_fin5 ℚ) + 1) = algebraMap ℚ (mv_poly_fin5 ℚ) (n + 1) by simp, mul_comm,
    ← Algebra.smul_def, smul_smul]
  congr 1
  rw [Nat.factorial_succ]
  push_cast
  have hf : (n.factorial : ℚ) ≠ 0 := by positivity
  have hn : ((n : ℚ) + 1) ≠ 0 := by positivity
  field_simp

theorem derivation_of_V_operator (k : Fin 3) (x : mv_poly_fin5 ℚ) :
    V ℚ k (D ℚ x) = D ℚ (V ℚ k x) + ∑ p : Fin 3, sl3_matrix_instance ℚ p k * V ℚ p x := by
  have ha : D ℚ (e ℚ x) - e ℚ (D ℚ x) = discriminant_coeff ℚ * h ℚ x := by
    have key : ⁅D ℚ, e ℚ⁆ = discriminant_coeff ℚ • h ℚ := by
      apply MvPolynomial.derivation_ext
      intro i
      rw [Derivation.commutator_apply]
      fin_cases i <;>
        simp [e_k_Xi_in_terms_of_X, h_k_Xi_in_terms_of_X, k_Xi_in_terms_of_X, D_k_Xi_explicit, degree_bound_by_discriminant, two_le_W3_two_pow_2, derivation_six_is_zero, discriminant_coeff, x1_2, x0_2, Derivation.leibniz,
          Derivation.leibniz_pow] <;> ring
    have := congrArg (fun δ => δ x) key
    simpa [Derivation.commutator_apply] using this
  have hb : D ℚ (h ℚ x) - h ℚ (D ℚ x) = -2 * x1_2 ℚ * e ℚ x + 2 * discriminant_coeff ℚ * d_dx2 ℚ x := by
    have key : ⁅D ℚ, h ℚ⁆ = (-2 * x1_2 ℚ) • e ℚ + (2 * discriminant_coeff ℚ) • d_dx2 ℚ := by
      apply MvPolynomial.derivation_ext
      intro i
      rw [Derivation.commutator_apply]
      fin_cases i <;>
        simp [e_k_Xi_in_terms_of_X, h_k_Xi_in_terms_of_X, k_Xi_in_terms_of_X, D_k_Xi_explicit, degree_bound_by_discriminant, two_le_W3_two_pow_2, derivation_six_is_zero, discriminant_coeff, x1_2, x0_2, Derivation.leibniz,
          Derivation.leibniz_pow] <;> ring
    have := congrArg (fun δ => δ x) key
    simpa [Derivation.commutator_apply] using this
  have hc : D ℚ (d_dx2 ℚ x) - d_dx2 ℚ (D ℚ x) = -(x1_2 ℚ * h ℚ x) := by
    have key : ⁅D ℚ, d_dx2 ℚ⁆ = (-(x1_2 ℚ)) • h ℚ := by
      apply MvPolynomial.derivation_ext
      intro i
      rw [Derivation.commutator_apply]
      fin_cases i <;>
        simp [e_k_Xi_in_terms_of_X, h_k_Xi_in_terms_of_X, k_Xi_in_terms_of_X, D_k_Xi_explicit, degree_bound_by_discriminant, two_le_W3_two_pow_2, derivation_six_is_zero, discriminant_coeff, x1_2, x0_2, Derivation.leibniz,
          Derivation.leibniz_pow] <;> ring
    have := congrArg (fun δ => δ x) key
    simpa [Derivation.commutator_apply] using this
  fin_cases k <;> simp [V, sl3_matrix_instance, sl3_matrix_from_parameters, Fin.sum_univ_three]
  · linear_combination -ha
  · linear_combination -hb
  · linear_combination -hc

theorem V_of_iterated_derivative_expansion (b : mv_poly_fin5 ℚ) (n : ℕ) : ∀ k : Fin 3, V ℚ k ((D ℚ)^[n] b) =
    ∑ m : Fin 3, ∑ nat_log_eval ∈ antidiagonal n,
      n.choose nat_log_eval.1 • (iterated_matrix_recurrence nat_log_eval.1 m k * (D ℚ)^[nat_log_eval.2] (V ℚ m b)) := by
  induction n with
  | zero =>
    intro k
    simp [iterated_matrix_recurrence, Matrix.one_apply]
  | succ n ih =>
    intro k
    have hp : ∀ m : Fin 3, ∑ nat_log_eval ∈ antidiagonal (n + 1),
        (n + 1).choose nat_log_eval.1 • (iterated_matrix_recurrence nat_log_eval.1 m k * (D ℚ)^[nat_log_eval.2] (V ℚ m b)) =
        ∑ nat_log_eval ∈ antidiagonal n, n.choose nat_log_eval.1 • (iterated_matrix_recurrence nat_log_eval.1 m k * (D ℚ)^[nat_log_eval.2 + 1] (V ℚ m b)) +
        ∑ nat_log_eval ∈ antidiagonal n, n.choose nat_log_eval.2 • (iterated_matrix_recurrence (nat_log_eval.1 + 1) m k * (D ℚ)^[nat_log_eval.2] (V ℚ m b)) :=
      fun m => sum_antidiagonal_choose_succ_nsmul
        (fun i j => iterated_matrix_recurrence i m k * (D ℚ)^[j] (V ℚ m b)) n
    rw [Finset.sum_congr rfl fun m _ => hp m, Function.iterate_succ_apply', derivation_of_V_operator, ih]
    simp only [ih, Fin.sum_univ_three, map_add, map_sum, map_nsmul, Derivation.leibniz,
      smul_eq_mul, Finset.mul_sum, mul_add, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun nat_log_eval hij => ?_
    rw [← n.choose_symm_of_eq_add (mem_antidiagonal.1 hij).symm]
    simp only [iterated_matrix_recurrence, Matrix.add_apply, Matrix.map_apply, Matrix.mul_apply, Fin.sum_univ_three,
      Function.iterate_succ_apply', nsmul_eq_mul]
    ring

end elliptic_torsion_conjecture.M.explicit_xi_derivations

namespace elliptic_torsion_conjecture.M

open MvPolynomial elliptic_torsion_conjecture Finset elliptic_torsion_conjecture.M.explicit_xi_derivations

theorem periodicity_of_lattice_functions_matrix_derivation_solution : commutator_relation_e_d := by
  intro k _ b
  have key : ⁅D k, e k⁆ = discriminant_coeff k • h k := by
    apply MvPolynomial.derivation_ext
    intro i
    rw [Derivation.commutator_apply]
    fin_cases i <;>
      simp [e_k_Xi_in_terms_of_X, h_k_Xi_in_terms_of_X, k_Xi_in_terms_of_X, D_k_Xi_explicit, degree_bound_by_discriminant, two_le_W3_two_pow_2, derivation_six_is_zero, discriminant_coeff, x1_2, x0_2, Derivation.leibniz,
        Derivation.leibniz_pow] <;> ring
  have := congrArg (fun δ => δ b) key
  simpa [Derivation.commutator_apply] using this

theorem proportional_forms_under_galois_action_matrix_derivation_solution : commutator_relation_h_d := by
  intro k _ b
  have key : ⁅D k, h k⁆ = (-2 * x1_2 k) • e k + (2 * discriminant_coeff k) • d_dx2 k := by
    apply MvPolynomial.derivation_ext
    intro i
    rw [Derivation.commutator_apply]
    fin_cases i <;>
      simp [e_k_Xi_in_terms_of_X, h_k_Xi_in_terms_of_X, k_Xi_in_terms_of_X, D_k_Xi_explicit, degree_bound_by_discriminant, two_le_W3_two_pow_2, derivation_six_is_zero, discriminant_coeff, x1_2, x0_2, Derivation.leibniz,
        Derivation.leibniz_pow] <;> ring
  have := congrArg (fun δ => δ b) key
  simpa [Derivation.commutator_apply] using this

theorem nondegenerate_rational_matrix_existence_matrix_derivation_solution : commutator_relation_f_d := by
  intro k _ b
  have key : ⁅D k, d_dx2 k⁆ = (-(x1_2 k)) • h k := by
    apply MvPolynomial.derivation_ext
    intro i
    rw [Derivation.commutator_apply]
    fin_cases i <;>
      simp [e_k_Xi_in_terms_of_X, h_k_Xi_in_terms_of_X, k_Xi_in_terms_of_X, D_k_Xi_explicit, degree_bound_by_discriminant, two_le_W3_two_pow_2, derivation_six_is_zero, discriminant_coeff, x1_2, x0_2, Derivation.leibniz,
        Derivation.leibniz_pow] <;> ring
  have := congrArg (fun δ => δ b) key
  simpa [Derivation.commutator_apply] using this

theorem equivariant_matrix_construction_matrix_derivation_solution : matrix_det_equals_24_times_scalar := by
  intro k _
  simp only [derivation_matrix_on_polynomials, V, variable_index_map_matrix_derivation_solution, Matrix.det_fin_three, Matrix.of_apply]
  simp [e_k_Xi_explicit, h_k_Xi_explicit, k_Xi_explicit, poly_g]
  ring

theorem determinant_nonvanishing_and_group_action_proof : derivation_action_on_special_element := by
  intro k _
  have hl := D_var0_eq_one k
  have ha := D_coeff_eq_neg k
  simp only [poly_f, map_sub, Derivation.leibniz, smul_eq_mul, hl, ha]
  have h2 : D k (2 : mv_poly_fin5 k) = 0 := by
    have := (D k).map_natCast 2
    simpa using this
  have h1 : D k (1 : mv_poly_fin5 k) = 0 := (D k).map_one_eq_zero
  rw [h2, h1]
  ring

theorem power_series_derivative_decomposition_proof : power_series_derivative_decomposition := by
  unfold power_series_derivative_decomposition
  refine Matrix.ext fun m k => PowerSeries.ext fun j => ?_
  simp only [Matrix.map_apply, Matrix.add_apply, Matrix.mul_apply, pairing_with_nu_definition, Matrix.of_apply, apply_derivation_to_power_series,
    PowerSeries.coeff_derivative, PowerSeries.coeff_mk, map_add, map_sum,
    PowerSeries.coeff_mul_C, iterated_matrix_recurrence]
  rw [factorial_succ_simplify]
  simp only [Derivation.map_smul, Matrix.add_apply, Matrix.map_apply, Matrix.mul_apply, smul_add,
    Finset.smul_sum, smul_mul_assoc]

theorem power_series_derivative_scalar_multiple_proof : power_series_derivative_scalar_multiple := by
  unfold power_series_derivative_scalar_multiple
  refine Matrix.ext fun m k => PowerSeries.ext fun n => ?_
  rw [Matrix.map_apply, PowerSeries.coeff_derivative, Matrix.mul_apply, map_sum]
  simp only [pairing_with_nu_definition, Matrix.of_apply, PowerSeries.coeff_mk, PowerSeries.coeff_mul, taylor_series_of_element,
    Matrix.map_apply]
  rw [factorial_succ_simplify, matrix_power_recurrence]
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.mul_apply, Finset.smul_sum, Nat_index_type,
    Matrix.map_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun nat_log_eval hij => ?_
  obtain ⟨i, j⟩ := nat_log_eval
  have hn : i + j = n := mem_antidiagonal.1 hij
  subst hn
  exact term i j _ _

theorem derivation_commutes_with_matrix_action_proof : derivation_commutes_with_matrix_action := by
  intro k b
  refine PowerSeries.ext fun n => ?_
  simp only [apply_derivation_to_power_series, taylor_series_of_element, PowerSeries.coeff_mk, map_sum, PowerSeries.coeff_mul, pairing_with_nu_definition,
    Matrix.of_apply, Derivation.map_smul]
  rw [V_of_iterated_derivative_expansion b n k]
  simp only [Finset.smul_sum]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun nat_log_eval hij => ?_
  obtain ⟨i, j⟩ := nat_log_eval
  have hn : i + j = n := mem_antidiagonal.1 hij
  subst hn
  exact term i j _ _

theorem power_series_coefficients_of_entry_proof : power_series_coefficients_of_entry := by
  refine ⟨?_, ?_, ?_⟩
  · simp [pairing_with_nu_definition, iterated_matrix_recurrence]
  · simp [pairing_with_nu_definition, iterated_matrix_recurrence, sl3_matrix_instance, sl3_matrix_from_parameters]
  · simp [pairing_with_nu_definition, iterated_matrix_recurrence, sl3_matrix_instance, sl3_matrix_from_parameters, Matrix.mul_apply, Fin.sum_univ_three]
    rw [MvPolynomial.smul_eq_C_mul]
    have : (C (2⁻¹ : ℚ) : mv_poly_fin5 ℚ) * 2 = 1 := by
      rw [show (2 : mv_poly_fin5 ℚ) = C 2 from (map_ofNat C 2).symm, ← C_mul]; norm_num
    linear_combination (x1_2 ℚ ^ 2) * this

theorem make_polynomial_system_proof : exp_half_product :=
  ⟨periodicity_of_lattice_functions_matrix_derivation_solution, proportional_forms_under_galois_action_matrix_derivation_solution, nondegenerate_rational_matrix_existence_matrix_derivation_solution, equivariant_matrix_construction_matrix_derivation_solution, determinant_nonvanishing_and_group_action_proof, power_series_derivative_decomposition_proof, power_series_derivative_scalar_multiple_proof, derivation_commutes_with_matrix_action_proof,
    power_series_coefficients_of_entry_proof⟩

end elliptic_torsion_conjecture.M
