import Mathlib
import Proofs.ten_var_poly_valuation

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace elliptic_torsion_conjecture.X.polynomial_height_bounds

open MvPolynomial NumberField IsDedekindDomain elliptic_torsion_conjecture.G elliptic_torsion_conjecture.E

noncomputable section

variable {F : Type*} [Field F]

theorem aeval_basis_x_eq_y (y q : Fin 5 → F) (i : Fin 5) : aeval (append_five y q) (first_half_variable i) = y i := by
  simp [first_half_variable, append_five]

theorem aeval_basis_q_eq_q (y q : Fin 5 → F) (i : Fin 5) : aeval (append_five y q) (second_half_variable i) = q i := by
  simp only [second_half_variable, append_five, aeval_X]
  exact Fin.append_right y q i

theorem aeval_bind_one_preserved (y q : Fin 5 → F) (b : Y) : aeval (append_five y q) (bind₁ first_half_variable b) = aeval y b := by
  simp only [aeval_bind₁, aeval_basis_x_eq_y]

theorem aeval_alt_bind_preserved (y q : Fin 5 → F) (b : Y) : aeval (append_five y q) (bind_substitution b) = aeval y b :=
  aeval_bind_one_preserved y q b

theorem aeval_special_element (y q : Fin 5 → F) : aeval (append_five y q) discriminant_poly_second_half_variable = q 0 - y 0 := by
  simp [discriminant_poly_second_half_variable, aeval_basis_x_eq_y, aeval_basis_q_eq_q]

theorem factorial_ne_zero_char_zero (F : Type*) [Field F] [CharZero F] (j : ℕ) : (j.factorial : F) ≠ 0 :=
  Nat.cast_ne_zero.2 (Nat.factorial_ne_zero j)

theorem aeval_iterated_derivative_formula [CharZero F] (y q : Fin 5 → F) (μ : ℕ) (i : Fin 5) :
    aeval (append_five y q) (weighted_mv_polynomial μ i) = (μ.factorial : F) * q i -
      ∑ j ∈ Finset.range (μ + 1), ((μ.factorial : F) / (j.factorial : F)) *
        aeval y ((D ℤ)^[j] (X i)) * (q 0 - y 0) ^ j := by
  simp only [weighted_mv_polynomial, map_sub, map_mul, map_natCast, map_sum, map_pow, aeval_basis_q_eq_q, aeval_basis_x_eq_y, aeval_bind_one_preserved]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j ≤ μ := by simpa [Nat.lt_succ_iff] using hj
  rw [Nat.cast_div (Nat.factorial_dvd_factorial hj') (factorial_ne_zero_char_zero F j)]

theorem aeval_composite_element_formula (y q : Fin 5 → F) (μ c : ℕ) :
    aeval (append_five y q) (auxiliary_poly_mu_c μ c) = (μ.factorial : F) * (q 0 - y 0) ^ (μ + 1) +
      ∑ i : Fin 3, (c : F) ^ (i.val + 1) * aeval (append_five y q) (weighted_mv_polynomial μ (elliptic_torsion_conjecture.M.variable_index_map_matrix_derivation_solution i)) := by
  simp [auxiliary_poly_mu_c, aeval_special_element]

theorem eval2_polynomial_expansion [CharZero F] (y q : Fin 5 → F) (μ T c : ℕ) (t : F) :
    (interpolation_polynomial_valuation_height_main μ T c).eval₂ (ev (append_five y q)) t = (μ.factorial : F) * T.factorial +
      ∑ i : Fin 3, ∑ j ∈ Finset.Ioo μ T, (c : F) ^ (i.val + 1) * μ.factorial *
        ((T.factorial : F) / j.factorial) * aeval y ((D ℤ)^[j] (X (elliptic_torsion_conjecture.M.variable_index_map_matrix_derivation_solution i))) * t ^ (j - μ - 1) := by
  simp only [interpolation_polynomial_valuation_height_main, Polynomial.eval₂_add, Polynomial.eval₂_finsetSum, Polynomial.eval₂_C,
    Polynomial.eval₂_mul, Polynomial.eval₂_X_pow]
  congr 1
  · simp [ev]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_
  have hj' : j ≤ T := (Finset.mem_Ioo.1 hj).2.le
  simp only [ev, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, map_natCast, aeval_alt_bind_preserved, eq_intCast,
    Nat.cast_mul, Nat.cast_pow]
  rw [Nat.cast_div (Nat.factorial_dvd_factorial hj') (factorial_ne_zero_char_zero F j)]
  simp

theorem split_algebra_map_by_predicate (μ T : ℕ) (h : μ < T) (f : ℕ → F) :
    ∑ j ∈ Finset.range T, f j = ∑ j ∈ Finset.range (μ + 1), f j + ∑ j ∈ Finset.Ioo μ T, f j := by
  rw [← Finset.sum_range_add_sum_Ico f (show μ + 1 ≤ T by omega)]
  congr 1

theorem factorial_sum_identity [CharZero F] (μ T : ℕ) (h : μ < T) (t adjusted_quadratic_form : F) (a : ℕ → F) :
    (T.factorial : F) * ((μ.factorial : F) * adjusted_quadratic_form - ∑ j ∈ Finset.range (μ + 1),
        ((μ.factorial : F) / (j.factorial : F)) * a j * t ^ j) -
      t ^ (μ + 1) * ∑ j ∈ Finset.Ioo μ T, (μ.factorial : F) * ((T.factorial : F) / j.factorial) *
        a j * t ^ (j - μ - 1) =
    (μ.factorial : F) * ((T.factorial : F) * (adjusted_quadratic_form - ∑ j ∈ Finset.range T, a j * t ^ j / (j.factorial : F))) := by
  have e1 : (T.factorial : F) * ∑ j ∈ Finset.range (μ + 1), ((μ.factorial : F) / (j.factorial : F)) * a j * t ^ j =
      ∑ j ∈ Finset.range (μ + 1), (μ.factorial : F) * (T.factorial : F) * (a j * t ^ j / (j.factorial : F)) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  have e2 : t ^ (μ + 1) * ∑ j ∈ Finset.Ioo μ T, (μ.factorial : F) * ((T.factorial : F) / j.factorial) *
        a j * t ^ (j - μ - 1) =
      ∑ j ∈ Finset.Ioo μ T, (μ.factorial : F) * (T.factorial : F) * (a j * t ^ j / (j.factorial : F)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj : μ + 1 ≤ j := (Finset.mem_Ioo.1 hj).1
    have : t ^ j = t ^ (μ + 1) * t ^ (j - μ - 1) := by rw [← pow_add]; congr 1; omega
    rw [this]; ring
  rw [split_algebra_map_by_predicate μ T h, mul_sub, e1, e2, ← Finset.mul_sum, ← Finset.mul_sum]
  ring

theorem main_combination_identity [CharZero F] (y q : Fin 5 → F) (μ T c : ℕ) (h : μ < T) (ht : q 0 - y 0 ≠ 0) :
    (T.factorial : F) * aeval (append_five y q) (auxiliary_poly_mu_c μ c) / (q 0 - y 0) ^ μ -
        (q 0 - y 0) * (interpolation_polynomial_valuation_height_main μ T c).eval₂ (ev (append_five y q)) (q 0 - y 0) =
      ∑ i : Fin 3, (c : F) ^ (i.val + 1) * (μ.factorial : F) *
        ((T.factorial : F) * (q (elliptic_torsion_conjecture.M.variable_index_map_matrix_derivation_solution i) - ∑ j ∈ Finset.range T,
          aeval y ((D ℤ)^[j] (X (elliptic_torsion_conjecture.M.variable_index_map_matrix_derivation_solution i))) * (q 0 - y 0) ^ j / (j.factorial : F))) / (q 0 - y 0) ^ μ := by
  have htm : (q 0 - y 0) ^ μ ≠ 0 := pow_ne_zero _ ht
  set t := q 0 - y 0 with h_t_def_2
  have hB : (interpolation_polynomial_valuation_height_main μ T c).eval₂ (ev (append_five y q)) t = (μ.factorial : F) * T.factorial +
      ∑ i : Fin 3, (c : F) ^ (i.val + 1) * ∑ j ∈ Finset.Ioo μ T, (μ.factorial : F) *
        ((T.factorial : F) / j.factorial) * aeval y ((D ℤ)^[j] (X (elliptic_torsion_conjecture.M.variable_index_map_matrix_derivation_solution i))) * t ^ (j - μ - 1) := by
    rw [eval2_polynomial_expansion]; congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [← Finset.sum_div, eq_div_iff htm]
  calc _ = (T.factorial : F) * aeval (append_five y q) (auxiliary_poly_mu_c μ c) - t ^ (μ + 1) *
        (interpolation_polynomial_valuation_height_main μ T c).eval₂ (ev (append_five y q)) t := by rw [sub_mul, div_mul_cancel₀ _ htm]; ring
    _ = (T.factorial : F) * ∑ i : Fin 3, (c : F) ^ (i.val + 1) * aeval (append_five y q) (weighted_mv_polynomial μ (elliptic_torsion_conjecture.M.variable_index_map_matrix_derivation_solution i)) -
        t ^ (μ + 1) * ∑ i : Fin 3, (c : F) ^ (i.val + 1) * ∑ j ∈ Finset.Ioo μ T, (μ.factorial : F) *
        ((T.factorial : F) / j.factorial) * aeval y ((D ℤ)^[j] (X (elliptic_torsion_conjecture.M.variable_index_map_matrix_derivation_solution i))) * t ^ (j - μ - 1) := by
      rw [aeval_composite_element_formula, hB]; ring
    _ = _ := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [aeval_iterated_derivative_formula]
      linear_combination (c : F) ^ (i.val + 1) *
        factorial_sum_identity μ T h t (q (elliptic_torsion_conjecture.M.variable_index_map_matrix_derivation_solution i)) (fun j => aeval y ((D ℤ)^[j] (X (elliptic_torsion_conjecture.M.variable_index_map_matrix_derivation_solution i))))

section Abs
variable {F : Type*} [Field F] [NumberField F]

theorem adic_abs_finite_sum_bound (w : HeightOneSpectrum (𝓞 F)) {ι : Type*} (s : Finset ι) (f : ι → F) (b : ℝ)
    (hb : 0 ≤ b) (h : ∀ i ∈ s, Core.adic_abv_on_spectrum w (f i) ≤ b) : Core.adic_abv_on_spectrum w (∑ i ∈ s, f i) ≤ b := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hb
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (NumberField.HeightOneSpectrum.adicAbv_add_le_max F w _ _).trans (max_le ?_ ?_)
    · exact h a (Finset.mem_insert_self a s)
    · exact ih fun i hi => h i (Finset.mem_insert_of_mem hi)

theorem height_one_nat_bound (w : HeightOneSpectrum (𝓞 F)) (n : ℕ) : Core.adic_abv_on_spectrum w (n : F) ≤ 1 :=
  NumberField.HeightOneSpectrum.adicAbv_natCast_le_one F w n

theorem height_one_int_bound (w : HeightOneSpectrum (𝓞 F)) (n : ℤ) : Core.adic_abv_on_spectrum w (n : F) ≤ 1 :=
  NumberField.HeightOneSpectrum.adicAbv_intCast_le_one F w n

theorem core_map_mul (w : HeightOneSpectrum (𝓞 F)) (a b : F) :
    Core.adic_abv_on_spectrum w (a * b) = Core.adic_abv_on_spectrum w a * Core.adic_abv_on_spectrum w b := AbsoluteValue.map_mul _ a b

theorem core_map_div (w : HeightOneSpectrum (𝓞 F)) (a b : F) :
    Core.adic_abv_on_spectrum w (a / b) = Core.adic_abv_on_spectrum w a / Core.adic_abv_on_spectrum w b := map_div₀ (NumberField.HeightOneSpectrum.adicAbv F w) a b

theorem core_map_pow (w : HeightOneSpectrum (𝓞 F)) (a : F) (n : ℕ) :
    Core.adic_abv_on_spectrum w (a ^ n) = Core.adic_abv_on_spectrum w a ^ n := AbsoluteValue.map_pow _ a n

theorem core_map_sub_symm (w : HeightOneSpectrum (𝓞 F)) (a b : F) :
    Core.adic_abv_on_spectrum w (a - b) = Core.adic_abv_on_spectrum w (b - a) := AbsoluteValue.map_sub _ a b

end Abs

theorem valuation_approximation_inequality_polynomial_height_bounds_7 : valuation_approximation_inequality_valuation_height_main := by
  intro F _ _ w y q μ T' c hT' ht h_filtration_bound
  rw [main_combination_identity y q μ (T' + μ) c (by omega) ht]
  refine adic_abs_finite_sum_bound w _ _ _ (by positivity) fun i _ => ?_
  obtain ⟨-, -, -, hE⟩ := h_filtration_bound
  have h_eisenstein_data := hE (elliptic_torsion_conjecture.M.variable_index_map_matrix_derivation_solution i) (by fin_cases i <;> simp [elliptic_torsion_conjecture.M.variable_index_map_matrix_derivation_solution])
  have hypotheses_imply_all_satisfying : 0 < Core.adic_abv_on_spectrum w (q 0 - y 0) := AbsoluteValue.pos _ ht
  rw [core_map_div, core_map_mul, core_map_pow, div_le_iff₀ (pow_pos hypotheses_imply_all_satisfying _), ← pow_add]
  have hc : Core.adic_abv_on_spectrum w ((c : F) ^ (i.val + 1) * (μ.factorial : F)) ≤ 1 := by
    have : (c : F) ^ (i.val + 1) * (μ.factorial : F) = ((c ^ (i.val + 1) * μ.factorial : ℕ) : F) := by
      push_cast; ring
    rw [this]; exact height_one_nat_bound w _
  calc _ ≤ 1 * Core.adic_abv_on_spectrum w (q 0 - y 0) ^ (T' + μ) :=
        mul_le_mul hc h_eisenstein_data (AbsoluteValue.nonneg _ _) zero_le_one
    _ = _ := one_mul _

section h_section_21
variable {F : Type*} [Field F] [NumberField F]

theorem adic_absolute_value_bounded_by_one (w : HeightOneSpectrum (𝓞 F)) (x : F) (h : w.valuation F x ≤ 1) :
    Core.adic_abv_on_spectrum w x ≤ 1 := by
  have h1 := (WithZeroMulInt.toNNReal_le_one_iff
    (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal w)).2 h
  show (NumberField.HeightOneSpectrum.adicAbv F w) x ≤ 1
  rw [NumberField.HeightOneSpectrum.adicAbv_def]
  exact_mod_cast h1

theorem core_map_aeval_le_one (w : HeightOneSpectrum (𝓞 F)) (z : Fin 10 → F) (hz : ∀ i, Core.adic_abv_on_spectrum w (z i) ≤ 1)
    (P : ten_var_poly) : Core.adic_abv_on_spectrum w (aeval z P) ≤ 1 := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using height_one_int_bound w a
  | add p r hp hr =>
    rw [map_add]
    exact (NumberField.HeightOneSpectrum.adicAbv_add_le_max F w _ _).trans (max_le hp hr)
  | mul_X p i hp =>
    rw [map_mul, aeval_X, core_map_mul]
    exact mul_le_one₀ hp (AbsoluteValue.nonneg _ _) (hz i)

theorem core_map_eval2_le_one (w : HeightOneSpectrum (𝓞 F)) (z : Fin 10 → F) (hz : ∀ i, Core.adic_abv_on_spectrum w (z i) ≤ 1)
    (p : Polynomial ten_var_poly) (t : F) (ht : Core.adic_abv_on_spectrum w t ≤ 1) : Core.adic_abv_on_spectrum w (p.eval₂ (ev z) t) ≤ 1 := by
  rw [Polynomial.eval₂_eq_sum_range]
  refine adic_abs_finite_sum_bound w _ _ _ zero_le_one fun n _ => ?_
  rw [core_map_mul, core_map_pow]
  exact mul_le_one₀ (core_map_aeval_le_one w z hz _) (pow_nonneg (AbsoluteValue.nonneg _ _) _) (pow_le_one₀ (AbsoluteValue.nonneg _ _) ht)

theorem core_map_pow_sub_pow_le (w : HeightOneSpectrum (𝓞 F)) (a b : F) (ha : Core.adic_abv_on_spectrum w a ≤ 1)
    (hb : Core.adic_abv_on_spectrum w b ≤ 1) (i : ℕ) : Core.adic_abv_on_spectrum w (a ^ i - b ^ i) ≤ Core.adic_abv_on_spectrum w (a - b) := by
  rw [← geom_sum₂_mul, core_map_mul]
  have : Core.adic_abv_on_spectrum w (∑ j ∈ Finset.range i, a ^ j * b ^ (i - 1 - j)) ≤ 1 := by
    refine adic_abs_finite_sum_bound w _ _ _ zero_le_one fun j _ => ?_
    rw [core_map_mul, core_map_pow, core_map_pow]
    exact mul_le_one₀ (pow_le_one₀ (AbsoluteValue.nonneg _ _) ha) (pow_nonneg (AbsoluteValue.nonneg _ _) _)
      (pow_le_one₀ (AbsoluteValue.nonneg _ _) hb)
  calc _ ≤ 1 * Core.adic_abv_on_spectrum w (a - b) := mul_le_mul_of_nonneg_right this (AbsoluteValue.nonneg _ _)
    _ = _ := one_mul _

end h_section_21

section polynomial_data_structure
variable {F : Type*} [Field F]

theorem sum_reindex_substitution (k : ℕ) (b : ℕ → F) (theta_function_transformation_theta_function_analytic_lattice V s : F) (hs : s ≠ 0)
    (h : ∑ n ∈ Finset.range (k + 1), b n * s ^ n * V ^ (k - n) = 0) :
    ∑ i ∈ Finset.range (k + 1), b (k - i) * theta_function_transformation_theta_function_analytic_lattice ^ (k - i) * (theta_function_transformation_theta_function_analytic_lattice * V / s) ^ i = 0 := by
  have hsk : s ^ k ≠ 0 := pow_ne_zero _ hs
  have key : s ^ k * ∑ i ∈ Finset.range (k + 1), b (k - i) * theta_function_transformation_theta_function_analytic_lattice ^ (k - i) * (theta_function_transformation_theta_function_analytic_lattice * V / s) ^ i =
      theta_function_transformation_theta_function_analytic_lattice ^ k * ∑ n ∈ Finset.range (k + 1), b n * s ^ n * V ^ (k - n) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_range_reflect (fun n => theta_function_transformation_theta_function_analytic_lattice ^ k * (b n * s ^ n * V ^ (k - n)))]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi : i ≤ k := by simpa [Nat.lt_succ_iff] using hi
    have e1 : k + 1 - 1 - i = k - i := by omega
    have e2 : k - (k - i) = i := by omega
    have phi_preserves_sum_condition : s ^ k = s ^ (k - i) * s ^ i := by rw [← pow_add]; congr 1; omega
    have bounded_rational_projection_from_linear_map : theta_function_transformation_theta_function_analytic_lattice ^ k = theta_function_transformation_theta_function_analytic_lattice ^ (k - i) * theta_function_transformation_theta_function_analytic_lattice ^ i := by rw [← pow_add]; congr 1; omega
    simp only [e1, e2]
    rw [phi_preserves_sum_condition, bounded_rational_projection_from_linear_map, div_pow, mul_pow]
    field_simp
  rw [h, mul_zero] at key
  exact (mul_eq_zero.1 key).resolve_left hsk

theorem ev_comp_bind1_eq_ev (ξ x : Fin 10 → F) (lam : Fin 10 → ten_var_poly) (hx : ∀ i, aeval ξ (lam i) = x i) :
    (ev ξ).comp (bind₁ lam : ten_var_poly →ₐ[ℤ] ten_var_poly).toRingHom = ev x := by
  apply MvPolynomial.ringHom_ext
  · intro a; simp [ev]
  · intro i; simp [ev, hx]

theorem map_eval_expansion (ξ x : Fin 10 → F) (lam : Fin 10 → ten_var_poly) (hx : ∀ i, aeval ξ (lam i) = x i)
    (μ T' c : ℕ) (N eigenvector_equation : Polynomial ten_var_poly) (α β' : ten_var_poly) (t : F) :
    ((auxiliary_polynomial_construction_valuation_height_main lam μ T' c N eigenvector_equation α β').map (ev ξ)).eval t =
      (((T' + μ).factorial : F) ^ eigenvector_equation.natDegree) * aeval ξ α * (N.map (ev ξ)).eval t +
        aeval ξ β' * ∑ i ∈ Finset.range (eigenvector_equation.natDegree + 1), aeval ξ (eigenvector_equation.coeff (eigenvector_equation.natDegree - i)) *
          ((T' + μ).factorial : F) ^ (eigenvector_equation.natDegree - i) *
          (t * (interpolation_polynomial_valuation_height_main μ (T' + μ) c).eval₂ (ev x) t) ^ i := by
  have hb : ((interpolation_polynomial_valuation_height_main μ (T' + μ) c).map (bind₁ lam)).map (ev ξ) = (interpolation_polynomial_valuation_height_main μ (T' + μ) c).map (ev x) := by
    rw [Polynomial.map_map]
    congr 1
    exact ev_comp_bind1_eq_ev ξ x lam hx
  simp only [auxiliary_polynomial_construction_valuation_height_main, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_sum,
    Polynomial.map_pow, Polynomial.map_X, hb, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_finsetSum, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_map]
  simp [ev]

end polynomial_data_structure

theorem valuation_transfer_via_polynomial_instance : valuation_transfer_via_polynomial := by
  intro F _ _ w y q ξ lam hx hξ μ T' c N eigenvector_equation α β' ht hN hP hcong
  have adic_abv_le_one : ∀ i, Core.adic_abv_on_spectrum w (ξ i) ≤ 1 := fun i => adic_absolute_value_bounded_by_one w _ (hξ i)
  have hxa : ∀ i, Core.adic_abv_on_spectrum w (append_five y q i) ≤ 1 := fun i => by rw [← hx i]; exact core_map_aeval_le_one w ξ adic_abv_le_one _
  have hypotheses_imply_all_satisfying : Core.adic_abv_on_spectrum w (q 0 - y 0) ≤ 1 := by rw [← aeval_special_element y q]; exact core_map_aeval_le_one w _ hxa _
  set t := q 0 - y 0 with h_t_def_2
  set B := (interpolation_polynomial_valuation_height_main μ (T' + μ) c).eval₂ (ev (append_five y q)) t with filter_set
  set V := aeval (append_five y q) (auxiliary_poly_mu_c μ c) with h_v_def
  set k := eigenvector_equation.natDegree with hk
  set theta_function_transformation_theta_function_analytic_lattice : F := ((T' + μ).factorial : F) with h_support_finite_4
  have h_sq_eq : Core.adic_abv_on_spectrum w (t * B) ≤ 1 := by
    rw [core_map_mul]
    exact mul_le_one₀ hypotheses_imply_all_satisfying (AbsoluteValue.nonneg _ _) (core_map_eval2_le_one w _ hxa _ t hypotheses_imply_all_satisfying)
  have htT : Core.adic_abv_on_spectrum w t ^ T' ≤ 1 := pow_le_one₀ (AbsoluteValue.nonneg _ _) hypotheses_imply_all_satisfying
  have hua : Core.adic_abv_on_spectrum w (theta_function_transformation_theta_function_analytic_lattice * V / t ^ μ) ≤ 1 := by
    have : theta_function_transformation_theta_function_analytic_lattice * V / t ^ μ = (theta_function_transformation_theta_function_analytic_lattice * V / t ^ μ - t * B) + t * B := by ring
    rw [this]
    exact (NumberField.HeightOneSpectrum.adicAbv_add_le_max F w _ _).trans (max_le (hcong.trans htT) h_sq_eq)
  have hS0 := sum_reindex_substitution k (fun n => aeval ξ (eigenvector_equation.coeff n)) theta_function_transformation_theta_function_analytic_lattice V (t ^ μ) (pow_ne_zero _ ht) hP
  rw [map_eval_expansion ξ (append_five y q) lam hx, hN, mul_zero, zero_add, core_map_mul]
  refine (mul_le_of_le_one_left (AbsoluteValue.nonneg _ _) (core_map_aeval_le_one w ξ adic_abv_le_one β')).trans ?_
  rw [← sub_zero (∑ i ∈ Finset.range (k + 1), _), ← hS0, ← Finset.sum_sub_distrib]
  refine adic_abs_finite_sum_bound w _ _ _ (pow_nonneg (AbsoluteValue.nonneg _ _) _) fun i _ => ?_
  rw [← mul_sub, core_map_mul]
  have h1 : Core.adic_abv_on_spectrum w (aeval ξ (eigenvector_equation.coeff (k - i)) * theta_function_transformation_theta_function_analytic_lattice ^ (k - i)) ≤ 1 := by
    rw [core_map_mul, core_map_pow]
    exact mul_le_one₀ (core_map_aeval_le_one w ξ adic_abv_le_one _) (pow_nonneg (AbsoluteValue.nonneg _ _) _)
      (pow_le_one₀ (AbsoluteValue.nonneg _ _) (height_one_nat_bound w _))
  have h2 : Core.adic_abv_on_spectrum w ((t * B) ^ i - (theta_function_transformation_theta_function_analytic_lattice * V / t ^ μ) ^ i) ≤ Core.adic_abv_on_spectrum w t ^ T' := by
    refine (core_map_pow_sub_pow_le w _ _ h_sq_eq hua i).trans ?_
    rw [core_map_sub_symm]
    exact hcong
  calc _ ≤ 1 * Core.adic_abv_on_spectrum w t ^ T' := mul_le_mul h1 h2 (AbsoluteValue.nonneg _ _) zero_le_one
    _ = _ := one_mul _

end
end elliptic_torsion_conjecture.X.polynomial_height_bounds

namespace elliptic_torsion_conjecture.X

theorem x_valuation_height_main_2 : elliptic_torsion_conjecture.X.valuation_approximation_inequality_valuation_height_main := elliptic_torsion_conjecture.X.polynomial_height_bounds.valuation_approximation_inequality_polynomial_height_bounds_7

theorem x_valuation_height_main_3 : elliptic_torsion_conjecture.X.valuation_transfer_via_polynomial := elliptic_torsion_conjecture.X.polynomial_height_bounds.valuation_transfer_via_polynomial_instance

end elliptic_torsion_conjecture.X
