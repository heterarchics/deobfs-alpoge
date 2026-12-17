import Proofs.place_height_structures
import Proofs.norm_height_bound
import Proofs.minkowski_height_approximation

noncomputable section
namespace multivariate_polynomial_homogeneous.polynomial_system_degree_bounds.witt_vector_filtration_2
open bounded_height_framework bounded_height_framework.diophantine_approximation_bounds_2 bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open _root_.NumberField bounded_height_framework


private theorem exp_neg_sum_bound {a b : ℝ} (h : b ≤ a) : Real.exp a + Real.exp b ≤
    Real.exp (a + 1) := by
  have h1 : Real.exp b ≤ Real.exp a := Real.exp_le_exp.mpr h
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  rw [Real.exp_add]
  nlinarith [Real.exp_pos a]

private theorem exp_difference_lower_bound {a b : ℝ} (h : b ≤ a - 1) :
    Real.exp (a - 1) ≤ Real.exp a - Real.exp b := by
  have h1 : Real.exp b ≤ Real.exp (a - 1) := Real.exp_le_exp.mpr h
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h3 : Real.exp a = Real.exp (a - 1) * Real.exp 1 := by rw [← Real.exp_add]; ring_nf
  nlinarith [Real.exp_pos (a - 1)]

section valuation_transfer_main
variable {F : Type} [Field F] [NumberField F]

private theorem place_bound_implies_height_bound {x : 𝓞 F} {R : ℝ} (hR : 0 ≤ R)
    (h : ∀ w : InfinitePlace F, w (x : F) ≤ Real.exp R) : height_bound_monomial_system.log_house x ≤ R := by
  have hh : house (x : F) ≤ Real.exp R := by
    show ‖canonicalEmbedding F (x : F)‖ ≤ Real.exp R
    rw [canonicalEmbedding.norm_le_iff]
    intro φ
    rw [← InfinitePlace.apply]
    exact h _
  show Real.log (max 1 (house (x : F))) ≤ R
  rw [Real.log_le_iff_le_exp (lt_of_lt_of_le one_pos (le_max_left _ _))]
  exact max_le (Real.one_le_exp hR) hh

private theorem place_mul_homomorphism (v : InfinitePlace F) (a b : 𝓞 F) :
    v ((a * b : 𝓞 F) : F) = v (a : F) * v (b : F) := by
  simp only [RingOfIntegers.coe_eq_algebraMap, map_mul]

private theorem place_subadditivity (v : InfinitePlace F) (a b : F) : v a - v b ≤ v (a + b) := by
  have h : v (a + b + -b) ≤ v (a + b) + v (-b) := v.1.add_le _ _
  have hn : v (-b) = v b := v.1.map_neg b
  rw [add_neg_cancel_right, hn] at h
  linarith

private theorem matrix_entry_place_bound {q N : ℕ} (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (f : Fin q)
    (i j : Fin N) : house ((B f i j : 𝓞 F) : F) ≤ max_house_of_matrix_entries B :=
  le_max_of_le_right (le_ciSup_of_le (Finite.bddAbove_range _) f
    (le_ciSup_of_le (Finite.bddAbove_range _) i
      (le_ciSup (f := fun j => house ((B f i j : 𝓞 F) : F)) (Finite.bddAbove_range _) j)))

private theorem padic_det_height_bound {N : ℕ} (w : InfinitePlace F)
    (M : Matrix (Fin N) (Fin N) (𝓞 F)) {H : ℝ}
    (hM : ∀ i j, w (M i j : F) ≤ H) : w (M.det : F) ≤ (N.factorial : ℝ) * H ^ N := by
  have h := Matrix.det_le (abv := w.1) (A := (algebraMap (𝓞 F) F).mapMatrix M) (x := H)
    (fun i j => hM i j)
  rw [← RingHom.map_det, Fintype.card_fin, nsmul_eq_mul] at h
  exact h

private theorem adjugate_entry_val_bound {N : ℕ} (w : InfinitePlace F)
    (M : Matrix (Fin N) (Fin N) (𝓞 F)) {H : ℝ}
    (hH : 1 ≤ H) (hM : ∀ i j, w (M i j : F) ≤ H) (i j : Fin N) :
    w (M.adjugate i j : F) ≤ (N.factorial : ℝ) * H ^ N := by
  rw [Matrix.adjugate_apply]
  refine padic_det_height_bound w _ (fun k l => ?_)
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]
    split_ifs
    · simpa using hH
    · simpa using (zero_le_one.trans hH)
  · exact hM k l

private theorem matrix_vector_dot_val_bound {q N : ℕ} (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (f : Fin q)
    (i : Fin N)
    (v : InfinitePlace F) (x : Fin N → 𝓞 F) {H R : ℝ} (hH : 0 ≤ H) (hB : ∀ j, v (B f i j : F) ≤ H)
    (hx : ∀ j, v (x j : F) ≤ Real.exp R) :
    v (matrix_row_vector_product B f i fun j => (x j : F)) ≤ N * H * Real.exp R := by
  unfold matrix_row_vector_product
  calc v (∑ j : Fin N, ((B f i j : 𝓞 F) : F) * (x j : F))
      ≤ ∑ j : Fin N, v (((B f i j : 𝓞 F) : F) * (x j : F)) := v.1.sum_le _ _
    _ ≤ ∑ _j : Fin N, H * Real.exp R := Finset.sum_le_sum fun j _ => by
        rw [map_mul]
        exact mul_le_mul (hB j) (hx j) (apply_nonneg _ _) hH
    _ = N * H * Real.exp R := by simp [mul_assoc]

private theorem solution_place_bound_from_linear_system {d N : ℕ} (hd : Module.finrank ℚ F = d) (w : InfinitePlace F)
    (M : Matrix (Fin N) (Fin N) (𝓞 F)) (hM : M.det ≠ 0) {H : ℝ} (hH : 1 ≤ H)
    (h_impl_prop : ∀ (v : InfinitePlace F) i j, v (M i j : F) ≤ H) (x : Fin N → 𝓞 F) {R : ℝ}
    (hx : ∀ i, w ((∑ k, M i k * x k : 𝓞 F) : F) ≤ Real.exp R) (j : Fin N) :
    w (x j : F) ≤
      Real.exp (R + Real.log N + ((d : ℝ) + 1) * Real.log ((N.factorial : ℝ) * H ^ N)) := by
  obtain ⟨P, h_p_def⟩ : ∃ P : ℝ, P = (N.factorial : ℝ) * H ^ N := ⟨_, rfl⟩
  rw [← h_p_def]
  have moller_column_decomposition : 1 ≤ d := hd ▸ Module.finrank_pos
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast moller_column_decomposition
  have hN : 0 < N := Fin.pos j
  have h_reduction_bound : (0 : ℝ) < N := by exact_mod_cast hN
  have hP1 : 1 ≤ P := h_p_def ▸ one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero N)) (one_le_pow₀ hH)
  have hP0 : 0 < P := lt_of_lt_of_le one_pos hP1
  have det_bound_divisibility : ∀ v : InfinitePlace F, v (M.det : F) ≤ Real.exp (Real.log P) := fun v => by
    rw [Real.exp_log hP0, h_p_def]
    exact padic_det_height_bound v M (h_impl_prop v)
  have hlh : height_bound_monomial_system.log_house M.det ≤ Real.log P := place_bound_implies_height_bound (Real.log_nonneg hP1) det_bound_divisibility
  have ideal_restriction_norm_bound := (norm_height_bound_proof d F hd M.det).2 hM w
  have h_scalar_det_zero : 0 < w (M.det : F) := by
    rw [InfinitePlace.pos_iff]
    exact_mod_cast hM
  have exp_neg_dlog_le_w : Real.exp (-((d : ℝ) * Real.log P)) ≤ w (M.det : F) := by
    rw [← Real.exp_log h_scalar_det_zero, Real.exp_le_exp]
    have h1 : ((d : ℝ) - 1) * height_bound_monomial_system.log_house M.det ≤ ((d : ℝ) - 1) * Real.log P :=
      mul_le_mul_of_nonneg_left hlh (by linarith)
    nlinarith [Real.log_nonneg hP1]
  have fiber_product_construction : M.det * x j = ∑ i, M.adjugate j i * ∑ k, M i k * x k := by
    have h : M.adjugate.mulVec (M.mulVec x) = M.det • x := by
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
    have h2 := congrFun h j
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h2
    exact h2.symm
  have bound_monotone_exponent : w (M.det : F) * w (x j : F) ≤ (N : ℝ) * (P * Real.exp R) := by
    rw [← place_mul_homomorphism, fiber_product_construction]
    calc w ((∑ i, M.adjugate j i * ∑ k, M i k * x k : 𝓞 F) : F)
        = w (∑ i, ((M.adjugate j i * ∑ k, M i k * x k : 𝓞 F) : F)) := by
          simp only [RingOfIntegers.coe_eq_algebraMap, map_sum]
      _ ≤ ∑ i, w ((M.adjugate j i * ∑ k, M i k * x k : 𝓞 F) : F) := w.1.sum_le _ _
      _ ≤ ∑ _i : Fin N, P * Real.exp R := Finset.sum_le_sum fun i _ => by
          rw [place_mul_homomorphism, h_p_def]
          exact mul_le_mul (adjugate_entry_val_bound w M hH (h_impl_prop w) j i) (hx i) (apply_nonneg _ _)
            (by rw [← h_p_def]; exact hP0.le)
      _ = (N : ℝ) * (P * Real.exp R) := by simp
  have h1 : Real.exp (-((d : ℝ) * Real.log P)) * w (x j : F) ≤ (N : ℝ) * (P * Real.exp R) :=
    (mul_le_mul_of_nonneg_right exp_neg_dlog_le_w (apply_nonneg _ _)).trans bound_monotone_exponent
  rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)] at h1
  calc w (x j : F) ≤ Real.exp ((d : ℝ) * Real.log P) * ((N : ℝ) * (P * Real.exp R)) := h1
    _ = Real.exp (R + Real.log N + ((d : ℝ) + 1) * Real.log P) := by
      rw [show ((d : ℝ) + 1) * Real.log P = (d : ℝ) * Real.log P + Real.log P by ring]
      rw [Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_log hP0, Real.exp_log h_reduction_bound]
      ring

private theorem place_power_mul_homomorphism (v : InfinitePlace F) (S θ : 𝓞 F) (k : ℕ) :
    v ((S ^ k * θ : 𝓞 F) : F) = v (S : F) ^ k * v (θ : F) := by
  simp only [RingOfIntegers.coe_eq_algebraMap, map_mul, map_pow]

private theorem sum_coe_omega_to_F {d : ℕ} (s : Fin d → 𝓞 F) : ((∑ ρ, s ρ : 𝓞 F) : F) = ∑ ρ,
    (s ρ : F) := by
  simp only [RingOfIntegers.coe_eq_algebraMap, map_sum]

end valuation_transfer_main

set_option maxHeartbeats 1000000 in
theorem main_result_with_hypothesis_witt_vector_filtration_2 (hC : approximation_by_integer_element_polynomial_system_degree_bounds_3) : infinite_place_bound_exists_witt_vector_filtration_2 bound_expression_witt_vector_filtration_2 := by
  intro N q d t u hN F _ _ hd B hB h_infinite_place y _hy c J hc1 norm_inv_two_complex_le_one hL left_kernel_of_one_minus_eps
  classical
  have moller_column_decomposition : 1 ≤ d := hd ▸ Module.finrank_pos
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast moller_column_decomposition
  have h_reduction_bound : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have h_pos_n : (0 : ℝ) < N := by linarith
  have one_le_h : 1 ≤ max_house_of_matrix_entries B := le_max_left _ _
  have h_alg_indep_apply : 0 < max_house_of_matrix_entries B := lt_of_lt_of_le one_pos one_le_h
  have hdisc : 1 ≤ |(discr F : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have h_log_nonneg_12 : 0 ≤ Real.log |(discr F : ℝ)| := Real.log_nonneg hdisc
  have log_bound_3 : 0 ≤ Real.log (max_house_of_matrix_entries B) := Real.log_nonneg one_le_h
  have h_shifted_eval : discriminant_log_bound_height_and_lattice_definitions_3 B = 1 + Real.log |(discr F : ℝ)| + Real.log (max_house_of_matrix_entries B) := rfl
  have norm_le_one_2 : 1 ≤ discriminant_log_bound_height_and_lattice_definitions_3 B := by linarith
  have height_and_eval_zero : exponential_error_bound_height_and_lattice_definitions F d = 16 * ((d : ℝ) + 1) ^ 2 * (1 + Real.log |(discr F : ℝ)|) := by
    simp [exponential_error_bound_height_and_lattice_definitions, error_bound_coefficient]
  have apply_endomorphism_to_poly_coefficients : exponential_error_bound_height_and_lattice_definitions F d ≤ 16 * ((d : ℝ) + 1) ^ 2 * discriminant_log_bound_height_and_lattice_definitions_3 B := by
    rw [height_and_eval_zero]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h_error_bound_nonneg : 0 ≤ exponential_error_bound_height_and_lattice_definitions F d := by rw [height_and_eval_zero]; positivity
  obtain ⟨P, h_p_def⟩ : ∃ P : ℝ, P = (N.factorial : ℝ) * max_house_of_matrix_entries B ^ N := ⟨_, rfl⟩
  have hP1 : 1 ≤ P := h_p_def ▸ one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero N)) (one_le_pow₀ one_le_h)
  have hP0 : 0 < P := lt_of_lt_of_le one_pos hP1
  have h_n_le_bound : (N : ℝ) ≤ N * discriminant_log_bound_height_and_lattice_definitions_3 B := le_mul_of_one_le_right h_pos_n.le norm_le_one_2
  have d_le_discriminant : (d : ℝ) ≤ d * discriminant_log_bound_height_and_lattice_definitions_3 B := le_mul_of_one_le_right (by linarith) norm_le_one_2
  have transform_neg_I_smul_composition : Real.log N ≤ N * discriminant_log_bound_height_and_lattice_definitions_3 B := by
    have := Real.log_le_sub_one_of_pos h_pos_n
    linarith
  have power_membership : Real.log (max_house_of_matrix_entries B) ≤ discriminant_log_bound_height_and_lattice_definitions_3 B := by linarith
  have pd : Real.log d ≤ d * discriminant_log_bound_height_and_lattice_definitions_3 B := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < d)
    linarith
  have log_witness_bound : Real.log P ≤ ((N : ℝ) ^ 2 + N) * discriminant_log_bound_height_and_lattice_definitions_3 B := by
    have h_subset_span : P ≤ ((N : ℝ) * max_house_of_matrix_entries B) ^ N := by
      rw [h_p_def, mul_pow]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le_pow N)
          (pow_nonneg h_alg_indep_apply.le N)
    have h1 : Real.log P ≤ N * (Real.log N + Real.log (max_house_of_matrix_entries B)) := by
      calc Real.log P ≤ Real.log (((N : ℝ) * max_house_of_matrix_entries B) ^ N) := Real.log_le_log hP0 h_subset_span
        _ = N * (Real.log N + Real.log (max_house_of_matrix_entries B)) := by
          rw [Real.log_pow, Real.log_mul h_pos_n.ne' h_alg_indep_apply.ne']
    have h2 : Real.log N + Real.log (max_house_of_matrix_entries B) ≤ N * discriminant_log_bound_height_and_lattice_definitions_3 B + discriminant_log_bound_height_and_lattice_definitions_3 B := by linarith
    calc Real.log P ≤ N * (Real.log N + Real.log (max_house_of_matrix_entries B)) := h1
      _ ≤ N * (N * discriminant_log_bound_height_and_lattice_definitions_3 B + discriminant_log_bound_height_and_lattice_definitions_3 B) := mul_le_mul_of_nonneg_left h2 h_pos_n.le
      _ = ((N : ℝ) ^ 2 + N) * discriminant_log_bound_height_and_lattice_definitions_3 B := by ring
  have h_log_nonneg_10 : 0 ≤ Real.log P := Real.log_nonneg hP1
  have log_nonneg_4 : 0 ≤ Real.log N := Real.log_nonneg (by linarith)
  have h_log_nonneg_16 : 0 ≤ Real.log d := Real.log_nonneg hdR
  obtain ⟨Y, h_y_def_3⟩ : ∃ Y : ℝ, Y = Real.log N + ((d : ℝ) + 1) * Real.log P := ⟨_, rfl⟩
  have log_height_nonneg_2 : 0 ≤ Y := by rw [h_y_def_3]; positivity
  have indexed_family_pullback_along_sigma : Y ≤ (N + ((d : ℝ) + 1) * ((N : ℝ) ^ 2 + N)) * discriminant_log_bound_height_and_lattice_definitions_3 B := by
    have := mul_le_mul_of_nonneg_left log_witness_bound (by positivity : (0 : ℝ) ≤ (d : ℝ) + 1)
    rw [h_y_def_3]
    linarith
  obtain ⟨Z, z_def_2⟩ : ∃ Z : ℝ, Z = (dimension_bound_N_d N d : ℝ) * discriminant_log_bound_height_and_lattice_definitions_3 B := ⟨_, rfl⟩
  have hsum : exponential_error_bound_height_and_lattice_definitions F d + Y + Real.log N + Real.log (max_house_of_matrix_entries B) + Real.log d + 2 ≤ Z := by
    have hW : (dimension_bound_N_d N d : ℝ) = 16 * ((d : ℝ) + 1) ^ 2 + ((d : ℝ) + 1) * N ^ 2 +
        ((d : ℝ) + 1) * N +
        2 * N + d + 3 := by simp [dimension_bound_N_d]
    rw [z_def_2, hW]
    linarith
  have hZ2 : 2 ≤ Z := by linarith
  set e : ℝ := (scaled_product_param N q d t : ℝ) with he
  have he1 : 1 ≤ e := by
    have : 1 ≤ scaled_product_param N q d t := by
      unfold scaled_product_param
      exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (Nat.succ_ne_zero _))
    rw [he]
    exact_mod_cast this
  have h_commutator_shift : 8 * ((N : ℝ) + 1) * (e + 1) * Z ≤ J := by
    have hc : (bound_expression_witt_vector_filtration_2 N q d t u : ℝ) = 8 * ((N : ℝ) + 1) * (e + 1) * (dimension_bound_N_d N d : ℝ) := by
      simp [bound_expression_witt_vector_filtration_2, he]
    rw [hc] at left_kernel_of_one_minus_eps
    rw [z_def_2]
    linarith
  have h_nonneg_prod_2 : 0 ≤ (N : ℝ) * e * Z := mul_nonneg (mul_nonneg h_pos_n.le (by linarith)) (by linarith)
  have e_z_nonneg : 0 ≤ e * Z := mul_nonneg (by linarith) (by linarith)
  have nonvanishing_period : 0 ≤ (N : ℝ) * Z := mul_nonneg h_pos_n.le (by linarith)
  have h_nz_le_j : 8 * (N : ℝ) * Z ≤ J := by linarith
  have bound_two_e_z : 2 * e * Z ≤ J := by linarith
  have h_z_le_j : Z ≤ J := by linarith
  have j_squared_eq_neg_one : 0 ≤ J := by linarith
  have hδ : Z ≤ 1 / (2 * e) * J := by
    rw [one_div_mul_eq_div, le_div_iff₀ (by linarith)]
    linarith
  have h_delta_nonneg : 0 ≤ 1 / (2 * e) := div_nonneg zero_le_one (by linarith)
  have h_y_le_bound : Y ≤ 1 / (8 * (N : ℝ)) * J := by
    rw [one_div_mul_eq_div, le_div_iff₀ (by linarith)]
    have := mul_le_mul_of_nonneg_right (show Y ≤ Z by linarith) (by linarith : (0 : ℝ) ≤ 8 * N)
    linarith

  set l : ℝ := (scaled_offset N q t : ℝ) with hl
  set s : ℝ := (offset_bound_height_and_lattice_definitions N q : ℝ) with hs
  set A : ℝ := (quadratic_form_height_and_lattice_definitions N q d t : ℝ) with hA
  have h_a_2 : A = 2 * d * N ^ 2 * (l + s) + 1 := by simp [hA, hl, hs, quadratic_form_height_and_lattice_definitions]
  have h_last_bound : 0 ≤ l := Nat.cast_nonneg _
  have h_s_ge_four : 4 ≤ s := by
    have : (4 : ℝ) ≤ (offset_bound_height_and_lattice_definitions N q : ℝ) := by
      unfold offset_bound_height_and_lattice_definitions; push_cast
      linarith [Nat.cast_nonneg (α := ℝ) (log_bound_height_and_lattice_definitions N q), Nat.cast_nonneg (α := ℝ) (linear_bound_height_and_lattice_definitions N q)]
    linarith
  have hg : ∀ w, auxiliary_real_expression_def q t (c w) = l * ∑ i, c w i + N * s := fun w => rfl
  have h_s_le_bound : ∀ w, ∑ i, c w i ≤ N := fun w => by
    calc ∑ i, c w i ≤ ∑ _i : Fin N, (1 : ℝ) := Finset.sum_le_sum fun i _ => hc1 w i
      _ = N := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have h_mult_bound_sum : ∀ w, -(2 * (d : ℝ) * N * N) ≤ ∑ i, c w i := fun w => by
    calc -(2 * (d : ℝ) * N * N) = ∑ _i : Fin N, -(2 * (d : ℝ) * N) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ ∑ i, c w i := Finset.sum_le_sum fun i _ => norm_inv_two_complex_le_one w i
  have fN : (N : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
  have h_n2_le_dn2 : (N : ℝ) ^ 2 ≤ d * (N : ℝ) ^ 2 := le_mul_of_one_le_left (sq_nonneg _) hdR
  have hN2 : (N : ℝ) ≤ 2 * d * N ^ 2 := by linarith
  have h_d_nonneg : 0 ≤ (d : ℝ) * N ^ 2 := by positivity
  have n_mul_sum_le : (N : ℝ) * (l + s) ≤ 2 * d * N ^ 2 * (l + s) :=
      mul_le_mul_of_nonneg_right hN2 (by linarith)
  have h_mem_cast : l * N ≤ l * (2 * d * N ^ 2) := mul_le_mul_of_nonneg_left hN2 h_last_bound
  have h_four_times_bound : 4 * ((d : ℝ) * N ^ 2) ≤ (d : ℝ) * N ^ 2 * s := by
    have := mul_le_mul_of_nonneg_left h_s_ge_four h_d_nonneg
    linarith
  have nonneg_product_2 : 0 ≤ (d : ℝ) * N ^ 2 * l := mul_nonneg h_d_nonneg h_last_bound
  have h_dn_le_dn2 : (d : ℝ) * N ≤ d * N ^ 2 := mul_le_mul_of_nonneg_left fN (by linarith)
  have h_family_bound : 0 ≤ (N : ℝ) * s := mul_nonneg h_pos_n.le (by linarith)
  have hA1 : 1 ≤ A := by rw [h_a_2]; linarith
  have wronskian_valuation_bounds : ∀ w, 1 ≤ A - auxiliary_real_expression_def q t (c w) := fun w => by
    have := mul_le_mul_of_nonneg_left (h_s_le_bound w) h_last_bound
    rw [hg, h_a_2]
    linarith
  have G2 : ∀ w, 1 ≤ A + auxiliary_real_expression_def q t (c w) := fun w => by
    have := mul_le_mul_of_nonneg_left (h_mult_bound_sum w) h_last_bound
    rw [hg, h_a_2]
    linarith
  have binary_cubic_jacobian : ∀ w v, auxiliary_real_expression_def q t (c w) - auxiliary_real_expression_def q t (c v) ≤ 2 * A - 1 := fun w v => by
    have h1 := mul_le_mul_of_nonneg_left (h_s_le_bound w) h_last_bound
    have h2 := mul_le_mul_of_nonneg_left (h_mult_bound_sum v) h_last_bound
    rw [hg, hg, h_a_2]
    linarith
  have form_preservation_diophantine : ∀ w i, 2 ≤ 2 * A + c w i := fun w i => by
    have := norm_inv_two_complex_le_one w i
    rw [h_a_2]
    linarith
  have h_j_le_product : ∀ w, J ≤ (A - auxiliary_real_expression_def q t (c w)) * J := fun w => by
    have := mul_nonneg (sub_nonneg.mpr (wronskian_valuation_bounds w)) j_squared_eq_neg_one
    linarith
  have h_ideal_lower_bound : ∀ w, J ≤ (A + auxiliary_real_expression_def q t (c w)) * J := fun w => by
    have := mul_nonneg (sub_nonneg.mpr (G2 w)) j_squared_eq_neg_one
    linarith
  have diff_times_j_bound : ∀ w v, (auxiliary_real_expression_def q t (c w) - auxiliary_real_expression_def q t (c v)) * J ≤ (2 * A - 1) * J :=
    fun w v => mul_le_mul_of_nonneg_right (binary_cubic_jacobian w v) j_squared_eq_neg_one
  have h_scaled_mul_le : ∀ w i, 2 * J ≤ (2 * A + c w i) * J :=
      fun w i => mul_le_mul_of_nonneg_right (form_preservation_diophantine w i) j_squared_eq_neg_one
  have a_prod_dvd_j : J ≤ A * J := le_mul_of_one_le_left j_squared_eq_neg_one hA1

  have hcard : Fintype.card (InfinitePlace F) ≤ Fintype.card (Fin d) := by
    rw [Fintype.card_fin, ← hd, ← InfinitePlace.sum_mult_eq, ← Finset.card_univ,
        Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun w _ => InfinitePlace.mult_pos
  obtain ⟨num⟩ := Function.Embedding.nonempty_of_card_le hcard
  obtain ⟨θ, h_theta_2⟩ := hC d F hd (fun w => Real.exp ((A - auxiliary_real_expression_def q t (c w)) * J))
    (fun w => (Real.exp_pos _).le)
  have hθ : ∀ v : InfinitePlace F, |v (θ : F) - Real.exp ((A - auxiliary_real_expression_def q t (c v)) * J)| ≤
      Real.exp (exponential_error_bound_height_and_lattice_definitions F d) := fun v => h_theta_2 v
  have h_epsilon_bound : ∀ ρ : Fin d, ∃ x : 𝓞 F, ∀ w : InfinitePlace F,
      |w (x : F) - (if num w = ρ then Real.exp (2 * A * J) else 0)| ≤ Real.exp (exponential_error_bound_height_and_lattice_definitions F d) :=
    fun ρ => hC d F hd _ (fun w => by split_ifs <;> positivity)
  choose h_t_decomposition h_epsilon_bound using h_epsilon_bound
  obtain ⟨ε, set_eps⟩ : ∃ ε : Fin d → 𝓞 F, ε = fun ρ => if ρ ∈ Set.range num then h_t_decomposition ρ else 0 :=
    ⟨_, rfl⟩
  have epsilon_zero_outside : ∀ ρ, ρ ∉ Set.range num → ε ρ = 0 := fun ρ h => by rw [set_eps]; simp only [if_neg h]
  have epsilon_minus_one_mem : ∀ v : InfinitePlace F, |v (ε (num v) : F) - Real.exp (2 * A * J)| ≤
      Real.exp (exponential_error_bound_height_and_lattice_definitions F d) := fun v => by
    have h := h_epsilon_bound (num v) v
    rw [if_pos rfl] at h
    rw [set_eps]
    simp only [if_pos (Set.mem_range_self v)]
    exact h
  have hε0 : ∀ ρ (v : InfinitePlace F), num v ≠ ρ → v (ε ρ : F) ≤ Real.exp (exponential_error_bound_height_and_lattice_definitions F d) :=
      fun ρ v h => by
    rw [set_eps]
    by_cases hρ : ρ ∈ Set.range num
    · simp only [if_pos hρ]
      have h2 := h_epsilon_bound ρ v
      rw [if_neg h, sub_zero, abs_of_nonneg (apply_nonneg _ _)] at h2
      exact h2
    · simp only [if_neg hρ, RingOfIntegers.coe_eq_algebraMap, map_zero]
      exact (Real.exp_pos _).le
  have h_exp_error_bound : exponential_error_bound_height_and_lattice_definitions F d + Real.log d + 2 ≤ 2 * A * J := by linarith
  have place_exp_bound : ∀ v : InfinitePlace F, v (ε (num v) : F) ≤ Real.exp (2 * A * J + 1) := fun v => by
    have h := (abs_sub_le_iff.mp (epsilon_minus_one_mem v)).1
    exact (by linarith : v (ε (num v) : F) ≤ Real.exp (2 * A * J) + Real.exp (exponential_error_bound_height_and_lattice_definitions F d)).trans
      (exp_neg_sum_bound (by linarith))
  have h_exp_bound_2 : ∀ v : InfinitePlace F, Real.exp (2 * A * J - 1) ≤ v (ε (num v) : F) := fun v => by
    have h := (abs_sub_le_iff.mp (epsilon_minus_one_mem v)).2
    exact (exp_difference_lower_bound (b := exponential_error_bound_height_and_lattice_definitions F d) (by linarith)).trans (by linarith)
  have epsilon_bound_2 : ∀ ρ (v : InfinitePlace F), v (ε ρ : F) ≤ Real.exp (2 * A * J + 1) := fun ρ v => by
    by_cases h : num v = ρ
    · rw [← h]; exact place_exp_bound v
    · exact (hε0 ρ v h).trans (Real.exp_le_exp.mpr (by linarith))
  have h_place_bound_8 : ∀ v : InfinitePlace F, v (θ : F) ≤ Real.exp ((A - auxiliary_real_expression_def q t (c v)) * J + 1) :=
      fun v => by
    have h := (abs_sub_le_iff.mp (hθ v)).1
    exact (by
        linarith : v (θ : F) ≤ Real.exp ((A - auxiliary_real_expression_def q t (c v)) * J) + Real.exp (exponential_error_bound_height_and_lattice_definitions F d)).trans
      (exp_neg_sum_bound (by linarith [h_j_le_product v]))
  have h_exp_bound_7 : ∀ v : InfinitePlace F, Real.exp ((A - auxiliary_real_expression_def q t (c v)) * J - 1) ≤ v (θ : F) :=
      fun v => by
    have h := (abs_sub_le_iff.mp (hθ v)).2
    exact (exp_difference_lower_bound (b := exponential_error_bound_height_and_lattice_definitions F d) (by linarith [h_j_le_product v])).trans (by linarith)
  have b_lt_h : ∀ (v : InfinitePlace F) f i j, v (B f i j : F) ≤ max_house_of_matrix_entries B :=
    fun v f i j => (place_le_house_height_and_lattice_definitions _ v).trans (matrix_entry_place_bound B f i j)
  have height_bound_bilinear : ∀ f i b, ((∑ k, B f i k * y b k : 𝓞 F) : F) =
      matrix_row_vector_product B f i (fun j => ((y b j : 𝓞 F) : F)) := by
    intro f i b
    simp only [matrix_row_vector_product, RingOfIntegers.coe_eq_algebraMap, map_sum, map_mul]
  have hyv : ∀ (v : InfinitePlace F) b j, v (y b j : F) ≤ Real.exp (J + Y) := fun v b j => by
    have h := solution_place_bound_from_linear_system hd v (B (h_infinite_place v)) (hB (h_infinite_place v)) one_le_h (fun v' => b_lt_h v' (h_infinite_place v)) (y b)
      (R := J) (fun i => by
        rw [height_bound_bilinear]
        have := mul_le_mul_of_nonneg_right (hc1 v i) j_squared_eq_neg_one
        exact (hL v i b).trans (Real.exp_le_exp.mpr (by linarith))) j
    rw [← h_p_def] at h
    exact h.trans (Real.exp_le_exp.mpr (by rw [h_y_def_3]; linarith))
  have h_sum_bound_12 : ∀ v : InfinitePlace F, v ((∑ ρ, ε ρ : 𝓞 F) : F) ≤
      Real.exp (2 * A * J + 1 + Real.log d) := fun v => by
    rw [sum_coe_omega_to_F]
    calc v (∑ ρ, (ε ρ : F)) ≤ ∑ ρ, v (ε ρ : F) := v.1.sum_le _ _
      _ ≤ ∑ sum_bound_index : Fin d, Real.exp (2 * A * J + 1) := Finset.sum_le_sum fun ρ _ => epsilon_bound_2 ρ v
      _ = Real.exp (2 * A * J + 1 + Real.log d) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Real.exp_add (2 * A * J + 1),
          Real.exp_log (by linarith)]
        ring
  have exp_bound_at_place : ∀ v : InfinitePlace F, Real.exp (2 * A * J - 2) ≤ v ((∑ ρ, ε ρ : 𝓞 F) : F) :=
      fun v => by
    rw [sum_coe_omega_to_F, ← Finset.add_sum_erase _ _ (Finset.mem_univ (num v))]
    have h_prod_bound_2 : v (∑ ρ ∈ Finset.univ.erase (num v), (ε ρ : F)) ≤
        Real.exp (exponential_error_bound_height_and_lattice_definitions F d + Real.log d) := by
      calc v (∑ ρ ∈ Finset.univ.erase (num v), (ε ρ : F))
          ≤ ∑ ρ ∈ Finset.univ.erase (num v), v (ε ρ : F) := v.1.sum_le _ _
        _ ≤ ∑ sum_bound_index ∈ Finset.univ.erase (num v), Real.exp (exponential_error_bound_height_and_lattice_definitions F d) :=
            Finset.sum_le_sum fun ρ hρ => hε0 ρ v (Finset.ne_of_mem_erase hρ).symm
        _ ≤ d * Real.exp (exponential_error_bound_height_and_lattice_definitions F d) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
            have := Finset.card_erase_le (s := (Finset.univ : Finset (Fin d))) (a := num v)
            rw [Finset.card_univ, Fintype.card_fin] at this
            exact_mod_cast this
        _ = Real.exp (exponential_error_bound_height_and_lattice_definitions F d + Real.log d) := by
            rw [Real.exp_add, Real.exp_log (by linarith)]; ring
    have h3 := place_subadditivity v (ε (num v) : F) (∑ ρ ∈ Finset.univ.erase (num v), (ε ρ : F))
    have h4 := exp_difference_lower_bound (a := 2 * A * J - 1) (b := exponential_error_bound_height_and_lattice_definitions F d + Real.log d)
        (by linarith)
    rw [show 2 * A * J - 1 - 1 = 2 * A * J - 2 by ring] at h4
    linarith [h_exp_bound_2 v]

  have h_psi_eq : ∀ v : InfinitePlace F, v (((∑ ρ, ε ρ) ^ scaled_product_param N q d t * θ : 𝓞 F) : F) =
      v ((∑ ρ, ε ρ : 𝓞 F) : F) ^ scaled_product_param N q d t * v (θ : F) := fun v => place_power_mul_homomorphism v _ _ _
  have psi_positive : ∀ v : InfinitePlace F, 0 < v (((∑ ρ, ε ρ) ^ scaled_product_param N q d t * θ : 𝓞 F) : F) := fun v => by
    rw [h_psi_eq]
    exact mul_pos (pow_pos ((Real.exp_pos _).trans_le (exp_bound_at_place v)) _)
      ((Real.exp_pos _).trans_le (h_exp_bound_7 v))
  refine ⟨num, ε, θ, ⟨num.injective, epsilon_zero_outside, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  ·
    intro b i
    refine place_bound_implies_height_bound (mul_nonneg (by positivity) j_squared_eq_neg_one) fun v => (hyv v b i).trans ?_
    exact Real.exp_le_exp.mpr (by linarith)
  ·
    intro ρ
    refine place_bound_implies_height_bound (mul_nonneg (by linarith) j_squared_eq_neg_one) fun v => (epsilon_bound_2 ρ v).trans ?_
    exact Real.exp_le_exp.mpr (by linarith)
  ·
    refine place_bound_implies_height_bound (mul_nonneg (by linarith) j_squared_eq_neg_one) fun v => (h_place_bound_8 v).trans ?_
    exact Real.exp_le_exp.mpr (by linarith [h_ideal_lower_bound v])
  ·
    intro w i b
    refine place_bound_implies_height_bound (mul_nonneg (by linarith [form_preservation_diophantine w i]) j_squared_eq_neg_one) fun v => ?_
    rw [place_mul_homomorphism, height_bound_bilinear]
    by_cases boolean_component_weight : v = w
    · subst boolean_component_weight
      calc v (ε (num v) : F) * v (matrix_row_vector_product B (h_infinite_place v) i fun j => ((y b j : 𝓞 F) : F))
          ≤ Real.exp (2 * A * J + 1) * Real.exp (c v i * J) :=
            mul_le_mul (place_exp_bound v) (hL v i b) (apply_nonneg _ _) (Real.exp_pos _).le
        _ ≤ _ := by rw [← Real.exp_add, Real.exp_le_exp]; linarith
    · have kernel_nonzero : num v ≠ num w := fun h => boolean_component_weight (num.injective h)
      calc v (ε (num w) : F) * v (matrix_row_vector_product B (h_infinite_place w) i fun j => ((y b j : 𝓞 F) : F))
          ≤ Real.exp (exponential_error_bound_height_and_lattice_definitions F d) * ((N : ℝ) * max_house_of_matrix_entries B * Real.exp (J + Y)) :=
            mul_le_mul (hε0 _ v kernel_nonzero)
              (matrix_vector_dot_val_bound B (h_infinite_place w) i v (y b) h_alg_indep_apply.le (fun j => b_lt_h v _ i j)
                  (fun j => hyv v b j))
              (apply_nonneg _ _) (Real.exp_pos _).le
        _ = Real.exp (exponential_error_bound_height_and_lattice_definitions F d + Real.log N + Real.log (max_house_of_matrix_entries B) + (J + Y)) := by
            simp only [Real.exp_add, Real.exp_log h_pos_n, Real.exp_log h_alg_indep_apply]; ring
        _ ≤ _ := Real.exp_le_exp.mpr (by linarith [h_scaled_mul_le w i])
  ·
    intro w
    refine place_bound_implies_height_bound (mul_nonneg (by linarith [wronskian_valuation_bounds w]) j_squared_eq_neg_one) fun v => ?_
    rw [place_mul_homomorphism]
    by_cases boolean_component_weight : v = w
    · subst boolean_component_weight
      calc v (ε (num v) : F) * v (θ : F)
          ≤ Real.exp (2 * A * J + 1) * Real.exp ((A - auxiliary_real_expression_def q t (c v)) * J + 1) :=
            mul_le_mul (place_exp_bound v) (h_place_bound_8 v) (apply_nonneg _ _) (Real.exp_pos _).le
        _ ≤ _ := by rw [← Real.exp_add, Real.exp_le_exp]; linarith
    · have kernel_nonzero : num v ≠ num w := fun h => boolean_component_weight (num.injective h)
      calc v (ε (num w) : F) * v (θ : F)
          ≤ Real.exp (exponential_error_bound_height_and_lattice_definitions F d) * Real.exp ((A - auxiliary_real_expression_def q t (c v)) * J + 1) :=
            mul_le_mul (hε0 _ v kernel_nonzero) (h_place_bound_8 v) (apply_nonneg _ _) (Real.exp_pos _).le
        _ ≤ _ := by rw [← Real.exp_add, Real.exp_le_exp]; linarith [diff_times_j_bound w v]
  ·
    have hee : 1 / (2 * e) * e = 1 / 2 := by field_simp
    have h_half_e_j_eq : 1 / (2 * e) * e * J = J / 2 := by rw [hee]; ring
    have log_le_id_2 : e * (1 + Real.log d) ≤ e * Z :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    refine place_bound_implies_height_bound (mul_nonneg (add_nonneg (mul_nonneg (by linarith) (by linarith))
        (by linarith))
      j_squared_eq_neg_one) fun v => ?_
    rw [h_psi_eq]
    have h_theta_bound : v (θ : F) ≤ Real.exp (2 * A * J) :=
      (h_place_bound_8 v).trans (Real.exp_le_exp.mpr (by linarith [h_ideal_lower_bound v]))
    calc v ((∑ ρ, ε ρ : 𝓞 F) : F) ^ scaled_product_param N q d t * v (θ : F)
        ≤ Real.exp (2 * A * J + 1 + Real.log d) ^ scaled_product_param N q d t * Real.exp (2 * A * J) :=
          mul_le_mul (pow_le_pow_left₀ (apply_nonneg _ _) (h_sum_bound_12 v) _) h_theta_bound (apply_nonneg _ _)
            (by positivity)
      _ = Real.exp (e * (2 * A * J + 1 + Real.log d) + 2 * A * J) := by
          rw [← Real.exp_nat_mul, ← Real.exp_add]
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  ·
    intro h0
    obtain ⟨v⟩ := (inferInstance : Nonempty (InfinitePlace F))
    have hpos := psi_positive v
    rw [h0] at hpos
    simp at hpos

  ·
    have hnorm : |(Algebra.norm ℤ ((∑ ρ, ε ρ) ^ scaled_product_param N q d t * θ) : ℝ)| =
        ∏ v : InfinitePlace F, v (((∑ ρ, ε ρ) ^ scaled_product_param N q d t * θ : 𝓞 F) : F) ^ v.mult := by
      rw [InfinitePlace.prod_eq_abs_norm, ← Algebra.coe_norm_int, Rat.cast_abs, Rat.cast_intCast]
    have log_place_lower_bound : ∀ v : InfinitePlace F, (2 * A * J - 2) * e + ((A - auxiliary_real_expression_def q t (c v)) * J - 1) ≤
        Real.log (v (((∑ ρ, ε ρ) ^ scaled_product_param N q d t * θ : 𝓞 F) : F)) := fun v => by
      have hs0 := (Real.exp_pos _).trans_le (exp_bound_at_place v)
      have h_siegel_exists := (Real.exp_pos _).trans_le (h_exp_bound_7 v)
      rw [h_psi_eq, Real.log_mul (pow_pos hs0 _).ne' h_siegel_exists.ne', Real.log_pow, ← he]
      have h1 : 2 * A * J - 2 ≤ Real.log (v ((∑ ρ, ε ρ : 𝓞 F) : F)) :=
        (Real.le_log_iff_exp_le hs0).mpr (exp_bound_at_place v)
      have h2 : (A - auxiliary_real_expression_def q t (c v)) * J - 1 ≤ Real.log (v (θ : F)) :=
        (Real.le_log_iff_exp_le h_siegel_exists).mpr (h_exp_bound_7 v)
      have h3 := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ e)
      linarith
    have h_nonzero_conductor : (∑ v : InfinitePlace F, (v.mult : ℝ)) = d := by
      rw [← hd]
      exact_mod_cast InfinitePlace.sum_mult_eq
    have hsplit : ∑ v : InfinitePlace F, (v.mult :
        ℝ) * ((2 * A * J - 2) * e + ((A - auxiliary_real_expression_def q t (c v)) * J - 1))
        = ((2 * A * J - 2) * e + A * J - 1 - N * s * J) * ∑ v : InfinitePlace F, (v.mult : ℝ)
          - l * J * ∑ v : InfinitePlace F, ∑ i, (v.mult : ℝ) * c v i := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [← Finset.mul_sum, hg]
      ring
    have j_le_exp_t : 2 * e + 1 ≤ J := by
      have := mul_le_mul_of_nonneg_left hZ2 (by linarith : (0 : ℝ) ≤ 2 * e)
      linarith
    have nonneg_product : (d : ℝ) * (2 * e + 1) ≤ d * J := mul_le_mul_of_nonneg_left j_le_exp_t (by linarith)
    rw [hnorm, Real.log_prod (fun v _ => (pow_pos (psi_positive v) _).ne')]
    simp only [Real.log_pow]
    calc _ ≤ ∑ v : InfinitePlace F, (v.mult :
          ℝ) * ((2 * A * J - 2) * e + ((A - auxiliary_real_expression_def q t (c v)) * J - 1)) := by
          rw [hsplit, h_nonzero_conductor]; linarith
      _ ≤ _ := Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (log_place_lower_bound v) (Nat.cast_nonneg _)

theorem main_result_unconditional_witt_vector_filtration_2 : infinite_place_bound_exists_witt_vector_filtration_2 bound_expression_witt_vector_filtration_2 :=
  main_result_with_hypothesis_witt_vector_filtration_2 approximation_by_integer_element_polynomial_system_degree_bounds_2

end multivariate_polynomial_homogeneous.polynomial_system_degree_bounds.witt_vector_filtration_2
