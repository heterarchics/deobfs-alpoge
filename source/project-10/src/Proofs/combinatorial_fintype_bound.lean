module
public import Proofs.bounded_degree_polynomial_finiteness

@[expose] public section

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.height_bound_implications.filtered_submodule_main_theorem
open entropy_decomposition_determinant MvPolynomial bounded_height_framework.height_bound_implications.Core matrix_construction_exists

theorem combinatorial_bound_with_fintype (hSM : shifted_basis_existence_property) (σ : Type) [Fintype σ] (κ m k M : ℕ) [Fintype (homogeneous_exponent_type σ κ)]
    [DecidableEq (homogeneous_exponent_type σ κ)] (hm : 0 < m) (h_frame_scalar : Fintype.card (homogeneous_exponent_type σ κ) ≤ M) :
    matrix_construction_unconditional σ κ m k (param_M_m_formula M m) (factorial_plus_M M) := by
  intro J x v left_kernel_of_one_minus_eps hx boolean_component_weight h_vec_mul_zero hH
  obtain ⟨N, hN⟩ : ∃ N, Fintype.card (homogeneous_exponent_type σ κ) = N := ⟨_, rfl⟩
  rw [hN] at h_frame_scalar
  have hNM : (N : ℝ) ≤ M := by exact_mod_cast h_frame_scalar
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h_height_error_eq : ((param_M_m_formula M m : ℕ) : ℝ) = 2 * m * M * (M + 1) ^ 2 + (M + 1) ^ 2 + 1 := by
    unfold param_M_m_formula; push_cast; ring
  rw [h_height_error_eq] at left_kernel_of_one_minus_eps
  have hP0 : (0 : ℝ) ≤ 2 * m * M * (M + 1) ^ 2 := by positivity
  have omega1_relation : (0 : ℝ) ≤ M := by positivity
  have hQ : (M : ℝ) + 1 ≤ (M + 1) ^ 2 := le_self_pow₀ (by linarith) two_ne_zero
  have hJ1 : 1 ≤ J := by linarith
  have j_squared_eq_neg_one : 0 ≤ J := by linarith
  have h_commute : (N : ℝ) < J := by linarith
  have height_sum_bound_3 : (N : ℝ) * (N + 1) ^ 2 * (2 * m) ≤ J := by
    have h1 : (N : ℝ) * (N + 1) ^ 2 ≤ M * (M + 1) ^ 2 := by gcongr
    have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 2 * m)
    linarith [show (M : ℝ) * (M + 1) ^ 2 * (2 * m) = 2 * m * M * (M + 1) ^ 2 by ring]
  have h_sq_le_j : ((N : ℝ) + 1) ^ 2 ≤ 2 * J := by
    have : ((N : ℝ) + 1) ^ 2 ≤ (M + 1) ^ 2 := by gcongr
    linarith
  obtain ⟨X, hX⟩ : ∃ X, Real.exp (J / (2 * m)) = X := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, Real.exp (J / (4 * m)) = E := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℕ, ⌊Real.exp (J / m)⌋₊ = B := ⟨_, rfl⟩
  have hX2 : X ^ 2 = Real.exp (J / m) := by
    rw [← hX, sq, ← Real.exp_add]; congr 1; field_simp; ring
  have implies_euclidean_plane : E ^ 2 = X := by
    rw [← hE, ← hX, sq, ← Real.exp_add]; congr 1; field_simp; ring
  have fourier_parity : 1 ≤ E := by rw [← hE]; exact Real.one_le_exp (by positivity)
  have hc0 : (0 : ℝ) ≤ N * (N + 1) ^ 2 := by positivity
  have h_analytic_at_3 : (N : ℝ) * (N + 1) ^ 2 + 1 ≤ X := by
    have h1 : (N : ℝ) * (N + 1) ^ 2 ≤ J / (2 * m) := by
      rw [le_div_iff₀ (by positivity)]; exact height_sum_bound_3
    have h2 := Real.add_one_le_exp (J / (2 * m))
    rw [hX] at h2
    linarith
  have b_le_g_sub_u : (B : ℝ) ≤ Real.exp (J / m) := by rw [← hB]; exact Nat.floor_le (Real.exp_pos _).le
  have h_exp_bound : Real.exp (J / m) < B + 1 := by rw [← hB]; exact Nat.lt_floor_add_one _
  have hX1 : 1 ≤ X := by linarith
  have c_le_x : (N : ℝ) * (N + 1) ^ 2 * X ≤ B := by
    have h1 := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ X - N * (N + 1) ^ 2 by linarith)
      (by linarith : (0 : ℝ) ≤ X)
    have h3 : X * (X - N * (N + 1) ^ 2) = X ^ 2 - N * (N + 1) ^ 2 * X := by ring
    have h4 : X ^ 2 < B + 1 := by rw [hX2]; exact h_exp_bound
    linarith
  have h_b_pos : (0 : ℝ) < B := by
    have h1 : 1 ≤ X ^ 2 := one_le_pow₀ hX1
    have h4 : X ^ 2 < B + 1 := by rw [hX2]; exact h_exp_bound
    linarith
  have b_pos_x : 0 < B := by exact_mod_cast h_b_pos
  have hv1 : (1 : ℝ) ≤ v := by exact_mod_cast (show (1 : ℤ) ≤ v from boolean_component_weight)
  rw [integer_log_equals_real_log (show (1 : ℤ) ≤ v from boolean_component_weight)] at h_vec_mul_zero ⊢
  have exp_le_v : Real.exp ((κ * k + 2) * J) ≤ v := (Real.le_log_iff_exp_le (by linarith)).1 h_vec_mul_zero
  have transition_matrix_existence : (0 : ℝ) ≤ κ * k := by positivity
  have h_log_bound : 2 * J ≤ Real.log v := by
    have h1 : ((κ : ℝ) * k + 2) * J = κ * k * J + 2 * J := by ring
    have h2 : (0 : ℝ) ≤ κ * k * J := mul_nonneg transition_matrix_existence j_squared_eq_neg_one
    linarith
  have h_index_set_def : J ≤ Real.log v := by linarith
  have h_log_nonneg_10 : 0 ≤ Real.log v := by linarith
  have hU' : ((v.toNat : ℕ) : ℤ) = v := Int.toNat_of_nonneg boolean_component_weight.le
  have u_r_nonneg : ((v.toNat : ℕ) : ℝ) = v := by rw [← Int.cast_natCast, hU']
  obtain ⟨ξ, h_xi_def⟩ : ∃ ξ : homogeneous_exponent_type σ κ → ℤ, ξ = fun i => eval x (monomial i.1 1) := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, Real.exp (κ * (k * J)) = P := ⟨_, rfl⟩
  have hP1 : 1 ≤ P := by rw [← hP]; exact Real.one_le_exp (by positivity)
  have hξ : ∀ i, |(ξ i : ℝ)| ≤ P := by
    intro i
    have h := eval_monomial_exp_bound x i.1 (k * J) hx
    rw [i.2, hP] at h
    rw [h_xi_def]
    exact h
  have hind : ∀ μ : homogeneous_exponent_type σ κ → ℤ, (∀ i, |μ i| ≤ (B : ℤ)) → ∑ i, μ i * ξ i = 0 → μ = 0 := by
    intro μ hμ hsum
    by_contra kernel_nonzero
    apply hH
    refine ⟨mv_poly_from_bounded_degree_coeffs μ, ?_, mv_poly_is_homogeneous μ,
      ⟨(mv_poly_is_homogeneous μ).totalDegree_le, ?_⟩, ?_⟩
    · obtain ⟨i, hi⟩ : ∃ i, μ i ≠ 0 := by
        by_contra h
        exact kernel_nonzero (funext fun i => not_not.1 fun hi => h ⟨i, hi⟩)
      intro h0
      apply hi
      rw [← mv_poly_coeff_from_bounded_degree μ i, h0]
      simp
    · intro a
      have h_deg : |((mv_poly_from_bounded_degree_coeffs μ).coeff a : ℝ)| ≤ Real.exp (J / m) := by
        rcases mv_poly_coeff_either_zero_or_in_range μ a with h | ⟨i, h⟩
        · rw [h]; simp only [Int.cast_zero, abs_zero]; exact (Real.exp_pos _).le
        · rw [h]
          have : |(μ i : ℝ)| ≤ (B : ℝ) := by exact_mod_cast hμ i
          linarith
      have h := log_bound_of_abs_le_exp (by positivity) h_deg
      rw [le_div_iff₀ hm0] at h
      linarith
    · rw [mv_poly_eval_from_bounded_degree]
      simpa [h_xi_def] using hsum
  have h_sum_eq_7 : (B : ℝ) * ∑ i, |(ξ i : ℝ)| < v := by
    have hs : ∑ i, |(ξ i : ℝ)| ≤ N * P := by
      calc ∑ i, |(ξ i : ℝ)| ≤ ∑ _i : homogeneous_exponent_type σ κ, P := Finset.sum_le_sum (fun i _ => hξ i)
        _ = N * P := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hN]
    have exp_nilpotent_intertiner : Real.exp (J / m) ≤ Real.exp J := Real.exp_le_exp.2 (div_le_self j_squared_eq_neg_one hm1)
    have prod_le_exp_sum : (N : ℝ) < Real.exp J := lt_of_lt_of_le h_commute (by linarith [Real.add_one_le_exp J])
    calc (B : ℝ) * ∑ i, |(ξ i : ℝ)| ≤ Real.exp (J / m) * (N * P) :=
          mul_le_mul b_le_g_sub_u hs (Finset.sum_nonneg (fun i _ => abs_nonneg _)) (Real.exp_pos _).le
      _ ≤ Real.exp J * (N * P) := mul_le_mul_of_nonneg_right exp_nilpotent_intertiner (by positivity)
      _ < Real.exp J * (Real.exp J * P) :=
          mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right prod_le_exp_sum (by linarith)) (Real.exp_pos _)
      _ = Real.exp ((κ * k + 2) * J) := by rw [← hP, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ ≤ v := exp_le_v
  have h_sum_eq_one : (B : ℤ) * ∑ i, |ξ i| < ((v.toNat : ℕ) : ℤ) := by
    rw [hU']
    exact_mod_cast h_sum_eq_7
  obtain ⟨t, w, ht, det_bound_divisibility, hy, hw⟩ := hSM (homogeneous_exponent_type σ κ) ξ v.toNat B b_pos_x h_sum_eq_one hind
  rw [hN] at hy hw
  have v_le_bound_expr : ((N : ℝ) + 1) * √((N : ℝ) / B) * E ≤ 1 := by
    have hs : √((N : ℝ) / B) ≤ 1 / ((N + 1) * E) := by
      rw [show (1 : ℝ) / ((N + 1) * E) = √((1 / ((N + 1) * E)) ^ 2) from
        (Real.sqrt_sq (by positivity)).symm]
      apply Real.sqrt_le_sqrt
      rw [div_pow, one_pow, mul_pow, implies_euclidean_plane, div_le_div_iff₀ h_b_pos (by positivity)]
      calc (N : ℝ) * (((N : ℝ) + 1) ^ 2 * X) = (N : ℝ) * ((N : ℝ) + 1) ^ 2 * X := by ring
        _ ≤ (B : ℝ) := c_le_x
        _ = 1 * (B : ℝ) := by ring
    calc ((N : ℝ) + 1) * √((N : ℝ) / B) * E ≤ (N + 1) * (1 / ((N + 1) * E)) * E := by gcongr
      _ = 1 := by field_simp
  have h_y_witness : ∀ b i, |((((t b : ℤ) * ξ i + v * w b i : ℤ)) : ℝ)| * E ≤ v := by
    intro b i
    have h := hy b i
    rw [hU', u_r_nonneg] at h
    calc |((((t b : ℤ) * ξ i + v * w b i : ℤ)) : ℝ)| * E ≤ (v * ((N + 1) * √((N : ℝ) / B))) * E :=
          mul_le_mul_of_nonneg_right h (by linarith)
      _ = v * ((N + 1) * √((N : ℝ) / B) * E) := by ring
      _ ≤ v * 1 := mul_le_mul_of_nonneg_left v_le_bound_expr (by linarith)
      _ = v := mul_one _
  have hyv : ∀ b i, |((t b : ℤ) * ξ i + v * w b i)| ≤ v := by
    intro b i
    have h := h_y_witness b i
    have h0 := abs_nonneg ((((t b : ℤ) * ξ i + v * w b i : ℤ)) : ℝ)
    have : |((((t b : ℤ) * ξ i + v * w b i : ℤ)) : ℝ)| ≤ v := (le_mul_of_one_le_right h0 fourier_parity).trans h
    exact_mod_cast this
  refine ⟨fun b => (t b : ℤ), w, fun b i => (t b : ℤ) * ξ i + v * w b i, ?_, ?_, ?_, ?_⟩
  · intro b i
    simp only [h_xi_def]
  · rw [hU'] at det_bound_divisibility
    exact det_bound_divisibility
  ·
    have h_det_prod_eq := Matrix.det_le (abv := AbsoluteValue.abs)
      (A := Matrix.of fun b i => (t b : ℤ) * ξ i + v * w b i) (x := v)
      (fun b i => by rw [AbsoluteValue.abs_apply, Matrix.of_apply]; exact hyv b i)
    rw [AbsoluteValue.abs_apply, hN, nsmul_eq_mul] at h_det_prod_eq
    have h_det_eq_one : |(((Matrix.of fun b i => (t b : ℤ) * ξ i + v * w b i).det : ℤ) : ℝ)| ≤
        (N.factorial : ℝ) * (v : ℝ) ^ N := by exact_mod_cast h_det_prod_eq
    apply log_bound_of_abs_le_exp (mul_nonneg (Nat.cast_nonneg _) h_log_nonneg_10)
    rw [show ((factorial_plus_M M : ℕ) : ℝ) = (M.factorial : ℝ) + M by unfold factorial_plus_M; push_cast; ring]
    rw [add_mul, Real.exp_add, Real.exp_nat_mul (Real.log v) M, Real.exp_log (by linarith)]
    have h_log_nonneg_5 : 1 ≤ Real.log v := by linarith
    have hf1 : (N.factorial : ℝ) ≤ M.factorial := by exact_mod_cast Nat.factorial_le h_frame_scalar
    have hf2 : (M.factorial : ℝ) + 1 ≤ Real.exp (M.factorial * Real.log v) := by
      have h1 := Real.add_one_le_exp (M.factorial : ℝ)
      have h2 : Real.exp (M.factorial : ℝ) ≤ Real.exp (M.factorial * Real.log v) := by
        apply Real.exp_le_exp.2
        have : (0 : ℝ) ≤ M.factorial := by positivity
        exact le_mul_of_one_le_right this h_log_nonneg_5
      linarith
    have house_pow_le_pow_house : (v : ℝ) ^ N ≤ (v : ℝ) ^ M := pow_le_pow_right₀ hv1 h_frame_scalar
    calc |(((Matrix.of fun b i => (t b : ℤ) * ξ i + v * w b i).det : ℤ) : ℝ)|
        ≤ (N.factorial : ℝ) * (v : ℝ) ^ N := h_det_eq_one
      _ ≤ Real.exp (M.factorial * Real.log v) * (v : ℝ) ^ M :=
          mul_le_mul (by linarith) house_pow_le_pow_house (by positivity) (Real.exp_pos _).le
  · intro b i
    refine ⟨?_, ?_, ?_⟩
    ·
      have hA : 0 ≤ Real.log v - J / (4 * m) := by
        have : J / (4 * m) ≤ J := div_le_self j_squared_eq_neg_one (by linarith)
        linarith
      apply log_bound_of_abs_le_exp hA
      rw [Real.exp_sub, Real.exp_log (by linarith), hE, le_div_iff₀ (by linarith)]
      exact h_y_witness b i
    ·
      apply log_bound_of_abs_le_exp h_log_nonneg_10
      rw [Real.exp_log (by linarith), Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _), ← u_r_nonneg]
      exact_mod_cast (ht b).le
    ·
      apply log_bound_of_abs_le_exp h_log_nonneg_10
      rw [Real.exp_log (by linarith)]
      have hw' : |(w b i : ℝ)| ≤ |(ξ i : ℝ)| + ((N : ℝ) + 1) ^ 2 := by exact_mod_cast hw b i
      have h_exp_bound_2 : P * Real.exp (2 * J) ≤ v := by
        calc P * Real.exp (2 * J) = Real.exp ((κ * k + 2) * J) := by
              rw [← hP, ← Real.exp_add]; congr 1; ring
          _ ≤ v := exp_le_v
      have h1 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (2 * J)) (by linarith : (0 : ℝ) ≤ P)
      have h2 := mul_nonneg (sub_nonneg.2 hP1) j_squared_eq_neg_one
      have h3 : P * (2 * J + 1) = 2 * (P * J) + P := by ring
      have h4 : (P - 1) * J = P * J - J := by ring
      linarith [hξ i]

end bounded_height_framework.height_bound_implications.filtered_submodule_main_theorem
