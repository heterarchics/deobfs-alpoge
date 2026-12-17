module
public import Proofs.dual_basis_determinant_heights

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.heights_valuations_kahler
open NumberField Module Polynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding diophantine_approximation_height_bounds

section measure_minkowski_constructions
variable {F : Type} [Field F] [NumberField F]

private lemma height_mul_le_add_heights_valuations_kahler_3 (x y : F) : ht (x * y) ≤ ht x + ht y := by
  have hF : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  unfold ht
  rw [← add_div]
  exact div_le_div_of_nonneg_right (Height.logHeight₁_mul_le x y) hF.le

private lemma height_add_le_add_log2 (x y : F) : ht (x + y) ≤ ht x + ht y + Real.log 2 := by
  have hF : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have level_weight : ((Height.totalWeight F : ℕ) : ℝ) = finrank ℚ F := by
    exact_mod_cast NumberField.totalWeight_eq_finrank F
  have h := Height.logHeight₁_add_le x y
  rw [level_weight] at h
  unfold ht
  rw [div_le_iff₀ hF, add_mul, add_mul, div_mul_cancel₀ _ hF.ne', div_mul_cancel₀ _ hF.ne']
  linarith

private lemma height_inv_eq_heights_valuations_kahler (x : F) : ht x⁻¹ = ht x := by
  unfold ht
  rw [Height.logHeight₁_inv]

private lemma height_nat_cast_le_heights_valuations_kahler_2 (n : ℕ) : ht (n : F) ≤ n := by
  induction n with
  | zero => simp [ht]
  | succ k ih =>
    push_cast
    have h1 := height_add_le_add_log2 (k : F) 1
    have h2 : ht (1 : F) = 0 := by simp [ht]
    have h3 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      linarith
    linarith

end measure_minkowski_constructions

private lemma nat_poly_bound_mn {m n : ℕ} (hm : m ≤ n) : (m + 1) * (2 * n) ≤ (n + 2) ^ 12 := by
  have a : (m + 1) * (2 * n) ≤ (n + 2) * ((n + 2) * (n + 2)) :=
    Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega))
  have b : (n + 2) * ((n + 2) * (n + 2)) = (n + 2) ^ 3 := by ring
  have c : (n + 2) ^ 3 ≤ (n + 2) ^ 12 := Nat.pow_le_pow_right (by omega) (by norm_num)
  omega

private lemma real_poly_bound_mnH {m n : ℕ} {H : ℝ} (hH : 0 ≤ H) (hm : m ≤ n) :
    ((m : ℝ) + 1 + 2 * n + 2) ^ 4 * (1 + H) + ((m : ℝ) + 1) ≤ ((n : ℝ) + 2) ^ 12 * (1 + H) := by
  have hmn : (m : ℝ) ≤ n := by exact_mod_cast hm
  have quadratic_form_real_part_nonnegativity : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  set x : ℝ := (n : ℝ) + 2 with hx
  have hx2 : 2 ≤ x := by linarith
  have h0 : 0 ≤ (m : ℝ) + 1 + 2 * n + 2 := by positivity
  have h1 : (m : ℝ) + 1 + 2 * n + 2 ≤ x ^ 2 := by nlinarith
  have h2 : ((m : ℝ) + 1 + 2 * n + 2) ^ 4 ≤ x ^ 8 := by
    calc ((m : ℝ) + 1 + 2 * n + 2) ^ 4 ≤ (x ^ 2) ^ 4 := pow_le_pow_left₀ h0 h1 4
      _ = x ^ 8 := by ring
  have pow_k_eq_16 : (16 : ℝ) ≤ x ^ 4 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hx2 4
    norm_num at this
    exact this
  have h_x_le_pow8 : x ≤ x ^ 8 := by
    calc x = x ^ 1 := (pow_one x).symm
      _ ≤ x ^ 8 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have z_sub_x_ne_zero : 0 ≤ x ^ 8 := by positivity
  have h3 : x ^ 8 + x ≤ x ^ 12 := by
    have : x ^ 8 * 16 ≤ x ^ 8 * x ^ 4 := mul_le_mul_of_nonneg_left pow_k_eq_16 z_sub_x_ne_zero
    have e : x ^ 8 * x ^ 4 = x ^ 12 := by ring
    linarith
  have one_le_h : 0 ≤ 1 + H := by linarith
  have ceiling_quotient_formula := mul_le_mul_of_nonneg_right h2 one_le_h
  have degree_formula_local_embedding_approximation := mul_le_mul_of_nonneg_right h3 one_le_h
  have unit_shift_lemma : 0 ≤ x * H := by positivity
  nlinarith

theorem mobius_dual_basis_main : main_implication_dual := by
  intro h_intro_7 h_intro_48 F K _ _ _ _ 𝓑 n H hH hm hd hT
  obtain ⟨kernel_nonzero, h_matrix_identity_2⟩ := h_intro_7 F K 𝓑
  set T : Matrix (Fin (𝓑.m + 1)) (Fin (𝓑.m + 1)) F[X] :=
    Matrix.of fun l l' => 𝓑.table l l' 0 with ht_def
  have total_coeff_degree : ∀ i j, (T i j).natDegree ≤ 2 * n := by
    intro i j
    by_cases h0 : 𝓑.table i j 0 = 0
    · simp [T, h0]
    · have h := 𝓑.hermite_degree_bound i j 0 h0
      rw [𝓑.d_zero] at h
      have hi := hd i
      have hj := hd j
      simp only [T, Matrix.of_apply]
      omega
  have h_approx_bound_11 : ∀ i j k, ht ((T i j).coeff k) ≤ H := fun i j k => hT i j 0 k
  obtain ⟨coeff_degree_bound_2, h_witness_53, hadj⟩ := h_intro_48 F (𝓑.m + 1) (2 * n) T H hH total_coeff_degree h_approx_bound_11
  have hD : (𝓑.m + 1) * (2 * n) ≤ degree_height_exponent n := nat_poly_bound_mn hm
  have hB := real_poly_bound_mnH (H := H) hH hm
  have hm0 : (0 : ℝ) ≤ (𝓑.m : ℝ) + 1 := by positivity
  have hs : ht ((𝓑.m + 1 : F)⁻¹) ≤ (𝓑.m : ℝ) + 1 := by
    rw [height_inv_eq_heights_valuations_kahler]
    have h := height_nat_cast_le_heights_valuations_kahler_2 (F := F) (𝓑.m + 1)
    push_cast at h
    exact h
  refine ⟨T.det, fun l b => C ((𝓑.m + 1 : F)⁻¹) * T.adjugate b l, kernel_nonzero, coeff_degree_bound_2.trans hD,
    fun j => ?_, fun l b => ⟨(natDegree_C_mul_le _ _).trans ((hadj b l).1.trans hD), fun j => ?_⟩,
    fun l => h_matrix_identity_2 l⟩
  · have h := h_witness_53 j
    unfold degree_height_exponent
    push_cast at h ⊢
    linarith
  · rw [coeff_C_mul]
    have h1 := height_mul_le_add_heights_valuations_kahler_3 ((𝓑.m + 1 : F)⁻¹) ((T.adjugate b l).coeff j)
    have h2 := (hadj b l).2 j
    unfold degree_height_exponent
    push_cast at h2 ⊢
    linarith

end valuation_height_bounds_3.heights_valuations_kahler
