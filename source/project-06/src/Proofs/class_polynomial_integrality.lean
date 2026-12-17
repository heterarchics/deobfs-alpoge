module

public import Proofs.integral_poly_coeff_existence
public import Proofs.q_polynomial_range
public import Proofs.rational_integral_is_integer
public import Proofs.j_function_range
public import Proofs.qseries_cusp_limits
public import Proofs.modular_forms_q_expansion
public import Proofs.sl2_mobius_realization

@[expose] public section

open UpperHalfPlane Polynomial ModularForm

open scoped MatrixGroups

noncomputable section

namespace modular_forms_q_expansion

theorem coeff_exists_integer_polynomial (m k : ℕ) :
    ∃ P : ℤ[X], ∀ τ,
      (class_polynomial m τ).coeff k = (P.map (Int.castRingHom ℂ)).eval (e4_cubed_over_discriminant τ) := by
  obtain ⟨P₁, hint, h₁⟩ := exists_integral_poly_for_coeff_sequence m k
  obtain ⟨P₂, h₂⟩ := coeff_is_polynomial_in_j m k
  have hP : P₁ = P₂.map (algebraMap ℚ ℂ) := polynomial_identity_on_j_range fun τ ↦ by rw [← h₁, h₂]
  have hl : P₁ ∈ Polynomial.lifts (Int.castRingHom ℂ) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    obtain ⟨z, hz⟩ := rational_integral_is_integer_modular_forms_q_expansion (hint n)
      ⟨P₂.coeff n, by rw [hP, Polynomial.coeff_map]; rfl⟩
    exact ⟨z, by simp [hz]⟩
  obtain ⟨P, p_eq_maximal_ideal⟩ := Polynomial.mem_lifts _ |>.mp hl
  exact ⟨P, fun τ ↦ by rw [p_eq_maximal_ideal, h₁]⟩

def chosen_integer_polynomial (m k : ℕ) : ℤ[X] :=
  (coeff_exists_integer_polynomial m k).choose

theorem coeff_eval_chosen_polynomial (m k : ℕ) (τ : ℍ) :
    (class_polynomial m τ).coeff k =
      ((chosen_integer_polynomial m k).map (Int.castRingHom ℂ)).eval (e4_cubed_over_discriminant τ) :=
  (coeff_exists_integer_polynomial m k).choose_spec τ

def aggregating_integer_polynomial (m : ℕ) : ℤ[X] :=
  ∑ k ∈ Finset.range ((divisors_antidiagonal_triple_set m).card + 1), X ^ k * chosen_integer_polynomial m k

theorem aggregating_poly_product_formula (m : ℕ) (τ : ℍ) :
    ((aggregating_integer_polynomial m).map (Int.castRingHom ℂ)).eval (e4_cubed_over_discriminant τ) =
      ∏ x ∈ divisors_antidiagonal_triple_set m, (e4_cubed_over_discriminant τ - e4_cubed_over_discriminant (triple_to_upper_half_plane x τ)) := by
  have H_product_rule : ∏ x ∈ divisors_antidiagonal_triple_set m, (e4_cubed_over_discriminant τ - e4_cubed_over_discriminant (triple_to_upper_half_plane x τ)) =
      (class_polynomial m τ).eval (e4_cubed_over_discriminant τ) := by
    simp [class_polynomial, Polynomial.eval_prod]
  rw [H_product_rule, Polynomial.eval_eq_sum_range (p := class_polynomial m τ), modular_polynomial_degree]
  simp only [aggregating_integer_polynomial, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [coeff_eval_chosen_polynomial, mul_comm]

theorem leading_coeff_is_unit {m : ℕ} (hm : 0 < m) (hsq : ¬IsSquare m) :
    IsUnit (aggregating_integer_polynomial m).leadingCoeff := by
  obtain ⟨a, c, hc, he⟩ := main_existence_theorem_modular_forms_q_expansion hm hsq
  obtain ⟨total_coeff_degree, hcoeff⟩ := qseries_coefficient_bound
    (P := (aggregating_integer_polynomial m).map (Int.castRingHom ℂ))
    (fun τ ↦ (aggregating_poly_product_formula m τ).symm) he
  have hinj : Function.Injective (Int.castRingHom ℂ) := Int.cast_injective
  have hc0 : c 0 ≠ 0 := by
    intro h
    simp [h] at hc
  have h_total_degree_bound_3 : ((aggregating_integer_polynomial m).map (Int.castRingHom ℂ)).natDegree = a :=
    le_antisymm total_coeff_degree (Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff]; exact hc0))
  rw [Polynomial.natDegree_map_eq_of_injective hinj] at h_total_degree_bound_3
  have hlc : (((aggregating_integer_polynomial m).leadingCoeff : ℤ) : ℂ) = c 0 := by
    rw [Polynomial.leadingCoeff, h_total_degree_bound_3, ← hcoeff, Polynomial.coeff_map]
    rfl
  have h1 : |((aggregating_integer_polynomial m).leadingCoeff : ℝ)| = 1 := by
    rw [← hc, ← hlc, Complex.norm_intCast]
  have h2 : |(aggregating_integer_polynomial m).leadingCoeff| = 1 := by exact_mod_cast h1
  rw [Int.isUnit_iff]
  rcases abs_eq zero_le_one |>.mp h2 with h | h
  · exact Or.inl h
  · exact Or.inr h

theorem fixed_point_integral_over_Z (A : Matrix (Fin 2) (Fin 2) ℤ) (hA : ¬IsSquare A.det)
    (τ : ℍ) (hτ : (A 0 0 * τ + A 0 1 : ℂ) = τ * (A 1 0 * τ + A 1 1)) :
    IsIntegral ℤ (e4_cubed_over_discriminant τ) := by
  classical
  have det_bound_divisibility : A.det = A 0 0 * A 1 1 - A 0 1 * A 1 0 := Matrix.det_fin_two A
  have hy : 0 < τ.im := τ.im_pos
  have hasFDeriv_re_of_hasDerivAt := congrArg Complex.re hτ
  have hasFDeriv_im_of_hasDerivAt := congrArg Complex.im hτ
  simp only [Complex.add_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im,
    Complex.add_im, Complex.mul_im, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, zero_mul,
    sub_zero, add_zero] at hasFDeriv_re_of_hasDerivAt hasFDeriv_im_of_hasDerivAt
  have hc : A 1 0 ≠ 0 := by
    intro hc0
    have h_c0_ne_zero : ((A 1 0 : ℤ) : ℝ) = 0 := by exact_mod_cast hc0
    rw [h_c0_ne_zero] at hasFDeriv_re_of_hasDerivAt hasFDeriv_im_of_hasDerivAt
    have block_sign_matrix : ((A 0 0 : ℤ) : ℝ) = A 1 1 := by
      have : (((A 0 0 : ℤ) : ℝ) - A 1 1) * τ.im = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · linarith
      · exact absurd h hy.ne'
    have hb : ((A 0 1 : ℤ) : ℝ) = 0 := by linear_combination hasFDeriv_re_of_hasDerivAt - τ.re * block_sign_matrix
    apply hA
    refine ⟨A 0 0, ?_⟩
    rw [det_bound_divisibility, hc0]
    have h1 : A 0 0 = A 1 1 := by exact_mod_cast block_sign_matrix
    have h2 : A 0 1 = 0 := by exact_mod_cast hb
    rw [h1, h2]
    ring
  have hcR : ((A 1 0 : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hc
  have hx : ((A 0 0 : ℤ) : ℝ) - A 1 1 = 2 * A 1 0 * τ.re := by
    have : (((A 0 0 : ℤ) : ℝ) - A 1 1 - 2 * A 1 0 * τ.re) * τ.im = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exact absurd h hy.ne'
  have h4 : 4 * ((A.det : ℤ) : ℝ) =
      (((A 0 0 : ℤ) : ℝ) + A 1 1) ^ 2 + 4 * ((A 1 0 : ℤ) : ℝ) ^ 2 * τ.im ^ 2 := by
    rw [det_bound_divisibility]
    push_cast
    have hb : ((A 0 1 : ℤ) : ℝ) = -(A 1 0) * (τ.re ^ 2 + τ.im ^ 2) := by
      linear_combination hasFDeriv_re_of_hasDerivAt - τ.re * hx
    rw [hb]
    have : ((A 0 0 : ℤ) : ℝ) = A 1 1 + 2 * A 1 0 * τ.re := by linarith
    rw [this]
    ring
  have det_pos_x : 0 < A.det := by
    have : (0 : ℝ) < 4 * ((A.det : ℤ) : ℝ) := by
      rw [h4]
      have : 0 < ((A 1 0 : ℤ) : ℝ) ^ 2 * τ.im ^ 2 := by positivity
      nlinarith [sq_nonneg (((A 0 0 : ℤ) : ℝ) + A 1 1)]
    have : (0 : ℝ) < ((A.det : ℤ) : ℝ) := by linarith
    exact_mod_cast this
  set m := A.det.toNat with hm
  have h_det_ne_zero_14 : (m : ℤ) = A.det := Int.toNat_of_nonneg det_pos_x.le
  have hm0 : 0 < m := by omega
  have hsq : ¬IsSquare m := by
    rintro ⟨r, hr⟩
    apply hA
    exact ⟨r, by rw [← h_det_ne_zero_14, hr]; push_cast; ring⟩
  obtain ⟨γ, x, hxm, hγ⟩ := sl2_action_realizes_mobius A det_pos_x
  have hden : ((A 1 0 : ℂ) * τ + A 1 1) ≠ 0 := by
    intro h0
    have := congrArg Complex.im h0
    simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
      UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, zero_mul, add_zero, Complex.zero_im] at this
    rcases mul_eq_zero.mp this with h | h
    · exact hcR h
    · exact hy.ne' h
  have hfix : γ • triple_to_upper_half_plane x τ = τ := by
    apply UpperHalfPlane.ext
    rw [hγ τ, div_eq_iff hden, hτ]
  have j_eq_j_prime : e4_cubed_over_discriminant τ = e4_cubed_over_discriminant (triple_to_upper_half_plane x τ) := by
    calc e4_cubed_over_discriminant τ = e4_cubed_over_discriminant (γ • triple_to_upper_half_plane x τ) := by rw [hfix]
      _ = e4_cubed_over_discriminant (triple_to_upper_half_plane x τ) := modular_form_sl2_invariance γ _
  have bounded_integral_power_and_root : ((aggregating_integer_polynomial m).map (Int.castRingHom ℂ)).eval (e4_cubed_over_discriminant τ) = 0 := by
    rw [aggregating_poly_product_formula]
    exact Finset.prod_eq_zero hxm (by rw [j_eq_j_prime, sub_self])
  obtain ⟨u, hu⟩ := leading_coeff_is_unit hm0 hsq
  refine ⟨Polynomial.C (↑u⁻¹ : ℤ) * aggregating_integer_polynomial m, ?_, ?_⟩
  · exact Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one (by rw [← hu]; simp)
  · rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, ← Polynomial.eval_map, algebraMap_int_eq, bounded_integral_power_and_root,
      mul_zero]

end modular_forms_q_expansion
