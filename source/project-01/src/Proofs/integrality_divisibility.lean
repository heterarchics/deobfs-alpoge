import Proofs.quadratic_forms_gauge
import Proofs.scaled_norm_divisibility

namespace matrix_quadratic_forms_2

open ring_automorphism_lifting.K ring_automorphism_lifting.K.approximation_hypotheses_valuation_definitions Matrix

variable {g h k j n r s t t' : ℕ} {W : Matrix (Fin h) (Fin h) ℂ} {κ ν ν' : ℂ} {R : Subring ℂ} {x z : V (Fin h)}
  {B B' : V (Fin h) → V (Fin h) → ℝ} {F G : V (Fin h) → ℂ} {v w : V (Fin h) →ₗ[ℝ] V (Fin h)}

theorem modular_form_like_structure.integrality [IsLocalRing R] (hF : modular_form_like_structure W R r t B F) (hW : symmetric_positive_definite_imaginary W) (b : integrality_condition_matrix_quadratic_forms_2 r W κ R) (hr : 2 ≤ r)
    (ht : Even (t + r)) (hB : ∀ a c, B a c = ((r ^ j) ^ 2 : ℕ) * sym a c)
    (hz : is_denominator R (scaled_lattice_function_definition W κ (r ^ 2) z) ν) : F z / ν ^ (r ^ j) ^ 2 ∈ R := by
  have r₀ : r ≠ 0 := by omega
  have r₁ : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 r₀
  have r₂ : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 r₀
  have n₁ : ((r ^ j : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (pow_ne_zero _ r₀)
  have : NeZero (r ^ 2 * r ^ j) := ⟨by positivity⟩
  obtain ⟨G, hG⟩ : ∃ G : V (Fin h) → ℂ, G = fun x => F (((r ^ j : ℕ) : ℝ)⁻¹ • x) := ⟨_, rfl⟩
  have c_prime_is_valid : structure_differentiable_at_zero W 1 G := by
    obtain ⟨f, f₁, f₂⟩ := hF.implies_matrix_quadratic_forms_4 hW hB
    refine ⟨fun w => f (((r ^ j : ℕ) : ℂ)⁻¹ • w), by fun_prop, fun x => ?_⟩
    simp only [hG, f₂, omega_form_smul, Prod.smul_fst, real_to_complex_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      Complex.ofReal_inv, Complex.ofReal_natCast]
    congr 2
    push_cast
    field_simp
  have period : ∀ l, S (((r ^ 2 * r ^ j : ℕ) : ℤ) • l) G = G := fun l => funext fun x => by
    have e : ((r ^ j : ℕ) : ℝ)⁻¹ • lattice_span (((r ^ 2 * r ^ j : ℕ) : ℤ) • l) = r ^ 2 • lattice_span l := by
      rw [embed_int_smul, Int.cast_natCast, Nat.cast_mul, mul_comm, mul_smul, inv_smul_smul₀ n₁, Nat.cast_smul_eq_nsmul]
    have p := hF.period l (((r ^ j : ℕ) : ℝ)⁻¹ • x)
    have e' : B (r ^ 2 • lattice_span l) (((r ^ j : ℕ) : ℝ)⁻¹ • x) = sym (lattice_span (((r ^ 2 * r ^ j : ℕ) : ℤ) • l)) x := by
      rw [hB, embed_int_smul, ← Nat.cast_smul_eq_nsmul ℝ, sym_smul_left_theta_exponential_symmetry, sym_smul_left_theta_exponential_symmetry, sym_smul_right_theta_exponential_symmetry]
      push_cast
      field_simp
    obtain ⟨k, hk⟩ : Even (t + (r ^ 2 * r ^ j) ^ 2) := by
      rw [← pow_add, ← pow_mul]
      simpa [Nat.even_add, Nat.even_pow] using ht
    simp only [S, hG, Pi.smul_apply, smul_eq_mul, sqrt_eight_lambda_eta, smul_add, Complex.ofReal_one, one_mul]
    rw [e, ← e', p, ← exp_int_one, ex_pow_monotone, ← mul_assoc, ← ex_additive_law, ex_periodic_mod_two (t := 0) (k * (l.1 ⬝ᵥ l.2)), ex_zero,
      one_mul]
    have hk' : (t : ℂ) + (r ^ 2 * r ^ j) ^ 2 = k + k := by exact_mod_cast hk
    simp only [Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    push_cast
    linear_combination (l.1 ⬝ᵥ l.2 : ℤ) * hk'
  have e := congrFun (theta_projection_sum_identity (m := r ^ 2 * r ^ j) (F := G)) (r ^ j • z)
  rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← inv_mul_eq_iff_eq_mul₀ (by simp [r₀]),
    show G (r ^ j • z) = F z by rw [hG, ← Nat.cast_smul_eq_nsmul ℝ]; exact congrArg F (inv_smul_smul₀ n₁ z)] at e
  have inv : ((r ^ 2 * r ^ j : ℕ) : ℂ)⁻¹ ∈ R := by
    simpa [← inv_pow] using R.mul_mem (R.pow_mem b.1 j) (R.pow_mem b.1 2)
  rw [← e, mul_div_assoc, Finset.sum_div]
  refine R.mul_mem (by simpa [mul_comm, mul_pow] using R.mul_mem (R.pow_mem inv h) (R.pow_mem inv h))
    (R.sum_mem fun c _ => ?_)
  obtain ⟨a, ha⟩ := exists_scalar_multiple_matrix_quadratic_forms_2 hW c_prime_is_valid period c
  obtain ⟨l, y, hy, one⟩ := b.exists_unit_inverse (is_rat_theta_exponential_symmetry_3 c)
  have u : IsRat (main_result_degree_four r l) := inverse_scalar_preserves_rational (is_rat_theta_exponential_symmetry_2 l) r₀
  have h₁ : P c G (main_result_degree_four r l) ∈ R := by
    rw [P, Finset.sum_apply]
    refine R.sum_mem fun d _ => R.mul_mem (by simpa using b.rat_sym_ex (is_rat_theta_exponential_symmetry_3 c) (is_rat_theta_exponential_symmetry_2 _) (-2))
      (R.mul_mem (by simpa using b.2.1 ((up d).1 ⬝ᵥ (up d).2 : ℤ))
        (R.mul_mem (by simpa using b.rat_sym_ex (is_rat_theta_exponential_symmetry_2 _) u 1) ?_))
    rw [hG]
    convert hF.value (j + 1) (l + (r : ℤ) • up d) using 2
    rw [main_result_degree_four, main_result_degree_four, isogeny_addition_formula, embed_int_smul, Int.cast_natCast, pow_succ r j, Nat.cast_mul, mul_inv, mul_smul,
      smul_add (r : ℝ)⁻¹, inv_smul_smul₀ r₁]
  convert R.mul_mem (R.mul_mem (R.mul_mem hy (b.rat_sym_ex (is_rat_theta_exponential_symmetry_3 c) u (-1))) h₁)
    (b.iterated_scalar_divisibility hW hr hz j (up c)) using 1
  have h₂ : ex ((-1 : ℤ) * sym (scaled_y0 c) (main_result_degree_four r l)) * ex ((1 : ℝ) * sym (scaled_y0 c) (main_result_degree_four r l)) = 1 := by
    simp [← ex_additive_law, ex_zero]
  rw [ha, scaled_lattice_function_definition, show main_result_degree_four (r ^ 2 * r ^ j) (up c) = scaled_y0 c from (eq_scaled_up c).symm]
  simp only [Pi.smul_apply, smul_eq_mul]
  generalize sqrt_eight_lambda_eta 1 (scaled_y0 c) (relation_data_fast_growing_bounds_algebraic W) (r ^ j • z) = T
  rw [sqrt_eight_lambda_eta, add_comm _ (scaled_y0 c)]
  linear_combination (-a * T / ν ^ (r ^ j) ^ 2) * (one + y * κ * relation_data_fast_growing_bounds_algebraic W (scaled_y0 c + main_result_degree_four r l) * h₂)

end matrix_quadratic_forms_2
