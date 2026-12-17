import Proofs.theta_function_decomposition

open multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open Matrix

variable {g h k j n r s t t' : ℕ} {W : Matrix (Fin h) (Fin h) ℂ} {κ ν ν' : ℂ} {R : Subring ℂ}
    {x z : phase_space_pair (Fin h)}
  {B B' : phase_space_pair (Fin h) → phase_space_pair (Fin h) → ℝ} {F G : phase_space_pair (Fin h) →
    ℂ} {v w : phase_space_pair (Fin h) →ₗ[ℝ] phase_space_pair (Fin h)}

theorem modular_form_data.local_ring_divisibility [IsLocalRing R] (hF : modular_form_data W R r t B F) (hW : valid_kahler_potential W)
    (b : integrality_condition_matrix_quadratic_forms_3 r W κ R) (hr : 2 ≤ r)
    (ht : Even (t + r)) (hB : ∀ a c, B a c = ((r ^ j) ^ 2 : ℕ) * symplectic_form_gaussian_sum_identities a c)
    (hz : is_denominator R (theta_function_scaled W κ (r ^ 2) z) ν) : F z / ν ^ (r ^ j) ^ 2 ∈ R := by
  have r₀ : r ≠ 0 := by omega
  have r₁ : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 r₀
  have r₂ : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 r₀
  have n₁ : ((r ^ j : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (pow_ne_zero _ r₀)
  have : NeZero (r ^ 2 * r ^ j) := ⟨by positivity⟩
  obtain ⟨G, hG⟩ : ∃ G : phase_space_pair (Fin h) → ℂ, G = fun x => F (((r ^ j : ℕ) : ℝ)⁻¹ • x) :=
    ⟨_, rfl⟩
  have gaussians_is_gaussian : oscillatory_integrand_class W 1 G := by
    obtain ⟨f, f₁, f₂⟩ := hF.implies_matrix_quadratic_forms_5 hW hB
    refine ⟨fun w => f (((r ^ j : ℕ) : ℂ)⁻¹ • w), by fun_prop, fun x => ?_⟩
    simp only [hG, f₂, bilinear_form_smul_gaussian_sum_identities, Prod.smul_fst, complex_map_smul, smul_dotProduct,
      dotProduct_smul, smul_eq_mul,
      Complex.ofReal_inv, Complex.ofReal_natCast]
    congr 2
    push_cast
    field_simp
  have period : ∀ l, twisted_translation_def (((r ^ 2 * r ^ j : ℕ) : ℤ) • l) G = G :=
    fun l => funext fun x => by
    have e : ((r ^ j : ℕ) : ℝ)⁻¹ • cast_integer_to_real_pair (((r ^ 2 * r ^ j : ℕ) : ℤ) • l) =
      r ^ 2 • cast_integer_to_real_pair l := by
      rw [lattice_map_smul_gaussian_sum_identities, Int.cast_natCast, Nat.cast_mul, mul_comm, mul_smul,
        inv_smul_smul₀ n₁, Nat.cast_smul_eq_nsmul]
    have p := hF.period l (((r ^ j : ℕ) : ℝ)⁻¹ • x)
    have e' : B (r ^ 2 • cast_integer_to_real_pair l) (((r ^ j : ℕ) : ℝ)⁻¹ • x) = symplectic_form_gaussian_sum_identities
      (cast_integer_to_real_pair (((r ^ 2 * r ^ j : ℕ) : ℤ) • l)) x := by
      rw [hB, lattice_map_smul_gaussian_sum_identities, ← Nat.cast_smul_eq_nsmul ℝ, bilinear_smul_left,
        bilinear_smul_left, bilinear_smul_right]
      push_cast
      field_simp
    obtain ⟨k, hk⟩ : Even (t + (r ^ 2 * r ^ j) ^ 2) := by
      rw [← pow_add, ← pow_mul]
      simpa [Nat.even_add, Nat.even_pow] using ht
    simp only [twisted_translation_def, hG, Pi.smul_apply, smul_eq_mul, gauss_kernel_twist, smul_add,
      Complex.ofReal_one, one_mul]
    rw [e, ← e', p, ← integer_power_neg_one, exponential_of_product, ← mul_assoc, ← is_additive_to_multiplicative,
      periodic_mod_two (t := 0) (k * (l.1 ⬝ᵥ l.2)), complex_exp_zero,
      one_mul]
    have hk' : (t : ℂ) + (r ^ 2 * r ^ j) ^ 2 = k + k := by exact_mod_cast hk
    simp only [Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    push_cast
    linear_combination (l.1 ⬝ᵥ l.2 : ℤ) * hk'
  have e := congrFun (sum_twisted_cosets_equals_cardinality (m := r ^ 2 * r ^ j) (F := G)) (r ^ j • z)
  rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← inv_mul_eq_iff_eq_mul₀ (by simp [r₀]),
    show G (r ^ j • z) = F z by
      rw [hG, ← Nat.cast_smul_eq_nsmul ℝ]; exact congrArg F (inv_smul_smul₀ n₁ z)] at e
  have inv : ((r ^ 2 * r ^ j : ℕ) : ℂ)⁻¹ ∈ R := by
    simpa [← inv_pow] using R.mul_mem (R.pow_mem b.1 j) (R.pow_mem b.1 2)
  rw [← e, mul_div_assoc, Finset.sum_div]
  refine R.mul_mem (by
    simpa [mul_comm, mul_pow] using R.mul_mem (R.pow_mem inv h) (R.pow_mem inv h))
    (R.sum_mem fun c _ => ?_)
  obtain ⟨a, ha⟩ := torsion_point_twisted_sum_is_scalar_multiple hW gaussians_is_gaussian period c
  obtain ⟨l, y, hy, one⟩ := b.unit_exists_in_ring (canonical_rep_satisfies_condition c)
  have u : rational_phase_space_point (scaled_lattice_vector_matrix_quadratic_forms_3 r l) := inverse_scalar_preserves_algebraic_integer (embedding_satisfies_condition l) r₀
  have h₁ : twisted_sum_over_cosets c G (scaled_lattice_vector_matrix_quadratic_forms_3 r l) ∈ R := by
    rw [twisted_sum_over_cosets, Finset.sum_apply]
    refine R.sum_mem fun d _ => R.mul_mem (by
      simpa using b.integer_multiple_in_ring (canonical_rep_satisfies_condition c)
        (embedding_satisfies_condition _) (-2))
      (R.mul_mem (by simpa using b.2.1 ((pair_nat_to_int_cast d).1 ⬝ᵥ (pair_nat_to_int_cast d).2 : ℤ))
        (R.mul_mem (by
          simpa using b.integer_multiple_in_ring (embedding_satisfies_condition _) u 1) ?_))
    rw [hG]
    convert hF.value (j + 1) (l + (r : ℤ) • pair_nat_to_int_cast d) using 2
    rw [scaled_lattice_vector_matrix_quadratic_forms_3, scaled_lattice_vector_matrix_quadratic_forms_3, lattice_map_additive_gaussian_sum_identities, lattice_map_smul_gaussian_sum_identities, Int.cast_natCast, pow_succ r j,
      Nat.cast_mul, mul_inv, mul_smul,
      smul_add (r : ℝ)⁻¹, inv_smul_smul₀ r₁]
  convert R.mul_mem
    (R.mul_mem (R.mul_mem hy (b.integer_multiple_in_ring (canonical_rep_satisfies_condition c) u
    (-1))) h₁)
    (b.valuation_scaled_membership hW hr hz j (pair_nat_to_int_cast c)) using 1
  have h₂ : complex_exponential_factor ((-1 : ℤ) * symplectic_form_gaussian_sum_identities (scale_lattice_point c) (scaled_lattice_vector_matrix_quadratic_forms_3 r l)) * complex_exponential_factor
    ((1 : ℝ) * symplectic_form_gaussian_sum_identities (scale_lattice_point c) (scaled_lattice_vector_matrix_quadratic_forms_3 r l)) = 1 := by
    simp [← is_additive_to_multiplicative, complex_exp_zero]
  rw [ha, theta_function_scaled,
    show scaled_lattice_vector_matrix_quadratic_forms_3 (r ^ 2 * r ^ j) (pair_nat_to_int_cast c) = scale_lattice_point c
    from (canonical_rep_formula c).symm]
  simp only [Pi.smul_apply, smul_eq_mul]
  generalize gauss_kernel_twist 1 (scale_lattice_point c) (gauss_sum_shifted W) (r ^ j • z) = T
  rw [gauss_kernel_twist, add_comm _ (scale_lattice_point c)]
  linear_combination (-a * T / ν ^ (r ^ j) ^ 2) * (one + y * κ * gauss_sum_shifted W
    (scale_lattice_point c + scaled_lattice_vector_matrix_quadratic_forms_3 r l) * h₂)

end matrix_quadratic_forms
