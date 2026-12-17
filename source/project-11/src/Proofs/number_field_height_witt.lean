import Proofs.number_field_degree_bounds
import Proofs.house_bound_infinite_places
import Proofs.power_basis_construction
import Proofs.minkowski_discriminant_bound

section

noncomputable section

namespace multivariate_polynomial_homogeneous.number_field_height_witt

open NumberField multivariate_polynomial_homogeneous.power_basis_discriminant Polynomial

variable {F : Type} [Field F] [NumberField F]

private theorem one_le_denominator_bound : 1 ≤ bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  unfold bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system
  linarith [Real.log_nonneg h]

private theorem norm_bounded_by_house_pow (x : 𝓞 F) :
    |((Algebra.norm ℤ x : ℤ) : ℝ)| ≤ house (x : F) ^ Module.finrank ℚ F := by
  rw [← power_basis_discriminant.product_of_galois_embeddings_equals_norm, ← power_basis_discriminant.card_algebra_maps_eq_finite_rank,
    ← Finset.card_univ, ← Finset.prod_const]
  gcongr with σ
  exact norm_le_pi_norm (canonicalEmbedding F (x : F)) σ.toRingHom

private theorem minpoly_coeff_bound_by_house {d : ℕ} (hd : Module.finrank ℚ F = d) (θ : F) (f : ℤ[X])
    (exists_orthogonal_nilpotent_element : minpoly ℚ θ = f.map (algebraMap ℤ ℚ)) (i : ℕ) :
    |(f.coeff i : ℝ)| ≤ max 1 (house θ) ^ d * 2 ^ d := by
  have hc := Embeddings.coeff_bdd_of_norm_le (A := ℂ) (x := θ)
    (fun φ => (canonicalEmbedding.norm_le_iff _ _).1 le_rfl φ) i
  have e : ‖algebraMap ℤ ℚ (f.coeff i)‖ = |(f.coeff i : ℝ)| := by simp [Int.norm_eq_abs]
  rw [exists_orthogonal_nilpotent_element, coeff_map, e, hd, max_comm] at hc
  exact hc.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.choose_le_two_pow d (d / 2))
    (by positivity))

private theorem house_of_derivative_bound (θ : F) (f : ℤ[X]) {d : ℕ} (total_coeff_degree : f.natDegree = d)
    (hd : 0 < d) {M H : ℝ} (hc : ∀ i, |(f.coeff i : ℝ)| ≤ M) (hH : 1 ≤ H) (hθ : house θ ≤ H) :
    house (aeval θ (derivative f)) ≤ d * (d * M * H ^ (d - 1)) := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hc 0)
  have hlt : (derivative f).natDegree < d := by
    have := natDegree_derivative_lt (p := f) (by omega)
    omega
  rw [aeval_eq_sum_range' hlt]
  refine (house_sum_le_sum_house _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ _ fun i hi => ?_).trans
    (by rw [Finset.card_range, nsmul_eq_mul])
  rw [Finset.mem_range] at hi
  rw [zsmul_eq_mul]
  refine (house_mul_le _ _).trans (mul_le_mul ?_ ?_ (house_nonneg _)
    (mul_nonneg (Nat.cast_nonneg _) hM))
  · rw [house_intCast, coeff_derivative]
    push_cast
    rw [abs_mul, mul_comm, abs_of_nonneg (by positivity : (0 : ℝ) ≤ i + 1)]
    exact mul_le_mul (by exact_mod_cast Nat.succ_le_of_lt hi) (hc _) (abs_nonneg _) (by positivity)
  · rw [house_pow]
    exact (pow_le_pow_left₀ (house_nonneg _) hθ _).trans (pow_le_pow_right₀ hH (by omega))

private theorem log_discriminant_bound_number_field_height_witt {d : ℕ} (hd : 0 < d) {N : ℤ} {H L : ℝ} (hH : 1 ≤ H)
    (hL : 1 ≤ L) (nonvanishing_log_representation : Real.log H ≤ 2 * (d + 1) * L)
    (hN : |(N : ℝ)| ≤ (d * (d * (H ^ d * 2 ^ d) * H ^ (d - 1))) ^ d) :
    bounded_height_framework.negation_vector N ≤ 4 * (d + 1) ^ 3 * L := by
  have moller_column_decomposition : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hB : (1 : ℝ) ≤ d * (d * (H ^ d * 2 ^ d) * H ^ (d - 1)) :=
    one_le_mul_of_one_le_of_one_le moller_column_decomposition (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le moller_column_decomposition (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hH)
        (one_le_pow₀ one_le_two))) (one_le_pow₀ hH))
  have log_b_nonneg : Real.log ((d * (d * (H ^ d * 2 ^ d) * H ^ (d - 1))) ^ d) =
      d * (2 * Real.log d + d * Real.log 2 + (2 * d - 1) * Real.log H) := by
    rw [Real.log_pow, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow,
      Nat.cast_sub hd, Nat.cast_one]
    ring
  have h_log_nonneg_13 : Real.log d ≤ d - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have linear_le_tower : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have h_node_preimage : 2 * Real.log d + d * Real.log 2 + (2 * d - 1) * Real.log H ≤
      (4 * (d : ℝ) ^ 2 + 5 * d - 2) * L := by
    nlinarith [mul_le_mul_of_nonneg_left nonvanishing_log_representation (by linarith : (0 : ℝ) ≤ 2 * d - 1),
      mul_le_mul_of_nonneg_left linear_le_tower (by positivity : (0 : ℝ) ≤ d)]
  calc bounded_height_framework.negation_vector N ≤ Real.log ((d * (d * (H ^ d * 2 ^ d) * H ^ (d - 1))) ^ d) :=
        Real.log_le_log (by positivity) (max_le (one_le_pow₀ hB) hN)
    _ ≤ d * ((4 * (d : ℝ) ^ 2 + 5 * d - 2) * L) := by
        rw [log_b_nonneg]
        exact mul_le_mul_of_nonneg_left h_node_preimage (by positivity)
    _ ≤ 4 * (d + 1) ^ 3 * L := by nlinarith

theorem denominator_clearing_main_lemma (F : Type) [Field F] [NumberField F] (d : ℕ) (θ : 𝓞 F)
    (f : Polynomial ℤ) (hd : Module.finrank ℚ F = d) (h_nat_degree_bound : f.Monic) (total_coeff_degree : f.natDegree = d)
    (bounded_integral_power_and_root : Polynomial.aeval θ f = 0) (hind : LinearIndependent ℤ (fun a : Fin d => θ ^ (a : ℕ)))
    (hθ : Real.log (max 1 (house (θ : F))) ≤ 2 * (d + 1) * bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F) :
    ∃ Δ : ℤ, Δ ≠ 0 ∧
      (∃ A B : Polynomial ℤ, A * f + B * Polynomial.derivative f = Polynomial.C Δ) ∧
      bounded_height_framework.negation_vector Δ ≤ 4 * (d + 1) ^ 3 * bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F ∧
      ∀ x : 𝓞 F, ∃ v : Fin d → ℤ, (Δ : 𝓞 F) * x = ∑ a : Fin d, v a • θ ^ (a : ℕ) := by
  have factorial_smul_divided_power : 0 < d := hd ▸ Module.finrank_pos
  have linear_indep_lifts := power_basis_discriminant.int_to_rat_linear_independence d θ hind
  have in_tsch_eval : aeval (θ : F) f = 0 := by rw [← power_basis_discriminant.aeval_coercion_commutes_power_basis_discriminant, bounded_integral_power_and_root]; rfl
  obtain ⟨N, hN, A, B, hAB⟩ :=
    power_basis_discriminant.norm_derivative_bezout d (θ : F) linear_indep_lifts hd factorial_smul_divided_power f h_nat_degree_bound total_coeff_degree in_tsch_eval
  have h_hypothesis : (((-1) ^ (d * (d - 1) / 2) * N : ℤ) : ℚ) =
      Algebra.discr ℚ (power_basis_discriminant.power_basis_from_independent_powers d (θ : F) linear_indep_lifts hd factorial_smul_divided_power).basis := by
    rw [power_basis_discriminant.discriminant_formula_power_basis_discriminant d (θ : F) linear_indep_lifts hd factorial_smul_divided_power f h_nat_degree_bound total_coeff_degree in_tsch_eval, ← hN]
    push_cast
    rfl
  refine ⟨(-1) ^ (d * (d - 1) / 2) * N, ?_, ⟨C ((-1) ^ (d * (d - 1) / 2)) * A,
    C ((-1) ^ (d * (d - 1) / 2)) * B, by rw [C_mul, ← hAB]; ring⟩, ?_,
    power_basis_discriminant.discr_multiple_in_integer_span d θ linear_indep_lifts hd factorial_smul_divided_power f h_nat_degree_bound total_coeff_degree bounded_integral_power_and_root _ h_hypothesis⟩
  · have := Algebra.discr_not_zero_of_basis ℚ
      (power_basis_discriminant.power_basis_from_independent_powers d (θ : F) linear_indep_lifts hd factorial_smul_divided_power).basis
    rw [← h_hypothesis] at this
    exact_mod_cast this
  · have hH := le_max_left 1 (house (θ : F))
    have h_coeff_bound_2 := house_of_derivative_bound (θ : F) f total_coeff_degree factorial_smul_divided_power
      (minpoly_coeff_bound_by_house hd _ f (power_basis_discriminant.minpoly_of_monic_annihilator d (θ : F) linear_indep_lifts f h_nat_degree_bound total_coeff_degree in_tsch_eval)) hH
      (le_max_right _ _)
    have hnorm : ((Algebra.norm ℤ (aeval θ (derivative f)) : ℤ) : ℚ) = N := by
      rw [Algebra.coe_norm_int, power_basis_discriminant.aeval_coercion_commutes_power_basis_discriminant, hN]
    have hN' := norm_bounded_by_house_pow (aeval θ (derivative f))
    rw [Int.cast_injective hnorm, power_basis_discriminant.aeval_coercion_commutes_power_basis_discriminant, hd] at hN'
    replace hN' := hN'.trans (pow_le_pow_left₀ (house_nonneg _) h_coeff_bound_2 _)
    have bounded_dep_constant : bounded_height_framework.negation_vector ((-1) ^ (d * (d - 1) / 2) * N) = bounded_height_framework.negation_vector N := by
      simp only [bounded_height_framework.negation_vector, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, abs_mul, abs_pow,
        abs_neg, abs_one, one_pow, one_mul]
    rw [bounded_dep_constant]
    exact log_discriminant_bound_number_field_height_witt factorial_smul_divided_power hH one_le_denominator_bound hθ hN'

end multivariate_polynomial_homogeneous.number_field_height_witt
