import Proofs.number_field_degree_bounds
import Proofs.house_bound_infinite_places
import Proofs.minkowski_discriminant_bound

section

noncomputable section

namespace multivariate_polynomial_homogeneous.number_field_height_witt

open NumberField

private theorem discriminant_abs_ge_one (F : Type) [Field F] [NumberField F] :
    (1 : ℝ) ≤ |(discr F : ℝ)| := by
  exact_mod_cast Int.one_le_abs (discr_ne_zero F)

private theorem unit_lower_bound (F : Type) [Field F] [NumberField F] : 1 ≤ bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F := by
  unfold bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system
  linarith [Real.log_nonneg (discriminant_abs_ge_one F)]

private theorem log_max_one_upper_bound (d : ℕ) {A h : ℝ} (hA : 1 ≤ A)
    (hh : h ≤ Real.sqrt A * 2 ^ d + 2) : Real.log (max 1 h) ≤ 2 * (d + 1) * (1 + Real.log A) := by
  have h2 : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ (by norm_num)
  have half_pow_sq : Real.sqrt A ≤ A := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  have hmax : max 1 h ≤ 2 ^ d * 4 * A := max_le (by nlinarith) (by nlinarith)
  have nonvanishing_log_representation := Real.log_le_log (by positivity) hmax
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by norm_num),
    Real.log_pow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow] at nonvanishing_log_representation
  have linear_le_tower : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hL : 0 ≤ Real.log A := Real.log_nonneg hA
  push_cast at nonvanishing_log_representation
  nlinarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]

private theorem height_bound_by_degree_and_log_parameter (d : ℕ) {c : ℤ} {H X : ℝ} (hH : 1 ≤ H)
    (hc : |(c : ℝ)| ≤ H ^ d * 2 ^ d) (hX : Real.log H ≤ 2 * (d + 1) * X) (hX1 : 1 ≤ X) :
    bounded_height_framework.negation_vector c ≤ cubic_degree_bound_number_field_height_witt d * X := by
  have hmax : max 1 |(c : ℝ)| ≤ (2 * H) ^ d :=
    max_le (one_le_pow₀ (by linarith)) (by rwa [mul_pow, mul_comm])
  have nonvanishing_log_representation := Real.log_le_log (by positivity) hmax
  rw [Real.log_pow, Real.log_mul (by norm_num) (by positivity)] at nonvanishing_log_representation
  have linear_le_tower : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  unfold bounded_height_framework.negation_vector cubic_degree_bound_number_field_height_witt
  push_cast
  calc Real.log (max 1 |(c : ℝ)|) ≤ d * (X + 2 * (d + 1) * X) := nonvanishing_log_representation.trans (by gcongr; linarith)
    _ = d * (2 * d + 3) * X := by ring
    _ ≤ 16 * (d + 1) ^ 3 * X := mul_le_mul_of_nonneg_right
      (by nlinarith [pow_nonneg hd 3, sq_nonneg (d : ℝ)]) (by linarith)

theorem exists_integral_element_small_house_number_field_height_witt (F : Type) [Field F] [NumberField F] (d : ℕ)
    (hd : Module.finrank ℚ F = d) :
    ∃ θ : 𝓞 F, (minpoly ℚ (θ : F)).natDegree = d ∧
      Real.log (max 1 (house (θ : F))) ≤ 2 * (d + 1) * bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F := by
  obtain ⟨θ, hgen, hθ⟩ := power_basis_discriminant.exists_generator_with_bounded_house F
  refine ⟨θ, hd ▸ (Field.primitive_element_iff_minpoly_natDegree_eq _ _).1 hgen, ?_⟩
  rw [hd] at hθ
  exact log_max_one_upper_bound d (discriminant_abs_ge_one F) hθ

theorem exists_monic_poly_small_coefficients (F : Type) [Field F] [NumberField F] (d : ℕ) (θ : 𝓞 F)
    (hd : Module.finrank ℚ F = d) (total_coeff_degree : (minpoly ℚ (θ : F)).natDegree = d)
    (hθ : Real.log (max 1 (house (θ : F))) ≤ 2 * (d + 1) * bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F) :
    ∃ f : Polynomial ℤ, f.Monic ∧ f.natDegree = d ∧ Polynomial.aeval θ f = 0 ∧
      LinearIndependent ℤ (fun a : Fin d => θ ^ (a : ℕ)) ∧
      ∀ i, bounded_height_framework.negation_vector (f.coeff i) ≤ cubic_degree_bound_number_field_height_witt d * bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F := by
  have hint : IsIntegral ℤ (θ : F) := RingOfIntegers.isIntegral_coe θ
  have is_unit_preserved_under_ring_map : minpoly ℚ (θ : F) = (minpoly ℤ (θ : F)).map (algebraMap ℤ ℚ) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint
  have h_minpoly_degree : (minpoly ℤ θ).natDegree = d := by
    rw [← total_coeff_degree, is_unit_preserved_under_ring_map, Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int _),
      RingOfIntegers.minpoly_coe]
  have hli : LinearIndependent ℤ (fun a : Fin d => θ ^ (a : ℕ)) := by
    have h := linearIndependent_pow (K := ℚ) (θ : F)
    rw [total_coeff_degree] at h
    refine LinearIndependent.of_comp (algebraMap (𝓞 F) F).toIntAlgHom.toLinearMap ?_
    convert (LinearIndependent.iff_fractionRing ℤ ℚ).2 h using 1
    ext a
    simp
  refine ⟨minpoly ℤ θ, minpoly.monic (RingOfIntegers.isIntegral θ), h_minpoly_degree, minpoly.aeval ℤ θ,
    hli, fun i => ?_⟩
  have hc := Embeddings.coeff_bdd_of_norm_le (A := ℂ) (x := (θ : F))
    (fun φ => (canonicalEmbedding.norm_le_iff _ _).1 le_rfl φ) i
  rw [is_unit_preserved_under_ring_map, Polynomial.coeff_map, hd, RingOfIntegers.minpoly_coe, max_comm] at hc
  refine height_bound_by_degree_and_log_parameter d (le_max_left _ _) ?_ hθ (unit_lower_bound F)
  have hc' : |((minpoly ℤ θ).coeff i : ℝ)| ≤ max 1 (house (θ : F)) ^ d * d.choose (d / 2) := by
    simpa [Int.norm_eq_abs, house] using hc
  refine hc'.trans ?_
  gcongr
  exact_mod_cast Nat.choose_le_two_pow d (d / 2)

end multivariate_polynomial_homogeneous.number_field_height_witt
