import Proofs.specialization_height_bounds
import Proofs.finsupp_degree_bounds
import Proofs.polynomial_coefficient_sums
import Proofs.polynomial_specialize_rename
import Proofs.log_norm_house_bounds

noncomputable section
namespace bounded_height_framework_2.algebraic_number_theory_minkowski.approximation_teichmuller.uniform_filtration_lift_structure.polynomial_specialization_ball
open MvPolynomial NumberField Module bounded_height_framework_2.V
open bounded_height_framework_2.V.number_field_p_adic_transfer (specialize)
open bounded_height_framework_2.V.primcodable_structure (bounded_height_number_field_conditions)
open bounded_height_framework_2.V.primcodable_structure.matrix_word_data.finsupp_degree_bounds (coeff_bound_variable_coefficient_bound_shift difference_increases_degree_bound monomial_algebraic_independence_bounding_3)
open bounded_height_framework_2.V.primcodable_structure.size_bound_class.algebraic_sum_product_matrix (degree_add_height_degree_bounds_2 coeff_bound_mul_coefficient_bound_shift poly_degree_monotone_algebraic_independence_bounding)
open bounded_height_framework_2.V.primcodable_structure.height_bound_implication_chain.auxiliary_singularity_bound (height_rename_height_degree_bounds_2)
open bounded_height_framework_2.V.number_field_p_adic_transfer.polynomial_specialize_rename_compat (specialize_rename_commutes specialize_rename_inr_eq_map)

variable {γ α β σ μ : Type}

def generator_system (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (E : ℕ)
    (mon : μ → σ →₀ ℕ) : β ⊕ Unit ⊕ μ × μ → MvPolynomial (γ ⊕ variable_index_type_number_field_p_adic_transfer α β μ) ℤ
  | .inl l => rename (Sum.map id (Sum.inl ∘ Sum.inl)) den * X (.inr (.inl (.inr l))) -
      rename (Sum.map id (Sum.inl ∘ Sum.inl)) (num l)
  | .inr (.inl _) => X (.inr (.inr (.inl 1))) -
      (1 + X (.inr (.inr (.inl 0))) * rename (Sum.map id (Sum.inl ∘ Sum.inl)) den ^ E)
  | .inr (.inr (b, i)) => X (.inr (.inr (.inr (.inr (b, i, true))))) -
      (X (.inr (.inr (.inr (.inl b)))) * rename (Sum.inr ∘ Sum.inl ∘ Sum.inl ∘ e) (monomial (mon i) 1) +
        X (.inr (.inr (.inl 2))) * X (.inr (.inr (.inr (.inr (b, i, false))))))

theorem specialize_commutes_with_auxiliary {R : Type} [CommRing R] (den : MvPolynomial (γ ⊕ α) ℤ)
    (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (E : ℕ) (mon : μ → σ →₀ ℕ) (c : γ → R)
    (q : β ⊕ Unit ⊕ μ × μ) :
    specialize c (generator_system den num e E mon q) =
      constraint_polynomial_system_number_field_p_adic_transfer (specialize c den) (fun l => specialize c (num l)) e E mon q := by
  have hX : ∀ v : variable_index_type_number_field_p_adic_transfer α β μ, specialize c (X (Sum.inr v) : MvPolynomial (γ ⊕ variable_index_type_number_field_p_adic_transfer α β μ) ℤ) = X v :=
    fun v => by simp [specialize]
  have hsub : ∀ P Q : MvPolynomial (γ ⊕ variable_index_type_number_field_p_adic_transfer α β μ) ℤ, specialize c (P - Q) = specialize c P - specialize c Q :=
    fun P Q => map_sub _ P Q
  have height_sum_bound_root_of_unity_height : ∀ P Q : MvPolynomial (γ ⊕ variable_index_type_number_field_p_adic_transfer α β μ) ℤ, specialize c (P + Q) = specialize c P + specialize c Q :=
    fun P Q => map_add _ P Q
  have hmul : ∀ P Q : MvPolynomial (γ ⊕ variable_index_type_number_field_p_adic_transfer α β μ) ℤ, specialize c (P * Q) = specialize c P * specialize c Q :=
    fun P Q => map_mul _ P Q
  have house_pow_le_pow_house : ∀ (P : MvPolynomial (γ ⊕ variable_index_type_number_field_p_adic_transfer α β μ) ℤ) (m : ℕ), specialize c (P ^ m) = specialize c P ^ m :=
    fun P m => map_pow _ P m
  have house_one_le_one_house_function_and_theta_polynomials : specialize c (1 : MvPolynomial (γ ⊕ variable_index_type_number_field_p_adic_transfer α β μ) ℤ) = 1 := map_one _
  rcases q with l | _ | ⟨b, i⟩
  · simp only [generator_system, constraint_polynomial_system_number_field_p_adic_transfer, hsub, hmul, hX, specialize_rename_commutes]
  · simp only [generator_system, constraint_polynomial_system_number_field_p_adic_transfer, hsub, height_sum_bound_root_of_unity_height, hmul, house_pow_le_pow_house, house_one_le_one_house_function_and_theta_polynomials, hX, specialize_rename_commutes]
  · simp only [generator_system, constraint_polynomial_system_number_field_p_adic_transfer, hsub, height_sum_bound_root_of_unity_height, hmul, hX]
    rw [show (Sum.inr ∘ Sum.inl ∘ Sum.inl ∘ e : σ → γ ⊕ variable_index_type_number_field_p_adic_transfer α β μ) = Sum.inr ∘ (Sum.inl ∘ Sum.inl ∘ e) from rfl,
      specialize_rename_inr_eq_map]
    simp

theorem one_has_property {τ : Type} : bounded_height_number_field_conditions 0 (1 : MvPolynomial τ ℤ) := by
  have h := monomial_algebraic_independence_bounding_3 (τ := τ) 0
  simpa using h

theorem pow_ball_containment_algebraic_dependence {τ : Type} {g : ℕ} {P : MvPolynomial τ ℤ} (hP : bounded_height_number_field_conditions g P) (m : ℕ) :
    bounded_height_number_field_conditions (g * m) (P ^ m) := by
  induction m with
  | zero => simpa using (one_has_property (τ := τ))
  | succ m ih =>
    rw [pow_succ, Nat.mul_succ]
    exact coeff_bound_mul_coefficient_bound_shift ih hP

theorem opaque_bound_auxiliary_polynomial (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α)
    (E : ℕ) (mon : μ → σ →₀ ℕ) {g : ℕ} (hg : 1 ≤ g) (hden : bounded_height_number_field_conditions g den) (hnum : ∀ l, bounded_height_number_field_conditions g (num l))
    (hE : E ≤ g) (h_nat_degree_bound_3 : ∀ i, (mon i).degree ≤ g) (q : β ⊕ Unit ⊕ μ × μ) :
    bounded_height_number_field_conditions (g * g + g + 4) (generator_system den num e E mon q) := by
  have h_eval_factorization : g * E ≤ g * g := Nat.mul_le_mul_left g hE
  rcases q with l | _ | ⟨b, i⟩
  · simp only [generator_system]
    exact poly_degree_monotone_algebraic_independence_bounding (by omega) (difference_increases_degree_bound (coeff_bound_mul_coefficient_bound_shift (height_rename_height_degree_bounds_2 _ hden) (coeff_bound_variable_coefficient_bound_shift _))
      (poly_degree_monotone_algebraic_independence_bounding (by omega) (height_rename_height_degree_bounds_2 _ (hnum l))))
  · simp only [generator_system]
    have h1 := coeff_bound_mul_coefficient_bound_shift (coeff_bound_variable_coefficient_bound_shift (Sum.inr (Sum.inr (Sum.inl 0)) : γ ⊕ variable_index_type_number_field_p_adic_transfer α β μ))
      (pow_ball_containment_algebraic_dependence (height_rename_height_degree_bounds_2 (Sum.map id (Sum.inl ∘ Sum.inl)) hden) E)
    have h2 := degree_add_height_degree_bounds_2 (poly_degree_monotone_algebraic_independence_bounding (Nat.zero_le (1 + g * E)) one_has_property) h1
    exact poly_degree_monotone_algebraic_independence_bounding (by omega) (difference_increases_degree_bound (poly_degree_monotone_algebraic_independence_bounding (by omega : 1 ≤ 1 + g * E + 1) (coeff_bound_variable_coefficient_bound_shift _)) h2)
  · simp only [generator_system]
    have h1 := coeff_bound_mul_coefficient_bound_shift (coeff_bound_variable_coefficient_bound_shift (Sum.inr (Sum.inr (Sum.inr (Sum.inl b))) : γ ⊕ variable_index_type_number_field_p_adic_transfer α β μ))
      (height_rename_height_degree_bounds_2 (Sum.inr ∘ Sum.inl ∘ Sum.inl ∘ e) (monomial_algebraic_independence_bounding_3 (mon i)))
    have h2 := coeff_bound_mul_coefficient_bound_shift (coeff_bound_variable_coefficient_bound_shift (Sum.inr (Sum.inr (Sum.inl 2)) : γ ⊕ variable_index_type_number_field_p_adic_transfer α β μ))
      (coeff_bound_variable_coefficient_bound_shift (Sum.inr (Sum.inr (Sum.inr (Sum.inr (b, i, false)))) : γ ⊕ variable_index_type_number_field_p_adic_transfer α β μ))
    have h3 := degree_add_height_degree_bounds_2 (poly_degree_monotone_algebraic_independence_bounding (by have := h_nat_degree_bound_3 i; omega : 1 + (mon i).degree ≤ g + 1) h1)
      (poly_degree_monotone_algebraic_independence_bounding (by omega : 1 + 1 ≤ g + 1) h2)
    exact poly_degree_monotone_algebraic_independence_bounding (by nlinarith) (difference_increases_degree_bound (poly_degree_monotone_algebraic_independence_bounding (by omega : 1 ≤ g + 1 + 1) (coeff_bound_variable_coefficient_bound_shift _)) h3)

theorem specialize_commutes_with_ring_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (c : γ → R)
    (P : MvPolynomial (γ ⊕ α) ℤ) : map f (specialize c P) = specialize (f ∘ c) P := by
  unfold specialize
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P i hP => cases i <;> simp [hP]

theorem mean_log_abs_norm_equals_real_log {F : Type} [Field F] [NumberField F] (w : ℕ) (hw : 1 ≤ w) :
    mean_log_abs_norm (w : 𝓞 F) = Real.log w := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hnorm : Algebra.norm ℤ (w : 𝓞 F) = (w : ℤ) ^ finrank ℚ F := by
    rw [show (w : 𝓞 F) = algebraMap ℤ (𝓞 F) (w : ℤ) by simp, Algebra.norm_algebraMap, RingOfIntegers.rank]
  have hw1 : (1 : ℝ) ≤ w := by exact_mod_cast hw
  unfold mean_log_abs_norm bounded_height_framework_2.iterate_F_R
  rw [hnorm]
  push_cast
  rw [abs_of_nonneg (by positivity), max_eq_right (one_le_pow₀ hw1), Real.log_pow]
  field_simp

theorem unit_implies_nonzero_constant_coeff {p : ℕ} [Fact p.Prime] {x : witt_vector_over_Zp p} (hx : IsUnit x) : x.coeff 0 ≠ 0 := by
  have h := hx.map WittVector.constantCoeff
  exact h.ne_zero

end bounded_height_framework_2.algebraic_number_theory_minkowski.approximation_teichmuller.uniform_filtration_lift_structure.polynomial_specialization_ball
