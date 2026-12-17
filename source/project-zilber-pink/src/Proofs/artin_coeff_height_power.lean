import Proofs.ideal_power_principal
import Proofs.algebraic_number_valuation

namespace bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant NumberField Module height_bound_monomial_system

section
variable {A : matroid_structure_entropy_decomposition_determinant_3} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
  (E : filter_extension_data A.toadmissible_structure_entropy_decomposition_determinant 𝔽 ω) {ι : Type} [Fintype ι] [DecidableEq ι] (S : E.B.M.Sub ι)

private theorem artin_coeff_vanishing (p : Nat.Primes) {x : 𝓞 𝔽} {m : ℤ} (hx : x ≠ 0) (hm : m ≠ 0)
    (pm_intertwining : ¬ ((p : ℕ) : ℤ) ∣ m) (hxm : x ∣ (m : 𝓞 𝔽)) : A.local_relation_at_prime p (integer_matrix_rep_of_integral_element ω ι x) (E.st.e ι S) = 0 := by
  obtain ⟨y, hy⟩ := hxm
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [mul_zero, Int.cast_eq_zero] at hy
    exact hm hy
  have h := valuation_additive_on_products_algebraic_number_theory_minkowski E S p hx hy0
  rw [← hy, valuation_of_integer_embedding_algebraic_number_theory_minkowski E S p hm, padicValInt.eq_zero_of_not_dvd pm_intertwining] at h
  simp only [Nat.cast_zero, zero_mul, ENNReal.ofReal_zero] at h
  exact (add_eq_zero.1 h.symm).1

private theorem height_power_mul (p : Nat.Primes) {x : 𝓞 𝔽} (hx : x ≠ 0) (k : ℕ) :
    A.local_relation_at_prime p (integer_matrix_rep_of_integral_element ω ι (x ^ k)) (E.st.e ι S) = k * A.local_relation_at_prime p (integer_matrix_rep_of_integral_element ω ι x) (E.st.e ι S) := by
  induction k with
  | zero =>
    have h := valuation_of_integer_embedding_algebraic_number_theory_minkowski E S p (q := 1) one_ne_zero
    simpa using h
  | succ k ih =>
    rw [pow_succ, valuation_additive_on_products_algebraic_number_theory_minkowski E S p (pow_ne_zero k hx) hx, ih]
    push_cast
    ring
end

theorem existence_with_characteristic_and_word : existence_with_char_and_word := by
  intro char feasible_set_def A 𝔽 _ _ ω E ℓ ι _ _ S a hS ha
  show A.local_relation_at_prime ℓ (integer_matrix_rep_of_integral_element ω ι a) (E.st.e ι S) = _
  have hw : A.sub_module_closure_inductive (E.st.e ι S) := (feasible_set_def A 𝔽 ω E).1 ι S hS
  have hℓ : (ℓ : ℕ).Prime := ℓ.2
  have : Fact (ℓ : ℕ).Prime := ⟨hℓ⟩
  have moller_character_formula : (0 : ℝ) < finrank ℚ 𝔽 := by exact_mod_cast Module.finrank_pos
  have h_log_pos_4 : 0 < Real.log (ℓ : ℕ) := Real.log_pos (by exact_mod_cast hℓ.one_lt)
  obtain ⟨h, M, α, β, m, hh, hab, hα, hm, h_p_adic_exp, hβ⟩ := prime_factorization_decomposition (ℓ : ℕ) hℓ ha
  have hα0 : α ≠ 0 := by
    rintro rfl
    exact pow_ne_zero h ha (by rw [hab, zero_mul])
  have beta_ne_zero : β ≠ 0 := by
    rintro rfl
    exact pow_ne_zero h ha (by rw [hab, mul_zero])
  have tβ := artin_coeff_vanishing E S ℓ beta_ne_zero hm h_p_adic_exp hβ
  have h_pow_ne_zero : ((ℓ : ℕ) : ℤ) ^ M ≠ 0 := pow_ne_zero _ (by exact_mod_cast hℓ.ne_zero)
  have h_dvd_2 : α ∣ ((((ℓ : ℕ) : ℤ) ^ M : ℤ) : 𝓞 𝔽) := by
    push_cast
    exact hα
  have tα : ∀ p : Nat.Primes, p ≠ ℓ → A.local_relation_at_prime p (integer_matrix_rep_of_integral_element ω ι α) (E.st.e ι S) = 0 := by
    intro p hp
    refine artin_coeff_vanishing E S p hα0 h_pow_ne_zero ?_ h_dvd_2
    intro hdvd
    have h' : (p : ℕ) ∣ (ℓ : ℕ) ^ M := by exact_mod_cast hdvd
    exact hp (Subtype.ext ((Nat.prime_dvd_prime_iff_eq p.2 hℓ).1 (p.2.dvd_of_dvd_pow h')))
  have norm_dives_pow : Algebra.norm ℤ α ∣ ((ℓ : ℕ) : ℤ) ^ (M * finrank ℚ 𝔽) := by
    obtain ⟨γ, hγ⟩ := h_dvd_2
    refine ⟨Algebra.norm ℤ γ, ?_⟩
    rw [← map_mul, ← hγ, ← eq_intCast (algebraMap ℤ (𝓞 𝔽)), Algebra.norm_algebraMap, RingOfIntegers.rank,
      pow_mul]
  have h_norm_dvd : (Algebra.norm ℤ α).natAbs ∣ (ℓ : ℕ) ^ (M * finrank ℚ 𝔽) := by
    have := Int.natAbs_dvd_natAbs.2 norm_dives_pow
    rwa [Int.natAbs_pow, Int.natAbs_natCast] at this
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hℓ).1 h_norm_dvd
  have h_padic_val : padicValInt (ℓ : ℕ) (Algebra.norm ℤ α) = j := by
    rw [padicValInt, hj, padicValNat.prime_pow]
  have h_norm_abs_eq : |((Algebra.norm ℤ α : ℤ) : ℝ)| = ((ℓ : ℕ) : ℝ) ^ j := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, hj]
    push_cast
    rfl
  have h_log_norm_split : local_height_weight α = j * Real.log (ℓ : ℕ) / finrank ℚ 𝔽 := by
    rw [local_height_weight, one_le_pow_2, h_norm_abs_eq, max_eq_right (one_le_pow₀ (by exact_mod_cast hℓ.one_lt.le)), Real.log_pow]
  have hτ := product_formula_valuation E S char hw hα0
  rw [matroid_structure_entropy_decomposition_determinant_3.delta_i, tsum_eq_single ℓ (fun p hp => by rw [matroid_structure_entropy_decomposition_determinant_3.eq_measure_toReal, tα p hp, ENNReal.toReal_zero, mul_zero]),
    matroid_structure_entropy_decomposition_determinant_3.eq_measure_toReal, h_log_norm_split] at hτ
  have hα' : (A.local_relation_at_prime ℓ (integer_matrix_rep_of_integral_element ω ι α) (E.st.e ι S)).toReal = j * finite_strict_complete_distance.theta_log_map S := by
    field_simp at hτ
    nlinarith [hτ]
  have house_pow_le_pow_house := height_power_mul E S ℓ ha h
  rw [hab, valuation_additive_on_products_algebraic_number_theory_minkowski E S ℓ hα0 beta_ne_zero, tβ, add_zero] at house_pow_le_pow_house
  have finrank_eq_3 : (h : ℝ) * (A.local_relation_at_prime ℓ (integer_matrix_rep_of_integral_element ω ι a) (E.st.e ι S)).toReal = j * finite_strict_complete_distance.theta_log_map S := by
    rw [← hα', house_pow_le_pow_house, ENNReal.toReal_mul, ENNReal.toReal_natCast]
  have h_norm_not_dvd : ¬ ((ℓ : ℕ) : ℤ) ∣ Algebra.norm ℤ β := by
    intro hdvd
    obtain ⟨γ, hγ⟩ := hβ
    have h1 : Algebra.norm ℤ β ∣ m ^ finrank ℚ 𝔽 := by
      refine ⟨Algebra.norm ℤ γ, ?_⟩
      rw [← map_mul, ← hγ, ← eq_intCast (algebraMap ℤ (𝓞 𝔽)), Algebra.norm_algebraMap, RingOfIntegers.rank]
    exact h_p_adic_exp ((Nat.prime_iff_prime_int.mp hℓ).dvd_of_dvd_pow (hdvd.trans h1))
  have norm_a_ne_zero : Algebra.norm ℤ a ≠ 0 := Algebra.norm_ne_zero_iff.2 ha
  have boolean_component_weight : h * padicValInt (ℓ : ℕ) (Algebra.norm ℤ a) = j := by
    have e := congrArg (fun z => padicValInt (ℓ : ℕ) (Algebra.norm ℤ z)) hab
    simp only [map_mul, map_pow] at e
    rw [padicValInt.mul (Algebra.norm_ne_zero_iff.2 hα0) (Algebra.norm_ne_zero_iff.2 beta_ne_zero), h_padic_val,
      padicValInt.eq_zero_of_not_dvd h_norm_not_dvd, add_zero, padicValInt, Int.natAbs_pow,
      padicValNat.pow] at e
    rw [← e]
    rfl
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  have key : (A.local_relation_at_prime ℓ (integer_matrix_rep_of_integral_element ω ι a) (E.st.e ι S)).toReal =
      padicValInt (ℓ : ℕ) (Algebra.norm ℤ a) * finite_strict_complete_distance.theta_log_map S := by
    have hv' : (h : ℝ) * padicValInt (ℓ : ℕ) (Algebra.norm ℤ a) = j := by exact_mod_cast boolean_component_weight
    apply mul_left_cancel₀ hh'.ne'
    rw [finrank_eq_3, ← hv']
    ring
  rw [← key, ENNReal.ofReal_toReal (valuation_finite E S hw ℓ a)]

end bounded_height_framework.algebraic_number_theory_minkowski
