module
public import Proofs.height_bound_framework

@[expose] public section

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.height_bound_framework
open MvPolynomial NumberField bounded_height_framework.height_bound_monomial_system

namespace log_house_valuation_properties
variable {F : Type} [Field F] [NumberField F]

theorem height_nonneg_height_bounds_and_polynomial_evaluation (x : 𝓞 F) : 0 ≤ log_house x := Real.log_nonneg (le_max_left _ _)

theorem height_mul_le_add_height_bounds_and_polynomial_evaluation (x y : 𝓞 F) : log_house (x * y) ≤ log_house x + log_house y := by
  have h : house ((x * y : 𝓞 F) : F) ≤ house (x : F) * house (y : F) := by
    push_cast
    exact house_mul_le _ _
  unfold log_house
  rw [← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log (by positivity) (max_le ?_ ?_)
  · exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)
  · exact h.trans (mul_le_mul (le_max_right _ _) (le_max_right _ _) (house_nonneg _) (by positivity))

theorem height_neg_eq_height_bounds_and_polynomial_evaluation (x : 𝓞 F) : log_house (-x) = log_house x := by
  unfold log_house house
  push_cast
  rw [map_neg, norm_neg]

theorem height_integer_embedding_2 (n : ℤ) : log_house (n : 𝓞 F) = negation_vector n := by
  have h : ((n : 𝓞 F) : F) = (n : F) := map_intCast (algebraMap (𝓞 F) F) n
  unfold log_house negation_vector
  rw [h, house_intCast, Int.cast_abs]

theorem one_is_zero_in_ring_int : log_house (1 : 𝓞 F) = 0 := by
  have h := height_integer_embedding_2 (F := F) 1
  push_cast at h
  rw [h]
  simp [negation_vector]

theorem height_zero_is_zero_height_integer_embedding : log_house (0 : 𝓞 F) = 0 := by
  have h := height_integer_embedding_2 (F := F) 0
  push_cast at h
  rw [h]
  simp [negation_vector]

theorem pow_subadditive (x : 𝓞 F) (n : ℕ) : log_house (x ^ n) ≤ n * log_house x := by
  induction n with
  | zero => simp [one_is_zero_in_ring_int]
  | succ n ih =>
    rw [pow_succ]
    push_cast
    linarith [height_mul_le_add_height_bounds_and_polynomial_evaluation (x ^ n) x]

theorem valuation_nonneg_witt_vector_weight_filtration (n : ℤ) : 0 ≤ negation_vector n := Real.log_nonneg (le_max_left _ _)

section monic_homogeneous_degree_condition
variable {R : Type} [CommRing R] {r : ℕ}

abbrev two_variable_inclusion (r : ℕ) : Fin 2 → move_type r := ![move_type.index_zero_index_type_constructors_3, move_type.index_one_index_type_constructors_3]

theorem two_variable_inclusion_injective : Function.Injective (two_variable_inclusion r) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all

theorem mv_poly_rename_evaluation (G : MvPolynomial (Fin 2) R) : witt_vector_coefficient_evaluation R r G = rename (two_variable_inclusion r) G := by
  unfold witt_vector_coefficient_evaluation
  rw [rename_eq_aeval]
  congr 2
  funext i
  fin_cases i <;> rfl

theorem coeff_of_rename_zero_or_original (G : MvPolynomial (Fin 2) R) (c : move_type r →₀ ℕ) :
    (witt_vector_coefficient_evaluation R r G).coeff c = 0 ∨ ∃ u, (witt_vector_coefficient_evaluation R r G).coeff c = G.coeff u := by
  rw [mv_poly_rename_evaluation]
  by_cases h : ∃ u : Fin 2 →₀ ℕ, u.mapDomain (two_variable_inclusion r) = c
  · obtain ⟨u, rfl⟩ := h
    exact Or.inr ⟨u, coeff_rename_mapDomain _ two_variable_inclusion_injective G u⟩
  · exact Or.inl (coeff_rename_eq_zero _ G c fun u hu => absurd ⟨u, hu⟩ h)

theorem coeff_zero_outside_range_log_house_valuation_properties (G : MvPolynomial (Fin 2) R) (c : move_type r →₀ ℕ) (x : move_type r)
    (hx : x ∉ Set.range (two_variable_inclusion r)) (hc : c x ≠ 0) : (witt_vector_coefficient_evaluation R r G).coeff c = 0 := by
  rw [mv_poly_rename_evaluation]
  refine coeff_rename_eq_zero _ G c fun u hu => ?_
  subst hu
  exact absurd (Finsupp.mapDomain_of_notMem_range u x hx) hc

theorem not_in_range_log_house_valuation_properties_2 : (move_type.index_type_constructor : move_type r) ∉ Set.range (two_variable_inclusion r) := by
  rintro ⟨i, hi⟩
  fin_cases i <;> simp at hi

theorem not_in_range_log_house_valuation_properties_3 : (move_type.epsilon_index : move_type r) ∉ Set.range (two_variable_inclusion r) := by
  rintro ⟨i, hi⟩
  fin_cases i <;> simp at hi

theorem product_powers_as_monomial {ι : Type} (s : Finset ι) (f : ι → move_type r) (e : ι → ℕ) :
    ∏ j ∈ s, (X (f j) ^ e j : MvPolynomial (move_type r) R) = monomial (∑ j ∈ s, Finsupp.single (f j) (e j)) 1 := by
  rw [monomial_sum_one]
  simp only [X_pow_eq_monomial]

end monic_homogeneous_degree_condition

theorem valuation_coeff_rename_bounded {r : ℕ} (G : MvPolynomial (Fin 2) (𝓞 F)) {o : ℝ} (ho : 0 ≤ o)
    (hG : ∀ c, log_house (G.coeff c) ≤ o) (c : move_type r →₀ ℕ) : log_house ((witt_vector_coefficient_evaluation (𝓞 F) r G).coeff c) ≤ o := by
  rcases coeff_of_rename_zero_or_original G c with h | ⟨u, h⟩
  · rw [h, height_zero_is_zero_height_integer_embedding]
    exact ho
  · rw [h]
    exact hG u

theorem coeff_bound_rename_minus_monomial {r : ℕ} (G : MvPolynomial (Fin 2) (𝓞 F)) {o : ℝ} (ho : 0 ≤ o)
    (hG : ∀ c, log_house (G.coeff c) ≤ o) (α : 𝓞 F) (m : move_type r →₀ ℕ) (x : move_type r)
    (hx : x ∉ Set.range (two_variable_inclusion r)) (hm : m x ≠ 0) (c : move_type r →₀ ℕ) :
    log_house ((C α * witt_vector_coefficient_evaluation (𝓞 F) r G - monomial m 1).coeff c) ≤ log_house α + o := by
  rw [coeff_sub, coeff_C_mul, coeff_monomial]
  split_ifs with h
  · subst h
    rw [coeff_zero_outside_range_log_house_valuation_properties G m x hx hm, mul_zero, zero_sub, height_neg_eq_height_bounds_and_polynomial_evaluation, one_is_zero_in_ring_int]
    linarith [height_nonneg_height_bounds_and_polynomial_evaluation α]
  · rw [sub_zero]
    linarith [height_mul_le_add_height_bounds_and_polynomial_evaluation α ((witt_vector_coefficient_evaluation (𝓞 F) r G).coeff c), valuation_coeff_rename_bounded G ho hG c]

end log_house_valuation_properties

open log_house_valuation_properties in
theorem main_theorem_18 : log_house_valuation_properties := by
  intro F _ _ r K' G s₀ n₀ M o hr ho hG hs hn hM i c
  have hs1 : negation_vector s₀ ≤ o := by
    have : (1 : ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
    nlinarith [valuation_nonneg_witt_vector_weight_filtration s₀]
  match i with
  | 0 => ?_
  | 1 => ?_
  | 2 => ?_
  | 3 => ?_
  | 4 => ?_
  · simp only [constraint_vector, Matrix.cons_val_zero]
    rw [← C_pow, X_pow_eq_monomial, ← pow_one (X move_type.index_type_constructor), X_pow_eq_monomial, monomial_mul_monomial, one_mul]
    refine (coeff_bound_rename_minus_monomial G ho hG _ _ move_type.index_type_constructor not_in_range_log_house_valuation_properties_2 ?_ c).trans ?_
    · rw [Finsupp.add_apply, Finsupp.single_eq_same]
      omega
    · have := pow_subadditive (s₀ : 𝓞 F) r
      rw [height_integer_embedding_2] at this
      linarith
  · simp only [constraint_vector, Matrix.cons_val_one]
    rw [prod_X_pow_ex, product_powers_as_monomial, ← pow_one (X move_type.epsilon_index), X_pow_eq_monomial, monomial_mul_monomial, one_mul]
    refine (coeff_bound_rename_minus_monomial G ho hG _ _ move_type.epsilon_index not_in_range_log_house_valuation_properties_3 ?_ c).trans ?_
    · rw [Finsupp.add_apply, Finsupp.single_eq_same]
      omega
    · rw [height_integer_embedding_2]
      linarith
  · simp only [constraint_vector, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    rw [← pow_one (X move_type.zeta), ← pow_one (X move_type.beta), X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial,
      one_mul, coeff_sub, coeff_monomial, coeff_C]
    split_ifs with h1 h2 h2
    · subst h1
      have := congrArg (fun m : move_type r →₀ ℕ => m move_type.zeta) h2
      simp at this
    · rw [sub_zero, one_is_zero_in_ring_int]
      linarith
    · rw [zero_sub, height_neg_eq_height_bounds_and_polynomial_evaluation, height_integer_embedding_2]
      linarith
    · rw [sub_zero, height_zero_is_zero_height_integer_embedding]
      linarith
  · simp only [constraint_vector, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons]
    rw [witt_product_polynomial, product_powers_as_monomial, ← pow_one (X move_type.lead), X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial,
      one_mul, coeff_sub, coeff_monomial, coeff_monomial]
    split_ifs <;> simp only [sub_self, sub_zero, zero_sub, height_neg_eq_height_bounds_and_polynomial_evaluation, one_is_zero_in_ring_int, height_zero_is_zero_height_integer_embedding] <;> linarith
  · simp only [constraint_vector, Matrix.cons_val_four, Matrix.tail_cons, Matrix.head_cons]
    have bound_add_diophantine_approximation_bounds_7 (p q : MvPolynomial (move_type r) (𝓞 F)) : (p + q).coeff c = p.coeff c + q.coeff c := by simp
    rw [← pow_one (X move_type.eta_index), ← pow_one (X move_type.index_zero_index_type_constructors_3), ← pow_one (X move_type.theta_index),
      ← pow_one (X move_type.index_one_index_type_constructors_3), X_pow_eq_monomial, X_pow_eq_monomial, X_pow_eq_monomial, X_pow_eq_monomial,
      monomial_mul_monomial, monomial_mul_monomial, one_mul, coeff_sub, bound_add_diophantine_approximation_bounds_7, coeff_monomial, coeff_monomial, coeff_C]
    split_ifs with h1 h2 h3 h4 h5 reduction_coordinate_height_dichotomy h7
    · have := congrArg (fun m : move_type r →₀ ℕ => m move_type.eta_index) (h1.trans h2.symm)
      simp at this
    · have := congrArg (fun m : move_type r →₀ ℕ => m move_type.eta_index) (h1.trans h2.symm)
      simp at this
    · have := congrArg (fun m : move_type r →₀ ℕ => m move_type.eta_index) (h1.trans h4.symm)
      simp at this
    · rw [add_zero, sub_zero, one_is_zero_in_ring_int]
      linarith
    · have := congrArg (fun m : move_type r →₀ ℕ => m move_type.theta_index) (h5.trans reduction_coordinate_height_dichotomy.symm)
      simp at this
    · rw [zero_add, sub_zero, one_is_zero_in_ring_int]
      linarith
    · rw [add_zero, zero_sub, height_neg_eq_height_bounds_and_polynomial_evaluation, height_integer_embedding_2]
      linarith
    · rw [add_zero, sub_zero, height_zero_is_zero_height_integer_embedding]
      linarith

end bounded_height_framework.height_bound_framework
